-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Order.GuardOrder
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Prog.Classes
public import Lemmas.Quiet.Progress.Async
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Inputs
public import Lemmas.Quiet.Step.CpDrainVisible
public import Lemmas.Quiet.Progress.AsyncCp
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.WfStep
public import Lemmas.Tmem.Tmem1Protocol
public import Lemmas.Flow.NotAsyncWait
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Prog.Poll
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Guarded
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.WriteBytes
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticChecks
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCode
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.StaticCommit
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Query.CpSource
import Lemmas.Flow.TcStLen
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TmemCode
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.MmaLayout
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export.Foot
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export.Commit
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Apart
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.TmemRace.Issue
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Query.CpBytes
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.DqVisible
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.PvVisible
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Tmem
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorLoad
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TensorSrc
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Safe.Base
import Lemmas.Quiet.Progress.TmemOne
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.AllocSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export.Tmem
import Lemmas.Tmem.AllocResult
import Lemmas.Tmem.Tmem1Ready
import Lemmas.Tmem.Tmem1ReadyG
import Lemmas.Tmem.TmemPairHistory
import Lemmas.Tcgen05.TcExtend
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Reg
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.BarSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar.Group
import Lemmas.Step.BulkWaitReady

public section
-- Merged from Guard.lean
/-! # Synchronization is guarded in a safe launch

The premise `SyncGuarded` of the library's asynchronous and released-lane steps
(`Sched.store_stepsQ`, `Sched.mma_steps_cpQ`, `Descent.NextEnvQ.guard`): the objects' records are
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

An issued output store that is not fully done steps (`Sched.store_stepsQ`) when the stores'
sources are fixed (`Sched.StoreSources`, `Prog.storeSources`): every tensor store of the program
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
    Sched.StoreSources L X := by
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
  exact Sched.store_stepsQ wfQuiet_all hmax (Prog.guarded hs hmax.1)
    (Prog.storeSources hpub hmax.1 hFw (Sched.safe_noUb (hs.2 X hmax.1))) hob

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

An open MMA obligation steps (`Sched.mma_steps_cpV`) when every MMA operand byte has a visible
write (`Prog.operandVisible`: the B bytes are the dequantized tile's, `dq_visible`; the PV MMA's A
bytes are the P tile's, `pv_visible`; a QK MMA reads no A byte from shared memory), the copies'
sources are fixed (`Prog.cpSources`: the copy's read keeps the Tensor Memory rule, `cp_readOk`, and
each source byte has its query load, `cp_bytes`), the A operands in Tensor Memory are apart from
the writes (`mma_aApart`), the layouts are injective and the kernel has no shift. An open commit
obligation steps (`Sched.commit_stepsQ`) when the MMAs it tracks have started, and otherwise the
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

/-- **The copies' sources are fixed** (`CpSourcesT`). -/
theorem Prog.cpSources (hp : Pre P L m) (hIn : Top.Inputs P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) :
    CpSourcesT L Assumptions.all X := by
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
  have hnu := Sched.safe_noUb (hs.2 X hmax.1)
  have hT := tmem_rows hp hmax.1 hFw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact Sched.mma_steps_cpV wfQuiet_all hmax (Prog.guarded hs hmax.1)
      (Prog.operandVisible hp hIn hmax.1 hFw) (TmRace.mma_aApart hp hmax.1 hT)
      (mmaLayoutInjective hmax.1) (Prog.cpSources hp hIn hmax.1 hFw)
      (fun _ _ ⟨pc, he⟩ => PTX.Flow.no_shift_of_code hmax.1 code_noShift he _ rfl) hob
  · by_cases starts : ∀ x i, AsyncCopy.TracksMma X x i → X.async.mmaStarted x = true
    · exact Sched.commit_stepsQ wfQuiet_all hmax starts (Prog.commitPrev hp hmax.1) hob
    · push Not at starts
      obtain ⟨x, _, tracked, missing⟩ := starts
      obtain ⟨_, _, issue, _⟩ := tracked
      refine .inr ⟨X, .mma, hmax, fun drained => ?_, by simp [Sched.rank]⟩
      exact missing (hmax.1.tma.2.1.2 x (drained x issue))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Tensor.lean
/-! # Progress class: the tensor loads

An issued tensor load steps (`Sched.tensor_stepsQ`) when its sources are fixed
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
  exact Sched.tensor_stepsQ wfQuiet_all hmax
    (Prog.tensorSources hp hmax.1 hFw (Sched.safe_noUb (hs.2 X hmax.1))) hob

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Tmem.lean
/-! # Progress class: the Tensor Memory's release

Warp 0 of each CTA makes every paired Tensor Memory operation, in group 1 (`Safe.tmemOne`, the
`cta_group::1` facts of safety), so the library's `Sched.tmem_one_stepsQ` steps an open `.tmem`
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
  exact Sched.tmem_one_stepsQ wfQuiet_all hmax (Safe.tmemOne hp hIn hmax.1 hFw).toTmem1Ops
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
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A lane whose allocation is performed but not published steps**: lane 0 of its warp is
at the store, earlier. -/
theorem Prog.publish_steps (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow P L X) {g pc n : Nat}
    {grp : CtaGroup} {dst : Option Loc} (hg : Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)) (hl : PTX.laneOf L g ≠ 0)
    (hmiss : ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out) :
    Sched.Steps (timed P L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := Sched.safe_noUb (hs.2 X hX)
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
    have hph : Frame.Pending L X (r.own.event L 0).1 := by
      refine ⟨hlt, Sched.not_canceled_of_peer hX hg.1 (List.ne_nil_of_length_pos hlen)
        (Sched.cluster_of_sameWarp (sameWarp_symm hsw)), fun _ hExit => ?_⟩
      have h1 := Sched.exit_get hExit
      rw [show (X.tr (r.own.event L 0).1).length - 1 = (r.own.event L 0).2 by omega] at h1
      rw [show X.get ((r.own.event L 0).1, (r.own.event L 0).2) = _ from hl0] at h1
      cases h1
    exact Sched.earlier_steps hmax hrel hph (alloc_earlier hp hX hFw hl0 hpc0 hlast.symm hzero
      he (alloc_pc hp hX hFw hg.1 he) (by omega) hl)

/-- **A lane blocked at a Tensor Memory resource operation steps.** -/
theorem Prog.tmem_steps (hp : Pre P L m) (hIn : Top.Inputs P L m)
    (hs : SafeGoal kernel Assumptions.all L m) (hmax : Maximal L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g : Nat} (hpd : Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (h : Sched.TmemWait L X g) : Sched.Steps (timed P L) m X (.thread g) := by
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

A pending lane that is not released is blocked by its last event (`Sched.thread_cases`): a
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
  obligation ranks below the lane (`Sched.rank_store_lt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem noAsyncWaitCode : kernel.code.all (fun ins => !asyncWaitOp ins.op) = true := by
  decide +kernel

/-- **A lane blocked at a bulk-group wait steps**: the code issues no bulk copy, so the wait
waits for the tensor stores, whose open obligation ranks below the lane. -/
theorem Prog.bulk_steps (hmax : Maximal L kernel Assumptions.all m X) {g : Nat}
    (hrel : ¬ Step.Released L X g) (hw : Sched.BulkWait L X g) :
    Sched.Steps (timed P L) m X (.thread g) := by
  obtain ⟨pc, mode, n, hq, hr⟩ := hw
  refine .inr ⟨X, .store, hmax, fun hd => hr ?_, Sched.rank_store_lt hrel⟩
  exact Step.BulkWait.ready_of_drained hmax.1 hq hd fun i s hi _ => (noCopy hmax.1 hi).elim

/-- **A pending lane that is not released steps.** -/
theorem Prog.blocked (hp : Pre P L m) (hIn : Top.Inputs P L m) :
    Prog.BlockedSteps P L m := by
  intro hs X hmax hFw g hpd hrel
  have hX := hmax.1
  have hna : ∀ pc n, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .asyncWait n⟩ :=
    fun pc n he => no_kind_of_code hX asyncWaitOp (fun k => ∃ n, k = .asyncWait n)
      (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => fires_asyncWait_op hf hk)
      noAsyncWaitCode he ⟨n, rfl⟩
  rcases Sched.thread_cases hX hpd.1 hna hrel with h | h | h | h | h | h | h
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

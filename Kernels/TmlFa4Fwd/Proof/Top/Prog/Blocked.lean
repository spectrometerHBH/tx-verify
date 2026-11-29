-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Kernel.Progress.Rank
public import Kernels.TmlFa4Fwd.Proof.Progress.Time
public import Kernels.TmlFa4Fwd.Proof.Progress.Clock
public import Kernels.TmlFa4Fwd.Proof.Common.Roles
public import Kernels.TmlFa4Fwd.Proof.Lib.Export
public import Kernels.TmlFa4Fwd.Proof.Top.Register
public import Kernels.TmlFa4Fwd.Proof.Top.Prog.Issue
public import Lemmas.Flow.NotBulkGroup
public import Lemmas.Kernel.Progress.Blocked
public import Lemmas.Flow.NotAsyncWait
public import Lemmas.Flow.NotClc
public import Lemmas.Kernel.Progress.Reg
public import Kernels.TmlFa4Fwd.Proof.SmWarp.Export.Follow
public import Lemmas.Kernel.NextReads
public import Lemmas.Kernel.Progress.WarpCollPair
public import Lemmas.Kernel.Progress.WarpCollRel
import Kernels.TmlFa4Fwd.Proof.Top.Prog.Entry
import Kernels.TmlFa4Fwd.Proof.Common.Frame
import Kernels.TmlFa4Fwd.Proof.Common.View
import Kernels.TmlFa4Fwd.Proof.Epilogue.Export.Bound
import Kernels.TmlFa4Fwd.Proof.Loader.Export.TimeLag
import Kernels.TmlFa4Fwd.Proof.Protocol.Bar.Count
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Top.Base
import Kernels.TmlFa4Fwd.Proof.Common.Sound
import Kernels.TmlFa4Fwd.Proof.Mma.Export.AllocNext
import Kernels.TmlFa4Fwd.Proof.Progress.OutputDrain
import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem.Ops
import Lemmas.Kernel.Progress.TcColl
import Lemmas.Tmem.AllocResult
import Lemmas.Tmem.Tmem1Ready
import Kernels.TmlFa4Fwd.Assumptions.WellFormed
import Kernels.TmlFa4Fwd.Flow.Code
import Kernels.TmlFa4Fwd.Proof.Correction.Export.TcTime
import Kernels.TmlFa4Fwd.Proof.Lib.NoTc
import Kernels.TmlFa4Fwd.Proof.Mma.Export.TcTime
import Kernels.TmlFa4Fwd.Proof.Protocol.Bar.Times
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.TcTime
import Lemmas.Flow.NotBulk
import Lemmas.Kernel.Progress.BarGroup
import Lemmas.Kernel.Progress.BarGroupU
import Lemmas.Kernel.Progress.TcCollU
import Kernels.TmlFa4Fwd.Proof.Correction.Export.CollPair
import Kernels.TmlFa4Fwd.Proof.Epilogue.Export.CollPair
import Kernels.TmlFa4Fwd.Proof.Loader.Export.CollPair
import Kernels.TmlFa4Fwd.Proof.Mma.Export.CollPair
import Kernels.TmlFa4Fwd.Proof.Protocol.KV.Obj
import Kernels.TmlFa4Fwd.Proof.Softmax.Export.CollPair
import Lemmas.Kernel.Progress.WarpCollRelU
import Lemmas.Kernel.Progress.WarpCollPairU

@[expose] public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Top

section RegTime
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A role's entry is at `scanBase`. -/
theorem entry_time {g : Nat} {i : Role} {d : (frag p L g i).D} {n : Cls → Nat} (hE : IsEntry i d) :
    Progress.time p L g (.inr ⟨i, d⟩, n) = Progress.scanBase := by
  cases i <;> simp only [IsEntry] at hE
  case mma => subst hE; rfl
  all_goals simp [Progress.time, Progress.roleTime, Progress.Out.time, Progress.Cr.time,
    Progress.Sm.time, Progress.Ld.time, hE, Progress.Cr.part, Progress.Cr.endOff,
    Progress.Sm.place, Progress.Sm.pre, Progress.Sm.endOff, Softmax.Control.D.scheduler,
      Correction.Control.D.scheduler]

/-- **A lane without a register request is at or before `scanBase`.** -/
theorem reg_before (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {h : Nat} (hh : h < L.threads)
    (hno : ∀ j pc inc n inst, X.get (h, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) :
    Sched.threadTime (Progress.timed p L) X h ≤ Progress.scanBase := by
  have key : ∀ k σ, k ≤ (X.tr h).length → Frame.stateAt (thread p L) X h k = some (some σ) →
      (Progress.time p L h σ < Progress.scanBase) ∨
        (k = (X.tr h).length ∧ Progress.time p L h σ = Progress.scanBase) := by
    intro k σ hk hσ
    obtain ⟨σ, n⟩ := σ
    rcases σ with s | r
    · refine .inl (Progress.startTime_lt fun r he => ?_)
      exact jr_start_site ((goodR' hp hX hh k).2 _ hσ) r he
    · obtain ⟨j, hj, i, n', hσ'⟩ := first_role k r n hσ
      have hE : IsEntry i (frag p L h i).init := by cases i <;> first | rfl | trivial
      have hJ := (goodR' hp hX hh j).2 _ hσ'
      have hlen : (X.tr h).length ≤ j := by
        by_contra hlt
        obtain ⟨e, he⟩ : ∃ e, X.get (h, j) = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega : j < (X.tr h).length)⟩
        obtain ⟨inc, nn, inst, hke⟩ := entry_fires hp hX hσ' hE hJ he (by
          obtain ⟨pc,kind⟩ := e; rintro f rfl; exact hub ⟨_,pc,f,he⟩)
        obtain ⟨pc, kd⟩ := e
        simp only at hke
        subst hke
        exact hno _ _ _ _ _ he
      obtain rfl : k = j := by omega
      rw [hσ] at hσ'
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hσ'
      obtain ⟨rfl, -⟩ := hσ'
      exact .inr ⟨by omega, entry_time hE⟩
  unfold Sched.threadTime
  split
  · rename_i d hd
    rcases key _ d le_rfl hd with h1 | ⟨-, h1⟩
    · exact h1.le
    · exact h1.le
  · exact Nat.zero_le _
  · split
    · rename_i hn _ d hd
      rcases key _ d (by omega) hd with h1 | ⟨h2, -⟩
      · exact h1
      · exfalso
        rw [← h2, hd] at hn
        cases hn
    · exact Nat.zero_le _

/-- A state of a scheduler pass after three collectives is after `scanBase`. -/
theorem pass_after {late coll : Bool} {c : Nat} (hc : 3 ≤ c) :
    Progress.scanBase <
      Progress.passTime (if late then Progress.endBase p else Progress.scanBase) c coll := by
  have := Progress.scanBase_le_endBase p
  unfold Progress.passTime
  split_ifs <;> omega

/-- **After its register request a lane is later than `scanBase`.** -/
theorem reg_after (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k pc n inst : Nat} {inc : Bool} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ∃ d, Frame.stateAt (thread p L) X g (k + 1) = some (some d) ∧
      Progress.scanBase < Progress.time p L g d := by
  obtain ⟨-, i, d, n0, hσ, hE⟩ := req_at hp hX (launchFollow hp hX) he
  have hJ := (goodR' hp hX hg k).2 _ hσ
  have step : ∀ d', (frag p L g i).next d ⟨pc, .setMaxReg inc n inst⟩ = some (some d') →
      Frame.stateAt (thread p L) X g (k + 1) = some (some (.inr ⟨i, d'⟩,
        Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩)) := by
    intro d' h
    rw [Frame.stateAt_succ (C := thread p L) (show (X.tr g)[k]? = _ from he), hσ]
    show (thread p L g).next (.inr ⟨i, d⟩, n0) _ = _
    simp [thread, glued, Code.counted, Code.glue, h]
  have h3 : n0 .shfl = Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩ .shfl := by
    simp [Code.bump, cls, Execution.isShfl]
  cases i with
  | stub r => exact (JR.not_stub hJ).elim
  | softmax =>
    obtain ⟨site, v, kk⟩ := d
    simp only [IsEntry] at hE
    subst hE
    refine ⟨_, step _ rfl, ?_⟩
    simp [Progress.time, Progress.roleTime, Progress.Sm.time, Progress.Sm.place, Progress.Sm.pre,
      Progress.Sm.endOff, Softmax.Control.D.scheduler, Softmax.Control.erase]
  | correction =>
    obtain ⟨site, v, kk⟩ := d
    simp only [IsEntry] at hE
    subst hE
    refine ⟨_, step _ rfl, ?_⟩
    simp [Progress.time, Progress.roleTime, Progress.Cr.time, Progress.Cr.part,
      Progress.Cr.endOff, Correction.Control.D.scheduler, Correction.Control.erase]
  | epilogue =>
    have hF := (JR.epilogue hJ).2.1
    obtain ⟨site, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17⟩ := d
    simp only [IsEntry] at hE
    subst hE
    have hn : n0 .shfl = 3 ∧ n0 .vote = 0 := hF
    have hv : Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩ .vote = 0 := by
      simp [Code.bump, cls, hn.2, isFullVote, voteClass]
    refine ⟨_, step _ rfl, ?_⟩
    have h3' : 3 ≤ Progress.collCount
        (Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩) := by
      unfold Progress.collCount
      omega
    have h1 := pass_after (p := p) (late := false) (coll := true) h3'
    have h2 := pass_after (p := p) (late := false) (coll := false) h3'
    simp only [Progress.time, Progress.roleTime]
    split <;> simpa [Progress.Out.time, Progress.Out.tail, Progress.Out.late, Progress.Out.coll,
      Epilogue.Scan.late, Epilogue.Site.shfl, Epilogue.Site.ballot] using by assumption
  | loader b =>
    have hF := ((JR.loader hJ).2.2 (ub_zero hX he hσ)).2
    obtain ⟨site, v, kk⟩ := d
    simp only [IsEntry] at hE
    subst hE
    have hn : n0 .shfl = 3 ∧ n0 .vote = 0 ∧ n0 (.load .commit) = 0 := hF
    have hc : Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩ (.load .commit) = 0 := by
      simp [Code.bump, cls, hn.2.2, Loader.cls]
    refine ⟨_, step _ rfl, ?_⟩
    have h3' : 3 ≤ Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩ .shfl -
        32 * Code.bump (cls L g) n0 ⟨pc, .setMaxReg inc n inst⟩ (.load .commit) + 0 := by
      omega
    have h1 := pass_after (p := p) (late := false) (coll := true) h3'
    have h2 := pass_after (p := p) (late := false) (coll := false) h3'
    simp only [Progress.time, Progress.roleTime, Loader.passStart, Loader.D.ite,
      Bool.false_eq_true, ↓reduceIte]
    split <;> simpa [Progress.Ld.time, Progress.Ld.late, Progress.Ld.toE, Progress.Out.ballots,
      Progress.Out.coll, Epilogue.Scan.late, Epilogue.Site.shfl, Epilogue.Site.ballot] using
        by assumption
  | mma =>
    simp only [IsEntry] at hE
    subst hE
    refine ⟨_, step _ rfl, ?_⟩
    show Progress.scanBase < Progress.scanBase + 1
    omega
end RegTime

section TmemBulk
open PTX PTX.Proof PTX.Flow

set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem kernel_noBulkGroup :
    kernel.code.all (fun ins => !Flow.bulkGroupOp ins.op) = true := by decide +kernel

/-- **A lane whose allocation is performed but not published steps**: lane 0 of its warp is at the
store. -/
theorem publish_steps (hp : Pre p L m)
    (hmax : Maximal L kernel Assumptions.all m X) {g pc n : Nat} {grp : CtaGroup}
    {dst : Option Loc} (hg : Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (he : X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)) (hl : laneOf L g ≠ 0)
    (hmiss : ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out) :
    StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hto := tmem1Ops hp hX (launchFollow hp hX)
  obtain ⟨cta, r, hr, lane, hlane⟩ := hperf
  have hv := ((hX.tmemPair.1 cta).1 r hr).2.2
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get he
    omega
  have hgw : Prologue.warpIndex L g = 12 := (hto.event hg.1 he).1
  -- the leader's event
  have hget := hv.2.2.1 lane
  rw [hlane, he] at hget
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hget
  obtain ⟨rfl, rfl, rfl, hact⟩ := hget
  have hl0 := hv.2.2.1 0
  rw [← hact] at hl0
  have hprop := Tmem.Pair.WarpRequest.event_props hv 0
  have hlt := hprop.2.2
  have hlw : Prologue.warpIndex L (r.own.event L 0).1 = 12 := (hto.event hlt hl0).1
  have hzero : laneOf L (r.own.event L 0).1 = 0 := by
    have hwl : r.own.warp * 32 < L.block := by have := hv.2.1; omega
    simp only [laneOf, Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero]
    rw [Nat.mul_comm r.own.cta, Nat.mul_add_mod, Nat.mod_eq_of_lt hwl]
    simp
  obtain ⟨-, hdst, nl, hσl⟩ := Mma.alloc_after hp hX hlw (g := (r.own.event L 0).1)
    (k := (r.own.event L 0).2) hl0
  have hcta : (r.own.event L 0).1 / L.block = r.own.cta := hprop.1
  have hll := len_of_get hl0
  by_cases hlater : (r.own.event L 0).2 + 1 < (X.tr (r.own.event L 0).1).length
  · exfalso
    obtain ⟨bytes, hs⟩ := Mma.alloc_store hp hX hlw hzero hl0
      (List.getElem?_eq_getElem hlater :
        X.get ((r.own.event L 0).1, (r.own.event L 0).2 + 1) = some _)
    have hst : X.get ((r.own.event L 0).1, (r.own.event L 0).2 + 1) = some _ :=
      List.getElem?_eq_getElem hlater
    rw [hs] at hst
    have hres := Tmem.Pair.AllocResult.of_warpRequest hv hact.symm hdst rfl hcta hst lane
    rw [hlane] at hres
    exact hmiss ⟨_, _, hres⟩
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
    refine Sched.earlier_steps hmax hrel hph ?_
    obtain ⟨-, -, ng, hσg⟩ := Mma.alloc_after hp hX hgw he
    rw [Nat.sub_add_cancel hlen] at hσg
    rw [hlast] at hσl
    rw [Sched.threadTime_of hσl, Sched.threadTime_of hσg]
    simp only [hzero, hl, ↓reduceIte]
    simp [Progress.timed, Progress.time, Progress.roleTime, Progress.Mm.startT, Progress.Mm.time,
      Mma.Site.pipe, Progress.Mm.endOff]

/-- **A lane blocked at a Tensor Memory resource operation steps.** -/
theorem tmem_steps (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X)
    (htw : ∀ {g : Nat}, Frame.Pending L X g → ¬ Step.Released L X g → Sched.TcWait L X g →
      StepsAt p L m X (.thread g)) {g : Nat} (hpd : Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) (h : Sched.TmemWait L X g) :
    StepsAt p L m X (.thread g) := by
  have hX := hmax.1
  have hto := tmem1Ops hp hX (launchFollow hp hX)
  obtain ⟨pc, grp, dst, act, he, hnr⟩ := h
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get he
    omega
  by_cases hperf : Tmem.Pair.Performed L X (g, (X.tr g).length - 1)
  · have hm : ∃ n, act = .alloc n ∧ laneOf L g ≠ 0 ∧
        ¬ ∃ store out, Tmem.Pair.AllocResult L X store (g, (X.tr g).length - 1) out := by
      by_contra hn
      refine hnr (Tmem.Pair.ReturnReady.ready hX.tmemPair he
        ⟨hperf, fun _ => Tmem.One.covered_of_performed hX hto hperf⟩ fun n hna hl => ?_)
      by_contra hmiss
      exact hn ⟨n, hna, hl, hmiss⟩
    obtain ⟨n, rfl, hl, hmiss⟩ := hm
    exact publish_steps hp hmax hpd hrel he hperf hl hmiss
  · have hk : X.TcK (g, (X.tr g).length - 1)
        (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl) := ⟨⟨_, he, rfl⟩, rfl⟩
    by_cases hall : ∀ h, h < L.threads → SameWarp L g h →
        ∃ j, X.TcK (h, j) (((X.tr g).take ((X.tr g).length - 1)).countP isTcColl)
    · have hsafe := hs.2 X hX
      obtain ⟨c, r, hR⟩ := Tmem.One.entry_ready hX hto
        ⟨hp.cluster.2.2, by rw [hp.cluster.1, Nat.mod_one]⟩
        (fun h => hsafe (by simp [Unsafe, h])) hpd.1 he hperf hk hall
      obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hX hR
        (wfStepAll.quiet hX Tmem.Pair.le_recordEntry rfl (Execution.noNewRead_of_tr rfl))
      exact .inl ⟨Y, hY, hle, hsize⟩
    · exact htw hpd hrel ⟨_, hlen, hk, hall⟩

/-- **A lane blocked at a bulk-group wait steps.** -/
theorem bulk_steps (hmax : Maximal L kernel Assumptions.all m X) {g : Nat}
    (hrel : ¬ Step.Released L X g) (h : Sched.BulkWait L X g) : StepsAt p L m X (.thread g) :=
  Progress.drain_steps hmax (fun _ _ hi => Flow.no_bulkGroup hmax.1 kernel_noBulkGroup hi) hrel h
end TmemBulk

section Blocked
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- The code has no `cp.async.wait_group`. -/
theorem kernel_noAsyncWait : kernel.code.all (fun ins => !Flow.asyncWaitOp ins.op) = true := by
  decide +kernel

/-- **The time table's facts for the blocked kinds**: after a warp-collective
`tcgen05` event or a named-barrier event a lane is later or stopped; a lane of the warp that has
made no more such events is no later than the lane's state before its event. -/
structure Prog.Blocked.Times (p : Params) (L : Launch) (X : Execution) : Prop where
  tcLag : ∀ {g h j k : Nat} {d : (thread p L g).D}, g < L.threads → h < L.threads →
    SameWarp L g h → X.TcK (g, j) k → Frame.stateAt (thread p L) X g j = some (some d) →
    (X.tr h).countP isTcColl ≤ k →
    Sched.threadTime (Progress.timed p L) X h ≤ Progress.time p L g d
  tcAfter : ∀ {g j k : Nat} {d : (thread p L g).D}, g < L.threads → X.TcK (g, j) k →
    Frame.stateAt (thread p L) X g j = some (some d) →
    (∃ d', Frame.stateAt (thread p L) X g (j + 1) = some (some d') ∧
      Progress.time p L g d < Progress.time p L g d') ∨
      Frame.stateAt (thread p L) X g (j + 1) = none
  barAfter : ∀ {g j pc id : Nat} {cnt : Option Nat} {md : BarMode} {d : (thread p L g).D},
    g < L.threads → X.get (g, j) = some ⟨pc, .bar id cnt md⟩ →
    Frame.stateAt (thread p L) X g j = some (some d) →
    (∃ d', Frame.stateAt (thread p L) X g (j + 1) = some (some d') ∧
      Progress.time p L g d < Progress.time p L g d') ∨
      Frame.stateAt (thread p L) X g (j + 1) = none
  barLagWarp : ∀ {g y j pc id : Nat} {cnt : Option Nat} {md : BarMode} {d : (thread p L g).D},
    g < L.threads → y < L.threads → SameWarp L g y →
    X.get (g, j) = some ⟨pc, .bar id cnt md⟩ → Frame.stateAt (thread p L) X g j = some (some d) →
    (X.tr y).countP (Execution.isBarId id) ≤ ((X.tr g).take j).countP (Execution.isBarId id) →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
        Sched.threadTime (Progress.timed p L) X y ≤ Progress.time p L g d

/-- **The named barriers' participant groups**, with the lag of a participant lane before a
`bar.sync`. -/
def Prog.Blocked.BarGroups (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∃ G : Nat → Nat → Prop,
    (∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id ∧
        ∀ w ∈ q, G id w) ∧
    ∀ {g y j pc id : Nat} {cnt : Option Nat} {d : (thread p L g).D},
      g < L.threads → y < L.threads → y / L.block = g / L.block → G id (y % L.block / 32) →
      X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ →
      Frame.stateAt (thread p L) X g j = some (some d) →
      (X.tr y).countP (Execution.isBarId id) ≤ ((X.tr g).take j).countP (Execution.isBarId id) →
        (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
          Sched.threadTime (Progress.timed p L) X y ≤ Progress.time p L g d

/-- **The named barriers' participant groups**, with the lag of a participant lane. -/
theorem blocked_groups (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : Prog.Blocked.BarGroups p L X :=
  ⟨barGroup, fun _ he => bar_group hp hX (launchFollow hp hX) he,
    fun _ hy hc hG he hσ hle =>
      bar_lag hp hX (launchFollow hp hX) (Sched.safe_noUb (hs.2 X hX)) he hσ hy hc
        (.inl ⟨rfl, hG⟩) hle⟩

/-- **The time table's facts**: the softmax and correction warps' `tcgen05` events (`soft_tcLag`,
`corr_tcLag`), the MMA warp's resource events (`mma_tcLag`, `tc_next`); the output and loader warps
have no `tcgen05` event. -/
theorem blocked_times (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) :
    Prog.Blocked.Times p L X := by
  have hX := hmax.1
  have hub := Sched.safe_noUb (hs.2 X hX)
  have hFw := launchFollow hp hX
  have hno : ∀ {g j k : Nat}, 13 ≤ Prologue.warpIndex L g → ¬ X.TcK (g, j) k := by
    rintro g j k hw ⟨⟨e, he, hcl⟩, -⟩
    rw [noTc_of_warp hp hX hFw hw he] at hcl
    cases hcl
  refine ⟨fun {g h j k d} hg hh hsw hK hσ hle => ?_, fun {g j k d} hg hK hσ => ?_,
    fun _ he hσ => .inl (bar_after hp hX hFw hub he hσ), fun _ hy hsw he hσ hle =>
      bar_lag hp hX hFw hub he hσ hy hsw.1.2.2.symm (.inr hsw.2.symm) hle⟩
  · rcases Nat.lt_or_ge (Prologue.warpIndex L g) 12 with h1 | h1
    · rcases Nat.lt_or_ge (Prologue.warpIndex L g) 8 with h8 | h8
      · exact soft_tcLag hp hX hFw hub h8 hg hsw hK hσ hle
      · exact corr_tcLag hp hX hFw hub h8 (by omega) hg hsw hK hσ hle
    rcases Nat.lt_or_ge (Prologue.warpIndex L g) 13 with h2 | h2
    · exact Mma.mma_tcLag hp hX hub hg (by omega) hFw hsw hK hσ hle
    · exact (hno h2 hK).elim
  · rcases Nat.lt_or_ge (Prologue.warpIndex L g) 12 with h1 | h1
    · have htr : Frame.Tracked (thread p L) X := fun h k hh => (goodR' hp hX hh k).1
      rcases Nat.lt_or_ge (Prologue.warpIndex L g) 8 with h8 | h8
      · exact soft_tcAfter hp hX hFw hub h8 hg htr hK hσ
      · exact corr_tcAfter hp hX hFw hub h8 (by omega) hg htr hK hσ
    rcases Nat.lt_or_ge (Prologue.warpIndex L g) 13 with h2 | h2
    · left
      obtain ⟨⟨e, he, hcl⟩, -⟩ := hK
      have hne : ∀ f, e.kind ≠ .ub f := fun f hf => by
        obtain ⟨pc, kd⟩ := e
        simp only at hf
        subst hf
        cases hcl
      obtain ⟨σ', hn, ht⟩ := Mma.tc_next ((Mma.mma_tc_ev hp hX (by omega) hFw he hne hσ).2 hcl) e
      refine ⟨σ', ?_, ht⟩
      rw [Frame.stateAt_succ (C := thread p L) (show (X.tr g)[j]? = some e from he), hσ]
      exact hn
    · exact (hno h2 hK).elim

/-- **A blocked pending lane steps**, for every consistent execution. -/
theorem Prog.blocked (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    ∀ X, Maximal L kernel Assumptions.all m X → ∀ g, Frame.Pending L X g →
      ¬ Step.Released L X g → StepsAt p L m X (.thread g) := by
  intro X hmax g hpd hrel
  have hX := hmax.1
  have hC : ∀ g < L.threads, ((Progress.timed p L).code g).SoundU :=
    fun g hg => thread_sound hp hg
  have htr : Frame.Tracked (Progress.timed p L).code X :=
    fun h k hh => (goodR' hp hX hh k).1
  have hwf : Assumption.WfStep (fun _ => true) L kernel m Assumptions.all :=
    fun X Y hX hle hord hr =>
      Assumptions.wfStep X Y hX hle (fun e r h1 h2 j pc sp hj _ hlt hno =>
        hord e r h1 h2 j pc sp hj rfl hlt hno) hr
  have hna : ∀ pc n, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .asyncWait n⟩ :=
    fun pc n he => Flow.no_kind_of_code hX Flow.asyncWaitOp (fun k => ∃ n, k = .asyncWait n)
      (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => Flow.fires_asyncWait_op hf hk)
      kernel_noAsyncWait he ⟨n, rfl⟩
  obtain ⟨G, hgroup, hlagS⟩ := blocked_groups hp hs hX
  have hT := blocked_times hp hs hmax
  have hmatch : Sched.RegMatch L X := regMatch hp hX
  have hexit : Sched.RegExit L X := regExit hp hX
  rcases Sched.thread_cases hX hpd.1 hna hrel with h | h | h | h | h | h | h
  · exfalso
    obtain ⟨pc, op, he, -⟩ := h
    exact Flow.no_kind_of_code hX Flow.clusterOp (fun k => ∃ op, k = .cluster op)
      (fun _ ⟨_, h⟩ => by cases h)
      (fun hf ⟨_, hk⟩ => by rw [Flow.fires_cluster_op hf hk]; rfl) kernel_noCluster he ⟨op, rfl⟩
  · exact Sched.reg_steps hs hmatch hexit (by rw [hp.block])
      (fun hh hno => reg_before hp hX (Sched.safe_noUb (hs.2 X hX)) hh hno) (fun hg he =>
          reg_after hp hX hg he) hmax hpd
      hrel h
  · exact tmem_steps hp hs hmax (fun hpd hrel h =>
      Sched.tc_stepsU hC hs htr hT.tcLag hT.tcAfter hmax hpd hrel h) hpd hrel h
  · exact Sched.barGroup_sync_stepsU hwf hC hs hgroup hT.barAfter hlagS htr hmax hpd hrel h
  · exact Sched.tc_stepsU hC hs htr hT.tcLag hT.tcAfter hmax hpd hrel h
  · exact Sched.barGroup_arrive_stepsU hwf hC hs hgroup hT.barAfter hT.barLagWarp htr hmax hpd
      hrel h
  · exact bulk_steps hmax hrel h
end Blocked

section WarpColl
open PTX PTX.Proof PTX.Flow

variable {p : Params} {L : Launch} {m : Mem0}

/-- The code has no mode vote. -/
theorem kernel_noVoteMode : kernel.code.all (fun ins => !Sched.voteModeOp ins.op) = true := by
  decide +kernel

/-- The static part of a collective state, by its warp. -/
private noncomputable def warpShape (p : Params) (L : Launch) (g : Nat) (σ : (thread p L g).D) :
    Sched.CollShape :=
  if Prologue.warpIndex L g < 8 then softShape p L g σ
  else if Prologue.warpIndex L g < 12 then corrShape p L g σ
  else if Prologue.warpIndex L g = 12 then mmaShape p L g σ
  else if Prologue.warpIndex L g = 13 then outShape p L g σ else ldShape p L g σ

private theorem warp_cases (hp : Pre p L m) (g : Nat) : Prologue.warpIndex L g < 8 ∨
    (8 ≤ Prologue.warpIndex L g ∧ Prologue.warpIndex L g ≤ 11) ∨ Prologue.warpIndex L g = 12 ∨
    Prologue.warpIndex L g = 13 ∨ ∃ b, Prologue.warpIndex L g = Loader.wOf b := by
  have h16 := Prologue.warpIndex_lt hp g
  by_cases h14 : Prologue.warpIndex L g = 14
  · exact .inr (.inr (.inr (.inr ⟨false, h14⟩)))
  · by_cases h15 : Prologue.warpIndex L g = 15
    · exact .inr (.inr (.inr (.inr ⟨true, h15⟩)))
    · omega

private theorem soft_shape {g : Nat} (h : Prologue.warpIndex L g < 8) :
    warpShape p L g = softShape p L g := by
  funext σ; simp only [warpShape, h, ite_true]

private theorem corr_shape {g : Nat}
    (h : 8 ≤ Prologue.warpIndex L g ∧ Prologue.warpIndex L g ≤ 11) :
    warpShape p L g = corrShape p L g := by
  funext σ
  simp only [warpShape, show ¬ Prologue.warpIndex L g < 8 by omega,
    show Prologue.warpIndex L g < 12 by omega, ite_false, ite_true]

private theorem mma_shape {g : Nat} (h : Prologue.warpIndex L g = 12) :
    warpShape p L g = mmaShape p L g := by
  funext σ; simp [warpShape, h]

private theorem out_shape {g : Nat} (h : Prologue.warpIndex L g = 13) :
    warpShape p L g = outShape p L g := by
  funext σ; simp [warpShape, h]

private theorem ld_shape {g : Nat} {b : Bool} (h : Prologue.warpIndex L g = Loader.wOf b) :
    warpShape p L g = ldShape p L g := by
  have hb : 14 ≤ Loader.wOf b := by cases b <;> decide
  funext σ
  simp only [warpShape, show ¬ Prologue.warpIndex L g < 8 by omega,
    show ¬ Prologue.warpIndex L g < 12 by omega, show ¬ Prologue.warpIndex L g = 12 by omega,
    show ¬ Prologue.warpIndex L g = 13 by omega, ite_false]

/-- **The kernel's warp-collective facts** (`soft_pair`, `corr_pair`, `mma_pair`, `out_pair`,
`ld_pair`). -/
theorem warpColl_facts (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) :
    Sched.WarpCollRel m (Progress.timed p L) X (warpKey L) (CollAt p L) := by
  have hX := hmax.1
  have hub := Sched.safe_noUb (hs.2 X hX)
  have hFw := launchFollow hp hX
  refine Sched.warpCollRel_of_pairsU (S := warpShape p L)
    (fun {g h} hg hh hk => ?_) (fun g hg => thread_sound hp hg) hX
    (fun {g k d} hg hP => ?_) (fun {g h} hsw => ?_)
  · simp only [warpKey, Prod.mk.injEq] at hk
    exact ⟨⟨hg, hh, hk.1⟩, hk.2⟩
  · have key : ∀ S : ∀ g, (thread p L g).D → Sched.CollShape, warpShape p L g = S g →
        Sched.ShapeAt (Progress.timed p L) S g d →
        Sched.ShapeAt (Progress.timed p L) (warpShape p L) g d := by
      intro S hS h
      unfold Sched.ShapeAt at h ⊢
      rw [hS]
      exact h
    rcases warp_cases hp g with hw | hw | hw | hw | ⟨b, hw⟩
    · exact key _ (soft_shape hw) (soft_shapeAt hp hX hFw hub hg hw rfl hP)
    · exact key _ (corr_shape hw) (corr_shapeAt hp hX hFw hub hg hw rfl hP)
    · exact key _ (mma_shape hw) (mma_shapeAt hp hX hFw hub hg hw hP)
    · exact key _ (out_shape hw) (out_shapeAt hp hX hFw hg hw hP)
    · exact key _ (ld_shape hw) (ld_shapeAt hp hX hFw hub hg hw hP)
  · have hwh : Prologue.warpIndex L h = Prologue.warpIndex L g := hsw.2.symm
    have key : ∀ S : ∀ g, (thread p L g).D → Sched.CollShape, warpShape p L g = S g →
        warpShape p L h = S h →
        Sched.WarpPair m (Progress.timed p L) X (CollAt p L) S g h →
        Sched.WarpPair m (Progress.timed p L) X (CollAt p L) (warpShape p L) g h := by
      rintro S hS hS' ⟨h1, h2, h3, h4, h5⟩
      refine ⟨fun hP hP' hn => ?_, h2, h3, h4, h5⟩
      rw [hS, hS']
      exact h1 hP hP' hn
    rcases warp_cases hp g with hw | hw | hw | hw | ⟨b, hw⟩
    · exact key _ (soft_shape hw) (soft_shape (by rw [hwh]; exact hw))
        (soft_pair hp hX hub hsw hw)
    · exact key _ (corr_shape hw) (corr_shape (by rw [hwh]; exact hw))
        (corr_pair hp hX hub hsw hw)
    · exact key _ (mma_shape hw) (mma_shape (hwh.trans hw)) (mma_pair hp hX hub hsw hw)
    · exact key _ (out_shape hw) (out_shape (hwh.trans hw)) (out_pair hp hX hub hsw hw)
    · exact key _ (ld_shape hw) (ld_shape (hwh.trans hw)) (ld_pair hp hX hub hsw hw)

/-- **A released lane at a warp collective steps**, for every consistent execution. -/
theorem Prog.warpColl (hp : Pre p L m) (hs : SafeGoal kernel Assumptions.all L m) :
    RelSteps p L m (CollAt p L) := by
  intro X hmax g σ hpd hrel hσ hc
  have hX := hmax.1
  have hnc := no_clc hp hX (launchFollow hp hX)
  have hlaunch : ∀ h, Step.Launched L X h := fun h ⟨i, s, ts, pc, hi⟩ =>
    (hnc i.1 i.2 pc s ts hi).elim
  have hcl : ∀ h, ¬ ClcCanceled L X h := by
    rintro h ⟨-, r, hr⟩
    obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
    exact hnc i.1 i.2 pc s ts hi
  have hwf : Assumption.WfStep (fun _ => true) L kernel m Assumptions.all :=
    fun X Y hX hle hord hr =>
      Assumptions.wfStep X Y hX hle (fun e r h1 h2 j pc sp hj _ hlt hno =>
        hord e r h1 h2 j pc sp hj rfl hlt hno) hr
  have happ : ∀ (ds : List Nat) (ev : Nat → Event), (∀ x, (ev x).kind.readsMem = false) →
      ∀ a ∈ Assumptions.all, a.wf L m (X.appendLanes ds ev) := fun ds ev hev =>
    hwf.quiet hX le_appendLanes rfl (noNewRead_appendLanes hev)
  have hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run kernel Assumptions.all L h {} (X.tr h) (some t) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L h) t t1 →
      out kernel Assumptions.all L h t1 = .ev (.ub f) →
      ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧ X.size L < Y.size L :=
    fun hh hrl hrun hl hout => Step.plain_counted_extension hX hh (.inr (hlaunch _)) hrl hrun hl
      (o := none) ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
      (hX.tmemPairResult.snoc_not_wr nofun)
      (hwf.quiet hX le_snoc rfl (Execution.noNewRead_snoc rfl))
  exact Sched.warpColl_steps_relU kernel_noVoteMode (fun hsw => by
      simp only [warpKey]; rw [hsw.1.2.2, hsw.2])
    (fun g hg => thread_sound hp hg) hs (fun h k hh => (goodR' hp hX hh k).1)
    (warpColl_facts hp hs hmax) (by rw [hp.block]) hlaunch hcl happ hubx hmax hpd hσ hc hrel
end WarpColl

end PTX.Kernels.TmlFa4Fwd.Proof.Top

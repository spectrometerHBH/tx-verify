-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Prologue.Sites
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Kernels.InklingRelDecode.Proof.Prologue.Export.RegBand
public import Lemmas.V5.Progress.Blocked
public import Lemmas.V5.Progress.Bar
public import Lemmas.Step.WarpLanes
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Softmax.PollStep
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Epilogue.Strict.Lane
import Mathlib.Tactic.IntervalCases
import Lemmas.V5.Progress.Warp

/-! ## Common.Time -/

section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Progress

@[expose] public def startupClock (d : Startup.D) : Nat :=
  match d.site with
  | .alloc => 2 | .allocWr => 4 | .bar0 => 10 | .ld0 => 12 | .bar1 => 20
  | .relinq => 22 | .shfl => 24 | .enter _ => 26

@[expose] public def dispatchClock (d : Dispatch.D) : Nat :=
  let finish := Lib.Slots.finish
  let late := if d.round = 0 then 0 else finish+7
  match d.site with
  | .head => if d.round = 0 then 30 else finish + 284
  | .sync => Lib.Slots.publish + late | .read => 283 + late | .idleDec => Lib.Slots.enter
  | .idleSync => Lib.Slots.reuse | .idleSyncAgain => finish + 276 | .idleInc => finish + 280
  | .badSync => 284 + late | .badSyncAgain => 285 + late
  | .loaderEntry | .mmaEntry => Lib.Slots.enter
  | .exitSync => finish + 292 | .exitDealloc => finish + 296 | .ret => finish + 300

@[expose] public noncomputable def workerClock {Q L g w x} : (workerCode5 Q L g w x).D → Nat
  | .inl d => dispatchClock d
  | .inr ⟨.loader _, d⟩ => Loader.time d
  | .inr ⟨.mma _, d⟩ => Mma.time d

@[expose] public noncomputable def siteClock {Q L g} : (thread Q L g).D → Nat
  | (.inl d, _) => startupClock d
  | (.inr ⟨.inl (.dispatch ..), d⟩, _) => workerClock d
  | (.inr ⟨.inl (.prologue _), .inl d⟩, _) => Prologue.time d
  | (.inr ⟨.inl (.prologue _), .inr ⟨_,.inl d⟩⟩, _) => Softmax.time d
  | (.inr ⟨.inl (.prologue _), .inr ⟨_,.inr ⟨_,d⟩⟩⟩, _) => Epilogue.time d
  | (.inr ⟨.inr _,_⟩, _) => 2

/-- Virtual time in the common startup, dispatch rounds and slot schedules: the time table of the
native thread machine. -/
@[expose] public noncomputable def scheduleV (Q : Params) (L : Launch) :
    Timed .deferred kernel Assumptions.all L := ⟨thread Q L, fun _ => siteClock⟩

public theorem worker_floor {Q L g w x} (d : (workerCode5 Q L g w x).D) : 2 ≤ workerClock d := by
  rcases d with ⟨s,n⟩ | ⟨n,d⟩
  · cases s <;> simp [workerClock, dispatchClock,
      Lib.Slots.enter,Lib.Slots.reuse,Lib.Slots.publish] <;>
      split_ifs <;> omega
  · cases n with
    | loader => exact (Loader.time_bounds d).1
    | mma =>
      obtain ⟨s,i,v⟩ := d
      cases s <;> simp [workerClock,Mma.time,Mma.slotTime,Lib.Slots.mma,
        Lib.Slots.frame,Lib.Slots.stride,Lib.Slots.enter,Lib.Slots.reuse,Lib.Slots.finish] <;> omega

public theorem schedule_floor {Q L g} (d : (thread Q L g).D) : 2 ≤ (scheduleV Q L).time g d := by
  obtain ⟨s,n⟩ := d
  rcases s with d | ⟨r,d⟩
  · obtain ⟨s,tm,x,w⟩ := d
    cases s <;> simp [scheduleV, siteClock, startupClock]
  · rcases r with r | r
    · cases r with
      | dispatch => exact worker_floor d
      | prologue =>
        rcases d with p|⟨_,s|⟨_,e⟩⟩
        · exact Prologue.time_floor p
        · exact Softmax.time_floor s
        · exact Epilogue.time_floor e
    · cases r <;> exact Nat.le_refl 2

/-- A witnessed worker poll has a nonempty prefix and a ranked, live thread. -/
public theorem poll_floor {Q L m X g pc l q sc} (hp : Pre Q L m) (hF : Follow Q L X)
    (hpc : 20 ≤ pc) (he : NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait l q false true sc⟩) :
    X.tr g ≠ [] ∧ 2 ≤ threadTime (scheduleV Q L) X g := by
  have hg := he.lt
  obtain ⟨Y,hY,hpre,hget⟩ := he
  have hstate := Frame5.stateAt_congr (C := thread Q L) (X := X) (Y := Y) (g := g) (k := (X.tr
      g).length)
    (by simp [hpre])
  have hnu : ∀ f, (Event.mk pc (.wait l q false true sc)).kind ≠ .ub f := fun _ => nofun
  rcases Frame5.firedU (fun g hg => thread_sound hp hg) hY hget with ⟨σ,o,hs,_⟩ | ⟨_,p,f,h⟩
  · cases σ with
    | none =>
      exact False.elim ((hF g hg _).1 (hstate ▸ hs))
    | some d =>
      have hd := Frame5.event_pcU (fun g hg => thread_sound hp hg) hY hget hs hnu
      have hx : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d) := hstate ▸ hs
      refine ⟨?_, (threadTime_of (M := scheduleV Q L) hx).symm ▸ schedule_floor d⟩
      intro hempty
      rw [hempty, List.length_nil, V5.Frame.stateAt_zero] at hx
      cases hx
      change pc = (thread Q L g).pc (thread Q L g).init at hd
      have hi := thread_init_pc (Q := Q) (L := L) (g := g)
      rw [hi] at hd
      unfold Startup.init at hd
      split at hd <;> simp only [Startup.Site.pc] at hd <;> omega
  · cases h

end PTX.Kernels.InklingRelDecode.Proof

end

/-! ## Common.EndTime -/

section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Progress

/-- The clock of a lane whose last state belongs to the Loader role. -/
public theorem loader_end {Q L X g w x r d n}
    (hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length =
      some (some (workerState w x (.loader r) d n))) :
    threadTime (scheduleV Q L) X g = Loader.time d := threadTime_of (M := scheduleV Q L)
    hs

/-- The clock of a lane whose last state belongs to the Mma role. -/
public theorem mma_end {Q L X g w x r d n}
    (hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length =
      some (some (workerState w x (.mma r) d n))) :
    threadTime (scheduleV Q L) X g = Mma.time d := threadTime_of (M := scheduleV Q L)
    hs

/-- The clock of a lane whose last state belongs to the Softmax role. -/
public theorem softmax_end {Q L X g w ent d n}
    (hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length =
      some (some (softState w ent d n))) :
    threadTime (scheduleV Q L) X g = Softmax.time d := threadTime_of (M := scheduleV Q L)
    hs

/-- The clock of a lane whose last state belongs to the Epilogue role. -/
public theorem epilogue_end {Q L X g w ent d n}
    (hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length =
      some (some (epiState w ent d n))) :
    threadTime (scheduleV Q L) X g = Epilogue.time d := threadTime_of (M := scheduleV Q L)
    hs

@[expose] public noncomputable def siteTime {Q L g} (d : (thread Q L g).D) : Nat := siteClock d
public theorem siteTime_soft {Q L g w ent d n} : siteTime (Q := Q) (L := L) (g := g)
    (softState w ent d n) = Softmax.time d := by unfold siteTime siteClock; rfl
public theorem siteTime_epi {Q L g w ent d n} : siteTime (Q := Q) (L := L) (g := g)
    (epiState w ent d n) = Epilogue.time d := by unfold siteTime siteClock; rfl
public theorem siteTime_pro {Q L g w d n} : siteTime (Q := Q) (L := L) (g := g)
    (.inr ⟨.inl (.prologue w), .inl d⟩, n) ≤ 283 := by
  unfold siteTime siteClock; exact (Prologue.Export.regBand d).1
public theorem siteTime_pro_idx {Q L g w d n} : siteTime (Q := Q) (L := L) (g := g)
    (.inr ⟨.inl (.prologue w), .inl d⟩, n) = 100 + Prologue.allSites.idxOf d.site := by
  unfold siteTime siteClock
  change Prologue.time d = _
  rfl
public theorem siteTime_startup {Q L g} (d : Startup.D) (n) :
    let t := siteTime (Q := Q) (L := L) (g := g) (.inl d, n)
    t ≤ 26 ∧ (d.site = .allocWr → t = 4) ∧ (d.site = .bar0 → t = 10) := by
  obtain ⟨s,t,x,w⟩ := d; cases s
  case' enter r => cases r
  all_goals simp [siteTime,siteClock,startupClock]
public theorem siteTime_startup_pc {Q L g} (d : Startup.D) (n) :
    let t := siteTime (Q := Q) (L := L) (g := g) (.inl d, n)
    (d.site.pc = 11 → 2 ≤ t ∧ t ≤ 4) ∧ (d.site.pc = 15 → t = 22) := by
  obtain ⟨s,tm,x,w⟩ := d; cases s
  case' enter r => cases r
  all_goals simp [siteTime,siteClock,startupClock,Startup.Site.pc,Startup.Entry.pc]

public theorem siteTime_startup_early {Q L g} (d : Startup.D) (n) :
    let t := siteTime (Q := Q) (L := L) (g := g) (.inl d, n)
    (d.site = .alloc → t = 2) ∧ (d.site = .relinq → t = 22) ∧
      (d.site ≠ .alloc → d.site ≠ .relinq → d.site ≠ .shfl → (∀ r, d.site ≠ .enter r) →
        t ≤ 20) := by
  obtain ⟨s,tm,x,w⟩ := d; cases s
  case' enter r => cases r
  all_goals simp [siteTime,siteClock,startupClock]

public theorem siteTime_startup_succ {Q L g d d' ev} (n n')
    (hpc : d.site.pc = 11 ∨ d.site.pc = 15 ∨ d.site.pc = 12 ∨ d.site.pc = 14)
    (h : Startup.succ L g d ev = some (some d')) :
    siteTime (Q := Q) (L := L) (g := g) (.inl d, n) <
      siteTime (Q := Q) (L := L) (g := g) (.inl d', n') := by
  obtain ⟨s,tm,x,w⟩ := d; cases s
  case' enter r => cases r
  all_goals simp [Startup.succ, Startup.Site.pc] at h hpc
  all_goals subst h
  all_goals try split_ifs
  all_goals simp [siteTime,siteClock,startupClock]

public theorem end_time {Q L X g d} (hs : V5.Frame.stateAt (thread Q L) X g (X.tr g).length =
    some (some d)) : threadTime (scheduleV Q L) X g = siteTime d :=
  threadTime_of (M := scheduleV Q L)
    hs
public theorem time_at {Q L X g k d} (hs : V5.Frame.stateAt (thread Q L) X g k = some (some d)) :
    timeAt (scheduleV Q L) X g k = siteTime d := by
  have h : V5.Frame.stateAt (scheduleV Q L).code X g k = some (some d) :=
    hs
  unfold timeAt; rw [h]; rfl
public theorem alive_iff {Q L X h t} :
    (∃ d, V5.Frame.stateAt (scheduleV Q L).code X h t = some (some d)) ↔
      ∃ d, V5.Frame.stateAt (thread Q L) X h t = some (some d) :=
  ⟨fun ⟨d, e⟩ => ⟨d, e⟩,
    fun ⟨d, e⟩ => ⟨d, e⟩⟩
public theorem time_zero {Q L X g j} (h0 : V5.Frame.stateAt (thread Q L) X g j = none)
    (h : V5.Frame.stateAt (thread Q L) X g (j + 1) = none) :
    timeAt (scheduleV Q L) X g (j + 1) = 0 := by
  have h1 : V5.Frame.stateAt (scheduleV Q L).code X g (j + 1) = none :=
    h
  have h2 : V5.Frame.stateAt (scheduleV Q L).code X g j = none := h0
  unfold timeAt
  rw [h1]
  simp only [Nat.add_sub_cancel, h2]
public theorem time_dead {Q L X g j d} (hs : V5.Frame.stateAt (thread Q L) X g j = some (some d))
    (h : V5.Frame.stateAt (thread Q L) X g (j + 1) = none) :
    timeAt (scheduleV Q L) X g (j + 1) = siteTime d + 1 := by
  have h1 : V5.Frame.stateAt (scheduleV Q L).code X g (j + 1) = none :=
    h
  have h0 : V5.Frame.stateAt (scheduleV Q L).code X g j = some (some d) :=
    hs
  unfold timeAt
  rw [h1]
  simp only [Nat.add_sub_cancel, h0]
  rfl
end PTX.Kernels.InklingRelDecode.Proof

end

/-! ## Common.InitPc -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

/-- **A lane without events is at the allocation (pc 11) or the first barrier (pc 12).** -/
theorem init_pc {Q : Params} {L : Launch} {g : Nat} :
    (thread Q L g).pc (thread Q L g).init = 11 ∨ (thread Q L g).pc (thread Q L g).init = 12 := by
  have hi := thread_init_pc (Q := Q) (L := L) (g := g)
  rw [hi]
  unfold Startup.init
  split <;> simp [Startup.Site.pc]

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.SchedV -/

section

public section

/-! # Blocked steps over a native time table

The blocked steps at a warp-collective `tcgen05` event (`tc_stepsV`) and at a register request
matched by ordinal (`reg_stepsV`) over any native time table. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

section
open V5.Progress

variable {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
  {M : Timed mode K A L} {X : Execution}

/-- **Progress at a warp-collective `tcgen05` event** some lane of the warp has not reached: that
lane is pending and no later than the thread's state before its event. -/
theorem tc_stepsV (hC : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X)
    (hlag : ∀ {g h j k : Nat} {d : (M.code g).D}, g < L.threads → h < L.threads →
      SameWarp L g h → X.TcK (g, j) k → V5.Frame.stateAt M.code X g j = some (some d) →
      (X.tr h).countP isTcColl ≤ k → threadTime M X h ≤ M.time g d)
    (hafter : ∀ {g j k : Nat} {d : (M.code g).D}, g < L.threads → X.TcK (g, j) k →
      V5.Frame.stateAt M.code X g j = some (some d) →
      (∃ d', V5.Frame.stateAt M.code X g (j + 1) = some (some d') ∧ M.time g d < M.time g d') ∨
        V5.Frame.stateAt M.code X g (j + 1) = none)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) (htw : TcWait L X g) : Steps M mem0 X (.thread g) := by
  obtain ⟨k, hlen, hk, hnd⟩ := htw
  have hX := hmax.1
  have hg := hp.1
  have hsafe := hs.2 X hX
  have hub := safe_noUb hsafe
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨h, hh, hsw, hnh⟩ : ∃ h, h < L.threads ∧ SameWarp L g h ∧ ∀ j, ¬ X.TcK (h, j) k := by
    by_contra hcon
    push Not at hcon
    exact hnd fun h hh hw => hcon h hh hw
  have hle : (X.tr h).countP isTcColl ≤ k := by
    by_contra hlt
    obtain ⟨j, e, hj, he, hjk⟩ := NamedBar.exists_ordinal isTcColl (X.tr h) (Nat.lt_of_not_le hlt)
    exact hnh j ⟨⟨e, hj, he⟩, hjk⟩
  have hnx : ∀ j pc, X.get (h, j) ≠ some ⟨pc, .exit⟩ := by
    intro j pc hj
    have htc : ¬ AlignedMismatch L K X := fun h => hsafe (by simp [Unsafe, h])
    obtain ⟨ev, hev, hcoll⟩ := hk.1
    refine htc ⟨.tc, .inr ⟨(g, (X.tr g).length - 1), (h, j), ev, hsw, hev, hcoll, rfl,
      ⟨pc, hj⟩, ?_⟩⟩
    show (X.tr h).countP isTcColl ≤ ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl
    rw [hk.2]
    exact hle
  have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hsw) hnx
  obtain ⟨ev, hev, -⟩ := hk.1
  obtain ⟨d, hd⟩ := V5.Frame.state_of_noUb hC hX htr hub hev
  have h1 : threadTime M X h ≤ M.time g d := hlag hg hh hsw hk hd hle
  have h2 : M.time g d < threadTime M X g := threadTime_after hlen hd (hafter hg hk hd)
  exact earlier_steps hmax hrel hph (by omega)

/-- **Progress at a register request, by ordinal**: a lane of the warp that has made no request
of the blocked thread's ordinal is pending and no later than the thread's state before its
request. -/
theorem reg_stepsV (hC : ∀ g < L.threads, (M.code g).Sound) (hs : SafeGoal K A L mem0)
    (htr : V5.Frame.Tracked M.code X) (hb : L.block % 32 = 0)
    (hexit : ∀ {e : EvId} {pc n inst : Nat} {inc : Bool}, e.1 < L.threads →
      SetMaxNReg.Request X e pc inc n inst → ∀ {h j pc' : Nat}, SameWarp L e.1 h →
      X.get (h, j) = some ⟨pc', .exit⟩ → ∃ j' pc'' inc' n' inst',
        SetMaxNReg.Request X (h, j') pc'' inc' n' inst' ∧
          SetMaxNReg.ordinal X (h, j') = SetMaxNReg.ordinal X e)
    (hbefore : ∀ {g h k pc n inst : Nat} {inc : Bool} {d : (M.code g).D}, g < L.threads →
      h < L.threads → SameWarp L g h →
      (∀ j pc' inc' n' inst', X.get (h, j) = some ⟨pc', .setMaxReg inc' n' inst'⟩ →
        SetMaxNReg.ordinal X (h, j) ≠ SetMaxNReg.ordinal X (g, k)) →
      X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ →
      V5.Frame.stateAt M.code X g k = some (some d) → threadTime M X h ≤ M.time g d)
    (hafter : ∀ {g k pc n inst : Nat} {inc : Bool} {d : (M.code g).D}, g < L.threads →
      X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ →
      V5.Frame.stateAt M.code X g k = some (some d) →
      (∃ d', V5.Frame.stateAt M.code X g (k + 1) = some (some d') ∧ M.time g d < M.time g d') ∨
        V5.Frame.stateAt M.code X g (k + 1) = none)
    (hmax : Maximal L K A mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) (hrw : RegWait L X g) : Steps M mem0 X (.thread g) := by
  obtain ⟨pc, inc, n, inst, hreq, hm⟩ := hrw
  have hX := hmax.1
  have hg := hp.1
  have hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hlast
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨dg, hdg⟩ := V5.Frame.state_of_noUb hC hX htr (safe_noUb (hs.2 X hX)) hlast
  obtain ⟨lane, hl, hmiss⟩ := Step.missing_member_lane (hs.2 X hX) hreq hm
  obtain ⟨h, hwh, hlane⟩ := Step.warp_full hb hg hl
  have hh : h < L.threads := hwh.1.2.1
  obtain ⟨-, hno⟩ := hmiss h hh hwh hlane
  have hnx : ∀ j pc', X.get (h, j) ≠ some ⟨pc', .exit⟩ := by
    intro j pc' hj
    obtain ⟨j', pc'', inc', n', inst', hj', hord⟩ := hexit hg hreq hwh hj
    exact hno j' pc'' inc' n' inst' hj' hord
  have hph := pending_of_noExit hX hg hne hh (cluster_of_sameWarp hwh) hnx
  refine earlier_steps hmax hrel hph ?_
  have h1 := hbefore hg hh hwh hno hlast hdg
  have h2 := threadTime_after hlen hdg (hafter hg hlast hdg)
  omega

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.History -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def historyTable (Q : Params) (L : Launch) : RoleTable (thread Q L) where
  J := guardedTable Q L
  Ev g d e := e.pc = (thread Q L g).pc d

private theorem historyShape {Q L} : (historyTable Q L).ShapeOkU (fun g => g < L.threads) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ fire _ => EventFrame.fires_source_pc fire⟩

/-- A step invariant of the dispatcher and its calls. It may use the event PC and the
new ledger, and starts at dispatch independently of earlier startup counts. -/
theorem worker_history {Q L m X g k w x} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g < L.threads)
    (P : (workerCode5 Q L g w x).D → (Cls → Nat) → Prop)
    (entry : ∀ n, P (workerCode5 Q L g w x).init n)
    (step : ∀ d n e d', workerInv Q L g w x d n → e.pc = (workerCode5 Q L g w x).pc d →
      P d n → (workerCode5 Q L g w x).next d e = some (some d') →
      workerInv Q L g w x d' (V5.SiteMachine.bump cls n e) → P d' (V5.SiteMachine.bump cls n e))
    {d n} (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inr ⟨.inl (.dispatch w x),d⟩,n))) : P
        d n := by
  apply RoleTable.roleInvU (T' := historyTable Q L) (fun g hg => thread_sound hp hg) hX
    historyShape (show (historyTable Q L).Followed X _ from hf) hg (.inl (.dispatch w x))
    (I := fun d n => n .ub=0 → P d n) (fun _ _ => entry _) (fun _ _ _ _ _ _ _ _ _ => entry _)
    _ k d n nu hs (prefix_ub_zero hs nu)
  intro d n e d' hi pc prev hn hnext zero
  have before := zero_before_bump zero
  exact step d n e d' (hi before).2 pc (prev before) hn (hnext zero).2

/-- Lift a per-invocation role invariant through the worker call and return. -/
theorem call_history {Q L m X g k w x} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (I : ∀ r, (workerFrag5 Q L g w x r).D → (Cls → Nat) → Prop)
    (start : ∀ r n, I r (workerFrag5 Q L g w x r).init n)
    (step : ∀ r d n e d', workerInv Q L g w x (.inr ⟨r,d⟩) n →
      e.pc = (workerFrag5 Q L g w x r).pc d → I r d n →
      (workerFrag5 Q L g w x r).next d e = some (some d') → I r d' (V5.SiteMachine.bump cls n e))
    {r d n} (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x r d n))) : I r d n := by
  let P : (workerCode5 Q L g w x).D → (Cls → Nat) → Prop := fun d n =>
    match d with | .inl _ => True | .inr ⟨i,s⟩ => I i s n
  apply worker_history hp hX hf hg P (fun _ => trivial) _ nu hs
  rintro (v | ⟨i,s⟩) n e d' hi pc prev hn _
  · obtain ⟨v', -, rfl⟩ := T5.loop_inl_some hn
    unfold V5.SiteMachine.enter
    split <;> first | apply start | trivial
  · obtain ⟨s', hz, rfl⟩ := T5.loop_inr_some hn
    have hh := step i s n e s' hi pc prev hz
    unfold V5.SiteMachine.backEnter
    split
    · unfold V5.SiteMachine.enter
      split <;> first | apply start | trivial
    · exact hh

/-- Per-worker forms of the call invariant, for use inside the two role directories. -/
theorem mma_history {Q L m X g k w x round} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (I : Mma.D → (Cls → Nat) → Prop) (start : ∀ n, I {} n)
    (step : ∀ d n e d', e.pc = d.site.pc → I d n →
      Mma.next L g d e = some (some d') → I d' (V5.SiteMachine.bump cls n e))
    {d n} (hu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma round) d n))) :
    I d n := by
  let P : ∀ r, (workerFrag5 Q L g w x r).D → (Cls → Nat) → Prop
    | .mma _,s,n => I s n
    | .loader _,_,_ => True
  apply call_history hp hX hf hg P _ _ hu hs
  · rintro (r | r) n
    · trivial
    · exact start _
  · rintro (r | r) s n e s' _ pc h hn
    · trivial
    · exact step s n e s' pc h hn

theorem loader_history {Q L m X g k w x round} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (I : Loader.D → (Cls → Nat) → Prop) (start : ∀ n, I {} n)
    (step : ∀ d n e d', e.pc = d.site.pc → I d n →
      Loader.next L g d e = some (some d') → I d' (V5.SiteMachine.bump cls n e))
    {d n} (hu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.loader round) d n))) :
    I d n := by
  let P : ∀ r, (workerFrag5 Q L g w x r).D → (Cls → Nat) → Prop
    | .mma _,_,_ => True
    | .loader _,s,n => I s n
  apply call_history hp hX hf hg P _ _ hu hs
  · rintro (r | r) n
    · exact start _
    · trivial
  · rintro (r | r) s n e s' _ pc h hn
    · exact step s n e s' pc h hn
    · trivial

theorem mma_state {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (lo : 2422 < e.pc) (hi : e.pc < 2557) :
    ∃ w x round, ∃ (d : Mma.D), ∃ n, V5.Frame.stateAt (thread Q L) X g k =
      some (some (workerState w x (.mma round) d n)) ∧ e.pc = d.site.pc := by
  obtain ⟨w,x,r,d,n,hs,_⟩ := worker_event hp hX hf he hu (by omega) (by omega) (by omega)
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  cases r with
  | mma => exact ⟨_,_,_,_,_,hs,pc⟩
  | loader =>
    change e.pc = d.site.pc at pc
    have h : ∀ s : Loader.Site, ¬ (2422 < s.pc ∧ s.pc < 2557) := by
      intro s
      cases s <;> first | decide | (rename_i p; fin_cases p <;> decide) |
        (rename_i p b; fin_cases p <;> cases b <;> decide)
    exact (h _ ⟨pc ▸ lo,pc ▸ hi⟩).elim

theorem loader_state {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (lo : 2344 < e.pc) (hi : e.pc < 2422) :
    ∃ w x round, ∃ (d : Loader.D), ∃ n, V5.Frame.stateAt (thread Q L) X g k =
      some (some (workerState w x (.loader round) d n)) ∧ e.pc = d.site.pc := by
  obtain ⟨w,x,r,d,n,hs,_⟩ := worker_event hp hX hf he hu (by omega) (by omega) (by omega)
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  cases r with
  | loader => exact ⟨_,_,_,_,_,hs,pc⟩
  | mma =>
    change e.pc = d.site.pc at pc
    have h : ∀ s : Mma.Site, ¬ (2344 < s.pc ∧ s.pc < 2422) := by
      intro s
      cases s <;> first | decide | (rename_i p; fin_cases p <;> decide)
    exact (h _ ⟨pc ▸ lo,pc ▸ hi⟩).elim

theorem elected_of_count {Q L g k X d} {lane}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some d)) (h : 0 < d.2 (.winner lane)) :
    Elected ((X.tr g).take k) lane := by
  rw [fcount hs] at h
  obtain ⟨e,hm,hk⟩ := List.countP_pos_iff.mp h
  refine ⟨e,hm,?_⟩
  cases he : e.kind <;> simp [cls,he] at hk
  subst lane
  exact ⟨_,_,rfl⟩

/-- The warp restriction established on entry to the Prologue persists in every
subsequent data-role state, including the final-poll handoff. -/
theorem data_lane {Q L m X g k w e s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inr ⟨.inl (.prologue w),.inr
        ⟨e,s⟩⟩,n))) :
    g%L.block<128 := by
  let I : (dataCode5 Q L g w).D → (Cls → Nat) → Prop
    | .inl _,_ => True
    | .inr _,_ => g%L.block<128
  apply RoleTable.roleInvU (T' := historyTable Q L) (fun g hg => thread_sound hp hg) hX
    historyShape (show (historyTable Q L).Followed X _ from hf) hg (.inl (.prologue w))
    (I := fun d n => n .ub=0 → I d n) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    _ k _ _ nu hs (prefix_ub_zero hs nu)
  rintro (v|⟨i,v⟩) n e d' hi _ prev _ _ zero
  · have h := (hi (zero_before_bump zero)).2.1
    cases d' <;> trivial
  · have h := prev (zero_before_bump zero)
    cases d' <;> trivial

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Successor -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- Within a call, the full machine takes the role's successor. An observed nonfaulting
next event rules out death or a stub. Only the dispatch-return site leaves the call. -/
theorem mma_successor {Q L m X g k w x r d n e ev}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma r) d n)))
    (he : X.get (g,k) = some e) (hn : X.get (g,k+1) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ d', Mma.next L g d e = some (some d') ∧ (d'.site ≠ .dispatch →
      V5.Frame.stateAt (thread Q L) X g (k+1) = some (some (workerState w x (.mma r) d'
        (V5.SiteMachine.bump cls n e)))) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨new,hnew,_⟩ := Frame5.good_stateU (fun g hg => thread_sound hp hg) hX hn
    (fun _ f h => hu f (congrArg Event.kind h)) (hf g hg (k+1))
  have landed := hnew
  rw [stateAt_succ he, hs] at hnew
  obtain ⟨σ, cnt⟩ := new
  have move : (thread Q L g).next (workerState w x (.mma r) d n) e = some (some (σ, cnt)) :=
    hnew
  obtain ⟨step, count⟩ := thread_counted_next move
  change cnt = V5.SiteMachine.bump cls n e at count
  subst cnt
  obtain ⟨next, hrole, rfl⟩ := thread_role_next step
  change (workerCode5 Q L g w x).next (.inr ⟨.mma r, d⟩) e = some (some next) at hrole
  change (Mma.next L g d e).map (Option.map _) = some (some next) at hrole
  rcases hz : Mma.next L g d e with _ | _ | d'
  · rw [hz] at hrole
    cases hrole
  · rw [hz] at hrole
    cases hrole
  · refine ⟨d', rfl, fun live => ?_⟩
    rw [hz] at hrole
    have eq : next = .inr ⟨.mma r, d'⟩ := by
      have h := (Option.some.inj (Option.some.inj hrole)).symm
      simpa [workerBack5, V5.SiteMachine.backEnter, live] using h
    rw [eq] at landed
    exact landed

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- The instruction and its ordinary event, available in local count-preservation proofs. -/
@[expose] def SourceAt (L : Launch) (g pc : Nat) (e : Event) : Prop :=
  ∃ (t : TState) (ins : Instr) (o : Option TState), kernel.code[pc]? = some ins ∧
    Fires pc (eventTmpl Assumptions.all L g t ins.op) e o ∧ ∀ f, e.kind ≠ .ub f

private def sourceTable (Q : Params) (L : Launch) : RoleTable (thread Q L) where
  J := guardedTable Q L
  Ev g d e := SourceAt L g ((thread Q L g).pc d) e

private theorem sourceShape {Q L} : (sourceTable Q L).ShapeOkU (fun g => g < L.threads) :=
  ⟨fun _ _ _ t ins _ o _ _ _ hc fire hu => ⟨t,ins,o,hc,fire,hu⟩⟩

/-- A ledger rooted before startup. Its dispatch predicate sees the counts left by
the startup shuffle and the preceding calls, including on returns to dispatch. -/
structure WorkerLedger (Q : Params) (L : Launch) where
  startup : Nat → Startup.D → (Cls → Nat) → Prop
  worker : ∀ g w x, (workerCode5 Q L g w x).D → (Cls → Nat) → Prop
  init : ∀ g, startup g (Startup.init L g) (fun _ => 0)
  first : ∀ g d n e d', startup g d n → SourceAt L g d.site.pc e →
    Startup.succ L g d e = some (some d') → startup g d' (V5.SiteMachine.bump cls n e)
  entry : ∀ g d n, startup g d n → d.site = .enter .worker →
    worker g d.w d.x (workerCode5 Q L g d.w d.x).init n
  step : ∀ g w x d n e d', worker g w x d n → workerInv Q L g w x d n →
    SourceAt L g ((workerCode5 Q L g w x).pc d) e →
    (workerCode5 Q L g w x).next d e = some (some d') →
      workerInv Q L g w x d' (V5.SiteMachine.bump cls n e) →
    worker g w x d' (V5.SiteMachine.bump cls n e)

@[expose] def WorkerLedger.holds {Q L g} (H : WorkerLedger Q L) :
    (thread Q L g).D → Prop
  | (.inl s,n) => H.startup g s n
  | (.inr ⟨.inl (.dispatch w x),d⟩,n) => H.worker g w x d n
  | _ => True

private theorem WorkerLedger.enter {Q L g} (H : WorkerLedger Q L) {d n}
    (h : H.startup g d n) : H.holds (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g) (T5.gatedExit Startup.enterOf (sel L g))
      d,n) := by
  obtain ⟨site,tm,x,w⟩ := d
  cases site <;> try exact h
  rename_i r
  cases r with
  | dp => trivial
  | worker => exact H.entry g _ _ h rfl

theorem WorkerLedger.at_holds {Q L m X g} (H : WorkerLedger Q L) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    {σ k} (nu : NoUbBefore X g k) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) :
    H.holds σ := by
  apply RoleTable.stateInvU (T := sourceTable Q L) (fun g hg => thread_sound hp hg) hX
    sourceShape (show (sourceTable Q L).Followed X _ from hf) (P := fun i s =>
      s.2 .ub=0 → @WorkerLedger.holds Q L i H s) hg _ _ k _ nu hs (prefix_ub_zero hs nu)
  · exact fun _ => H.enter (H.init g)
  · rintro ⟨s,n⟩ e ⟨s',n'⟩ hj _ src ih hn hj' zero
    obtain ⟨next,count⟩ := thread_counted_next hn
    change n' = V5.SiteMachine.bump cls n e at count
    subst n'
    have before := zero_before_bump zero
    have prev := ih before
    rcases s with d | ⟨r,d⟩
    · obtain ⟨d', hv, rfl⟩ := thread_start_next next
      exact H.enter (H.first g _ _ _ _ prev src hv)
    · obtain ⟨d', fired, rfl⟩ := thread_role_next next
      rcases r with r | r
      · cases r with
        | dispatch w x => exact H.step g _ _ _ _ _ _ prev (hj before).2 src fired (hj' zero).2
        | prologue => trivial
      · cases r <;> cases fired

theorem WorkerLedger.at_worker {Q L m X g} (H : WorkerLedger Q L) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    {w x d n k} (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inr ⟨.inl (.dispatch w x),d⟩,n))) :
    H.worker g w x d n :=
  H.at_holds hp hX hf hg nu hs

theorem WorkerLedger.at_startup {Q L m X g} (H : WorkerLedger Q L) (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    {d n k} (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inl d,n))) : H.startup g d n :=
  H.at_holds hp hX hf hg nu hs

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RequestPrefix -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof
noncomputable section

/-- The number of register requests before a state. -/
@[expose] def requests {Q L g} : (thread Q L g).D → Nat
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => workerRequests s
  | (.inr ⟨.inl (.prologue _),s⟩,_) => dataRequests s
  | _ => 0

/-- The states on which the count is exact: the dispatch loop never takes the retry path, and
no thread waits at the stub of an unselected role. -/
@[expose] def requestClean {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),s⟩,_) => workerClean s
  | (.inr ⟨.inr _,_⟩,_) => False
  | _ => True

private theorem site_clear_RequestPrefix (s : Startup.Site) (h : ∀ r, s ≠ .enter r) :
    s.pc ∉ Lib.requestPcs := by
  cases s <;> first | decide | exact absurd rfl (h _)

private theorem startup_clear {L g} {s : Startup.D} {ev sn}
    (hn : Startup.succ L g s ev = some (some sn)) : s.site.pc ∉ Lib.requestPcs := by
  apply site_clear_RequestPrefix
  intro r h
  simp [Startup.succ, h] at hn

theorem enter_requests {Q L g} (s : Startup.D) (n : Cls → Nat) :
    requests (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

theorem enter_requests5 {Q L g} (s : Startup.D) (n : Cls → Nat) :
    requests (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s, n) = 0 := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | rfl | (rename_i r; cases r <;> rfl)

theorem request_step {Q L g} {s sn : (thread Q L g).D} {ev} (ok : requestClean s)
    (hn : (thread Q L g).next s ev = some (some sn)) :
    requests sn = requests s + if (thread Q L g).pc s ∈ Lib.requestPcs then 1 else 0 := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step,_⟩ := thread_counted_next hn
  rcases s with s | ⟨r,s⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    rw [enter_requests]
    change 0 = 0 + if s.site.pc ∈ Lib.requestPcs then 1 else 0
    simp [startup_clear go]
  · obtain ⟨_,sub,rfl⟩ := thread_role_next step
    rcases r with r | r
    · cases r with
      | dispatch w x => exact worker_requests_next ok sub
      | prologue w => exact data_requests_next sub
    · cases sub

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RequestCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof
noncomputable section

private theorem read_good {i : Fin 4} {r : Nat} {d}
    (h : Dispatch.readTarget [(V5.Core.b32 (if r=0 then 16777730 else 50529027)).toBytes[i.val]?] =
      some d) : DispatchClean ⟨d,r⟩ := by
  have := Dispatch.role_target i (decide (r=0))
  simp only [decide_eq_true_eq] at this
  rw [this] at h
  by_cases r0 : r=0
  · simp only [r0,ite_true] at h
    cases h
    subst r0
    split <;> try split
    all_goals simp [DispatchClean]
  · simp only [r0,ite_false] at h
    cases h
    simp [DispatchClean]
    omega

private theorem dispatch_good {Q L m X g k w x s n ev sn} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k =
      some (some (.inr ⟨.inl (.dispatch w x),.inl s⟩,n)))
    (ok : DispatchClean s) (move : Dispatch.next L g s ev=some (some sn)) : DispatchClean sn := by
  obtain ⟨site,r⟩ := s
  cases site
  case read =>
    have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
    change 128≤g%L.block at low
    have high : g%L.block<256 := by rw [hp.block]; omega
    simp only [Dispatch.next] at move
    split at move <;> try contradiction
    rename_i a bs kind
    have bytes := dispatch_bytes hp hX words he hs rfl kind
    let i : Fin 4 := ⟨g%L.block/32-4,by omega⟩
    rw [bytes] at move
    obtain ⟨dest,eq,h⟩ := Option.map_eq_some_iff.mp move
    cases h
    exact read_good (i := i) (r := r) eq
  all_goals simp only [Dispatch.next] at move
  all_goals repeat' split at move
  all_goals try contradiction
  all_goals cases move
  all_goals simp [DispatchClean] at ok ⊢
  all_goals omega

private theorem clean_start {Q L g} (s : Startup.D) (n : Cls → Nat) :
    requestClean (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> first | trivial |
    (rename_i r; cases r <;> first | trivial | exact ⟨nofun,nofun,nofun,nofun⟩)

private theorem clean_back {Q L g w x i} (s : (workerFrag5 Q L g w x i).D)
    (ok : @workerClean Q L g w x (.inr ⟨i,s⟩)) :
    workerClean (Q := Q) (L := L) (g := g) (w := w) (x := x)
      (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x)
        workerEntry (workerBack5 Q L g w x) i s) := by
  cases i <;> obtain ⟨site,rest⟩ := s <;> cases site <;>
    first | exact ok | exact ⟨nofun,nofun,nofun,nofun⟩

private theorem clean_enter {Q L g w x} (d : Dispatch.D) (ok : DispatchClean d) :
    workerClean (Q := Q) (L := L) (g := g) (w := w) (x := x)
      (V5.SiteMachine.enter (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x)
        workerEntry d) := by
  obtain ⟨s,r⟩ := d
  cases s <;> first | trivial | exact ok.2.2.1 (by simp)

theorem request_clean_step {Q L m X g k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (ok : requestClean s) (hn : (thread Q L g).next s ev=some (some sn)) : requestClean sn := by
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨move,_⟩ := thread_counted_next hn
  rcases s with s|⟨r,s⟩
  · obtain ⟨_,_,rfl⟩ := thread_start_next move
    exact clean_start ..
  · obtain ⟨_,step,rfl⟩ := thread_role_next move
    rcases r with (r|r)
    · cases r with
      | prologue => trivial
      | dispatch w x =>
        rcases s with s|⟨i,s⟩
        · change (Dispatch.next L g s ev).map _ = _ at step
          obtain ⟨_,mv,h⟩ := Option.map_eq_some_iff.mp step
          obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          exact clean_enter _ (dispatch_good hp hX words he hs ok mv)
        · change ((workerFrag5 Q L g w x i).next s ev).map _ = _ at step
          obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp step
          obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
          exact clean_back _ (by cases i <;> exact ok)
    · trivial

/-- **The count of register requests before an event is the state's.** -/
theorem request_prefix {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (hk : k≤(X.tr g).length) (nu : NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) :
    ((X.tr g).take k).countP SetMaxNReg.isRequest = requests s ∧ requestClean s := by
  induction k generalizing s with
  | zero =>
    rw [stateAt_zero] at hs
    cases hs
    exact ⟨by simpa using (enter_requests5 ..).symm,clean_start ..⟩
  | succ k ih =>
    have ev := List.getElem?_eq_getElem (l := X.tr g) (i := k) (by omega)
    have clear := nu k (Nat.lt_succ_self k) _ ev
    rw [stateAt_succ ev] at hs
    rcases prev : V5.Frame.stateAt (thread Q L) X g k with _|_|old <;> rw [prev] at hs <;>
      try solve | cases hs
    obtain ⟨count,ok⟩ := ih (by omega) (fun j hj => nu j (Nat.lt_succ_of_lt hj)) prev
    refine ⟨?_,request_clean_step hp hX words ev prev ok hs⟩
    obtain ⟨_,ins,_,_,_,hc,fire⟩ := fired_siteU (fun g hg => thread_sound hp hg) hX ev prev clear
    have hit := (Lib.request_fires hc fire).1
    rw [List.take_add_one,ev,List.countP_append,count,request_step ok hs]
    simp [hit]

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerBar -/

section

public section

/-! # The pc of a worker lane's rendezvous, by its ordinal

A worker thread runs the startup, then one or two dispatch rounds. Its rendezvous are
`Lib.workerBar`: the barrier-zero count of a worker state is two plus the final sync behind it,
and the barrier-one count is the publication phase, so their sum is the ordinal. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private def inv : (thread Q L g).D → Prop
  | (.inl s,n) => LaunchCounts n (Startup.barriers s.site)
  | (.inr ⟨.inl (.dispatch _ _),.inl s⟩,n) =>
    Dispatch.Allowed s ∧ n (.bar 0) = 2 + Dispatch.finalDone s
  | (.inr ⟨.inl (.dispatch _ _),.inr ⟨.loader r,_⟩⟩,n) => r = 0 ∧ n (.bar 0) = 2
  | (.inr ⟨.inl (.dispatch _ _),.inr ⟨.mma r,_⟩⟩,n) => r = 0 ∧ n (.bar 0) = 2
  | (.inr ⟨.inr _,_⟩,_) => False
  | _ => True

private theorem dispatch_zero (s : Dispatch.Site) :
    Lib.zeroSite s.pc = decide (s.pc = 2853) := by
  cases s <;> decide +kernel

private theorem loader_zero (s : Loader.Site) : Lib.zeroSite s.pc = false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_zero (s : Mma.Site) : Lib.zeroSite s.pc = false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem bar_bump {k n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) :
    V5.SiteMachine.bump cls n ev (.bar 0)=n (.bar 0)+(Lib.zeroSite ev.pc).toNat := by
  have kind := Lib.zero_event hX hp.block get nu
  change n _+(if cls (.bar 0) ev then 1 else 0)=_
  rw [cls_bar0,kind]
  cases Lib.zeroSite ev.pc <;> rfl

private theorem start_inv (s : Startup.D) (n : Cls → Nat)
    (h : LaunchCounts n (Startup.barriers s.site)) :
    inv (Q := Q) (L := L) (g := g) (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred
      (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,x,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r with
  | dp => trivial
  | worker => exact ⟨Dispatch.allowed_init,h.first⟩

private theorem step_inv {k s sn ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (he : X.get (g,k)=some ev) (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s))
    (clean : ∀ f, ev.kind≠.ub f) (old : inv s) (hn : (thread Q L g).next s ev=some (some sn)) :
    inv sn := by
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  obtain ⟨s,n⟩ := s
  obtain ⟨sn,nn⟩ := sn
  obtain ⟨step, count⟩ := thread_counted_next hn
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases s with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    exact start_inv _ _ (launch_counts_step old (start_ev hp hX he hs clean) go)
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | prologue => trivial
    | dispatch w x =>
      rcases d with d|⟨i,d⟩
      · change (Dispatch.next L g d ev).map _ = _ at sub
        obtain ⟨_,move,h⟩ := Option.map_eq_some_iff.mp sub
        obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        have ⟨low,_⟩ := worker_warp hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
        change 128≤g%L.block at low
        have lt : g%L.block<256 := by rw [hp.block]; omega
        have al := Dispatch.allowed_next (by omega) (by omega)
          (fun _ _ read kind => dispatch_bytes hp hX words he hs read kind) old.1 move
        change ev.pc=d.site.pc at pc
        have hz : (V5.SiteMachine.bump cls n ev) (.bar 0) = 2+Dispatch.finalDone sn := by
          rw [bar_bump hp hX he clean,pc,dispatch_zero,old.2,Dispatch.finalDone_next move]
          by_cases c : d.site.pc=2853
          · simp [c]; omega
          · simp [c]
        obtain ⟨st,rd⟩ := sn
        cases st <;> first
          | exact ⟨al,hz⟩
          | (rcases al with ⟨hr,hm⟩|⟨hr,hm⟩
             · exact ⟨hr,by simpa [Dispatch.finalDone] using hz⟩
             · simp [Dispatch.round1] at hm)
      · change ((workerFrag5 Q L g w x i).next d ev).map _ = _ at sub
        obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp sub
        obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
        have hz : (V5.SiteMachine.bump cls n ev) (.bar 0) = 2 := by
          rw [bar_bump hp hX he clean]
          cases i <;> (change ev.pc=d.site.pc at pc; rw [pc]) <;> [rw [loader_zero]; rw [mma_zero]]
          all_goals simp [old.2]
        cases i <;> obtain ⟨site,rest⟩ := sn <;> cases site <;> first
          | exact ⟨old.1,hz⟩
          | (obtain rfl := old.1
             exact ⟨Dispatch.allowed_back,by simpa [Dispatch.finalDone] using hz⟩)
  · cases sub

private theorem inv_reach {j s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (words : RoleBytes L X)
    (hj : j≤(X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g j=some (some s))
    (nu : NoUbBefore X g j) : inv s :=
  reference_induction (P := inv) (start_inv _ _ launch_counts_init)
    (fun he hs clean ih hn => step_inv hp hX words he hs clean ih hn) hj hs (prefix_ub_zero hs nu)

private theorem start_bar (s : Startup.Site)
    (h : s.pc ∈ Lib.barOneSites ∨ Lib.zeroSite s.pc = true) : s = .bar0 ∨ s = .bar1 := by
  cases s <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h; decide) |
    (rename_i r; cases r <;> (exfalso; revert h; decide))

private theorem dispatch_pc (d : Dispatch.D) (w : Nat) (al : Dispatch.Allowed d)
    (idle : (d.site=.idleDec ∨ d.site=.idleSync ∨ d.site=.idleSyncAgain ∨ d.site=.idleInc) → w<6)
    (bar : d.site.pc ∈ Lib.barOneSites ∨ Lib.zeroSite d.site.pc = true) :
    d.site.pc = Lib.workerBar w (2+Dispatch.finalDone d+Dispatch.publicationPhase d) := by
  obtain ⟨st,r⟩ := d
  rcases al with ⟨hr,hm⟩|⟨hr,hm⟩ <;> simp only at hr <;> subst hr <;>
    simp [Dispatch.round0,Dispatch.round1] at hm <;>
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [Dispatch.finalDone,Dispatch.publicationPhase,Dispatch.publicationOffset,
      Lib.workerBar_fixed,Lib.workerBar_idle,Dispatch.Site.pc,Lib.barOneSites,Lib.zeroSite,
      BarRow.fullZeroSites,BarRow.halfZeroSites]

private theorem loader_pc (s : Loader.Site)
    (bar : s.pc ∈ Lib.barOneSites ∨ Lib.zeroSite s.pc = true) :
    s.pc = Lib.workerBar 6 (2+Loader.publicationPhase s) := by
  revert bar
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_pc (s : Mma.Site)
    (bar : s.pc ∈ Lib.barOneSites ∨ Lib.zeroSite s.pc = true) :
    s.pc = Lib.workerBar 7 (2+Mma.publicationPhase s) := by
  revert bar
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A worker state at a rendezvous is at the pc the schedule gives its ordinal.** -/
theorem worker_bar_state {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k)
    (lw : 128≤g%L.block)
    (bar : (thread Q L g).pc s ∈ Lib.barOneSites ∨ Lib.zeroSite ((thread Q L g).pc s)=true) :
    (thread Q L g).pc s=Lib.workerBar (g%L.block/32) (s.2 (.bar 0)+publication s) := by
  have iv := inv_reach hp hX words hk hs nu
  obtain ⟨s,n⟩ := s
  rcases s with st|⟨r,d⟩
  · change LaunchCounts n (Startup.barriers st.site) at iv
    change st.site.pc ∈ _ ∨ Lib.zeroSite st.site.pc=true at bar
    change st.site.pc=Lib.workerBar _ (n (.bar 0)+0)
    rw [iv.first]
    have fixed := Lib.workerBar_fixed (g%L.block/32)
    rcases start_bar st.site bar with h|h <;> rw [h] <;> simp [Startup.barriers,fixed] <;> rfl
  rcases r with r|r
  · cases r with
    | prologue w =>
      have := data_warp hp hX hk hs
      omega
    | dispatch w x =>
      rcases d with d|⟨i,d⟩
      · obtain ⟨idle,-,-⟩ := idle_warp hp hX words hk hs
        have h := dispatch_pc d (g%L.block/32) iv.1 (fun h => idle h) bar
        change d.site.pc=Lib.workerBar _ (n (.bar 0)+Dispatch.publicationPhase d)
        rw [iv.2]
        exact h
      · have called := worker_called hp hX words hk hs
        cases i with
        | loader r0 =>
          obtain ⟨hw,-⟩ := called
          rw [hw]
          change d.site.pc=Lib.workerBar 6 (n (.bar 0)+(3*r0+Loader.publicationPhase d.site))
          rw [iv.2,iv.1]
          simpa using loader_pc d.site bar
        | mma r0 =>
          obtain ⟨hw,-⟩ := called
          rw [hw]
          change d.site.pc=Lib.workerBar 7 (n (.bar 0)+(3*r0+Mma.publicationPhase d.site))
          rw [iv.2,iv.1]
          simpa using mma_pc d.site bar
  · exact iv.elim

private theorem start_final (s : Startup.Site) : Lib.finalSync s.pc = false := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem dispatch_final_site (s : Dispatch.Site) (h : Lib.finalSync s.pc = true) :
    s = .exitSync := by
  cases s <;> first | rfl | (exfalso; revert h; decide)

/-- **A worker state at the final rendezvous has made only the two startup rendezvous of
barrier 0.** -/
theorem worker_final_count {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k)
    (lw : 128≤g%L.block) (h : Lib.finalSync ((thread Q L g).pc s) = true) :
    s.2 (.bar 0) = 2 := by
  have iv := inv_reach hp hX words hk hs nu
  obtain ⟨s,n⟩ := s
  rcases s with st|⟨r,d⟩
  · exact absurd h (by simp [show Lib.finalSync st.site.pc = false from start_final st.site])
  rcases r with r|r
  · cases r with
    | prologue w =>
      have := data_warp hp hX hk hs
      omega
    | dispatch w x =>
      rcases d with d|⟨i,d⟩
      · have e := dispatch_final_site d.site h
        change n (.bar 0) = 2
        rw [iv.2]
        simp [Dispatch.finalDone, e]
      · cases i with
        | loader r0 => exact iv.2
        | mma r0 => exact iv.2
  · exact iv.elim

/-- **The rounds a worker state is in**: a dispatch state is an allowed one, a role state is the
first round's. -/
theorem worker_rounds {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k) :
    (∀ w x d n, s = (.inr ⟨.inl (.dispatch w x), .inl d⟩, n) → Dispatch.Allowed d) ∧
    (∀ w x r d n, s = (.inr ⟨.inl (.dispatch w x), .inr ⟨.loader r, d⟩⟩, n) → r = 0) ∧
    (∀ w x r d n, s = (.inr ⟨.inl (.dispatch w x), .inr ⟨.mma r, d⟩⟩, n) → r = 0) := by
  have iv := inv_reach hp hX words hk hs nu
  refine ⟨fun w x d n h => ?_, fun w x r d n h => ?_, fun w x r d n h => ?_⟩ <;> subst h
  · exact iv.1
  · exact iv.1
  · exact iv.1

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RequestLedger -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX
noncomputable section

private theorem startup_ledger (s : Startup.Site) : Lib.ledgerOk s.pc 0 0 = true := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

/-- **The ledger of register requests and barrier-1 events holds at every clean state.** -/
theorem state_ledger {Q L g} (s : (thread Q L g).D) (ok : requestClean s) :
    Lib.ledgerOk ((thread Q L g).pc s) (publication s) (requests s) = true := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · exact startup_ledger s.site
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · exact Prologue.reg_ledger s.site
        · exact Softmax.reg_ledger s.site
        · exact Epilogue.reg_ledger s.site
      | dispatch w x =>
        rcases s with s | ⟨r,s⟩
        · obtain ⟨g1,g2,early,late⟩ := ok
          exact Dispatch.reg_ledger s.site s.round (fun h => early h) (fun h => late h) ⟨g1,g2⟩
        · cases r with
          | loader k =>
            have z : k = 0 := ok
            subst z
            have h := Loader.reg_ledger s.site
            simp only [publication,requests,workerPublication,workerRequests,Nat.mul_zero,
              Nat.zero_add]
            exact h
          | mma k =>
            have z : k = 0 := ok
            subst z
            have h := Mma.reg_ledger s.site
            simp only [publication,requests,workerPublication,workerRequests,Nat.mul_zero,
              Nat.zero_add]
            exact h
    · change Lib.ledgerOk r.pc 0 0 = true
      cases r <;> decide

/-- The role a state belongs to, by the position of its thread. -/
@[expose] def DataRole {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue _),_⟩,_) => True
  | _ => False

@[expose] def WorkerRole {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),_⟩,_) => True
  | _ => False

private theorem site_pc_clear (s : Startup.Site) (h : ∀ r, s ≠ .enter r) :
    s.pc ∉ Lib.requestPcs := by
  cases s <;> first | decide | exact absurd rfl (h _)

private theorem site_clear_RequestLedger (d : Startup.D) (h : Startup.enterOf d = none) :
    d.site.pc ∉ Lib.requestPcs := by
  apply site_pc_clear
  intro r hr
  simp [Startup.enterOf, hr] at h

/-- **A state at a request belongs to the default partition or to the workers, with the
position of that role.** -/
theorem state_group {Q L g} (s : (thread Q L g).D) (ok : requestClean s)
    (act : ∀ st n, s = (.inl st,n) → Startup.enterOf st = none)
    (h : (thread Q L g).pc s ∈ Lib.requestPcs) :
    (DataRole s ∧ Lib.dataReq ((thread Q L g).pc s) = true) ∨
      (WorkerRole s ∧ Lib.workerReq ((thread Q L g).pc s) = true) := by
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · exact (site_clear_RequestLedger s (act s n rfl) h).elim
  · rcases r with r | r
    · cases r with
      | prologue w =>
        refine .inl ⟨trivial,?_⟩
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · exact Prologue.request_group s.site h
        · exact Softmax.request_group s.site h
        · exact Epilogue.request_group s.site h
      | dispatch w x =>
        refine .inr ⟨trivial,?_⟩
        rcases s with s | ⟨r,s⟩
        · exact Dispatch.request_group s.site h
        · cases r with
          | loader k => exact Loader.request_group s.site h
          | mma k => exact Mma.request_group s.site h
    · exact ok.elim

end
end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.FinalCap -/

section

public section

/-! # The clock of every state against the final rendezvous

Every state before the final rendezvous of barrier 0 is no later than it, strictly unless it
stands at it, where it is exactly at the clock `finish + 292`. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- What a state before the final rendezvous says about its clock. -/
@[expose] def FinalCapAt (time pc : Nat) : Prop :=
  Lib.afterFinal pc = 0 → time ≤ Lib.Slots.finish + 292 ∧
    (Lib.finalSync pc = false → time < Lib.Slots.finish + 292) ∧
    (Lib.finalSync pc = true → time = Lib.Slots.finish + 292)

private theorem dispatch_final (d : Dispatch.D) (al : Dispatch.Allowed d) (n : Cls → Nat) (w x) :
    FinalCapAt (siteTime (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x), .inl d⟩, n))
      d.site.pc := by
  unfold FinalCapAt
  obtain ⟨st, r⟩ := d
  rcases al with ⟨hr, hm⟩ | ⟨hr, hm⟩ <;> simp only at hr <;> subst hr <;>
    simp [Dispatch.round0, Dispatch.round1] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [siteTime, siteClock, workerClock, dispatchClock, Dispatch.Site.pc, Lib.afterFinal,
      Lib.finalSync, Lib.Slots.publish, Lib.Slots.reuse, Lib.Slots.enter, Lib.Slots.finish,
      Lib.Slots.frame, Lib.Slots.stride]

private theorem pc_low {p t : Nat} (h : p < 2850) (ht : t ≤ Lib.Slots.finish + 284) :
    FinalCapAt t p := by
  intro _
  have a : Lib.finalSync p = false := by simp [Lib.finalSync]; omega
  exact ⟨by omega, fun _ => by omega, fun h => by simp [a] at h⟩

private theorem start_low (s : Startup.Site) : s.pc < 2850 := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem loader_low (s : Loader.Site) : s.pc < 2850 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_low (s : Mma.Site) : s.pc < 2850 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_final (d : Epilogue.Control.D) :
    FinalCapAt (Epilogue.time d) d.site.pc := by
  intro h
  obtain ⟨s, v⟩ := d
  cases s
  case store k =>
    have := k.isLt
    simp [Epilogue.time, Epilogue.startTime, Epilogue.Site.position, Epilogue.Site.pc,
      Lib.afterFinal, Lib.finalSync, Epilogue.storePc] at h ⊢
    omega
  all_goals simp [Epilogue.time, Epilogue.startTime, Epilogue.Site.position,
    Epilogue.Site.pc, Lib.afterFinal, Lib.finalSync] at h ⊢

/-- **A state before the final rendezvous of barrier 0 is no later than it.** -/
theorem final_cap_state {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (nub : NoUbBefore X g k) :
    FinalCapAt (siteTime s) ((thread Q L g).pc s) := by
  have tbl := reached_table hf hg nub hs
  obtain ⟨rd, rl, rm⟩ := worker_rounds hp hX words hk hs nub
  obtain ⟨s, n⟩ := s
  rcases s with st | ⟨r, d⟩
  · exact pc_low (start_low st.site) (by
      have := (siteTime_startup (Q := Q) (L := L) (g := g) st n).1
      omega)
  rcases r with r | r
  swap
  · refine pc_low (show Startup.Entry.pc r < 2850 by cases r <;> decide) ?_
    simp [siteTime, siteClock]
  cases r with
  | dispatch w x =>
    rcases d with d | ⟨i, d⟩
    · exact dispatch_final d (rd w x d n rfl) n w x
    · cases i with
      | loader r0 =>
        obtain rfl := rl w x r0 d n rfl
        refine pc_low (loader_low d.site) ?_
        have := (Loader.time_bounds d).2
        simpa [siteTime, siteClock, workerClock] using this
      | mma r0 =>
        obtain rfl := rm w x r0 d n rfl
        refine pc_low (mma_low d.site) ?_
        have := (Mma.time_bounds (show Mma.Inv d from tbl.1.1)).2
        simpa [siteTime, siteClock, workerClock] using this
  | prologue w =>
    rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
    · refine pc_low (by have := Prologue.Site.pc_range d.site; change d.site.pc < 2850; omega) ?_
      have := (Prologue.Export.regBand d).1
      change Prologue.time d ≤ _
      omega
    · refine pc_low (by
        change d.site.pc < 2850
        rcases Softmax.Site.pc_range d.site with r | e
        · omega
        · rw [e]; decide) ?_
      have := (Softmax.Export.time_le_finish tbl.1.1).1
      exact this.trans (Nat.le_add_right _ _)
    · exact epi_final d

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BarCmp -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control

/-- **A Softmax state with no more fixed rendezvous than a half-CTA rendezvous is no later than
it**, strictly unless it is the same site of the same round, but for a state past the optional
rendezvous of its round, when the rendezvous is the optional one. -/
public theorem soft_bar_cmp {sh sE : Site} {ih iE lim : Nat} {vh vE : Carry}
    (hE : sE = .bar20 ∨ sE = .bar21 ∨ sE = .bar22 ∨ sE = .bar23 ∨ sE = .bar24)
    (fc : fixedCount ⟨sh, ih, vh⟩ ≤ fixedCount ⟨sE, iE, vE⟩)
    (epiH : sh = .epilogue → ih = lim) (loopE : iE < lim) :
    (time ⟨sh, ih, vh⟩ ≤ time ⟨sE, iE, vE⟩ ∧
      (time ⟨sh, ih, vh⟩ = time ⟨sE, iE, vE⟩ → sh = sE ∧ ih = iE)) ∨
    (sE = .bar24 ∧ ih = iE ∧ (sh = .stO ∨ sh = .waitStO ∨ sh = .bar20) ∧
      fixedCount ⟨sh, ih, vh⟩ = fixedCount ⟨sE, iE, vE⟩) := by
  unfold fixedCount at fc ⊢
  simp only at fc ⊢
  cases sh
  all_goals rcases hE with rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) [syncPosition, time, Site.position,
    Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride, Lib.Slots.enter, Lib.Slots.reuse,
    Lib.Slots.finish] at fc epiH ⊢
  all_goals omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Common.PreloadOrder -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

private def gated (p : Nat) (s : Prologue.Site) : Bool :=
  match s.block with
  | some b => decide (b.val < p)
  | none => true

private def orderOk (p : Nat) : Bool :=
  Prologue.allSites.all fun s => Prologue.allSites.all fun s' =>
    !(gated p s && gated p s' && Prologue.preloadSync s &&
      decide (Prologue.preloadPosition p s' ≤ Prologue.preloadPosition p s)) ||
    (decide (Prologue.allSites.idxOf s' ≤ Prologue.allSites.idxOf s) &&
      (Prologue.allSites.idxOf s' != Prologue.allSites.idxOf s || s' == s))

private def posOk (p : Nat) : Bool :=
  Prologue.allSites.all fun s =>
    !(gated p s && Prologue.preloadSync s) || decide (Prologue.preloadPosition p s ≤ 2 + 5 * p)

private theorem pos_all : ∀ p < 4, posOk p = true := by decide +kernel

private def syncOk : Bool :=
  Prologue.allSites.all fun s => !decide (s.pc ∈ BarRow.halfZeroSites) || Prologue.preloadSync s

private theorem sync_all : syncOk = true := by decide +kernel

private theorem order_all : ∀ p < 4, orderOk p = true := by decide +kernel

private theorem mem_all (s : Prologue.Site) : s ∈ Prologue.allSites := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem gated_of {p s} (gs : ∀ b : Fin 3, s.block = some b → b.val < p) :
    gated p s = true := by
  unfold gated
  split
  · rename_i b hb; simpa using gs b hb
  · rfl

/-- A prologue site at a half-CTA rendezvous pc is a preload rendezvous. -/
theorem sync_of_half {s : Prologue.Site} (h : s.pc ∈ BarRow.halfZeroSites) :
    Prologue.preloadSync s = true := by
  have := List.all_eq_true.mp sync_all s (mem_all s)
  simpa [h] using this

/-- The preload count of a CTA is at most three. -/
theorem preload_le_three (Q : Params) (L : Launch) (c : Nat) : Iface.preloadCount Q L c ≤ 3 :=
  Nat.min_le_left _ _

/-- **Prologue sites with no more rendezvous than a rendezvous site are no later than it**, and
equal only if they are it. -/
theorem pro_cmp {p : Nat} (hp : p ≤ 3) {d d' : Prologue.Control.D}
    (gs : ∀ b : Fin 3, d.site.block = some b → b.val < p)
    (gs' : ∀ b : Fin 3, d'.site.block = some b → b.val < p)
    (sync : Prologue.preloadSync d.site = true)
    (le : Prologue.preloadPosition p d'.site ≤ Prologue.preloadPosition p d.site) :
    Prologue.allSites.idxOf d'.site ≤ Prologue.allSites.idxOf d.site ∧
      (Prologue.allSites.idxOf d'.site = Prologue.allSites.idxOf d.site → d'.site = d.site) := by
  have ok := order_all p (by omega)
  unfold orderOk at ok
  have h1 := List.all_eq_true.mp ok d.site (mem_all _)
  have h2 := List.all_eq_true.mp h1 d'.site (mem_all _)
  simp only [gated_of gs, gated_of gs', sync, le, Bool.and_self, decide_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h2
  obtain ⟨a, b⟩ := h2
  refine ⟨a, fun e => ?_⟩
  rcases b with b | b
  · exact absurd e b
  · exact b

/-- **A rendezvous site of a preloaded block is before the Softmax entry.** -/
theorem pro_pos_le {p : Nat} (hp : p ≤ 3) {d : Prologue.Control.D}
    (gs : ∀ b : Fin 3, d.site.block = some b → b.val < p)
    (sync : Prologue.preloadSync d.site = true) :
    Prologue.preloadPosition p d.site ≤ 2 + 5 * p := by
  have ok := List.all_eq_true.mp (pos_all p (by omega)) d.site (mem_all _)
  simpa [gated_of gs, sync] using ok

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.ElectOrdinal -/

section

public section

/-! # The elections a data lane has made

A data lane makes twelve elections for the barrier initializations and four for each preloaded
block, all in the prologue; the Softmax and the epilogue make none. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private def elInv {Q L g} (p : Nat) : (thread Q L g).D → Prop
  | (.inl _,n) => n .elect=0
  | (.inr ⟨.inl (.prologue _),.inl d⟩,n) => n .elect=Prologue.electPosition p d.site
  | (.inr ⟨.inl (.prologue _),.inr _⟩,n) => n .elect=12+4*p
  | _ => True

private theorem start_at {Q L g n p} (s : Startup.D) (h : n .elect=0) :
    elInv (Q := Q) (L := L) (g := g) p
      (V5.SiteMachine.enter (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) s,n) := by
  obtain ⟨s,t,v,w⟩ := s
  cases s <;> try exact h
  rename_i r
  cases r with
  | dp => exact h
  | worker => trivial

private theorem pro_at {Q L g w n p} (s : Prologue.Control.D)
    (z : n .elect=Prologue.electPosition p s.site) :
    elInv (Q := Q) (L := L) (g := g) p (.inr ⟨.inl (.prologue w),
      V5.SiteMachine.enter (Ref.Prologue.machine Q L g w) (fun e => softCode5 e L g)
        (dataExit5 Q L g w) s⟩,n) := by
  obtain ⟨s,a,b,c,d,e⟩ := s
  cases s <;> exact z

private theorem bump_elect (n : Cls → Nat) (e : Event) :
    V5.SiteMachine.bump cls n e .elect = n .elect + (isElectEv e).toNat := by
  change _ + (if isElectEv e then 1 else 0) = _; cases isElectEv e <;> rfl

private theorem no_elect {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) (off : Lib.canElect e.pc = false) :
    isElectEv e = false := by
  obtain ⟨f,bad⟩|⟨t,ins,o,_,code,fire⟩ := get_source hX get
  · exact (nu f bad).elim
  · exact (Lib.collective_at code fire).election off

private theorem startup_off (s : Startup.Site) : Lib.canElect s.pc=false := by
  cases s <;> first | decide +kernel | (rename_i r; cases r <;> decide +kernel)

private theorem soft_off_ElectOrdinal (s : Softmax.Site) : Lib.canElect s.pc=false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_off_ElectOrdinal (s : Epilogue.Site) : Lib.canElect s.pc=false := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem elect_at {Q L m X g k s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some s)) (nu : NoUbBefore X g k) :
    elInv (Q := Q) (L := L) (g := g) (Iface.preloadCount Q L (g/L.block)) s := by
  let p := Iface.preloadCount Q L (g/L.block)
  apply reference_induction (P := elInv p)
    (start_at _ (by rfl)) _ hk hs (prefix_ub_zero hs nu)
  rintro j ⟨old,n⟩ ev ⟨sn,nn⟩ get prev clean ih move
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX get prev clean
  obtain ⟨step, count⟩ := thread_counted_next move
  change nn = V5.SiteMachine.bump cls n ev at count
  subst nn
  rcases old with s|⟨r,d⟩
  · obtain ⟨_,go,rfl⟩ := thread_start_next step
    apply start_at
    change ev.pc=s.site.pc at pc
    rw [bump_elect, no_elect hX get clean (pc ▸ startup_off s.site)]
    exact ih
  obtain ⟨next,sub,rfl⟩ := thread_role_next step
  rcases r with r|r
  · cases r with
    | dispatch => trivial
    | prologue w =>
      change (dataCode5 Q L g w).next d ev = some (some next) at sub
      rcases d with s|⟨ent,s|⟨_,s⟩⟩
      · obtain ⟨dn,go,rfl⟩ := T5.branch_inl_some sub
        have hg := V5.Frame.lt_of_get hX get
        have hist := (data_ref_get hp hX get prev).1
        change ev.pc=s.site.pc at pc
        apply pro_at
        have cap : 180≤s.site.pc → min 3 (Prologue.Control.preload Q.splits
            ((L.ctaidOf (g/L.block)).get .x) s)=p := fun large =>
          Prologue.preload_count hp hg (hist.known.first (by omega))
            (hist.known.last (by omega)) (hist.known.seq (by omega))
        have cnt : Prologue.electPosition p dn.site = Prologue.electPosition p s.site +
            s.site.isElect.toNat := Prologue.elect_next go cap hist.block
        have kind : isElectEv ev = s.site.isElect := by
          by_cases e : s.site.isElect = true
          · obtain ⟨_,_,_,k⟩ := Prologue.elect_kind go e
            rw [e]; simp [isElectEv, k]
          · rw [Bool.not_eq_true] at e
            rw [e]
            exact no_elect hX get clean (pc ▸ Prologue.canElect_off s.site e)
        rw [bump_elect, kind, cnt]
        have z : n .elect=Prologue.electPosition p s.site := ih
        omega
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inl_some go
        change ev.pc=s.site.pc at pc
        change V5.SiteMachine.bump cls n ev .elect=12+4*p
        rw [bump_elect, no_elect hX get clean (pc ▸ soft_off_ElectOrdinal s.site)]
        exact ih
      · obtain ⟨_,go,rfl⟩ := T5.branch_inr_some sub
        obtain ⟨dn,localStep,rfl⟩ := T5.branch_inr_some go
        change ev.pc=s.site.pc at pc
        change V5.SiteMachine.bump cls n ev .elect=12+4*p
        rw [bump_elect, no_elect hX get clean (pc ▸ epi_off_ElectOrdinal s.site)]
        exact ih
  · cases sub

/-- A data lane in the prologue has made the elections before its site. -/
theorem elect_prologue {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    n .elect=Prologue.electPosition (Iface.preloadCount Q L (g/L.block)) d.site :=
  elect_at hp hX hk hs nu

/-- A lane in the startup has made no election. -/
theorem elect_startup {Q L m X g k s n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (.inl s,n))) (nu : NoUbBefore X g k) :
    n .elect=0 :=
  elect_at hp hX hk hs nu

/-- A lane past the prologue has made all its elections, a lane in the startup none. -/
theorem elect_late {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (softState w ent d n))) (nu : NoUbBefore
        X g k) :
    n .elect=12+4*Iface.preloadCount Q L (g/L.block) :=
  elect_at hp hX hk hs nu

/-- A lane in the epilogue has made all its elections. -/
theorem elect_epi {Q L m X g k w ent d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k≤(X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k=some (some (epiState w ent d n))) (nu : NoUbBefore X
        g k) :
    n .elect=12+4*Iface.preloadCount Q L (g/L.block) :=
  elect_at hp hX hk hs nu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WarpColl -/

section

public section

/-! # The warp collectives of the code

The code's fifty-seven warp collectives are shuffles with immediate lane operands, elections with
the immediate full mask, and warp barriers. A state at one has the static part of its pc (`collS`),
and its template has that static part (`collS_shape`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- The warp of a thread: its CTA and its warp rank. -/
@[expose] def warpKey (L : Launch) (g : Nat) : Nat × Nat := (g / L.block, g % L.block / 32)

theorem warpKey_eq {L : Launch} {g h : Nat} (hs : SameWarp L g h) : warpKey L g = warpKey L h := by
  simp only [warpKey]; rw [hs.1.2.2, hs.2]

/-- The state of lane `g` is at a warp instruction. -/
@[expose] def CollAt (Q : Params) (L : Launch) (g : Nat) (d : ((scheduleV Q L).code g).D) : Prop :=
  ∃ ins, kernel.code[((scheduleV Q L).code g).pc d]? = some ins ∧
    isWarpInstruction ins.op = true

/-- The static part of the warp instruction at a pc: its immediate operands, or the full election
mask. -/
@[expose] def pcShape (pc : Nat) : V5.Progress.CollShape :=
  (kernel.code[pc]?.bind fun i => opShapeV i.op).getD (.elect 4294967295)

@[expose] noncomputable def collS (Q : Params) (L : Launch) (g : Nat)
    (d : ((scheduleV Q L).code g).D) : V5.Progress.CollShape :=
  pcShape (((scheduleV Q L).code g).pc d)

private theorem warp_ck : kernel.code.all (fun ins => !isWarpInstruction ins.op ||
    ((opShapeV ins.op).isSome || V5.Domain.electOp ins.op) && !ins.op.isLocal) = true := by
  decide +kernel

private theorem full_ck : kernel.code.all (fun ins => (opShapeV ins.op).all fun s =>
    match s with
    | .shfl .. => true
    | .elect mk | .warpBar mk | .vote mk => mk == 4294967295) = true := by
  decide +kernel

private theorem elect_ck : Lib.electMaskOk kernel.code = true := Lib.kernel_electMaskOk

/-- The code's elections have the shape of `elect_tmpl`. -/
private def electShape : Op → Bool
  | .warp ⟨.elect, _, [_, some _], [], some (.imm (-1))⟩ => true
  | .warp ⟨.elect, _, _, _, _⟩ => false
  | _ => true

private theorem elect_shape_ck : kernel.code.all (fun ins => electShape ins.op) = true := by
  decide +kernel

private theorem electShape_eq {op : Op} (h : electShape op = true)
    (he : V5.Domain.electOp op = true) :
    ∃ ty d p, op = .warp ⟨.elect, ty, [d, some p], [], some (.imm (-1))⟩ := by
  cases op <;> try (simp [V5.Domain.electOp] at he; done)
  rename_i w
  obtain ⟨kd, ty, ds, ss, mk⟩ := w
  cases kd <;> simp only [V5.Domain.electOp, Bool.false_eq_true] at he
  rcases ds with _ | ⟨d1, _ | ⟨p, _ | ⟨_, _⟩⟩⟩ <;> rcases ss with _ | ⟨_, _⟩ <;>
    rcases mk with _ | ⟨_ | ⟨v⟩ | _⟩ <;> try (simp [electShape] at h; done)
  rcases p with _ | p
  · simp [electShape] at h
  by_cases hv : v = -1
  · subst hv; exact ⟨ty, d1, p, rfl⟩
  · simp [electShape, hv] at h

/-- An election with the immediate full mask has the full mask for its static part. -/
private theorem elect_tmpl {L : Launch} {g : Nat} {t : TState} {ty : Option DType}
    {d : Option Nat} {p : Nat} :
    (∃ f, warpTmpl L g t ⟨.elect, ty, [d, some p], [], some (.imm (-1))⟩ = .ub f) ∨
      V5.Progress.tmplShape (warpTmpl L g t ⟨.elect, ty, [d, some p], [], some (.imm (-1))⟩) =
        some (.elect 4294967295) := by
  have h : warpTmpl L g t ⟨.elect, ty, [d, some p], [], some (.imm (-1))⟩ =
      electTmpl L g t d p (.imm (-1)) := rfl
  rw [h]
  have hr : readBits L g t 32 (.imm (-1)) = .ok 4294967295 := by
    simp [readBits, truncBits, pure, Except.pure]
  right
  have hm : electMember (4294967295 : BitVec 64).toNat (laneOf L g) := by
    have : (4294967295 : BitVec 64).toNat = 4294967295 := by decide
    rw [this]
    exact V5.Progress.full_member (by unfold laneOf; omega)
  simp only [electTmpl, hr, hm, ↓reduceIte, V5.Progress.tmplShape]
  rfl

/-- **A state at a warp instruction** has the static part of its pc: its instruction is no local
instruction, and its template is undefined behaviour or has that part, which is full. -/
theorem collS_shape {Q : Params} {L : Launch} {g : Nat} {d : ((scheduleV Q L).code g).D}
    (hd : CollAt Q L g d) : (collS Q L g d).Full ∧ ∀ t ins,
      kernel.code[((scheduleV Q L).code g).pc d]? = some ins →
      ins.op.isLocal = false ∧ ((∃ f, eventTmpl Assumptions.all L g t ins.op = .ub f) ∨
        V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
          some (collS Q L g d)) := by
  obtain ⟨ins0, hc0, hk⟩ := hd
  have key : ∀ ins, kernel.code[((scheduleV Q L).code g).pc d]? = some ins → ins = ins0 :=
    fun ins h => Option.some.inj (h.symm.trans hc0)
  have ck := List.all_eq_true.mp warp_ck ins0 (List.mem_of_getElem? hc0)
  simp only [hk, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at ck
  have fk := List.all_eq_true.mp full_ck ins0 (List.mem_of_getElem? hc0)
  have sh : collS Q L g d = (opShapeV ins0.op).getD (.elect 4294967295) := by
    simp [collS, pcShape, hc0]
  cases ho : opShapeV ins0.op with
  | some s =>
    simp only [ho, Option.getD_some] at sh
    simp only [ho, Option.all_some] at fk
    refine ⟨by rw [sh]; cases s <;> simp_all [V5.Progress.CollShape.Full], fun t ins hi => ?_⟩
    obtain rfl := key ins hi
    exact ⟨ck.2, by rw [sh]; exact warpOp_tmplV ho⟩
  | none =>
    simp only [ho, Option.getD_none] at sh
    refine ⟨by rw [sh]; rfl, fun t ins hi => ?_⟩
    obtain rfl := key ins hi
    refine ⟨ck.2, ?_⟩
    have he : V5.Domain.electOp ins.op = true := by simpa [ho] using ck.1
    have es := List.all_eq_true.mp elect_shape_ck ins (List.mem_of_getElem? hc0)
    obtain ⟨gd, op⟩ := ins
    obtain ⟨ty, d1, p, rfl⟩ := electShape_eq es he
    rw [sh]
    exact elect_tmpl (L := L) (g := g) (t := t) (ty := ty) (d := d1) (p := p)

/-- A warp instruction's template is undefined behaviour or has the static part of its pc. -/
theorem warp_tmpl_shape {L : Launch} {g : Nat} {t : TState} {pc : Nat} {ins : Instr}
    (hc : kernel.code[pc]? = some ins) (hk : isWarpInstruction ins.op = true) :
    (∃ f, eventTmpl Assumptions.all L g t ins.op = .ub f) ∨
      V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) = some (pcShape pc) := by
  have ck := List.all_eq_true.mp warp_ck ins (List.mem_of_getElem? hc)
  simp only [hk, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at ck
  have sh : pcShape pc = (opShapeV ins.op).getD (.elect 4294967295) := by simp [pcShape, hc]
  cases ho : opShapeV ins.op with
  | some s =>
    rw [sh, ho]
    exact warpOp_tmplV (A := Assumptions.all) (L := L) (g := g) (t := t) ho
  | none =>
    have he : V5.Domain.electOp ins.op = true := by simpa [ho] using ck.1
    have es := List.all_eq_true.mp elect_shape_ck ins (List.mem_of_getElem? hc)
    rw [sh, ho]
    obtain ⟨gd, op⟩ := ins
    obtain ⟨ty, d1, p, rfl⟩ := electShape_eq es he
    exact elect_tmpl (L := L) (g := g) (t := t) (ty := ty) (d := d1) (p := p)

/-- A warp collective event is fired by a warp instruction. -/
theorem coll_warp_op {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hc : V5.Progress.isWarpColl e = true) :
    isWarpInstruction op = true := by
  obtain ⟨w, rfl⟩ := warp_of_coll hf hc
  rfl

private theorem fires_coll_of_shape {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc m e o) (hs : (V5.Progress.tmplShape m).isSome = true) :
    V5.Progress.isWarpColl e = true := by
  obtain ⟨epc, ek⟩ := e
  cases m <;> simp only [V5.Progress.tmplShape, Option.isSome_none, Bool.false_eq_true] at hs <;>
    simp only [Fires] at hf <;> aesop (add norm simp [V5.Progress.isWarpColl])

/-- The instruction at a pc is a warp instruction. -/
@[expose] def isWarpAt (pc : Nat) : Bool := kernel.code[pc]?.any fun ins => isWarpInstruction ins.op

/-- **A clean event fired from an instruction is a warp collective** exactly when the instruction
is a warp instruction. -/
theorem fired_coll {L : Launch} {g pc : Nat} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (code : kernel.code[pc]? = some ins)
    (fire : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) (nu : ∀ f, e.kind ≠ .ub f) :
    V5.Progress.isWarpColl e = isWarpAt pc := by
  unfold isWarpAt
  rw [code, Option.any_some]
  by_cases hk : isWarpInstruction ins.op = true
  · simp only [hk]
    rcases warp_tmpl_shape (L := L) (g := g) (t := t) code hk with ⟨f, hf⟩ | hs
    · rw [hf] at fire
      exact absurd (by rw [fire.1]) (nu f)
    · exact fires_coll_of_shape fire (by rw [hs]; rfl)
  · have : V5.Progress.isWarpColl e = false :=
      Bool.eq_false_iff.mpr fun hc => hk (coll_warp_op fire hc)
    rw [this, Bool.eq_false_iff.mpr hk]

/-- **An event of a consistent execution is a warp collective** exactly when its instruction is
a warp instruction. -/
theorem warp_event {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (nu : ∀ f, e.kind ≠ .ub f) :
    V5.Progress.isWarpColl e = isWarpAt e.pc := by
  obtain ⟨f, bad⟩ | ⟨t, ins, o, -, code, fire⟩ := V5.Core.get_source hX get
  · exact (nu f bad).elim
  exact fired_coll code fire nu

/-- **A warp collective event has the static part of its pc.** -/
theorem warp_kind {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get i = some e) (hc : V5.Progress.isWarpColl e = true) :
    V5.Progress.kindShape e.kind = some (pcShape e.pc) := by
  obtain ⟨f, bad⟩ | ⟨t, ins, o, -, code, fire⟩ := V5.Core.get_source hX get
  · obtain ⟨pc, kd⟩ := e
    simp only at bad
    subst bad
    simp [V5.Progress.isWarpColl] at hc
  have hk : isWarpInstruction ins.op = true := coll_warp_op fire hc
  obtain ⟨s, hs, hk'⟩ := fires_shape fire hc
  rcases warp_tmpl_shape (L := L) (g := i.1) (t := t) code hk with ⟨f, hf⟩ | h
  · rw [hf] at hs; simp [V5.Progress.tmplShape] at hs
  · rw [hs] at h; cases h; exact hk'

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.TcState -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.TcState
open PTX PTX.Proof PTX.V5.Progress PTX.Tmem.Pair
variable {Q : Params} {L : Launch} {g : Nat}
@[expose] def SoftEpi {Q L g} (s : (thread Q L g).D) : Prop :=
  (∃ w ent d n, s = softState w ent d n) ∨ ∃ w ent d n, s = epiState w ent d n
theorem soft_fwd {w ent d n ev s'} (hi : Softmax.Control.Inv ent (g % L.block) d)
    (step : (thread Q L g).next (softState w ent d n) ev = some (some s')) :
    SoftEpi s' ∧ siteTime (Q := Q) (L := L) (g := g) (softState w ent d n) ≤ siteTime s' ∧
      (d.site.pc ∈ Lib.loopTcPcs ∨ d.site.pc ∈ Lib.loopBarPcs →
        siteTime (Q := Q) (L := L) (g := g) (softState w ent d n) < siteTime s') := by
  obtain ⟨s1, cnt⟩ := s'
  obtain ⟨p1, m1, rfl⟩ := thread_role_next (thread_counted_next step).1
  change (dataCode5 Q L g w).next (.inr ⟨ent, .inl d⟩) ev = some (some p1) at m1
  obtain ⟨p2, m2, rfl⟩ := T5.branch_inr_some m1
  obtain ⟨dn, m3, rfl⟩ := T5.branch_inl_some m2
  have tn := Softmax.Export.time_next hi m3
  by_cases hs : dn.site = .epilogue
  · rw [V5.SiteMachine.enter_some (show epiExit5 dn = some () by simp [epiExit5, hs])]
    change SoftEpi (epiState w ent {} cnt) ∧ siteTime (softState w ent d n) ≤
      siteTime (epiState w ent {} cnt) ∧
      (_ → siteTime (softState w ent d n) < siteTime (epiState w ent {} cnt))
    simp only [siteTime_soft, siteTime_epi]
    obtain ⟨s, i, v⟩ := dn
    simp only at hs
    subst hs
    exact ⟨.inr ⟨_, _, _, _, rfl⟩, tn⟩
  · rw [V5.SiteMachine.enter_none (show epiExit5 dn = none by simp [epiExit5, hs])]
    change SoftEpi (softState w ent dn cnt) ∧ siteTime (softState w ent d n) ≤
      siteTime (softState w ent dn cnt) ∧
      (_ → siteTime (softState w ent d n) < siteTime (softState w ent dn cnt))
    simp only [siteTime_soft]
    exact ⟨.inl ⟨_, _, _, _, rfl⟩, tn⟩
theorem epi_fwd {w ent d n ev s'}
    (step : (thread Q L g).next (epiState w ent d n) ev = some (some s')) :
    SoftEpi s' ∧ siteTime (Q := Q) (L := L) (g := g) (epiState w ent d n) ≤ siteTime s' ∧
      ((d.site.pc = 2607 ∨ d.site.pc = 2608 ∨ d.site.pc = 2851 ∨
        d.site.pc = 2846 ∨ d.site.pc = 2849 ∨ d.site.pc = 2850) →
        siteTime (Q := Q) (L := L) (g := g) (epiState w ent d n) < siteTime s') := by
  obtain ⟨s1, cnt⟩ := s'
  obtain ⟨p1, m1, rfl⟩ := thread_role_next (thread_counted_next step).1
  change (dataCode5 Q L g w).next (.inr ⟨ent, .inr ⟨(), d⟩⟩) ev = some (some p1) at m1
  obtain ⟨p2, m2, rfl⟩ := T5.branch_inr_some m1
  obtain ⟨dn, m3, rfl⟩ := T5.branch_inr_some m2
  change SoftEpi (epiState w ent dn cnt) ∧ siteTime (epiState w ent d n) ≤
    siteTime (epiState w ent dn cnt) ∧
    (_ → siteTime (epiState w ent d n) < siteTime (epiState w ent dn cnt))
  simp only [siteTime_epi]
  exact ⟨.inr ⟨_, _, _, _, rfl⟩, Epilogue.Export.time_next m3⟩
theorem step_of {X t ev} {s s1 : (thread Q L g).D}
    (get : (X.tr g)[t]? = some ev) (hs : V5.Frame.stateAt (thread Q L) X g t = some (some s))
    (hs1 : V5.Frame.stateAt (thread Q L) X g (t + 1) = some (some s1)) :
    (thread Q L g).next s ev = some (some s1) := by
  have := V5.Frame.stateAt_succ (C := thread Q L) get
  rw [hs, hs1] at this
  exact this.symm
section Env
variable {m : Mem0} {X : Execution} (hp : Pre Q L m)
  (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
include hp hX hf
theorem coll_state {j pc k} (he : X.get (g, j) = some ⟨pc, k⟩) (tc : isTcColl ⟨pc, k⟩ = true) :
    ∃ s : (thread Q L g).D, V5.Frame.stateAt (thread Q L) X g j = some (some s) ∧
      TcInv s ∧ (thread Q L g).inv s ∧ Frame5.NoUbBefore X g j ∧
      ((∃ st n, s = (.inl st, n) ∧ pc = st.site.pc ∧ (pc = 11 ∨ pc = 15)) ∨
       (∃ w ent d n, s = softState w ent d n ∧ pc = d.site.pc ∧ pc ∈ Lib.loopTcPcs) ∨
       (∃ w ent d n, s = epiState w ent d n ∧ pc = d.site.pc ∧
         (pc = 2607 ∨ pc = 2608 ∨ pc = 2851))) := by
  have nu : ∀ f, (⟨pc, k⟩ : Event).kind ≠ .ub f := by
    intro f h
    change k = .ub f at h
    subst h
    simp [isTcColl] at tc
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ f h => nu f (congrArg Event.kind h)) (hf g hg j)
  have nub := Frame5.noUbBefore_of_get hX he
  have hpc : pc = (thread Q L g).pc s :=
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have tbl := reached_table hf hg nub hs
  have pl := state_role s
  rw [← hpc] at pl
  refine ⟨s, hs, tc_inv hp hX hf hg hk hs nub, tbl.1, nub, ?_⟩
  have inv := tbl.1
  have loop (h : pc ∈ Lib.loopTcPcs) : 574 < pc ∧ pc < 2331 := by
    simp only [Lib.loopTcPcs, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  have epi (h : pc = 2607 ∨ pc = 2608 ∨ pc = 2851) : 2565 ≤ pc ∧ pc < 2853 := by omega
  rcases Export.tc_pc_where hp hX hf he tc with h | h | h | h | h | h
  · obtain ⟨st, n, rfl⟩ := pl.startup (by omega)
    exact .inl ⟨st, n, rfl, hpc, .inl h⟩
  · obtain ⟨st, n, rfl⟩ := pl.startup (by omega)
    exact .inl ⟨st, n, rfl, hpc, .inr h⟩
  · obtain ⟨w, ent, d, n, rfl⟩ := pl.softmax (loop h).1 (loop h).2
    exact .inr (.inl ⟨w, ent, d, n, rfl, hpc, h⟩)
  all_goals
    obtain ⟨w, ent, d, n, rfl⟩ := pl.epilogue (epi (by omega)).1 (epi (by omega)).2 inv
    exact .inr (.inr ⟨w, ent, d, n, rfl, hpc, by omega⟩)
theorem next_of {t} (hg : g < L.threads) (hu : NoUbLane X g) {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g t = some (some s)) (hlen : t + 1 < (X.tr g).length) :
    ∃ s1, V5.Frame.stateAt (thread Q L) X g (t + 1) = some (some s1) ∧
      (thread Q L g).next s (X.tr g)[t] = some (some s1) := by
  have get : (X.tr g)[t]? = some (X.tr g)[t] := List.getElem?_eq_getElem (by omega)
  have get' : X.get (g, t + 1) = some (X.tr g)[t + 1] := List.getElem?_eq_getElem hlen
  obtain ⟨s2, hs2, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX get'
    (fun _ f h => hu.kind get' f (congrArg Event.kind h)) (hf g hg (t + 1))
  exact ⟨s2, hs2, step_of get hs hs2⟩
theorem chain {j} (hu : NoUbLane X g) (hg : g < L.threads) {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g j = some (some s)) (se : SoftEpi s) {j' : Nat}
    (hj : j ≤ j') : j' < (X.tr g).length → ∃ s' : (thread Q L g).D,
      V5.Frame.stateAt (thread Q L) X g j' = some (some s') ∧ SoftEpi s' ∧
        siteTime s ≤ siteTime s' := by
  induction j', hj using Nat.le_induction with
  | base => exact fun _ => ⟨s, hs, se, Nat.le_refl _⟩
  | succ t ht ih =>
    intro hlen
    obtain ⟨s1, hs1, se1, le1⟩ := ih (by omega)
    obtain ⟨s2, hs2, step⟩ := next_of hp hX hf hg hu hs1 hlen
    have get : (X.tr g)[t]? = some (X.tr g)[t] := List.getElem?_eq_getElem (by omega)
    have tbl := reached_table hf hg (Frame5.noUbBefore_of_get hX get) hs1
    refine ⟨s2, hs2, ?_⟩
    rcases se1 with ⟨w, ent, d, n, rfl⟩ | ⟨w, ent, d, n, rfl⟩
    · obtain ⟨se2, le2, -⟩ := soft_fwd tbl.1.1 step
      exact ⟨se2, Nat.le_trans le1 le2⟩
    · obtain ⟨se2, le2, -⟩ := epi_fwd step
      exact ⟨se2, Nat.le_trans le1 le2⟩
theorem coll_after {j pc k} (he : X.get (g, j) = some ⟨pc, k⟩) (tc : isTcColl ⟨pc, k⟩ = true)
    {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g j = some (some s)) {s1 : (thread Q L g).D}
    (hs1 : V5.Frame.stateAt (thread Q L) X g (j + 1) = some (some s1)) :
    siteTime s < siteTime s1 ∧ (SoftEpi s → SoftEpi s1) := by
  obtain ⟨s0, hs0, -, -, nub, cls⟩ := coll_state hp hX hf he tc
  rw [hs] at hs0
  cases hs0
  have step := step_of he hs hs1
  rcases cls with ⟨st, n, rfl, hpc, hpc2⟩ | ⟨w, ent, d, n, rfl, hpc, hl⟩ |
      ⟨w, ent, d, n, rfl, hpc, hl⟩
  · rw [next_start] at step
    rcases hsu : Startup.succ L g st ⟨pc, k⟩ with _ | _ | st' <;> rw [hsu] at step <;>
      simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at step
    have hx : Startup.enterOf st' = none := by
      obtain ⟨sit, tm, x, w⟩ := st
      cases sit <;> simp [Startup.Site.pc] at hpc <;> simp [Startup.succ] at hsu <;>
        first | (exfalso; omega) | (subst hsu; first | rfl | (split_ifs <;> rfl))
    rw [enter_inl hx] at step
    subst step
    refine ⟨?_, fun h => ?_⟩
    · exact siteTime_startup_succ _ _ (by omega) hsu
    · rcases h with ⟨w, ent, d, n', h⟩ | ⟨w, ent, d, n', h⟩ <;> cases h
  · obtain ⟨se, lt, hlt⟩ := soft_fwd (reached_table hf (V5.Frame.lt_of_get hX he) nub hs).1.1 step
    exact ⟨hlt (.inl (hpc ▸ hl)), fun _ => se⟩
  · obtain ⟨se, lt, hlt⟩ := epi_fwd step
    exact ⟨hlt (by rcases hl with h | h | h <;> simp [← hpc, h]), fun _ => se⟩
end Env
theorem tracked_ne {X : Execution} (hf : Follow Q L X) (hg : g < L.threads) (k : Nat) :
    V5.Frame.stateAt (thread Q L) X g k ≠ some none := (hf g hg k).1
end PTX.Kernels.InklingRelDecode.Proof.TcState

end
end

/-! ## Common.DataColl -/

section

public section

/-! # The collectives a data lane has made

A lane of the first four warps runs the startup and then the data roles, none of which holds a
warp barrier or a ballot: its warp collectives are its shuffles and its elections. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem tag_ck : kernel.code.zipIdx.all (fun x => !isWarpInstruction x.1.op ||
    decide (2344 < x.2 ∧ x.2 < 2557 ∧ x.2 ≠ 2422) ||
    decide ((V5.Progress.CollShape.tag (pcShape x.2)) ≤ 1)) = true := by
  decide +kernel

/-- **An event of a data lane is a warp collective** exactly when it is a shuffle or an
election. -/
theorem data_event {Q L m X g j ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (lane : g % L.block < 128)
    (get : X.get (g, j) = some ev) (nu : ∀ f, ev.kind ≠ .ub f) :
    V5.Progress.isWarpColl ev = (Execution.isShfl ev || isElectEv ev) := by
  have hg := lt_of_get hX get
  obtain ⟨s, hs, -⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (fun pc f h => nu f (by rw [h])) ⟨control_tracked hp hX g j hg, fun _ _ => trivial⟩
  have pos := event_pcU (fun g hg => thread_sound hp hg) hX get hs nu
  have off : ¬ (2344 < ev.pc ∧ ev.pc < 2557 ∧ ev.pc ≠ 2422) := by
    rintro ⟨a, b, c⟩
    obtain ⟨w, x, r, d, n, rfl⟩ := (pos ▸ state_role s).worker a b c
    have := (worker_warp hp hX (List.getElem?_eq_some_iff.mp get).1.le hs).1
    simp only at this
    omega
  cases hc : V5.Progress.isWarpColl ev
  · obtain ⟨pc, k⟩ := ev
    cases k <;> simp_all [V5.Progress.isWarpColl, Execution.isShfl, isElectEv]
  · have hk := warp_kind hX get hc
    have hw := warp_event hX get nu
    unfold isWarpAt at hw
    rw [hc] at hw
    cases hco : kernel.code[ev.pc]? with
    | none => rw [hco] at hw; simp at hw
    | some ins =>
      rw [hco] at hw
      simp only [Option.any_some] at hw
      have ck := List.all_eq_true.mp tag_ck (ins, ev.pc) (List.mem_zipIdx_iff_getElem?.mpr hco)
      have tag : (V5.Progress.CollShape.tag (pcShape ev.pc)) ≤ 1 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ck
        rcases ck with (h | h) | h
        · exact Bool.noConfusion (hw.trans h)
        · exact absurd h off
        · exact h
      rw [V5.Progress.shfl_tag ev _ hk, V5.Progress.elect_tag ev _ hk]
      generalize V5.Progress.CollShape.tag (pcShape ev.pc) = t at tag
      interval_cases t <;> rfl

private theorem not_both (e : Event) :
    ¬ (Execution.isShfl e = true ∧ isElectEv e = true) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Execution.isShfl, isElectEv]

private theorem count_or (l : List Event)
    (h : ∀ e ∈ l, V5.Progress.isWarpColl e = (Execution.isShfl e || isElectEv e)) :
    l.countP V5.Progress.isWarpColl = l.countP Execution.isShfl + l.countP isElectEv := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    have he := h e (List.mem_cons_self ..)
    have ih := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.countP_cons, ih, he]
    cases hs : Execution.isShfl e <;> cases hl : isElectEv e
    · simp
    · simp; omega
    · simp; omega
    · exact absurd ⟨hs, hl⟩ (not_both e)

/-- **A data lane's collectives** are its shuffles and its elections. -/
theorem data_collCount {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (lane : g % L.block < 128)
    (nu : NoUbBefore X g k) :
    collCount X g k = ((X.tr g).take k).countP Execution.isShfl +
      ((X.tr g).take k).countP isElectEv := by
  refine count_or _ fun e he => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  rw [List.getElem?_take] at hi
  split_ifs at hi with hik
  exact data_event hp hX lane hi (nu i hik e hi)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataScript -/

section

public section

/-! # The collectives of the data warps and their times

A data warp's collectives, in order: the startup's shuffle, the twelve elections of the barrier
initializations, five for each preloaded block (its shuffle and four elections), the Softmax
shuffles (three in round 0, nine in each later round) and the epilogue's shuffle when there are
blocks. `dataCn p lim n` is the pc of the `n`-th, `dataSlot p lim n` its time. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Descent

/-- The times of the sites of the data roles, as functions of the site (those of the roles'
`time`). -/
@[expose] def proClock (s : Prologue.Site) : Nat := Lib.Slots.prologue + Prologue.allSites.idxOf s

@[expose] def softClock (s : Softmax.Site) (i : Nat) : Nat :=
  match s with
  | .setMaxReg => Lib.Slots.enter | .bar0 => Lib.Slots.reuse | .pre j => 293+4*j.val
  | .epilogue => Lib.Slots.finish
  | s => Lib.Slots.softmax i+s.position

@[expose] def epiClock (s : Epilogue.Site) : Nat := Lib.Slots.finish + 4*s.position

/-- The prologue's collective sites of a lane with `p` preloaded blocks. -/
@[expose] def proColl (p : Nat) : List Prologue.Site :=
  (List.finRange 12).map .el ++ ((List.finRange 3).take p).flatMap fun b =>
    [.psh b, .pel b 0, .pel b 1, .pel b 2, .pel b 3]

/-- The Softmax shuffle site of the `m`-th shuffle of the loop. -/
@[expose] def softSite (m : Nat) : Softmax.Site :=
  [.shfl4, .shfl5, .shfl6, .shfl7, .shfl8, .shfl9, .shfl10, .shfl11, .shfl12].getD
    (if m < 3 then m else (m - 3) % 9) .shfl4

/-- The round of the `m`-th shuffle of the loop. -/
@[expose] def softRound (m : Nat) : Nat := if m < 3 then 0 else (m - 3) / 9 + 1

@[expose] def dataCn (p lim n : Nat) : Option Nat :=
  if n = 0 then some 17
  else if n ≤ 12 + 5 * p then ((proColl p)[n - 1]?).map Prologue.Site.pc
  else if n - (13 + 5 * p) < Lib.shflBase lim then some (softSite (n - (13 + 5 * p))).pc
  else if n - (13 + 5 * p) = Lib.shflBase lim ∧ lim ≠ 0 then some 2603 else none

@[expose] def dataSlot (p lim n : Nat) : Nat :=
  if n = 0 then 24
  else if n ≤ 12 + 5 * p then proClock (((proColl p)[n - 1]?).getD .sMax)
  else if n - (13 + 5 * p) < Lib.shflBase lim then
    softClock (softSite (n - (13 + 5 * p))) (softRound (n - (13 + 5 * p)))
  else epiClock .shfl

theorem proColl_length {p} (hp : p ≤ 3) : (proColl p).length = 12 + 5 * p := by
  interval_cases p <;> decide

/-- The collectives a prologue site follows: one for the startup, then the shuffles and
elections before it. -/
@[expose] def proCount (p : Nat) (s : Prologue.Site) : Nat :=
  1 + Prologue.shflPosition p s + Prologue.electPosition p s

private def proOk (p : Nat) : Bool := Prologue.allSites.all fun s =>
  (match s.block with | some b => !decide (b.val < p) | none => false) ||
  ((isWarpAt s.pc == decide (s ∈ proColl p)) &&
    (!decide (s ∈ proColl p) || (proColl p)[proCount p s - 1]? == some s) &&
    (decide (s ∈ proColl p) ||
      if proCount p s ≤ 12 + 5 * p then
        match (proColl p)[proCount p s - 1]? with
        | some t => decide (proClock s < proClock t) && t.pc != s.pc
        | none => false
      else decide (proClock s < 1200)))

private theorem pro_ok : ∀ p < 4, proOk p = true := by decide +kernel

/-! ## The slots rise along the script -/

@[expose] def ds_posOf (r : Nat) : Nat := [65, 68, 69, 72, 73, 74, 75, 79, 80].getD r 0

theorem ds_posOf_lt : ∀ r < 9, ∀ r' < 9, r < r' → ds_posOf r < ds_posOf r' := by decide

theorem ds_posOf_bound : ∀ r < 9, 65 ≤ ds_posOf r ∧ ds_posOf r ≤ 80 := by decide

@[expose] def ds_softIdx (m : Nat) : Nat := if m < 3 then m else (m - 3) % 9

theorem ds_softIdx_lt (m : Nat) : ds_softIdx m < 9 := by unfold ds_softIdx; split_ifs <;> omega

theorem ds_soft_clock (m : Nat) :
    softClock (softSite m) (softRound m) = 1200 + 400 * softRound m + ds_posOf (ds_softIdx m) := by
  have h := ds_softIdx_lt m
  unfold softSite softRound ds_softIdx at *
  generalize (if m < 3 then m else (m - 3) % 9) = r at h ⊢
  interval_cases r <;> simp [softClock, Softmax.Site.position, ds_posOf, Lib.Slots.softmax,
    Lib.Slots.frame, Lib.Slots.stride] <;> omega

theorem ds_soft_mono {m m' : Nat} (h : m < m') :
    softClock (softSite m) (softRound m) < softClock (softSite m') (softRound m') := by
  rw [ds_soft_clock, ds_soft_clock]
  have a := ds_softIdx_lt m
  have b := ds_softIdx_lt m'
  have c := ds_posOf_bound _ a
  have d := ds_posOf_bound _ b
  by_cases hr : softRound m = softRound m'
  · have : ds_softIdx m < ds_softIdx m' := by
      unfold softRound ds_softIdx at *; split_ifs at * <;> omega
    have := ds_posOf_lt _ a _ b this
    omega
  · have : softRound m < softRound m' := by unfold softRound at *; split_ifs at * <;> omega
    omega

theorem ds_pro_clock_lt (s : Prologue.Site) : proClock s < 1200 := by
  have : Prologue.allSites.idxOf s ≤ Prologue.allSites.length := List.idxOf_le_length
  have h : Prologue.allSites.length < 1000 := by decide +kernel
  unfold proClock Lib.Slots.prologue
  omega

theorem ds_pro_clock_ge (s : Prologue.Site) : 100 ≤ proClock s := by
  unfold proClock Lib.Slots.prologue; omega

private def monoOk (p : Nat) : Bool := (List.range 28).all fun a => (List.range 28).all fun b =>
  decide (a < 1 ∨ b ≤ a ∨ 12 + 5 * p < b ∨
    proClock (((proColl p)[a - 1]?).getD .sMax) < proClock (((proColl p)[b - 1]?).getD .sMax))

private theorem mono_ok : ∀ p < 4, monoOk p = true := by decide +kernel

theorem ds_epi_clock : epiClock .shfl = Lib.Slots.finish + 4 := by
  simp [epiClock, Epilogue.Site.position]

theorem ds_finish_big : 1500 + 400 * 2 ^ 32 < Lib.Slots.finish := by
  simp [Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride]

theorem ds_slot_pro {p lim n : Nat} (h1 : 1 ≤ n) (h : n ≤ 12 + 5 * p) :
    dataSlot p lim n = proClock (((proColl p)[n - 1]?).getD .sMax) := by
  have h0 : ¬ n = 0 := by omega
  simp [dataSlot, h0, h]

theorem ds_slot_soft {p lim n : Nat} (h : 12 + 5 * p < n)
    (hs : n - (13 + 5 * p) < Lib.shflBase lim) :
    dataSlot p lim n = 1200 + 400 * softRound (n - (13 + 5 * p)) +
      ds_posOf (ds_softIdx (n - (13 + 5 * p))) := by
  have h0 : ¬ n = 0 := by omega
  have h1 : ¬ n ≤ 12 + 5 * p := by omega
  simp [dataSlot, h0, h1, hs, ds_soft_clock]

theorem ds_slot_epi {p lim n : Nat} (h : 12 + 5 * p < n)
    (hs : ¬ n - (13 + 5 * p) < Lib.shflBase lim) :
    dataSlot p lim n = Lib.Slots.finish + 4 := by
  have h0 : ¬ n = 0 := by omega
  have h1 : ¬ n ≤ 12 + 5 * p := by omega
  simp [dataSlot, h0, h1, hs, ds_epi_clock]

theorem ds_round_lt {m lim : Nat} (hl : lim < 2 ^ 31) (h : m < Lib.shflBase lim) :
    softRound m < 2 ^ 32 := by
  unfold Lib.shflBase at h; unfold softRound; split_ifs at * <;> omega

/-- **The slots of the script rise.** -/
theorem data_slot_mono {p lim a b : Nat} (hp : p ≤ 3) (hl : lim < 2 ^ 31) (hab : a < b)
    (hb : (dataCn p lim b).isSome = true) : dataSlot p lim a < dataSlot p lim b := by
  have hbd : b ≤ 12 + 5 * p ∨ b - (13 + 5 * p) < Lib.shflBase lim ∨
      b - (13 + 5 * p) = Lib.shflBase lim := by
    unfold dataCn at hb
    split_ifs at hb <;> first | omega | simp at hb
  by_cases hb1 : b ≤ 12 + 5 * p
  · have ha1 : a ≤ 12 + 5 * p := by omega
    by_cases ha0 : a = 0
    · subst ha0
      have : dataSlot p lim 0 = 24 := by unfold dataSlot; simp
      rw [this, ds_slot_pro (by omega) hb1]
      have := ds_pro_clock_ge (((proColl p)[b - 1]?).getD .sMax)
      omega
    · rw [ds_slot_pro (by omega) ha1, ds_slot_pro (by omega) hb1]
      have := List.all_eq_true.mp (mono_ok p (by omega)) a (List.mem_range.mpr (by omega))
      have := List.all_eq_true.mp this b (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at this
      omega
  · have bs : 1200 ≤ dataSlot p lim b := by
      by_cases hs : b - (13 + 5 * p) < Lib.shflBase lim
      · rw [ds_slot_soft (by omega) hs]; omega
      · rw [ds_slot_epi (by omega) hs]
        unfold Lib.Slots.finish Lib.Slots.frame Lib.Slots.stride; omega
    by_cases ha1 : a ≤ 12 + 5 * p
    · by_cases ha0 : a = 0
      · subst ha0
        have : dataSlot p lim 0 = 24 := by unfold dataSlot; simp
        omega
      · rw [ds_slot_pro (by omega) ha1]
        have := ds_pro_clock_lt (((proColl p)[a - 1]?).getD .sMax)
        omega
    · have hbs : b - (13 + 5 * p) < Lib.shflBase lim ∨ b - (13 + 5 * p) = Lib.shflBase lim := by
        omega
      by_cases hs : b - (13 + 5 * p) < Lib.shflBase lim
      · have has : a - (13 + 5 * p) < Lib.shflBase lim := by omega
        rw [ds_slot_soft (by omega) has, ds_slot_soft (by omega) hs, ← ds_soft_clock,
          ← ds_soft_clock]
        exact ds_soft_mono (by omega)
      · have has : a - (13 + 5 * p) < Lib.shflBase lim := by omega
        rw [ds_slot_soft (by omega) has, ds_slot_epi (by omega) hs]
        have := ds_round_lt hl has
        have := ds_finish_big
        have := ds_posOf_bound _ (ds_softIdx_lt (a - (13 + 5 * p)))
        omega

theorem ds_mem_all (s : Prologue.Site) : s ∈ Prologue.allSites := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- The pcs of the Softmax shuffles and the epilogue's. -/
@[expose] def shufPcs : List Nat := [1261, 1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255, 2603]

theorem ds_cn_mem {p lim n q : Nat} (h : 12 + 5 * p < n) (hq : dataCn p lim n = some q) :
    q ∈ shufPcs := by
  unfold dataCn at hq
  have h0 : ¬ n = 0 := by omega
  have h1 : ¬ n ≤ 12 + 5 * p := by omega
  simp only [h0, h1, ite_false] at hq
  split_ifs at hq <;> cases hq
  · have : softSite (n - (13 + 5 * p)) =
        [.shfl4, .shfl5, .shfl6, .shfl7, .shfl8, .shfl9, .shfl10, .shfl11, .shfl12].getD
          (ds_softIdx (n - (13 + 5 * p))) .shfl4 := rfl
    rw [this]
    have := ds_softIdx_lt (n - (13 + 5 * p))
    generalize ds_softIdx (n - (13 + 5 * p)) = r at this ⊢
    interval_cases r <;> decide
  · decide

theorem ds_cn_late {p lim n q : Nat} (h : 12 + 5 * p < n) (hq : dataCn p lim n = some q) :
    1261 ≤ q := by
  have := ds_cn_mem h hq
  simp only [shufPcs, List.mem_cons, List.not_mem_nil, or_false] at this
  omega

private theorem pro_facts {p : Nat} (hp : p ≤ 3) {s : Prologue.Site}
    (gate : ∀ b : Fin 3, s.block = some b → b.val < p) :
    (isWarpAt s.pc = decide (s ∈ proColl p)) ∧
    (s ∈ proColl p → (proColl p)[proCount p s - 1]? = some s) ∧
    (s ∉ proColl p → (proCount p s ≤ 12 + 5 * p →
        proClock s < proClock (((proColl p)[proCount p s - 1]?).getD .sMax) ∧
        (((proColl p)[proCount p s - 1]?).map Prologue.Site.pc ≠ some s.pc)) ∧
      (12 + 5 * p < proCount p s → proClock s < 1200)) := by
  have h := List.all_eq_true.mp (pro_ok p (by omega)) s (ds_mem_all s)
  have g : (match s.block with | some b => !decide (b.val < p) | none => false) = false := by
    cases hb : s.block with
    | none => rfl
    | some b => simp [gate b hb]
  rw [g, Bool.false_or] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun hm => ?_, fun hm => ?_⟩
  · rcases h2 with h2 | h2
    · simp [hm] at h2
    · exact h2
  · rcases h3 with h3 | h3
    · exact absurd h3 hm
    · constructor
      · intro hc
        simp only [hc, ite_true] at h3
        cases ht : (proColl p)[proCount p s - 1]? with
        | none => simp [ht] at h3
        | some t =>
          simp only [ht, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h3
          simpa [ht, Ne.symm] using h3
      · intro hc
        have : ¬ proCount p s ≤ 12 + 5 * p := by omega
        simpa [this] using h3

/-- **A prologue site is at a warp collective** exactly when the script has its pc at its count. -/
theorem pro_at_iff {p lim : Nat} (hp : p ≤ 3) {s : Prologue.Site}
    (gate : ∀ b : Fin 3, s.block = some b → b.val < p) :
    isWarpAt s.pc = true ↔ dataCn p lim (proCount p s) = some s.pc := by
  obtain ⟨h1, h2, h3⟩ := pro_facts hp gate
  have len := proColl_length hp
  constructor
  · intro h
    rw [h1] at h
    have hm := of_decide_eq_true h
    have e := h2 hm
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have c0 : 1 ≤ proCount p s := by unfold proCount; omega
    have h0 : ¬ proCount p s = 0 := by omega
    have h1 : proCount p s ≤ 12 + 5 * p := by omega
    simp [dataCn, h0, h1, e]
  · intro h
    by_contra hn
    have hm : s ∉ proColl p := fun hm => hn (by rw [h1]; exact decide_eq_true hm)
    obtain ⟨a, -⟩ := h3 hm
    by_cases hc : proCount p s ≤ 12 + 5 * p
    · have c0 : 1 ≤ proCount p s := by unfold proCount; omega
      have h0 : ¬ proCount p s = 0 := by omega
      simp only [dataCn, h0, hc, ite_false, ite_true] at h
      exact (a hc).2 h
    · have := ds_cn_late (by omega) h
      have := s.pc_range
      omega

/-- The time of a prologue collective is its script slot. -/
theorem pro_slot_at {p lim : Nat} (hp : p ≤ 3) {s : Prologue.Site}
    (gate : ∀ b : Fin 3, s.block = some b → b.val < p) (h : isWarpAt s.pc = true) :
    dataSlot p lim (proCount p s) = proClock s := by
  obtain ⟨h1, h2, -⟩ := pro_facts hp gate
  rw [h1] at h
  have e := h2 (of_decide_eq_true h)
  have lt := (List.getElem?_eq_some_iff.mp e).1
  have len := proColl_length hp
  have c0 : 1 ≤ proCount p s := by unfold proCount; omega
  rw [ds_slot_pro c0 (by omega), e]
  rfl

/-- A prologue site that is no collective is earlier than every later slot. -/
theorem pro_slot_lt {p lim n : Nat} (hp : p ≤ 3) (hl : lim < 2 ^ 31) {s : Prologue.Site}
    (gate : ∀ b : Fin 3, s.block = some b → b.val < p) (h : isWarpAt s.pc = false)
    (hn : (dataCn p lim n).isSome = true) (hle : proCount p s ≤ n) :
    proClock s < dataSlot p lim n := by
  obtain ⟨h1, -, h3⟩ := pro_facts hp gate
  have hm : s ∉ proColl p := by
    intro hm; rw [h] at h1; simp [hm] at h1
  obtain ⟨a, b⟩ := h3 hm
  have len := proColl_length hp
  have c0 : 1 ≤ proCount p s := by unfold proCount; omega
  by_cases hc : proCount p s ≤ 12 + 5 * p
  · obtain ⟨hlt, -⟩ := a hc
    cases e : (proColl p)[proCount p s - 1]? with
    | none => have := List.getElem?_eq_none_iff.mp e; omega
    | some t =>
      simp only [e, Option.getD_some] at hlt
      have : dataSlot p lim (proCount p s) = proClock t := by rw [ds_slot_pro c0 hc, e]; rfl
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt2
      · rw [this]; exact hlt
      · have := data_slot_mono hp hl hlt2 hn
        omega
  · have bound := b (by omega)
    have : 1200 ≤ dataSlot p lim n := by
      have hbd : n - (13 + 5 * p) < Lib.shflBase lim ∨ ¬ n - (13 + 5 * p) < Lib.shflBase lim := by
        omega
      rcases hbd with hs | hs
      · rw [ds_slot_soft (by omega) hs]; omega
      · rw [ds_slot_epi (by omega) hs]
        unfold Lib.Slots.finish Lib.Slots.frame Lib.Slots.stride; omega
    omega

/-! ## The startup states -/

/-- The collectives a startup site follows: the shuffle is made when the lane enters its role. -/
@[expose] def startCount : Startup.Site → Nat
  | .enter _ => 1
  | _ => 0

/-- The clock of a startup site. -/
@[expose] def startClock : Startup.Site → Nat
  | .alloc => 2 | .allocWr => 4 | .bar0 => 10 | .ld0 => 12 | .bar1 => 20
  | .relinq => 22 | .shfl => 24 | .enter _ => 26

private theorem cn_zero (p lim : Nat) : dataCn p lim 0 = some 17 := by simp [dataCn]

private theorem cn_one (p lim : Nat) : dataCn p lim 1 = some 130 := by
  have : ¬ (1 : Nat) = 0 := by omega
  simp [dataCn, this, proColl, Prologue.Site.pc, Prologue.elPc]

theorem ds_slot_ge_100 {p lim n : Nat} (h1 : 1 ≤ n) :
    100 ≤ dataSlot p lim n := by
  by_cases h : n ≤ 12 + 5 * p
  · rw [ds_slot_pro h1 h]; exact ds_pro_clock_ge _
  · have : 1200 ≤ dataSlot p lim n := by
      by_cases hs : n - (13 + 5 * p) < Lib.shflBase lim
      · rw [ds_slot_soft (by omega) hs]; omega
      · rw [ds_slot_epi (by omega) hs]
        unfold Lib.Slots.finish Lib.Slots.frame Lib.Slots.stride; omega
    omega

/-- A startup site is at a warp collective exactly when the script has its pc at its count. -/
theorem start_at_iff (p lim : Nat) (s : Startup.Site) :
    isWarpAt s.pc = true ↔ dataCn p lim (startCount s) = some s.pc := by
  cases s <;> simp only [startCount, cn_zero, cn_one, Startup.Site.pc] <;> first
    | decide +kernel
    | (rename_i r; cases r <;> simp [Startup.Entry.pc] <;> decide +kernel)

theorem start_slot_at (p lim : Nat) (s : Startup.Site) (h : isWarpAt s.pc = true) :
    dataSlot p lim (startCount s) = startClock s := by
  cases s with
  | shfl => simp [startCount, dataSlot, startClock]
  | enter r =>
    cases r <;> exact absurd h (by simp only [Startup.Site.pc, Startup.Entry.pc]; decide +kernel)
  | _ => exact absurd h (by simp only [Startup.Site.pc]; decide +kernel)

/-- A startup site that is no collective is earlier than every later slot. -/
theorem start_slot_lt {p lim n : Nat} (s : Startup.Site)
    (h : isWarpAt s.pc = false) (hle : startCount s ≤ n) :
    startClock s < dataSlot p lim n := by
  by_cases e : ∃ r, s = .enter r
  · obtain ⟨r, rfl⟩ := e
    have := ds_slot_ge_100 (p := p) (lim := lim) (show 1 ≤ n from hle)
    simp only [startClock]; omega
  · by_cases sh : s = .shfl
    · subst sh
      have : isWarpAt Startup.Site.shfl.pc = true := by simp only [Startup.Site.pc]; decide +kernel
      rw [this] at h; cases h
    · have c0 : startCount s = 0 := by cases s <;> simp_all [startCount]
      have clk : startClock s < 24 := by cases s <;> simp_all [startClock]
      by_cases n0 : n = 0
      · subst n0; simp [dataSlot]; omega
      · have := ds_slot_ge_100 (p := p) (lim := lim) (show 1 ≤ n by omega)
        omega

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BarAfter -/

section

public section

/-! # The clock rises after a barrier-0 event

At a half-CTA or full rendezvous of barrier 0 the state's clock is below its successor's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.TcState
open PTX PTX.Proof PTX.V5.Progress
variable {Q : Params} {L : Launch} {g : Nat}

theorem start_after {st n ev s1} (step : (thread Q L g).next (.inl st, n) ev = some (some s1))
    (hpc : st.site.pc = 12 ∨ st.site.pc = 14) :
    siteTime (Q := Q) (L := L) (g := g) (.inl st, n) < siteTime s1 := by
  obtain ⟨s1, cnt⟩ := s1
  rw [next_start] at step
  rcases hsu : Startup.succ L g st ev with _ | _ | st' <;> rw [hsu] at step <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at step
  have hx : Startup.enterOf st' = none := by
    obtain ⟨sit, tm, x, w⟩ := st
    cases sit <;> simp [Startup.Site.pc] at hpc <;> simp [Startup.succ] at hsu <;>
      (subst hsu; first | rfl | (split_ifs <;> rfl))
  rw [enter_inl hx] at step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj step
  exact siteTime_startup_succ _ _ (.inr (.inr hpc)) hsu

private theorem enter_time {w : Value} (d : Prologue.Control.D) (n : Cls → Nat) :
    Prologue.time d ≤ siteTime (Q := Q) (L := L) (g := g)
      (.inr ⟨.inl (.prologue w), (Ref.Prologue.machine Q L g w).enter
        (fun e => softCode5 e L g) (dataExit5 Q L g w) d⟩, n) := by
  by_cases hx : d.site = .exit
  · rw [V5.SiteMachine.enter_some (show dataExit5 Q L g w d = some (dataEntry5 Q L g w d) by
      simp [dataExit5, hx])]
    have : siteTime (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.prologue w),
        .inr ⟨dataEntry5 Q L g w d, (softCode5 (dataEntry5 Q L g w d) L g).init⟩⟩, n) = 285 := rfl
    rw [this]
    have := (Prologue.Export.regBand d).1
    omega
  · rw [V5.SiteMachine.enter_none (show dataExit5 Q L g w d = none by simp [dataExit5, hx])]
    exact Nat.le_refl _

theorem pro_after {w d n ev s1}
    (step : (thread Q L g).next (proState w d n) ev = some (some s1)) :
    siteTime (Q := Q) (L := L) (g := g) (proState w d n) < siteTime s1 := by
  obtain ⟨s1, cnt⟩ := s1
  obtain ⟨p1, m1, rfl⟩ := thread_role_next (thread_counted_next step).1
  obtain ⟨dn, m2, rfl⟩ := T5.branch_inl_some m1
  have lt := Prologue.Export.time_next (Q := Q) (L := L) (g := g) m2
  exact lt.trans_le (enter_time dn cnt)

theorem exit_after {w x d n ev s1} (h : d.site = .exitSync)
    (step : (thread Q L g).next (.inr ⟨.inl (.dispatch w x), .inl d⟩, n) ev = some (some s1)) :
    siteTime (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x), .inl d⟩, n) <
      siteTime s1 := by
  obtain ⟨s1, cnt⟩ := s1
  obtain ⟨p1, m1, rfl⟩ := thread_role_next (thread_counted_next step).1
  change (Dispatch.next L g d ev).map _ = _ at m1
  obtain ⟨site, round⟩ := d
  simp only at h
  subst h
  simp only [Dispatch.next, Option.map_some] at m1
  split_ifs at m1 <;> simp only [Option.some.injEq] at m1 <;> subst m1 <;>
    rw [V5.SiteMachine.enter_none (by rfl)] <;>
    simp [siteTime, siteClock, workerClock, dispatchClock]

private theorem start_ne (s : Startup.Site) : s.pc ≠ 2853 := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem loader_ne (s : Loader.Site) : s.pc ≠ 2853 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_ne (s : Mma.Site) : s.pc ≠ 2853 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem epi_ne (s : Epilogue.Site) : s.pc ≠ 2853 := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

private theorem exit_site (s : Dispatch.Site) (h : s.pc = 2853) : s = .exitSync := by
  cases s <;> first | rfl | (exfalso; revert h; decide)

/-- **The clock rises after a rendezvous of barrier 0.** -/
theorem zero_after {s s1 : (thread Q L g).D} {ev} (tab : tableInv Q L g s)
    (step : (thread Q L g).next s ev = some (some s1))
    (site : (thread Q L g).pc s ∈ BarRow.fullZeroSites ++ BarRow.halfZeroSites) :
    siteTime s < siteTime s1 := by
  have pl := state_role s
  generalize e : (thread Q L g).pc s = P at pl site
  simp only [BarRow.fullZeroSites, BarRow.halfZeroSites, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at site
  have hr : P < 27 ∨ (27 < P ∧ P < 574) ∨ (574 < P ∧ P < 2331) ∨ P = 2850 ∨ P = 2853 := by
    omega
  rcases hr with h | h | h | h | h
  · obtain ⟨st, n, rfl⟩ := pl.startup h
    exact start_after step (by change st.site.pc = P at e; omega)
  · obtain ⟨w, d, n, rfl⟩ := pl.prologue h.1 h.2
    exact pro_after step
  · obtain ⟨w, ent, d, n, rfl⟩ := pl.softmax h.1 h.2
    refine (soft_fwd tab.1.1 step).2.2 (.inr ?_)
    change d.site.pc = P at e
    simp only [Lib.loopBarPcs, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · obtain ⟨w, ent, d, n, rfl⟩ := pl.epilogue (by omega) (by omega) tab.1
    refine (epi_fwd step).2.2 ?_
    change d.site.pc = P at e
    omega
  · obtain ⟨s0, n⟩ := s
    rcases s0 with st | ⟨r, d⟩
    · exact absurd (e.trans h) (start_ne st.site)
    rcases r with r | r
    swap
    · have e' : (thread Q L g).pc (Sum.inr ⟨Sum.inr r, d⟩, n) = Startup.Entry.pc r := rfl
      rw [e'] at e
      subst h
      exfalso
      revert e
      cases r <;> decide
    cases r with
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · have := Prologue.Site.pc_range d.site
        change d.site.pc = P at e
        omega
      · change d.site.pc = P at e
        rcases Softmax.Site.pc_range d.site with r | r
        · omega
        · rw [r] at e
          subst h
          exact absurd e (by decide)
      · exact absurd (e.trans h) (epi_ne d.site)
    | dispatch w x =>
      rcases d with d | ⟨i, d⟩
      · exact exit_after (exit_site _ (e.trans h)) step
      · cases i with
        | loader r0 => exact absurd (e.trans h) (loader_ne d.site)
        | mma r0 => exact absurd (e.trans h) (mma_ne d.site)

end PTX.Kernels.InklingRelDecode.Proof.TcState

end
end

/-! ## Common.WarpStep -/

section

public section

/-! # A released lane at a warp collective steps

From the facts of the pairs of lanes of each warp (`WarpPair`), over the native thread
machine: the `n`-th collective of a warp has one position and static part (`collAt`), so no
lane is ahead of a lane at a collective (`V5.Progress.no_ahead`; the code has no mode vote); when
every lane of the warp is at the collective, the warp performs it (`V5.Progress.coll_batch`), and
otherwise a lane not at it is earlier. Every lane of a warp is launched, none is canceled, and the
extensions append events that read no memory. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Descent

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem no_voteMode :
    kernel.code.all (fun ins => !V5.Progress.voteModeOp ins.op) = true := by
  decide +kernel

/-- **A released pending lane at a warp collective steps.** -/
theorem warp_steps (hp : Pre Q L m) (hc : ReleasedEvents.Env L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hpairs : ∀ {g h : Nat}, SameWarp L g h →
      WarpPair m (scheduleV Q L) X (CollAt Q L) (collS Q L) g h)
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    {d : (thread Q L g).D}
    (hσ : V5.Frame.stateAt (thread Q L) X g (X.tr g).length = some (some d))
    (hat : CollAt Q L g d) : V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hc.max.1
  have hg := hpd.1
  have hub := hc.noUb
  have hC : ∀ g < L.threads, (thread Q L g).Sound := fun _ hg => thread_sound hp hg
  have ht : V5.Frame.Tracked (thread Q L) X := fun h k hh => (hf h hh k).1
  have hlaunch : ∀ h, Step.Launched L X h := fun _ ⟨_, _, _, ⟨_, hi⟩⟩ => (Lib.no_clc hX hi).elim
  have hcl : ∀ h, ¬ ClcCanceled L X h := by
    rintro h ⟨-, r, hr⟩
    obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
    exact Lib.no_clc hX hi
  have happ : ∀ (ds : List Nat) (ev : Nat → Event), (∀ x, (ev x).kind.readsMem = false) →
      ∀ a ∈ Assumptions.all, a.wf L m (X.appendLanes ds ev) := fun ds ev h a ha =>
    Lib.assumptions_step _ _ hX le_appendLanes (Execution.notifiedInOrder_of_eq rfl)
      (noNewRead_appendLanes h) a ha
  have hubx : ∀ {h : Nat} {t t1 : TState} {f : Fault}, h < L.threads → Step.Released L X h →
      Run kernel Assumptions.all L h {} (X.tr h) (some t) → TauTo L h t t1 →
      out kernel Assumptions.all L h t1 = .ev (.ub f) →
      ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧ X.size L < Y.size L :=
    fun hh hrl hrun hl hout => Step.plain_counted_extension hX hh (.inr (hlaunch _)) hrl hrun hl
      (o := none) ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (hc.snoc_wf rfl)
  have hkey : ∀ {g h : Nat}, g < L.threads → h < L.threads → warpKey L g = warpKey L h →
      SameWarp L g h := fun hg hh hk => ⟨⟨hg, hh, congrArg Prod.fst hk⟩, congrArg Prod.snd hk⟩
  -- a state at a collective is at a warp instruction
  have hAt : ∀ {h k : Nat} {d : (thread Q L h).D},
      CollPos (scheduleV Q L) X (CollAt Q L) h k d → CollAt Q L h d := by
    intro h k d hpos
    rcases hpos.2 with ⟨e, he, hc⟩ | ⟨-, hat⟩
    · have hu : ∀ f, e.kind ≠ .ub f := fun f hf => by
        obtain ⟨pc, kd⟩ := e
        simp only at hf
        subst hf
        simp [V5.Progress.isWarpColl] at hc
      obtain ⟨t, ins, o, -, -, hins, hf⟩ :=
        Frame5.fired_siteU (C := thread Q L) hC hX he hpos.1 hu
      exact ⟨ins, hins, coll_warp_op hf hc⟩
    · exact hat
  -- the common position and static part of a warp's collective
  have hF : ∀ {h k : Nat} {d : (thread Q L h).D}, h < L.threads →
      CollPos (scheduleV Q L) X (CollAt Q L) h k d →
      collAt (scheduleV Q L) X (warpKey L) (CollAt Q L) (collS Q L) (warpKey L h)
        (((X.tr h).take k).countP V5.Progress.isWarpColl) =
        (((scheduleV Q L).code h).pc d, collS Q L h d) := by
    intro h k d hh hd
    have hex : ∃ g' k', ∃ d' : ((scheduleV Q L).code g').D, g' < L.threads ∧
        warpKey L g' = warpKey L h ∧ CollPos (scheduleV Q L) X (CollAt Q L) g' k' d' ∧
        ((X.tr g').take k').countP V5.Progress.isWarpColl =
          ((X.tr h).take k).countP V5.Progress.isWarpColl := ⟨h, k, d, hh, rfl, hd, rfl⟩
    unfold collAt
    simp only [hex, dite_true]
    obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec hex).choose_spec
    obtain ⟨e1, e2⟩ := (hpairs (hkey h1 hh h2)).pc h3 hd h4
    simp only [e1, e2]
  have hfull : ∀ c n,
      (collAt (scheduleV Q L) X (warpKey L) (CollAt Q L) (collS Q L) c n).2.Full := by
    intro c n
    unfold collAt
    split
    · rename_i h
      obtain ⟨-, -, h3, -⟩ := Classical.choose_spec (Classical.choose_spec h).choose_spec
      exact (collS_shape (hAt h3)).1
    · trivial
  have hwrec : V5.Progress.WarpRec (thread Q L) X (warpKey L) := by
    refine ⟨fun c n =>
      (collAt (scheduleV Q L) X (warpKey L) (CollAt Q L) (collS Q L) c n).2, hfull, ?_⟩
    intro h k e d hh hσh he hc
    have hpos : CollPos (scheduleV Q L) X (CollAt Q L) h k d :=
      ⟨hσh, .inl ⟨e, he, hc⟩⟩
    dsimp only
    rw [hF hh hpos]
    have hu : ∀ f, e.kind ≠ .ub f := fun f hf => by
      obtain ⟨pc, kd⟩ := e
      simp only at hf
      subst hf
      simp [V5.Progress.isWarpColl] at hc
    obtain ⟨t, ins, o, -, -, hins, hfi⟩ := Frame5.fired_siteU (C := thread Q L) hC hX he hσh hu
    obtain ⟨s, hs, hk⟩ := fires_shape hfi hc
    rcases ((collS_shape (hAt hpos)).2 t ins hins).2 with ⟨f, h'⟩ | h'
    · rw [h'] at hs
      cases hs
    · rw [hk, ← hs, h']
  obtain ⟨tg, hrg⟩ := V5.Frame.run_some hX hub hpd
  have hle : ∀ h, SameWarp L g h →
      (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl := by
    intro h hsw
    refine Nat.le_of_not_lt fun hlt => V5.Progress.no_ahead no_voteMode
      (fun hsw => warpKey_eq hsw) hX hC ht hub hwrec hg hsw hrg ?_
    exact hlt
  have hσF := hσ
  -- a lane of the warp with no more collectives has not exited
  have hnoExit : ∀ h, SameWarp L g h →
      (X.tr h).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl →
      V5.Frame.Pending L X h := by
    intro h hsw hle'
    refine ⟨hsw.1.2.1, hcl h, fun pc hl => ?_⟩
    have hex := V5.Progress.exit_get hl
    obtain ⟨dx, hdx⟩ := V5.Frame.state_of_noUb hC hX ht hub hex
    have h1 := (hpairs hsw).exit hσF hat hdx hex
    have h3 : ((X.tr h).take ((X.tr h).length - 1)).countP V5.Progress.isWarpColl ≤
        (X.tr h).countP V5.Progress.isWarpColl := (List.take_sublist _ _).countP_le
    omega
  by_cases hall : ∀ h, SameWarp L g h →
      (X.tr h).countP V5.Progress.isWarpColl = (X.tr g).countP V5.Progress.isWarpColl ∧
      ∃ dh, V5.Frame.stateAt (thread Q L) X h (X.tr h).length = some (some dh) ∧ CollAt Q L h dh
  · -- every lane at the collective
    by_cases hext : ∃ Y, Consistent L kernel Assumptions.all m Y ∧ X.le Y ∧ X.size L < Y.size L
    · exact .inl hext
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      exact ((hpairs hsw).released hσF hat hσh hkh hn hrel).resolve_right hext
    obtain ⟨⟨pc0, s0⟩, hP⟩ : ∃ P, collAt (scheduleV Q L) X (warpKey L) (CollAt Q L)
        (collS Q L) (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl) = P := ⟨_, rfl⟩
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 mt, Run kernel Assumptions.all L h {} (X.tr h)
        (some t) ∧ TauTo L h t t1 ∧ out kernel Assumptions.all L h t1 = .ev mt ∧
        ((∃ f, mt = .ub f) ∨ (t1.pc = pc0 ∧ V5.Progress.tmplShape mt = some s0)) := by
      intro h hsw
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub (hnoExit h hsw (hle h hsw))
      rcases V5.Frame.end_at_or_dead hC hh hr hσh with
        ⟨t1, ins, hτ, hat', -, hins, hout⟩ | ⟨u, f, hτ, ho⟩
      case inr => exact ⟨t, u, _, hr, hτ, ho, .inl ⟨f, rfl⟩⟩
      have hpos : CollPos (scheduleV Q L) X (CollAt Q L) h (X.tr h).length dh :=
        ⟨hσh, .inr ⟨rfl, hkh⟩⟩
      have e := hF hh hpos
      rw [List.take_length, hn, ← warpKey_eq hsw, hP] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine ⟨t, t1, _, hr, hτ, hout, ?_⟩
      rcases ((collS_shape hkh).2 t1 ins hins).2 with h' | h'
      · exact .inl h'
      · exact .inr ⟨((thread Q L h).atD_pc hat').trans e1.symm,
          h'.trans (congrArg some e2.symm)⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run kernel Assumptions.all L h {} (X.tr h)
        (some t) ∧ TauTo L h t t1 ∧ out kernel Assumptions.all L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (hubx hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      have hs0 : s0.Full := by
        have := hfull (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
        rw [hP] at this
        exact this
      refine .inl (V5.Progress.coll_batch hX (by rw [hp.block]) hg (pc := pc0) (s := s0)
        hs0 (fun h hsw => ?_) (fun h _ => .inr (hlaunch h)) happ hrels)
      obtain ⟨t, t1, mt, hr, hτ, hout, hm⟩ := hfire h hsw
      rcases hm with ⟨f, rfl⟩ | ⟨hpc, hsh⟩
      · exact (hubl h hsw t t1 f hr hτ hout).elim
      · exact ⟨t, t1, mt, hr, hτ, hout, hpc, hsh⟩
  · -- a lane not at the collective is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hph := hnoExit h hsw (hle h hsw)
    by_cases hnone : V5.Frame.stateAt (thread Q L) X h (X.tr h).length = none
    · obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub hph
      obtain ⟨t1, f, hτ, hout⟩ := V5.Frame.end_dead hC hph.1 hr hnone
      exact .inl (hubx hph.1 ((hpairs ⟨⟨hph.1, hph.1, rfl⟩, rfl⟩).dead hph hnone)
        hr hτ hout)
    have hlag := (hpairs hsw).lag hσF hat (hle h hsw)
      (fun ⟨hn, dh, hσh, hkh⟩ => hnot hn dh hσh hkh)
      (fun e => hnone e)
    have htime : V5.Progress.threadTime (scheduleV Q L) X h <
        V5.Progress.threadTime (scheduleV Q L) X g := by
      have := V5.Progress.threadTime_of (M := scheduleV Q L) (g := g) hσF
      omega
    refine .inr ⟨X, .thread h, hc.max, hph, ?_⟩
    rw [V5.Progress.rank_released hrel]
    exact V5.Progress.rank_lt_of_time_lt htime

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataScriptSoft -/

section

public section

/-! # The Softmax and epilogue arms of a data warp's script -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Descent

/-- The collectives a Softmax site of round `i` follows. -/
@[expose] def softCount (p i : Nat) (s : Softmax.Site) : Nat :=
  13 + 5 * p + Lib.shflBase i + Softmax.shflInRound s i

theorem soft_off (s : Softmax.Site) (h : s.isShuffle = false) : s.pc ∉ shufPcs := by
  cases s <;> first
    | (simp [Softmax.Site.isShuffle] at h; done)
    | (rename_i j; revert j; decide +kernel)
    | decide +kernel

theorem soft_warp_iff (s : Softmax.Site) : isWarpAt s.pc = s.isShuffle := by
  cases s <;> first
    | (rename_i j; revert j; decide +kernel)
    | decide +kernel

theorem soft_idx_in {i r : Nat} (h : (0 < i ∧ r < 9) ∨ (i = 0 ∧ r < 3)) :
    softRound (Lib.shflBase i + r) = i ∧ ds_softIdx (Lib.shflBase i + r) = r := by
  unfold Lib.shflBase softRound ds_softIdx; split_ifs <;> omega

theorem soft_idx_next {i r : Nat} (h : (0 < i ∧ r = 9) ∨ (i = 0 ∧ r = 3)) :
    softRound (Lib.shflBase i + r) = i + 1 ∧ ds_softIdx (Lib.shflBase i + r) = 0 := by
  unfold Lib.shflBase softRound ds_softIdx; split_ifs <;> omega

theorem cn_soft {p lim i r : Nat} (hm : Lib.shflBase i + r < Lib.shflBase lim) :
    dataCn p lim (13 + 5 * p + Lib.shflBase i + r) =
      some (softSite (Lib.shflBase i + r)).pc := by
  have e : 13 + 5 * p + Lib.shflBase i + r - (13 + 5 * p) = Lib.shflBase i + r := by omega
  have h1 : ¬ 13 + 5 * p + Lib.shflBase i + r ≤ 12 + 5 * p := by omega
  simp [dataCn, h1, e, hm]

/-- A Softmax shuffle site is the script's shuffle at its count. -/
theorem soft_site_eq {i : Nat} (s : Softmax.Site) (sh : s.isShuffle = true)
    (h : (s = .shfl4 ∨ s = .shfl5 ∨ s = .shfl6) ∨ 0 < i) :
    softSite (Lib.shflBase i + Softmax.shflInRound s i) = s ∧
      softRound (Lib.shflBase i + Softmax.shflInRound s i) = i := by
  have key : ∀ r, ((0 < i ∧ r < 9) ∨ (i = 0 ∧ r < 3)) →
      softSite (Lib.shflBase i + r) = [.shfl4, .shfl5, .shfl6, .shfl7, .shfl8, .shfl9, .shfl10,
        .shfl11, .shfl12].getD r .shfl4 := fun r hr => by
    have := (soft_idx_in hr).2
    change [Softmax.Site.shfl4, .shfl5, .shfl6, .shfl7, .shfl8, .shfl9, .shfl10, .shfl11,
      .shfl12].getD (ds_softIdx _) .shfl4 = _
    rw [this]
  by_cases hi : i = 0
  · subst hi
    rcases h with h | h
    · rcases h with rfl | rfl | rfl <;>
        exact ⟨by rw [key _ (Or.inr ⟨rfl, by decide⟩)]; rfl,
          (soft_idx_in (Or.inr ⟨rfl, by decide⟩)).1⟩
    · omega
  · have hi' : 0 < i := by omega
    cases s <;> simp only [Softmax.Site.isShuffle, Bool.false_eq_true] at sh <;>
      exact ⟨by rw [key _ (Or.inl ⟨hi', by simp [Softmax.shflInRound]⟩)]; rfl,
        (soft_idx_in (Or.inl ⟨hi', by simp [Softmax.shflInRound]⟩)).1⟩

private theorem shuf_info (s : Softmax.Site) (i : Nat) (sh : s.isShuffle = true)
    (prev : Softmax.needsPrevious s = true → 0 < i) :
    ((s = .shfl4 ∨ s = .shfl5 ∨ s = .shfl6) ∨ 0 < i) ∧ Softmax.shflInRound s i < 9 ∧
      (i = 0 → Softmax.shflInRound s i < 3) := by
  cases s <;> simp_all [Softmax.Site.isShuffle, Softmax.needsPrevious, Softmax.shflInRound] <;>
    omega

private theorem round_room {i lim r : Nat} (hi : i < lim) (hr : r < 9) (h0 : i = 0 → r < 3) :
    Lib.shflBase i + r < Lib.shflBase lim := by
  have : Lib.shflBase (i + 1) ≤ Lib.shflBase lim := by
    rcases Nat.lt_or_ge (i + 1) lim with h | h
    · exact Nat.le_of_lt (Lib.shflBase_lt h)
    · have : i + 1 = lim := by omega
      rw [this]
  unfold Lib.shflBase at *
  split_ifs at * <;> omega

/-- **A Softmax site is at a warp collective** exactly when the script has its pc at its
count. -/
theorem soft_at_iff {p lim i : Nat} (s : Softmax.Site) (hv : s.isShuffle = true → i < lim)
    (prev : Softmax.needsPrevious s = true → 0 < i) :
    isWarpAt s.pc = true ↔ dataCn p lim (softCount p i s) = some s.pc := by
  by_cases sh : s.isShuffle = true
  · have w : isWarpAt s.pc = true := by rw [soft_warp_iff]; exact sh
    refine ⟨fun _ => ?_, fun _ => w⟩
    obtain ⟨hi, r9, r3⟩ := shuf_info s i sh prev
    obtain ⟨e1, -⟩ := soft_site_eq s sh hi
    have := cn_soft (p := p) (lim := lim) (i := i) (round_room (hv sh) r9 r3)
    unfold softCount
    rw [this, e1]
  · have off : s.isShuffle = false := by simpa using sh
    have w : isWarpAt s.pc = false := by rw [soft_warp_iff]; exact off
    rw [w]
    constructor
    · intro h; cases h
    · intro h
      exact absurd (ds_cn_mem (by unfold softCount; omega) h) (soft_off s off)

theorem soft_slot_at {p lim i : Nat} (s : Softmax.Site) (hv : i < lim)
    (prev : Softmax.needsPrevious s = true → 0 < i) (h : isWarpAt s.pc = true) :
    dataSlot p lim (softCount p i s) = softClock s i := by
  have sh : s.isShuffle = true := by rw [← soft_warp_iff]; exact h
  obtain ⟨hi, r9, r3⟩ := shuf_info s i sh prev
  obtain ⟨e1, e2⟩ := soft_site_eq s sh hi
  have hm := round_room hv r9 r3
  have e : softCount p i s - (13 + 5 * p) = Lib.shflBase i + Softmax.shflInRound s i := by
    unfold softCount; omega
  have hs := ds_soft_clock (Lib.shflBase i + Softmax.shflInRound s i)
  rw [e1, e2] at hs
  rw [hs]
  have big : 12 + 5 * p < softCount p i s := by unfold softCount; omega
  rw [ds_slot_soft big (by rw [e]; exact hm), e, e2]

private theorem early_clock (s : Softmax.Site) (i : Nat)
    (h : s = .setMaxReg ∨ s = .bar0 ∨ (∃ j, s = .pre j)) : softClock s i < 1200 := by
  rcases h with rfl | rfl | ⟨j, rfl⟩ <;> simp [softClock, Lib.Slots.enter, Lib.Slots.reuse]
  omega

private theorem loop_clock (s : Softmax.Site) (i : Nat) (h1 : s ≠ .setMaxReg) (h2 : s ≠ .bar0)
    (h3 : ∀ j, s ≠ .pre j) (h4 : s ≠ .epilogue) :
    softClock s i = 1200 + 400 * i + s.position := by
  cases s <;> simp_all [softClock, Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride] <;>
    omega

private theorem loop_pos (s : Softmax.Site) (i : Nat) (h1 : s ≠ .setMaxReg) (h2 : s ≠ .bar0)
    (h3 : ∀ j, s ≠ .pre j) (h4 : s ≠ .epilogue) (hs : s.isShuffle = false)
    (h : (0 < i ∧ Softmax.shflInRound s i < 9) ∨ (i = 0 ∧ Softmax.shflInRound s i < 3)) :
    s.position < ds_posOf (Softmax.shflInRound s i) := by
  by_cases i0 : i = 0 <;> cases s <;>
    simp_all [Softmax.shflInRound, Softmax.Site.position, ds_posOf, Softmax.Site.isShuffle] <;>
    omega

theorem cn_some_of_le {p lim m n : Nat} (hm : 13 + 5 * p ≤ m) (hle : m ≤ n)
    (hn : (dataCn p lim n).isSome = true) : (dataCn p lim m).isSome = true := by
  unfold dataCn at hn ⊢
  have h0 : ¬ m = 0 := by omega
  have h1 : ¬ m ≤ 12 + 5 * p := by omega
  have h2 : ¬ n = 0 := by omega
  have h3 : ¬ n ≤ 12 + 5 * p := by omega
  simp only [h0, h1, h2, h3, ite_false] at hn ⊢
  split_ifs at hn ⊢ <;> first | rfl | omega

private theorem r_cases (s : Softmax.Site) (i : Nat)
    (pv : Softmax.needsPrevious s = true → 0 < i) :
    (0 < i ∧ Softmax.shflInRound s i < 9) ∨ (i = 0 ∧ Softmax.shflInRound s i < 3) ∨
    (0 < i ∧ Softmax.shflInRound s i = 9) ∨ (i = 0 ∧ Softmax.shflInRound s i = 3) := by
  by_cases i0 : i = 0
  · subst i0; cases s <;> simp_all [Softmax.shflInRound, Softmax.needsPrevious]
  · have : 0 < i := by omega
    cases s <;> simp [Softmax.shflInRound, i0, this]

private theorem not_early (s : Softmax.Site) : (s = .setMaxReg ∨ s = .bar0 ∨ (∃ j, s = .pre j)) ∨
    (s ≠ .setMaxReg ∧ s ≠ .bar0 ∧ (∀ j, s ≠ .pre j)) := by
  by_cases h : s = .setMaxReg ∨ s = .bar0 ∨ (∃ j, s = .pre j)
  · exact .inl h
  · right
    refine ⟨fun e => h (.inl e), fun e => h (.inr (.inl e)), fun j e => h (.inr (.inr ⟨j, e⟩))⟩

private theorem soft_here {p lim i : Nat} (hl : lim < 2 ^ 31) (s : Softmax.Site)
    (hv : (s ≠ .epilogue ∧ i < lim) ∨ (s = .epilogue ∧ i = lim)) (hs : s.isShuffle = false)
    (pv : Softmax.needsPrevious s = true → 0 < i)
    (hn : (dataCn p lim (softCount p i s)).isSome = true) :
    softClock s i < dataSlot p lim (softCount p i s) := by
  have big : 12 + 5 * p < softCount p i s := by unfold softCount; omega
  have e : softCount p i s - (13 + 5 * p) = Lib.shflBase i + Softmax.shflInRound s i := by
    unfold softCount; omega
  have fin := ds_finish_big
  have disj : Lib.shflBase i + Softmax.shflInRound s i < Lib.shflBase lim ∨
      (Lib.shflBase i + Softmax.shflInRound s i = Lib.shflBase lim ∧ lim ≠ 0) := by
    unfold dataCn at hn
    have h0 : ¬ softCount p i s = 0 := by omega
    have h1 : ¬ softCount p i s ≤ 12 + 5 * p := by omega
    simp only [h0, h1, ite_false, e] at hn
    split_ifs at hn with a b
    · exact .inl a
    · exact .inr b
    · simp at hn
  by_cases hepi : s = .epilogue
  · subst hepi
    have hi : i = lim := by rcases hv with ⟨h, -⟩ | ⟨-, h⟩ <;> [exact absurd rfl h; exact h]
    subst hi
    have r0 : Softmax.shflInRound .epilogue i = 0 := rfl
    have nA : ¬ softCount p i .epilogue - (13 + 5 * p) < Lib.shflBase i := by
      rw [e, r0]; omega
    rw [ds_slot_epi big nA]
    simp [softClock]
  · have hi : i < lim := by rcases hv with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact h; exact absurd h hepi]
    have i31 : i < 2 ^ 31 := by omega
    rcases not_early s with early | ⟨h1, h2, h3⟩
    · have c := early_clock s i early
      have : 1200 ≤ dataSlot p lim (softCount p i s) := by
        by_cases hA : softCount p i s - (13 + 5 * p) < Lib.shflBase lim
        · rw [ds_slot_soft big hA]; omega
        · rw [ds_slot_epi big hA]
          unfold Lib.Slots.finish Lib.Slots.frame Lib.Slots.stride; omega
      omega
    · have c := loop_clock s i h1 h2 h3 hepi
      have pb : s.position ≤ 90 := Softmax.position_bound s
      by_cases hA : softCount p i s - (13 + 5 * p) < Lib.shflBase lim
      · rw [ds_slot_soft big hA, e]
        have hb := ds_posOf_bound _ (ds_softIdx_lt (Lib.shflBase i + Softmax.shflInRound s i))
        rcases r_cases s i pv with h | h | h | h
        · obtain ⟨a, b⟩ := soft_idx_in (Or.inl ⟨h.1, h.2⟩)
          have := loop_pos s i h1 h2 h3 hepi hs (Or.inl h)
          rw [a, b]; omega
        · obtain ⟨a, b⟩ := soft_idx_in (Or.inr h)
          have := loop_pos s i h1 h2 h3 hepi hs (Or.inr h)
          rw [a, b]; omega
        · obtain ⟨a, b⟩ := soft_idx_next (Or.inl h)
          rw [a, b]; simp [ds_posOf]; omega
        · obtain ⟨a, b⟩ := soft_idx_next (Or.inr h)
          rw [a, b]; simp [ds_posOf]; omega
      · rw [ds_slot_epi big hA]
        omega

/-- A Softmax site that is no collective is earlier than every later slot. -/
theorem soft_slot_lt {p lim i n : Nat} (hp : p ≤ 3) (hl : lim < 2 ^ 31) (s : Softmax.Site)
    (hv : (s ≠ .epilogue ∧ i < lim) ∨ (s = .epilogue ∧ i = lim)) (hs : s.isShuffle = false)
    (pv : Softmax.needsPrevious s = true → 0 < i)
    (hn : (dataCn p lim n).isSome = true) (hle : softCount p i s ≤ n) :
    softClock s i < dataSlot p lim n := by
  have hc := cn_some_of_le (p := p) (lim := lim) (by unfold softCount; omega) hle hn
  have := soft_here hl s hv hs pv hc
  rcases Nat.eq_or_lt_of_le hle with rfl | h
  · exact this
  · have := data_slot_mono hp hl h hn
    omega

/-! ## The epilogue states -/

/-- The collectives before the epilogue's shuffle. -/
@[expose] def epiBase (p lim : Nat) : Nat := 13 + 5 * p + Lib.shflBase lim

theorem epi_warp_iff (s : Epilogue.Site) : isWarpAt s.pc = decide (s = .shfl) := by
  cases s <;> first
    | (rename_i j; revert j; decide +kernel)
    | decide +kernel

theorem epi_off (s : Epilogue.Site) (h : s ≠ .shfl) : s.pc ∉ shufPcs := by
  cases s <;> first
    | exact absurd rfl h
    | (rename_i j; revert j; decide +kernel)
    | decide +kernel

theorem cn_epi {p lim : Nat} (h : lim ≠ 0) : dataCn p lim (epiBase p lim) = some 2603 := by
  have h1 : ¬ epiBase p lim ≤ 12 + 5 * p := by unfold epiBase; omega
  have h0 : ¬ epiBase p lim = 0 := by unfold epiBase; omega
  have e : epiBase p lim - (13 + 5 * p) = Lib.shflBase lim := by unfold epiBase; omega
  simp [dataCn, h0, h1, e, h]

theorem slot_epi_at {p lim : Nat} :
    dataSlot p lim (epiBase p lim) = Lib.Slots.finish + 4 := by
  have big : 12 + 5 * p < epiBase p lim := by unfold epiBase; omega
  have e : epiBase p lim - (13 + 5 * p) = Lib.shflBase lim := by unfold epiBase; omega
  exact ds_slot_epi big (by rw [e]; omega)

/-- **An epilogue site is at a warp collective** exactly when the script has its pc at its
count. -/
theorem epi_at_iff {p lim count : Nat} (s : Epilogue.Site) (hc : epiBase p lim ≤ count)
    (hs : s = .shfl → count = epiBase p lim ∧ lim ≠ 0) :
    isWarpAt s.pc = true ↔ dataCn p lim count = some s.pc := by
  rw [epi_warp_iff]
  by_cases sh : s = .shfl
  · subst sh
    obtain ⟨rfl, h⟩ := hs rfl
    simp [cn_epi h, Epilogue.Site.pc]
  · simp only [sh, decide_false, Bool.false_eq_true, false_iff]
    intro h
    exact epi_off s sh (ds_cn_mem (by unfold epiBase at hc; omega) h)

/-- The time of the epilogue's shuffle is its script slot. -/
theorem epi_slot_at {p lim : Nat} : dataSlot p lim (epiBase p lim) = epiClock .shfl := by
  rw [slot_epi_at, ds_epi_clock]

/-- An epilogue site that is no collective is earlier than the later slots. -/
theorem epi_slot_lt {p lim count n : Nat} (s : Epilogue.Site) (hc : epiBase p lim ≤ count)
    (hsh : s ≠ .shfl)
    (past : s ≠ .wait → lim ≠ 0 → epiBase p lim + 1 ≤ count)
    (hn : (dataCn p lim n).isSome = true) (hle : count ≤ n) :
    epiClock s < dataSlot p lim n := by
  have hn' : lim ≠ 0 ∧ n = epiBase p lim := by
    unfold dataCn at hn
    have h0 : ¬ n = 0 := by unfold epiBase at hc; omega
    have h1 : ¬ n ≤ 12 + 5 * p := by unfold epiBase at hc; omega
    simp only [h0, h1, ite_false] at hn
    split_ifs at hn with a b
    · unfold epiBase at hc; omega
    · unfold epiBase; omega
    · simp at hn
  obtain ⟨hl0, rfl⟩ := hn'
  have hw : s = .wait := by
    by_contra hw
    have := past hw hl0
    omega
  subst hw
  rw [slot_epi_at]
  simp [epiClock, Epilogue.Site.position]

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataState -/

section

public section

/-! # The states of a data warp against its script

`DataCnt p lim σ c`: the number `c` of collectives a data lane has made at the state `σ`, as far as
the state fixes it (exactly for the startup, the prologue and the Softmax, from below for the
epilogue). `data_state` then gives the three facts of the classification: a state is at a
collective exactly when the script has its pc at `c`, its time is the slot of `c`, and a state at no
collective is earlier than every later slot. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {Q : Params} {L : Launch} {g : Nat}

/-- What a state says about the collectives its lane has made (`p` preloaded blocks, `lim`
loop rounds). -/
@[expose] def DataCnt (p lim : Nat) : (thread Q L g).D → Nat → Prop
  | (.inl s, _), c => c = startCount s.site
  | (.inr ⟨.inl (.prologue _), .inl d⟩, _), c =>
    c = proCount p d.site ∧ ∀ b : Fin 3, d.site.block = some b → b.val < p
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inl d⟩⟩, _), c =>
    c = softCount p d.i d.site ∧ d.site ≠ .epilogue ∧
      (d.site.isShuffle = true → d.i < lim) ∧ (d.i < lim ∨ lim = 0) ∧
      (Softmax.needsPrevious d.site = true → 0 < d.i)
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inr ⟨_, e⟩⟩⟩, _), c =>
    epiBase p lim ≤ c ∧ (e.site = .shfl → c = epiBase p lim ∧ lim ≠ 0) ∧
      (e.site ≠ .wait → e.site ≠ .shfl → lim ≠ 0 → epiBase p lim + 1 ≤ c)
  | _, _ => False

/-- The clock of a data lane's state: the time table's, by role. -/
@[expose] def stateClock : (thread Q L g).D → Nat
  | (.inl s, _) => startClock s.site
  | (.inr ⟨.inl (.prologue _), .inl d⟩, _) => proClock d.site
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inl d⟩⟩, _) => softClock d.site d.i
  | (.inr ⟨.inl (.prologue _), .inr ⟨_, .inr ⟨_, e⟩⟩⟩, _) => epiClock e.site
  | _ => 0

/-- With no loop rounds the script ends before the Softmax. -/
private theorem cn_none_zero {p n : Nat} (h : 13 + 5 * p ≤ n) : dataCn p 0 n = none := by
  have h0 : ¬ n = 0 := by omega
  have h1 : ¬ n ≤ 12 + 5 * p := by omega
  have e : Lib.shflBase 0 = 0 := by simp [Lib.shflBase]
  simp [dataCn, h0, h1, e]

/-- The three facts of a state with pc `pc` and clock `clk` at script position `c`. -/
@[expose] def DataFacts (p lim c pc clk : Nat) : Prop :=
  (isWarpAt pc = true ↔ dataCn p lim c = some pc) ∧
  (isWarpAt pc = true → clk = dataSlot p lim c) ∧
  (isWarpAt pc = false → ∀ n, (dataCn p lim n).isSome = true → c ≤ n → clk < dataSlot p lim n)

/-- **The three facts of a data state** at a script position. -/
theorem data_state {p lim : Nat} (hp : p ≤ 3) (hl : lim < 2 ^ 31) {σ : (thread Q L g).D} {c : Nat}
    (h : DataCnt p lim σ c) : DataFacts p lim c ((thread Q L g).pc σ) (stateClock σ) := by
  obtain ⟨s, n⟩ := σ
  rcases s with st | ⟨r, d⟩
  · change c = startCount st.site at h
    subst h
    change DataFacts p lim _ st.site.pc (startClock st.site)
    exact ⟨start_at_iff p lim st.site, fun w => (start_slot_at p lim _ w).symm,
      fun w m _ le => start_slot_lt (p := p) (lim := lim) st.site w le⟩
  rcases r with r | r
  · cases r with
    | dispatch => exact h.elim
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · obtain ⟨rfl, gate⟩ := h
        change DataFacts p lim _ d.site.pc (proClock d.site)
        exact ⟨pro_at_iff hp gate, fun w => (pro_slot_at hp gate w).symm, fun w m hn le =>
          pro_slot_lt hp hl gate w hn le⟩
      · obtain ⟨rfl, noE, sh, early, pv⟩ := h
        change DataFacts p lim _ d.site.pc (softClock d.site d.i)
        refine ⟨soft_at_iff d.site sh pv, fun w => ?_, fun w m hn le => ?_⟩
        · have w' : d.site.isShuffle = true := by rwa [← soft_warp_iff]
          exact (soft_slot_at (p := p) (lim := lim) d.site (sh w') pv w).symm
        · rcases early with lt | rfl
          · exact soft_slot_lt (p := p) (lim := lim) hp hl d.site (.inl ⟨noE, lt⟩)
              (by rwa [← soft_warp_iff]) pv hn le
          · exfalso
            have := cn_none_zero (p := p) (n := m) (by unfold softCount at le; omega)
            rw [this] at hn
            cases hn
      · obtain ⟨hc, hs, past⟩ := h
        change DataFacts p lim _ d.site.pc (epiClock d.site)
        refine ⟨epi_at_iff d.site hc hs, fun w => ?_, fun w m hn le => ?_⟩
        · have sh : d.site = .shfl := by
            have := epi_warp_iff d.site
            rw [w] at this
            exact of_decide_eq_true this.symm
          obtain ⟨rfl, -⟩ := hs sh
          rw [epi_slot_at (p := p) (lim := lim), sh]
        · have sh : d.site ≠ .shfl := fun e => by
            have := epi_warp_iff d.site
            rw [w] at this
            simp [e] at this
          exact epi_slot_lt d.site hc sh (fun a b => past a sh b) hn le
  · exact h.elim

private theorem cn_le {p lim n : Nat} (h : (dataCn p lim n).isSome = true) :
    n < epiBase p lim ∨ (lim ≠ 0 ∧ n = epiBase p lim) := by
  have e : epiBase p lim = 13 + 5 * p + Lib.shflBase lim := rfl
  unfold dataCn at h
  split_ifs at h with a b c d
  · omega
  · omega
  · omega
  · omega
  · simp at h

/-- **A state at the exit** has made more collectives than the script has. -/
theorem data_exit {p lim : Nat} {σ : (thread Q L g).D} {c : Nat} (h : DataCnt p lim σ c)
    (hpc : (thread Q L g).pc σ = 2855) :
    ∀ n, (dataCn p lim n).isSome = true → n < c := by
  intro n hn
  obtain ⟨s, k⟩ := σ
  rcases s with st | ⟨r, d⟩
  · change st.site.pc = 2855 at hpc
    exfalso
    revert hpc
    cases st.site <;> first | decide | (rename_i r; cases r <;> decide)
  rcases r with r | r
  · cases r with
    | dispatch => exact h.elim
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · have := d.site.pc_range
        change d.site.pc = 2855 at hpc
        omega
      · change d.site.pc = 2855 at hpc
        rcases d.site.pc_range with a | a
        · omega
        · exfalso
          obtain ⟨-, noE, -⟩ := h
          exact noE a
      · obtain ⟨hc, hs, past⟩ := h
        change d.site.pc = 2855 at hpc
        have nw : d.site ≠ .wait := fun e => by rw [e] at hpc; exact absurd hpc (by decide)
        have ns : d.site ≠ .shfl := fun e => by rw [e] at hpc; exact absurd hpc (by decide)
        rcases cn_le hn with a | ⟨nz, rfl⟩
        · omega
        · have := past nw ns nz
          omega
  · exact h.elim

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.DataCls -/

section

public section

/-! # The collectives a data lane has made, against its script

`data_cnt`: at every state a data lane reaches, the number of warp collectives it has made is what
`DataCnt` says of its state, from the ordinals of its shuffles and elections. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

private theorem pro_block_pc (s : Prologue.Site) (b : Fin 3) (h : s.block = some b) :
    41 < s.pc := by
  have ck : Prologue.allSites.all (fun s => s.block.isNone || decide (41 < s.pc)) = true := by
    decide +kernel
  have := List.all_eq_true.mp ck s (ds_mem_all s)
  simp only [h, Option.isNone_some, Bool.false_or, decide_eq_true_eq] at this
  exact this

private theorem shuf_loop (s : Softmax.Site) (h : s.isShuffle = true) :
    s ≠ .setMaxReg ∧ s ≠ .bar0 ∧ (∀ j, s ≠ .pre j) ∧ s ≠ .epilogue := by
  cases s <;> simp_all [Softmax.Site.isShuffle]

/-- A prologue site of a block is one of the preloaded blocks. -/
private theorem gate_of {w d n} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d n))) (nu : NoUbBefore X g
        k) :
    ∀ b : Fin 3, d.site.block = some b → b.val < Iface.preloadCount Q L (g / L.block) := by
  intro b hb
  have hist := (data_reference hp hX hk hs (prefix_ub_zero hs nu)).1
  have c41 := pro_block_pc _ b hb
  have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
    (hist.known.last (by omega)) (hist.known.seq (by omega))
  have := hist.block b hb
  have := b.isLt
  omega

private theorem data_n {σ : (thread Q L g).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (lane : g % L.block < 128)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (nu : NoUbBefore X g k) :
    collCount X g k = σ.2 .shfl + σ.2 .elect := by
  rw [data_collCount hp hX lane nu, fcount hs, fcount hs]
  rfl

/-- **A data lane's state** says how many collectives the lane has made. -/
theorem data_cnt {σ : (thread Q L g).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (lane : g % L.block < 128) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (nu : NoUbBefore X g k) :
    DataCnt (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) σ
      (collCount X g k) := by
  rw [data_n hp hX lane hs nu]
  obtain ⟨s, n⟩ := σ
  rcases s with st | ⟨r, d⟩
  · have a := shfl_startup_exact hp hX hk hs nu
    have b := elect_startup hp hX hk hs nu
    change n .shfl + n .elect = startCount st.site
    rw [a, b]
    cases st.site <;> rfl
  rcases r with r | r
  · cases r with
    | dispatch w x => exact absurd (worker_warp hp hX hk hs).1 (by omega)
    | prologue w =>
      rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
      · have a := shfl_prologue hp hX hk hs nu
        have b := elect_prologue hp hX hk hs nu
        refine ⟨?_, gate_of hp hX hg hk hs nu⟩
        show n .shfl + n .elect = proCount _ d.site
        unfold proCount
        omega
      · have a := shfl_ordinal hp hX hk hs nu
        have b := elect_late hp hX hk hs nu
        have tbl := reached_table hf hg nu hs
        have inv : Softmax.Control.Inv ent (g % L.block) d := tbl.1.1
        have lim := reached_limit hp hX hg hk hs
        have pv := shfl_previous hp hX hk hs nu
        have noEpi : d.site ≠ .epilogue := fun e => by have := tbl.1.2; simp [epiExit5, e] at this
        have early : d.i < ent.limit ∨ ent.limit = 0 := by
          by_cases e0 : d.i = 0
          · by_cases l0 : ent.limit = 0
            · exact .inr l0
            · exact .inl (by omega)
          · exact .inl (inv.loop noEpi (fun e => e0 (inv.init (.inl e)))
              (fun e => e0 (inv.init (.inr e))) fun j e => e0 (inv.pre j e).1)
        refine ⟨?_, noEpi, fun sh => ?_, ?_, pv⟩
        · show n .shfl + n .elect = softCount _ d.i d.site
          unfold softCount
          rw [a, b]
          simp only [Softmax.shflCount]
          omega
        · obtain ⟨h1, h2, h3, h4⟩ := shuf_loop _ sh
          rw [← lim]
          exact inv.loop h4 h1 h2 h3
        · rw [← lim]
          exact early
      · have a1 := shfl_epilogue hp hX hk hs nu
        have a2 := (shfl_epi hp hX hk hs nu).1
        have a3 := (shfl_epi hp hX hk hs nu).2.2
        have b := elect_epi hp hX hk hs nu
        have lim := reached_both hp hX hg hk hs
        have live := (tc_inv hp hX hf hg hk hs nu).2
        have sk : (epiEntry ent (g % L.block)).skip = decide (ent.limit = 0) := lim.1.2
        refine ⟨?_, fun sh => ?_, fun nw nh nz => ?_⟩
        · show _ ≤ n .shfl + n .elect
          unfold epiBase
          rw [← lim.1.1]
          omega
        · have lv : (epiEntry ent (g % L.block)).skip = false := live (.inl sh)
          rw [sk] at lv
          have nz : ent.limit ≠ 0 := by simpa using lv
          refine ⟨?_, by rw [← lim.1.1]; exact nz⟩
          show n .shfl + n .elect = epiBase _ _
          unfold epiBase
          rw [← lim.1.1]
          have := a2 (.inr sh)
          omega
        · have past : Epilogue.pastShfl d.site = true := by
            cases h : d.site <;> simp_all [Epilogue.pastShfl]
          have lv : (epiEntry ent (g % L.block)).skip = false := by
            rw [sk]; simpa using fun h => nz (by rw [← lim.1.1]; exact h)
          have := a3 past lv
          show epiBase _ _ + 1 ≤ n .shfl + n .elect
          unfold epiBase
          rw [← lim.1.1]
          omega
  · exact no_stub hp hX hk hs

end PTX.Kernels.InklingRelDecode.Proof

end
end

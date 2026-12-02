-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Progress.Blocked
public import Lemmas.V5.Progress.Bar
public import Lemmas.Hw.Step.WarpLanes
import Mathlib.Tactic.IntervalCases
import Lemmas.V5.Progress.Warp
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Epilogue.Sites
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Mma.Machine
public import Kernels.InklingRelDecode.Proof.Prologue.Export.RegBand
public import Kernels.InklingRelDecode.Proof.Prologue.Sites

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

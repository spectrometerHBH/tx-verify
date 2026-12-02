-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Lemmas.Hw.Step.CtaBarNamed
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Progress.Blocked
import Kernels.InklingRelDecode.Proof.Prologue.Export.RegBand
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
import Kernels.InklingRelDecode.Proof.Startup.Export.AllocSteps
import Lemmas.V5.Core.Exec
public import Lemmas.V5.Progress.BarPhased
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Common.BiasEntry
import Kernels.InklingRelDecode.Proof.Common.Export.EpiSupport
import Kernels.InklingRelDecode.Proof.Common.Export.RegLedger
public import Kernels.InklingRelDecode.Proof.Common.FinalBarrier
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.SoftFixed
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Common.Staged.FinalPrefix
public import Kernels.InklingRelDecode.Proof.Common.TcState
public import Kernels.InklingRelDecode.Proof.Common.Time
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
import Kernels.InklingRelDecode.Proof.Softmax.BarrierCap

/-! ## Common.BarState -/

section

public section

/-! # The clock of every state against the generations of barrier 1

At a state of any role of the thread reached with no earlier undefined behaviour, the clock is at
most the clock of the generation numbered by the barrier-1 count (`publication`), strictly
unless the state stands at a rendezvous of the barrier, where it is exactly at it. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem start_clear (s : Startup.Site) : s.pc ∉ Lib.barOneSites := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem start_cap (st : Startup.D) (n : Cls → Nat) :
    Lib.BarCapAt (siteTime (Q := Q) (L := L) (g := g) (.inl st, n)) st.site.pc 0 := by
  unfold Lib.BarCapAt
  have t := (siteTime_startup (Q := Q) (L := L) (g := g) st n).1
  have c0 : Lib.barCap 0 = 281 := by simp [Lib.barCap, Lib.Slots.publish]
  rw [c0]
  exact ⟨fun e => absurd e (start_clear st.site), fun _ =>
    ⟨by omega, fun e => absurd e (start_clear st.site), fun _ => by omega⟩⟩

private theorem dispatch_cap (d : Dispatch.D) (al : Dispatch.Allowed d) (n : Cls → Nat) (w x) :
    Lib.BarCapAt (siteTime (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x), .inl d⟩, n))
      d.site.pc (Dispatch.publicationPhase d) := by
  unfold Lib.BarCapAt
  obtain ⟨st, r⟩ := d
  rcases al with ⟨hr, hm⟩ | ⟨hr, hm⟩ <;> simp only at hr <;> subst hr <;>
    simp [Dispatch.round0, Dispatch.round1] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [siteTime, siteClock, workerClock, dispatchClock, Dispatch.publicationPhase,
      Dispatch.publicationOffset, Lib.barCap, Lib.Slots.publish, Lib.Slots.reuse,
      Lib.Slots.enter, Lib.Slots.finish, Dispatch.Site.pc, Lib.barOneSites]
  all_goals omega

theorem bar_cap_state {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (nub : NoUbBefore X g k) :
    Lib.BarCapAt (siteTime s) ((thread Q L g).pc s) (publication s) := by
  have tbl := reached_table hf hg nub hs
  obtain ⟨rd, rl, rm⟩ := worker_rounds hp hX words hk hs nub
  obtain ⟨s, n⟩ := s
  rcases s with st | ⟨r, d⟩
  · exact start_cap st n
  rcases r with r | r
  swap
  · have c0 : Lib.barCap 0 = 281 := by simp [Lib.barCap, Lib.Slots.publish]
    have : ∀ e : Startup.Entry, Startup.Entry.pc e ∉ Lib.barOneSites := by
      intro e; cases e <;> decide
    unfold Lib.BarCapAt
    simp only [publication, c0]
    exact ⟨fun h => absurd h (this r), fun _ => ⟨by simp [siteTime, siteClock],
      fun h => absurd h (this r), fun _ => by simp [siteTime, siteClock]⟩⟩
  cases r with
  | dispatch w x =>
    rcases d with d | ⟨i, d⟩
    · exact dispatch_cap d (rd w x d n rfl) n w x
    · cases i with
      | loader r0 =>
        obtain rfl := rl w x r0 d n rfl
        have := Loader.Export.bar_cap d
        simpa [publication, workerPublication, siteTime, siteClock, workerClock] using this
      | mma r0 =>
        obtain rfl := rm w x r0 d n rfl
        have := Mma.Export.bar_cap (show Mma.Inv d from tbl.1.1)
        simpa [publication, workerPublication, siteTime, siteClock, workerClock] using this
  | prologue w =>
    rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
    · exact Prologue.Export.bar_cap d
    · exact Softmax.Export.bar_cap tbl.1.1
    · exact Epilogue.Export.bar_cap d

private theorem dispatch_low (d : Dispatch.D) (al : Dispatch.Allowed d) (n : Cls → Nat) (w x) :
    Lib.BarLow (siteTime (Q := Q) (L := L) (g := g) (.inr ⟨.inl (.dispatch w x), .inl d⟩, n))
      (Dispatch.publicationPhase d) := by
  unfold Lib.BarLow
  obtain ⟨st, r⟩ := d
  rcases al with ⟨hr, hm⟩ | ⟨hr, hm⟩ <;> simp only at hr <;> subst hr <;>
    simp [Dispatch.round0, Dispatch.round1] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [siteTime, siteClock, workerClock, dispatchClock, Dispatch.publicationPhase,
      Dispatch.publicationOffset, Lib.barCap, Lib.Slots.publish, Lib.Slots.reuse,
      Lib.Slots.enter, Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride]

/-- **A state's clock is later than the generation of barrier 1 it has passed.** -/
theorem bar_low_state {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) (nub : NoUbBefore X g k) :
    Lib.BarLow (siteTime s) (publication s) := by
  obtain ⟨rd, rl, rm⟩ := worker_rounds hp hX words hk hs nub
  obtain ⟨s, n⟩ := s
  rcases s with st | ⟨r, d⟩
  · exact fun h => absurd h (by simp [publication])
  rcases r with r | r
  swap
  · exact fun h => absurd h (by simp [publication])
  cases r with
  | dispatch w x =>
    rcases d with d | ⟨i, d⟩
    · exact dispatch_low d (rd w x d n rfl) n w x
    · cases i with
      | loader r0 =>
        obtain rfl := rl w x r0 d n rfl
        have := Loader.Export.bar_low d
        simpa [publication, workerPublication, siteTime, siteClock, workerClock] using this
      | mma r0 =>
        obtain rfl := rm w x r0 d n rfl
        have := Mma.Export.bar_low d
        simpa [publication, workerPublication, siteTime, siteClock, workerClock] using this
  | prologue w =>
    rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
    · exact Prologue.Export.bar_low d
    · exact Softmax.Export.bar_low d
    · exact Epilogue.Export.bar_low d

private theorem pc_2855 (s : Startup.Site) : s.pc ≠ 2855 := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem loader_2855 (s : Loader.Site) : s.pc ≠ 2855 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_2855 (s : Mma.Site) : s.pc ≠ 2855 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A state at the exit has seen all four generations of barrier 1.** -/
theorem bar_exit_phase {k s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (nub : NoUbBefore X g k) (h : (thread Q L g).pc s = 2855) : 4 ≤ publication s := by
  obtain ⟨rd, rl, rm⟩ := worker_rounds hp hX words hk hs nub
  obtain ⟨s, n⟩ := s
  rcases s with st | ⟨r, d⟩
  · exact absurd h (pc_2855 st.site)
  rcases r with r | r
  swap
  · change Startup.Entry.pc r = 2855 at h
    exact absurd h (by cases r <;> decide)
  cases r with
  | dispatch w x =>
    rcases d with d | ⟨i, d⟩
    · have al := rd w x d n rfl
      obtain ⟨st, r⟩ := d
      rcases al with ⟨hr, hm⟩ | ⟨hr, hm⟩ <;> simp only at hr <;> subst hr <;>
        simp [Dispatch.round0, Dispatch.round1] at hm <;>
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [publication, workerPublication, Dispatch.publicationPhase,
          Dispatch.publicationOffset, Dispatch.Site.pc]
    · cases i with
      | loader r0 => exact absurd h (loader_2855 d.site)
      | mma r0 => exact absurd h (mma_2855 d.site)
  | prologue w =>
    rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
    · have := Prologue.Site.pc_range d.site
      change d.site.pc = 2855 at h
      omega
    · change d.site.pc = 2855 at h
      rcases Softmax.Site.pc_range d.site with r | e
      · omega
      · rw [e] at h
        exact absurd h (by decide)
    · change d.site.pc = 2855 at h
      have : d.site = .exit := by
        generalize d.site = t at h
        cases t <;> first | rfl | (exfalso; revert h; decide) |
          (rename_i j; exfalso; revert h; revert j; decide +kernel)
      simp [publication, dataPublication, softPublication, this, Epilogue.publicationPhase]

end

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.RegState -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- The states of the startup and of the data partition. -/
@[expose] def DataState {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.dispatch _ _),_⟩,_) => False
  | _ => True

/-- The states of the startup and of a worker. -/
@[expose] def WorkerState {Q L g} : (thread Q L g).D → Prop
  | (.inr ⟨.inl (.prologue _),_⟩,_) => False
  | _ => True

@[expose] def workClock (r : Nat) : Nat :=
  [30, 285, Lib.Slots.finish + 280, Lib.Slots.finish + 284].getD r 0

theorem wc0 : workClock 0 = 30 := rfl
theorem wc1 : workClock 1 = 285 := rfl
theorem wc2 : workClock 2 = Lib.Slots.finish + 280 := rfl
theorem wc3 : workClock 3 = Lib.Slots.finish + 284 := rfl

theorem startup_site_pc (s : Startup.Site) (h : ∀ r, s ≠ .enter r) :
    s.pc ∉ Lib.requestPcs := by
  cases s <;> first | decide | exact absurd rfl (h _)

theorem startup_pc {Q L g} (st : Startup.D) (n : Cls → Nat)
    (tab : tableInv Q L g (.inl st, n)) : st.site.pc ∉ Lib.requestPcs := by
  have none := T5.gatedExit_none.mp tab.1.2
  apply startup_site_pc
  intro r hr
  simp [Startup.enterOf, hr] at none

theorem pro_not_exit {Q L g w} {d : Prologue.Control.D}
    (tab : tableInv Q L g (.inr ⟨.inl (.prologue w), .inl d⟩, n)) : d.site ≠ .exit := by
  intro e
  have h := tab.1.2
  simp [dataExit5, e] at h

theorem pro_hit (s : Prologue.Site) : s.pc ∈ Lib.requestPcs ↔ s = .sMax ∨ s = .exit := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem soft_hit (s : Softmax.Site) : s.pc ∈ Lib.requestPcs ↔ s = .setMaxReg := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

theorem epi_hit (s : Epilogue.Site) : s.pc ∈ Lib.requestPcs ↔ s = .setMax := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

theorem loader_phase (d : Loader.D) :
    1 ≤ Loader.requestPhase d.site ∧ Loader.requestPhase d.site ≤ 3 := by
  unfold Loader.requestPhase; split <;> omega

theorem mma_phase (d : Mma.D) :
    1 ≤ Mma.requestPhase d.site ∧ Mma.requestPhase d.site ≤ 3 := by
  unfold Mma.requestPhase; split <;> omega

theorem worker_pick {t p : Nat}
    (b1 : p = 1 → t = 285) (b2 : p = 2 → 285 < t ∧ t ≤ Lib.Slots.finish + 280)
    (b3 : p = 3 → t = Lib.Slots.finish + 284) (h : 1 ≤ p) (h3 : p ≤ 3) :
    t ≤ workClock p ∧ workClock (p - 1) < t := by
  have big : 285 < Lib.Slots.finish := by decide +kernel
  obtain rfl | rfl | rfl : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  · have := b1 rfl
    rw [Nat.sub_self, wc1, wc0]
    omega
  · obtain ⟨l, u⟩ := b2 rfl
    rw [wc2, show 2 - 1 = 1 from rfl, wc1]
    exact ⟨u, l⟩
  · have := b3 rfl
    rw [wc3, show 3 - 1 = 2 from rfl, wc2]
    generalize Lib.Slots.finish = F at *
    omega

theorem worker_eq {t p : Nat} (h3 : p ≤ 3) (h : 1 ≤ p)
    (e : t = [0, 285, Lib.Slots.finish + 280, Lib.Slots.finish + 284].getD p 0) :
    t = workClock p := by
  obtain rfl | rfl | rfl : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  all_goals exact e
variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

theorem live_state (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (nu : Frame5.NoUbBefore X g k) {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) :
    tableInv Q L g s ∧ requestClean s ∧
      ((X.tr g).take k).countP SetMaxNReg.isRequest = requests s := by
  obtain ⟨count, ok⟩ := request_prefix hp hX words hk nu hs
  exact ⟨reached_table hf hg nu hs, ok, count⟩

theorem lane_state (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hk : k ≤ (X.tr g).length) {s : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s)) :
    (g % L.block < 128 → DataState s) ∧ (128 ≤ g % L.block → WorkerState s) := by
  obtain ⟨s0, n⟩ := s
  rcases s0 with st | ⟨r, d⟩
  · exact ⟨fun _ => trivial, fun _ => trivial⟩
  rcases r with r | r
  · cases r with
    | prologue w =>
      have := data_warp hp hX hk hs
      exact ⟨fun _ => trivial, fun h => by omega⟩
    | dispatch w x =>
      have := (worker_warp hp hX hk hs).1
      exact ⟨fun h => by omega, fun _ => trivial⟩
  · exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem request_at (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {pc inc n inst}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) (nu : Frame5.NoUbBefore X g k)
    {d : (thread Q L g).D} (hs : V5.Frame.stateAt (thread Q L) X g k = some (some d)) :
    tableInv Q L g d ∧ requestClean d ∧ (thread Q L g).pc d ∈ Lib.requestPcs ∧
      requests d ≤ (if g % L.block < 128 then 2 else 3) ∧
      (g % L.block < 128 → DataState d) ∧ (128 ≤ g % L.block → WorkerState d) := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨tab, ok, cnt⟩ := live_state hp hX hf words hg hk nu hs
  have pcs := Frame5.event_pcU (fun g h => thread_sound hp h) hX he hs (by simp)
  obtain ⟨-, low, high⟩ := Export.request_pc hp hX hf words he
  have mem : pc ∈ Lib.requestPcs := by
    rcases Export.request_group hp hX hf words he with ⟨-, d⟩ | ⟨-, d⟩
    exacts [Lib.dataReq_mem d, Lib.workerReq_mem d]
  refine ⟨tab, ok, by rw [← pcs]; exact mem, ?_, (lane_state hp hX hk hs).1,
    (lane_state hp hX hk hs).2⟩
  rw [← cnt]
  split
  · exact low (by assumption)
  · exact high (by omega)
theorem noub_succ {e : Event} (nu : Frame5.NoUbBefore X g k) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) : Frame5.NoUbBefore X g (k + 1) := by
  intro j hj ev hev f hf
  by_cases h : j = k
  · subst h
    rw [he] at hev
    cases hev
    exact hu f hf
  · exact nu j (by omega) ev hev f hf

theorem request_ordinal {h : Nat} {r : Nat} (hr : r < (X.tr h).countP SetMaxNReg.isRequest) :
    ∃ j pc inc n inst, X.get (h, j) = some ⟨pc, .setMaxReg inc n inst⟩ ∧
      SetMaxNReg.ordinal X (h, j) = r := by
  obtain ⟨j, ⟨pc, kd⟩, hj, hq, hc⟩ := NamedBar.exists_ordinal SetMaxNReg.isRequest (X.tr h) hr
  obtain ⟨inc, n, inst, rfl⟩ := isRequest_kind hq
  exact ⟨j, pc, inc, n, inst, hj, hc⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.RegBand -/

section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

private theorem dispatch_band (d : Dispatch.D) (ok : DispatchClean d) :
    (Dispatch.requestPhase d = 0 → dispatchClock d = 30) ∧
    (Dispatch.requestPhase d = 1 → 30 < dispatchClock d ∧ dispatchClock d ≤ 285) ∧
    (Dispatch.requestPhase d = 2 → 285 < dispatchClock d ∧
      dispatchClock d ≤ Lib.Slots.finish + 280) ∧
    (Dispatch.requestPhase d = 3 → dispatchClock d = Lib.Slots.finish + 284) ∧
    (Dispatch.requestPhase d = 4 → Lib.Slots.finish + 284 < dispatchClock d) ∧
    (Dispatch.requestPhase d ≤ 3 → d.site.pc ∈ Lib.requestPcs → dispatchClock d =
      [30, 285, Lib.Slots.finish + 280, Lib.Slots.finish + 284].getD
        (Dispatch.requestPhase d) 0) ∧
    (Dispatch.requestPhase d ≤ 3 → d.site.pc ∉ Lib.requestPcs → dispatchClock d <
      [30, 285, Lib.Slots.finish + 280, Lib.Slots.finish + 284].getD
        (Dispatch.requestPhase d) 0) := by
  obtain ⟨s,r⟩ := d
  obtain ⟨g1,g2,early,late⟩ := ok
  simp only [Dispatch.requestPhase, Dispatch.requestOffset, dispatchClock, Lib.Slots.publish,
    Lib.Slots.enter, Lib.Slots.reuse, Lib.Slots.finish, Lib.Slots.frame, Lib.Slots.stride] at *
  rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | h <;> cases s <;>
    simp_all [Dispatch.Site.pc, Lib.requestPcs] <;> omega

/-- The clock of a data request site, by the number of requests before it. -/
def dataClock (r : Nat) : Nat := [100, 285, Epilogue.startTime + 280].getD r 0

private theorem startup_clock {Q L g} (st : Startup.D) (n : Cls → Nat) :
    (scheduleV Q L).time g (.inl st, n) ≤ 26 := by
  obtain ⟨s,t,x,w⟩ := st; change startupClock _ ≤ 26
  cases s <;> first | (rename_i r; cases r <;> simp [startupClock]) | simp [startupClock]

private theorem dc0 : dataClock 0 = 100 := rfl
private theorem dc1 : dataClock 1 = 285 := rfl
private theorem dc2 : dataClock 2 = Epilogue.startTime + 280 := rfl

/-- The clock of a state of the startup or the data partition is bounded by its request count. -/
theorem data_upper {Q L g} (s : (thread Q L g).D) (tab : tableInv Q L g s)
    (ok : requestClean s) (ds : DataState s) (le : requests s ≤ 2) :
    (scheduleV Q L).time g s ≤ dataClock (requests s) ∧
    ((thread Q L g).pc s ∈ Lib.requestPcs →
      (scheduleV Q L).time g s = dataClock (requests s)) ∧
    ((thread Q L g).pc s ∉ Lib.requestPcs →
      (scheduleV Q L).time g s < dataClock (requests s)) := by
  obtain ⟨s0,n⟩ := s
  rcases s0 with st | ⟨r, d⟩
  · have := startup_clock (Q := Q) (L := L) (g := g) st n
    have pc := startup_pc st n tab
    have r0 : requests ((.inl st, n) : (thread Q L g).D) = 0 := rfl
    exact ⟨by rw [r0, dc0]; omega, fun h => (pc h).elim, fun _ => by rw [r0, dc0]; omega⟩
  rcases r with r | r
  swap
  · exact ok.elim
  cases r with
  | dispatch => exact ds.elim
  | prologue w =>
    rcases d with p | ⟨ent, sm | ⟨u, e⟩⟩
    · obtain ⟨b1, b2, -⟩ := Prologue.Export.regBand p
      have ne := pro_not_exit tab
      change Prologue.time p ≤ dataClock (Prologue.requestPhase p.site) ∧
        (p.site.pc ∈ Lib.requestPcs → Prologue.time p = dataClock (Prologue.requestPhase p.site)) ∧
        (p.site.pc ∉ Lib.requestPcs → Prologue.time p < dataClock (Prologue.requestPhase p.site))
      by_cases h : p.site = .sMax
      · have : Prologue.requestPhase p.site = 0 := by simp [Prologue.requestPhase, h]
        rw [this, dc0]
        exact ⟨(b2 this).le, fun _ => b2 this, fun hp => (hp ((pro_hit _).mpr (.inl h))).elim⟩
      · have : Prologue.requestPhase p.site = 1 := by simp [Prologue.requestPhase, h]
        rw [this, dc1]
        exact ⟨by omega, fun hp => ((pro_hit _).mp hp |>.elim h ne).elim, fun _ => by omega⟩
    · have inv : Softmax.Control.Inv ent (g % L.block) sm := tab.1.1
      obtain ⟨b1, b2⟩ := Softmax.Export.regBand inv
      change Softmax.time sm ≤ dataClock (Softmax.requestPhase sm.site) ∧
        (sm.site.pc ∈ Lib.requestPcs → Softmax.time sm = dataClock (Softmax.requestPhase sm.site)) ∧
        (sm.site.pc ∉ Lib.requestPcs → Softmax.time sm < dataClock (Softmax.requestPhase sm.site))
      by_cases h : sm.site = .setMaxReg
      · have : Softmax.requestPhase sm.site = 1 := by simp [Softmax.requestPhase, h]
        rw [this, dc1]
        exact ⟨(b1 this).le, fun _ => b1 this, fun hp => (hp ((soft_hit _).mpr h)).elim⟩
      · have : Softmax.requestPhase sm.site = 2 := by simp [Softmax.requestPhase]
        rw [this, dc2]
        have up := (b2 this).2
        refine ⟨Nat.le_trans up (Nat.le_add_right _ _), fun hp => (h ((soft_hit _).mp hp)).elim,
          fun _ => Nat.lt_of_le_of_lt up (by decide +kernel)⟩
    · obtain ⟨b1, -, b3⟩ := Epilogue.Export.regBand e
      change Epilogue.time e ≤ dataClock (Epilogue.requestPhase e.site) ∧
        (e.site.pc ∈ Lib.requestPcs → Epilogue.time e = dataClock (Epilogue.requestPhase e.site)) ∧
        (e.site.pc ∉ Lib.requestPcs → Epilogue.time e < dataClock (Epilogue.requestPhase e.site))
      have p2 : Epilogue.requestPhase e.site = 2 := by
        simp only [requests, dataRequests, softRequests] at le
        have lo : 2 ≤ Epilogue.requestPhase e.site := by
          unfold Epilogue.requestPhase; split <;> omega
        omega
      rw [p2, dc2]
      refine ⟨b1 p2, fun hp => ?_, fun hp => b3 p2 (fun h => hp ((epi_hit _).mpr h))⟩
      have : e.site = .setMax := (epi_hit _).mp hp
      simp [Epilogue.time, this, Epilogue.Site.position, Epilogue.startTime]
private theorem start_big : 285 < Epilogue.startTime := by decide +kernel

/-- A state of the startup or the data partition after `k + 1` requests is later than the
`(k+1)`-th request's site. -/
theorem data_lower {Q L g} (s : (thread Q L g).D) (tab : tableInv Q L g s)
    (ok : requestClean s) (ds : DataState s) {k : Nat} (hk : requests s = k + 1) :
    dataClock k < (scheduleV Q L).time g s := by
  obtain ⟨s0,n⟩ := s
  rcases s0 with st | ⟨r, d⟩
  · exact absurd hk (by change 0 ≠ _; omega)
  rcases r with r | r
  swap
  · exact ok.elim
  cases r with
  | dispatch => exact ds.elim
  | prologue w =>
    rcases d with p | ⟨ent, sm | ⟨u, e⟩⟩
    · obtain ⟨-, -, b3⟩ := Prologue.Export.regBand p
      change Prologue.requestPhase p.site = k + 1 at hk
      by_cases h : p.site = .sMax
      · simp [Prologue.requestPhase, h] at hk
      have : Prologue.requestPhase p.site = 1 := by simp [Prologue.requestPhase, h]
      have k0 : k = 0 := by omega
      subst k0
      exact b3 this
    · have inv : Softmax.Control.Inv ent (g % L.block) sm := tab.1.1
      obtain ⟨b1, b2⟩ := Softmax.Export.regBand inv
      change Softmax.requestPhase sm.site = k + 1 at hk
      change dataClock k < Softmax.time sm
      by_cases h : sm.site = .setMaxReg
      · have ph : Softmax.requestPhase sm.site = 1 := by simp [Softmax.requestPhase, h]
        have k0 : k = 0 := by omega
        subst k0
        rw [b1 ph]
        decide
      · have ph : Softmax.requestPhase sm.site = 2 := by simp [Softmax.requestPhase]
        have k1 : k = 1 := by omega
        subst k1
        rw [dc1]
        exact (b2 ph).1
    · obtain ⟨b1, b2, -⟩ := Epilogue.Export.regBand e
      change Epilogue.requestPhase e.site = k + 1 at hk
      change dataClock k < Epilogue.time e
      have two : Epilogue.requestPhase e.site = 2 ∨ Epilogue.requestPhase e.site = 3 := by
        unfold Epilogue.requestPhase; split <;> omega
      rcases two with h | h
      · have k1 : k = 1 := by omega
        subst k1
        have : Epilogue.startTime ≤ Epilogue.time e := Nat.le_add_right _ _
        have := start_big
        rw [dc1]; omega
      · have k2 : k = 2 := by omega
        subst k2
        rw [dc2]
        exact b2 h
variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- The clock of a state of the startup or of a worker is bounded by its request count. -/
theorem worker_upper {Q L g} (s : (thread Q L g).D) (tab : tableInv Q L g s)
    (ok : requestClean s) (ws : WorkerState s) (le : requests s ≤ 3) :
    (scheduleV Q L).time g s ≤ workClock (requests s) ∧
    ((thread Q L g).pc s ∈ Lib.requestPcs →
      (scheduleV Q L).time g s = workClock (requests s)) ∧
    ((thread Q L g).pc s ∉ Lib.requestPcs →
      (scheduleV Q L).time g s < workClock (requests s)) := by
  obtain ⟨s0,n⟩ := s
  rcases s0 with st | ⟨r, d⟩
  · have := startup_clock (Q := Q) (L := L) (g := g) st n
    have pc := startup_pc st n tab
    have r0 : requests ((.inl st, n) : (thread Q L g).D) = 0 := rfl
    exact ⟨by rw [r0, wc0]; omega, fun h => (pc h).elim, fun _ => by rw [r0, wc0]; omega⟩
  rcases r with r | r
  swap
  · exact ok.elim
  cases r with
  | prologue => exact ws.elim
  | dispatch w x =>
    rcases d with dd | ⟨i, ld⟩
    · obtain ⟨b0, b1, b2, b3, -, b5, b6⟩ := dispatch_band dd ok
      change dispatchClock dd ≤ workClock (Dispatch.requestPhase dd) ∧
        (dd.site.pc ∈ Lib.requestPcs → dispatchClock dd = workClock (Dispatch.requestPhase dd)) ∧
        (dd.site.pc ∉ Lib.requestPcs → dispatchClock dd < workClock (Dispatch.requestPhase dd))
      change Dispatch.requestPhase dd ≤ 3 at le
      refine ⟨?_, b5 le, b6 le⟩
      rcases (by omega : Dispatch.requestPhase dd = 0 ∨ Dispatch.requestPhase dd = 1 ∨
        Dispatch.requestPhase dd = 2 ∨ Dispatch.requestPhase dd = 3) with h | h | h | h
      · rw [h, wc0, b0 h]
      · rw [h, wc1]; exact (b1 h).2
      · rw [h, wc2]; exact (b2 h).2
      · rw [h, wc3, b3 h]
    · cases i with
      | loader k =>
        have z : k = 0 := ok
        subst z
        obtain ⟨b1, b2, b3, b4⟩ := Loader.Export.regBand ld
        obtain ⟨p1, p3⟩ := loader_phase ld
        change Loader.time ld ≤ workClock (3 * 0 + Loader.requestPhase ld.site) ∧
          (ld.site.pc ∈ Lib.requestPcs →
            Loader.time ld = workClock (3 * 0 + Loader.requestPhase ld.site)) ∧
          (ld.site.pc ∉ Lib.requestPcs →
            Loader.time ld < workClock (3 * 0 + Loader.requestPhase ld.site))
        rw [Nat.mul_zero, Nat.zero_add]
        refine ⟨(worker_pick b1 b2 b3 p1 p3).1, fun hp => worker_eq p3 p1 (b4.1 hp), fun hn => ?_⟩
        have h2 : Loader.requestPhase ld.site = 2 := by
          by_contra ne
          exact hn (b4.2.2 ne)
        rw [h2, wc2]
        exact b4.2.1 h2 hn
      | mma k =>
        have z : k = 0 := ok
        subst z
        have inv : Mma.Inv ld := by
          have h := tab.1
          simp only at h
          exact h.1
        obtain ⟨b1, b2, b3, b4⟩ := Mma.Export.regBand ld inv
        obtain ⟨p1, p3⟩ := mma_phase ld
        change Mma.time ld ≤ workClock (3 * 0 + Mma.requestPhase ld.site) ∧
          (ld.site.pc ∈ Lib.requestPcs →
            Mma.time ld = workClock (3 * 0 + Mma.requestPhase ld.site)) ∧
          (ld.site.pc ∉ Lib.requestPcs →
            Mma.time ld < workClock (3 * 0 + Mma.requestPhase ld.site))
        rw [Nat.mul_zero, Nat.zero_add]
        refine ⟨(worker_pick b1 b2 b3 p1 p3).1, fun hp => worker_eq p3 p1 (b4.1 hp), fun hn => ?_⟩
        have h2 : Mma.requestPhase ld.site = 2 := by
          by_contra ne
          exact hn (b4.2.2 ne)
        rw [h2, wc2]
        exact b4.2.1 h2 hn
/-- A state of a worker after `k + 1` requests is later than the `(k+1)`-th request's site. -/
theorem worker_lower {Q L g} (s : (thread Q L g).D) (tab : tableInv Q L g s)
    (ok : requestClean s) (ws : WorkerState s) {k : Nat} (hk : requests s = k + 1)
    (le : k ≤ 3) : workClock k < (scheduleV Q L).time g s := by
  obtain ⟨s0,n⟩ := s
  rcases s0 with st | ⟨r, d⟩
  · exact absurd hk (by change 0 ≠ _; omega)
  rcases r with r | r
  swap
  · exact ok.elim
  cases r with
  | prologue => exact ws.elim
  | dispatch w x =>
    rcases d with dd | ⟨i, ld⟩
    · obtain ⟨-, b1, b2, b3, b4, -, -⟩ := dispatch_band dd ok
      change Dispatch.requestPhase dd = k + 1 at hk
      change workClock k < dispatchClock dd
      have big : 285 < Lib.Slots.finish := by decide +kernel
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [wc0]; exact (b1 hk).1
      · rw [wc1]; exact (b2 hk).1
      · rw [wc2, b3 hk]; generalize Lib.Slots.finish = F at *; omega
      · rw [wc3]; exact b4 hk
    · cases i with
      | loader j =>
        have z : j = 0 := ok
        subst z
        obtain ⟨b1, b2, b3, -⟩ := Loader.Export.regBand ld
        obtain ⟨p1, p3⟩ := loader_phase ld
        change 3 * 0 + Loader.requestPhase ld.site = k + 1 at hk
        change workClock k < Loader.time ld
        have := (worker_pick b1 b2 b3 p1 p3).2
        rw [Nat.mul_zero, Nat.zero_add] at hk
        rw [show k = Loader.requestPhase ld.site - 1 by omega]
        exact this
      | mma j =>
        have z : j = 0 := ok
        subst z
        have inv : Mma.Inv ld := by
          have h := tab.1
          simp only at h
          exact h.1
        obtain ⟨b1, b2, b3, -⟩ := Mma.Export.regBand ld inv
        obtain ⟨p1, p3⟩ := mma_phase ld
        change 3 * 0 + Mma.requestPhase ld.site = k + 1 at hk
        change workClock k < Mma.time ld
        have := (worker_pick b1 b2 b3 p1 p3).2
        rw [Nat.mul_zero, Nat.zero_add] at hk
        rw [show k = Mma.requestPhase ld.site - 1 by omega]
        exact this

def regClk (data : Bool) (r : Nat) : Nat := if data then dataClock r else workClock r

theorem regClk_lt {data : Bool} {a b : Nat} (h : a < b)
    (hb : b ≤ if data then 2 else 3) : regClk data a < regClk data b := by
  have big : 285 < Lib.Slots.finish := by decide +kernel
  cases data
  · simp only [regClk, Bool.false_eq_true, ↓reduceIte] at *
    obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    · omega
    all_goals obtain rfl | rfl | rfl := (by omega : a = 0 ∨ a = 1 ∨ a = 2)
    all_goals simp only [wc0, wc1, wc2, wc3]
    all_goals generalize Lib.Slots.finish = F at *
    all_goals omega
  · simp only [regClk, ↓reduceIte] at *
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · omega
    all_goals obtain rfl | rfl := (by omega : a = 0 ∨ a = 1)
    all_goals simp only [dc0, dc1, dc2, Epilogue.startTime]
    all_goals generalize Lib.Slots.finish = F at *
    all_goals omega

theorem band_state (data : Bool) {s : (thread Q L g).D} (tab : tableInv Q L g s)
    (ok : requestClean s) (role : if data then DataState s else WorkerState s)
    (le : requests s ≤ if data then 2 else 3) :
    (scheduleV Q L).time g s ≤ regClk data (requests s) ∧
    ((thread Q L g).pc s ∈ Lib.requestPcs → (scheduleV Q L).time g s = regClk data (requests s)) ∧
    ((thread Q L g).pc s ∉ Lib.requestPcs →
      (scheduleV Q L).time g s < regClk data (requests s)) := by
  cases data
  · exact worker_upper s tab ok role le
  · exact data_upper s tab ok role le

/-- **After a register request the lane is at a later clock**, or its machine has stopped. -/
private theorem reg_after (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {pc inc n inst}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) (nu : Frame5.NoUbBefore X g k)
    {d : ((scheduleV Q L).code g).D}
    (hd : V5.Frame.stateAt (scheduleV Q L).code X g k = some (some d)) :
    (∃ d', V5.Frame.stateAt (scheduleV Q L).code X g (k + 1) = some (some d') ∧
      (scheduleV Q L).time g d < (scheduleV Q L).time g d') ∨
      V5.Frame.stateAt (scheduleV Q L).code X g (k + 1) = none := by
  have hg := V5.Frame.lt_of_get hX he
  have hs : V5.Frame.stateAt (thread Q L) X g k = some (some d) := hd
  obtain ⟨tab, ok, mem, le, ds, ws⟩ := request_at hp hX hf words he nu hs
  have ev : (X.tr g)[k]? = some ⟨pc, .setMaxReg inc n inst⟩ := he
  have next : V5.Frame.stateAt (thread Q L) X g (k + 1) =
      (thread Q L g).next d ⟨pc, .setMaxReg inc n inst⟩ := by
    rw [V5.Frame.stateAt_succ ev, hs]; rfl
  show _ ∨ V5.Frame.stateAt (scheduleV Q L).code X g (k + 1) = none
  rcases hn : (thread Q L g).next d ⟨pc, .setMaxReg inc n inst⟩ with _ | _ | d'
  · exact .inr (next.trans hn)
  · exact ((hf g hg (k + 1)).1 (next.trans hn)).elim
  refine .inl ⟨d', (next.trans hn), ?_⟩
  have hk1 : k + 1 ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp ev).1
  have hs' : V5.Frame.stateAt (thread Q L) X g (k + 1) = some (some d') := next.trans hn
  have nu' := noub_succ nu he (fun _ => nofun)
  obtain ⟨tab', ok', -⟩ := live_state hp hX hf words hg hk1 nu' hs'
  have step := request_step ok hn
  simp only [mem, ↓reduceIte] at step
  obtain ⟨-, lo⟩ := lane_state hp hX hk1 hs'
  obtain ⟨dlo, -⟩ := lane_state hp hX hk1 hs'
  by_cases low : g % L.block < 128
  · have a := (data_upper d tab ok (ds low) (by simpa [low] using le)).2.1 mem
    have b := data_lower d' tab' ok' (dlo low) step
    rw [a]; exact b
  · have high : 128 ≤ g % L.block := by omega
    have a := (worker_upper d tab ok (ws high) (by simpa [low] using le)).2.1 mem
    have b := worker_lower d' tab' ok' (lo high) step (by simp [low] at le; omega)
    rw [a]; exact b
/-- **A warp-mate with no request of the ordinal is no later than the request's site.** -/
private theorem reg_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {h pc inc n inst}
    (hh : h < L.threads) (hw : SameWarp L g h)
    (noord : ∀ j pc' inc' n' inst', X.get (h, j) = some ⟨pc', .setMaxReg inc' n' inst'⟩ →
      SetMaxNReg.ordinal X (h, j) ≠ SetMaxNReg.ordinal X (g, k))
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) (nu : Frame5.NoUbBefore X g k)
    (nuh : Frame5.NoUbBefore X h (X.tr h).length)
    {d : ((scheduleV Q L).code g).D}
    (hd : V5.Frame.stateAt (scheduleV Q L).code X g k = some (some d)) :
    V5.Progress.threadTime (scheduleV Q L) X h ≤ (scheduleV Q L).time g d := by
  have hg := V5.Frame.lt_of_get hX he
  have hs : V5.Frame.stateAt (thread Q L) X g k = some (some d) := hd
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨tab, ok, mem, le, ds, ws⟩ := request_at hp hX hf words he nu hs
  obtain ⟨-, -, cnt⟩ := live_state hp hX hf words hg hk nu hs
  have warp : g % L.block / 32 = h % L.block / 32 := hw.2
  let data : Bool := decide (g % L.block < 128)
  have roleOf : ∀ {j} {t : (thread Q L h).D}, j ≤ (X.tr h).length →
      V5.Frame.stateAt (thread Q L) X h j = some (some t) →
      if data then DataState t else WorkerState t := by
    intro j t hj hts
    obtain ⟨a, b⟩ := lane_state hp hX hj hts
    by_cases low : g % L.block < 128
    · simp only [data, low, decide_true, ↓reduceIte]; exact a (by omega)
    · simp only [data, low, decide_false, Bool.false_eq_true, ↓reduceIte]; exact b (by omega)
  have role : if data then DataState d else WorkerState d := by
    by_cases low : g % L.block < 128
    · simp only [data, low, decide_true, ↓reduceIte]; exact ds low
    · simp only [data, low, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ws (by omega)
  have le' : requests d ≤ if data then 2 else 3 := by
    by_cases low : g % L.block < 128 <;> simpa [data, low] using le
  obtain ⟨-, eqd, -⟩ := band_state data tab ok role le'
  have hdt : (scheduleV Q L).time g d = regClk data (requests d) := eqd mem
  have hcle : (X.tr h).countP SetMaxNReg.isRequest ≤ requests d := by
    by_contra big
    obtain ⟨j, pc', inc', n', inst', hj, ho⟩ := request_ordinal (X := X) (h := h) (r := requests d)
      (by omega)
    exact noord j pc' inc' n' inst' hj (by rw [ho]; exact cnt.symm)
  have mono : ∀ a, a ≤ requests d → regClk data a ≤ regClk data (requests d) := by
    intro a ha
    rcases Nat.lt_or_ge a (requests d) with lt | ge
    · exact (regClk_lt lt le').le
    · rw [show a = requests d by omega]
  rw [← hdt] at mono
  unfold V5.Progress.threadTime
  rcases hend : V5.Frame.stateAt (scheduleV Q L).code X h (X.tr h).length with _ | _ | t
  · rcases hprev : V5.Frame.stateAt (scheduleV Q L).code X h ((X.tr h).length - 1) with _ | _ | t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    have hts : V5.Frame.stateAt (thread Q L) X h ((X.tr h).length - 1) = some (some t) :=
        hprev
    have hlen : 0 < (X.tr h).length := by
      by_contra z
      have z0 : (X.tr h).length = 0 := by omega
      rw [z0, V5.Frame.stateAt_zero] at hend
      cases hend
    have hl1 : (X.tr h).length - 1 < (X.tr h).length := by omega
    have ev := List.getElem?_eq_getElem (l := X.tr h) (i := (X.tr h).length - 1) hl1
    have clear := nuh _ hl1 _ ev
    have nu1 : Frame5.NoUbBefore X h ((X.tr h).length - 1) := fun j hj => nuh j (by omega)
    obtain ⟨tab', ok', cnt'⟩ := live_state hp hX hf words hh (by omega) nu1 hts
    obtain ⟨_, ins, _, _, _, hc, fire⟩ := Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX ev
      hts clear
    have hq := (Lib.request_fires hc fire).1
    have whole : ((X.tr h).take ((X.tr h).length - 1)).countP SetMaxNReg.isRequest ≤
        (X.tr h).countP SetMaxNReg.isRequest := (List.take_sublist _ _).countP_le
    have role' := roleOf (j := (X.tr h).length - 1) (by omega) hts
    have bs := band_state data tab' ok' role' (by omega)
    show (scheduleV Q L).time h t + 1 ≤ (scheduleV Q L).time g d
    by_cases hit : (thread Q L h).pc t ∈ Lib.requestPcs
    · have hreq : SetMaxNReg.isRequest ((X.tr h)[(X.tr h).length - 1]) = true := by
        rw [hq]; exact decide_eq_true hit
      have step : (X.tr h).countP SetMaxNReg.isRequest =
          ((X.tr h).take ((X.tr h).length - 1)).countP SetMaxNReg.isRequest + 1 := by
        have tk := List.take_add_one (l := X.tr h) (i := (X.tr h).length - 1)
        rw [show (X.tr h).length - 1 + 1 = (X.tr h).length by omega, List.take_length, ev] at tk
        have := congrArg (List.countP SetMaxNReg.isRequest) tk
        rw [List.countP_append] at this
        simpa [hreq] using this
      have lt : requests t < requests d := by omega
      have := bs.1
      have := regClk_lt (data := data) lt le'
      omega
    · have := bs.2.2 hit
      have := mono (requests t) (by omega)
      omega
  · exact Nat.zero_le _
  · have hts : V5.Frame.stateAt (thread Q L) X h (X.tr h).length = some (some t) := hend
    obtain ⟨tab', ok', cnt'⟩ := live_state hp hX hf words hh le_rfl nuh hts
    simp only [List.take_length] at cnt'
    have b := (band_state data tab' ok' (roleOf le_rfl hts) (by omega)).1
    exact b.trans (mono _ (by omega))

/-- An exit of a lane follows a request of every ordinal a warp-mate made. -/
private theorem reg_exit (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {pc inc n inst} {h j pc' : Nat}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) (hw : SameWarp L g h)
    (hx : X.get (h, j) = some ⟨pc', .exit⟩) :
    ∃ j' pc'' inc' n' inst', X.get (h, j') = some ⟨pc'', .setMaxReg inc' n' inst'⟩ ∧
      SetMaxNReg.ordinal X (h, j') = SetMaxNReg.ordinal X (g, k) := by
  obtain ⟨-, low, high⟩ := Export.request_pc hp hX hf words he
  obtain ⟨xlow, xhigh⟩ := Export.exit_requests hp hX hf words hx
  have warp : g % L.block / 32 = h % L.block / 32 := hw.2
  have whole : ((X.tr h).take j).countP SetMaxNReg.isRequest ≤
      (X.tr h).countP SetMaxNReg.isRequest := (List.take_sublist _ _).countP_le
  have bound : SetMaxNReg.ordinal X (g, k) < (X.tr h).countP SetMaxNReg.isRequest := by
    change ((X.tr g).take k).countP SetMaxNReg.isRequest < _
    by_cases d : g % L.block < 128
    · have := low d
      have := xlow (by omega)
      omega
    · have := high (by omega)
      have := xhigh (by omega)
      omega
  exact request_ordinal bound

/-- **A pending lane blocked at a register request steps.** -/
public theorem reg_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g) (hw : V5.Progress.RegWait L X g) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  have nub : ∀ g k, Frame5.NoUbBefore X g k := fun g k j _ e he f hf' => hnu ⟨(g, j), e.pc, f, by
    rw [he]; cases e; simp only at hf'; rw [hf']⟩
  have hb : L.block % 32 = 0 := by rw [hp.block]
  refine reg_stepsV (M := scheduleV Q L) (fun g hg => thread_sound hp hg) hs
    (fun h k hh => (hf h hh k).1) hb ?_ ?_ ?_ hmax hpd hrel hw
  · intro e pc n inst inc _ req h j pc' hw' hx
    exact reg_exit hp hX hf words (k := e.2) (g := e.1) req hw' hx
  · intro g h k pc n inst inc d hg hh hw' noord he hd
    exact reg_before hp hX hf words hh hw' noord he (nub g k) (nub h _) hd
  · intro g k pc n inst inc d hg he hd
    rcases reg_after hp hX hf words he (nub g k) hd with ⟨d', h1, lt⟩ | h1
    · exact .inl ⟨d', h1, lt⟩
    · exact .inr h1
end PTX.Kernels.InklingRelDecode.Proof

end

/-! ## Common.Export.TcLag -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof PTX.V5.Progress PTX.Tmem.Pair TcState
variable {Q : Params} {L : Launch} {g : Nat}
private theorem start_coll {m X h t e} {st : Startup.D} {nh : Cls → Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : NoUbLane X h)
    (he : X.get (h, t) = some e) (hs : V5.Frame.stateAt (thread Q L) X h t = some (some (.inl st,
        nh)))
    (hnc : isTcColl e = false) : st.site ≠ .alloc ∧ st.site ≠ .relinq := by
  have ev := start_ev hp hX he hs (fun f hk => hu.kind he f hk)
  obtain ⟨site, tm, x, w⟩ := st
  constructor <;> intro hsite <;> simp only at hsite <;> subst hsite <;>
    simp only [Startup.Ev] at ev <;>
    subst ev <;> simp [isTcColl] at hnc
private theorem soft_ne_epi_TcLag {Q L g w ent d n}
    (inv : (thread Q L g).inv (softState w ent d n)) :
    d.site ≠ .epilogue := by
  intro e
  have pl := state_role (Q := Q) (L := L) (g := g) (softState w ent d n)
  have hpc : (thread Q L g).pc (softState w ent d n) = 2565 := by
    change d.site.pc = _
    rw [e]; rfl
  rw [hpc] at pl
  obtain ⟨_, _, _, _, h⟩ := pl.epilogue (by omega) (by omega) inv
  cases h
private theorem site_pc_off {m X h t e} {s : (thread Q L h).D} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hu : NoUbLane X h)
    (he : X.get (h, t) = some e) (hs : V5.Frame.stateAt (thread Q L) X h t = some (some s))
    (hnc : isTcColl e = false) :
    e.pc = (thread Q L h).pc s ∧ e.pc ∉ Lib.dataPcs ∧ isTmemOp e = false := by
  have nu := hu.kind he
  have := Lib.tcColl_event hX he nu
  rw [hnc] at this
  simp only [Bool.false_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  exact ⟨Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs nu, this.2, this.1⟩
/-- The lane's machine state at index `t` is alive. -/
@[expose]
public def TcAlive (Q : Params) (L : Launch) (X : Execution) (h t : Nat) : Prop :=
  ∃ d, V5.Frame.stateAt (scheduleV Q L).code X h t = some (some d)
/-- A lane's clock at `t` is its alive state's, one more than before the stopping event, or 0. -/
public theorem tc_time_cases {X : Execution} (hf : Follow Q L X) {h : Nat} (hh : h < L.threads)
    (t : Nat) : TcAlive Q L X h t ∨ timeAt (scheduleV Q L) X h t = 0 ∨
      (0 < t ∧ TcAlive Q L X h (t - 1) ∧
        timeAt (scheduleV Q L) X h t = timeAt (scheduleV Q L) X h (t - 1) + 1) := by
  rcases h1 : V5.Frame.stateAt (thread Q L) X h t with _ | _ | d
  · rcases t with _ | t
    · simp [V5.Frame.stateAt_zero] at h1
    rcases h0 : V5.Frame.stateAt (thread Q L) X h t with _ | _ | d0
    · exact .inr (.inl (time_zero h0 h1))
    · exact absurd h0 (tracked_ne hf hh t)
    · exact .inr (.inr ⟨by omega, alive_iff.2 ⟨d0, h0⟩,
        by simp only [Nat.add_sub_cancel]; rw [time_dead h0 h1, time_at h0]⟩)
  · exact absurd h1 (tracked_ne hf hh t)
  · exact .inl (alive_iff.2 ⟨d, h1⟩)
/-- **A lane with the collective events of a lane at a collective event is no later** (strictly so
when its event at `t` is not collective), unless it decided the rescale the other way. -/
public theorem tc_lag_at {m X j t pc k h} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hu : NoUbLane X h)
    (hg : g < L.threads) (hh : h < L.threads) (sw : SameWarp L g h)
    (he : X.get (g, j) = some ⟨pc, k⟩) (tc : isTcColl ⟨pc, k⟩ = true)
    (ht : t ≤ (X.tr h).length) (hal : TcAlive Q L X h t)
    (hv : ∀ P ∈ Lib.dataPcs, ((X.tr h).take t).countP (fun e => e.pc == P) =
      ((X.tr g).take j).countP (fun e => e.pc == P))
    (htm : tmemOps ((X.tr h).take t) = tmemOps ((X.tr g).take j)) :
    (timeAt (scheduleV Q L) X h t ≤ timeAt (scheduleV Q L) X g j ∧ (∀ e, X.get (h, t) = some e →
      isTcColl e = false → timeAt (scheduleV Q L) X h t < timeAt (scheduleV Q L) X g j)) ∨
      (pc = 2260 ∧ Lib.Dissent L X g j h t) := by
  obtain ⟨s, hs⟩ := alive_iff.1 hal
  rw [time_at hs]
  have hk' := (List.getElem?_eq_some_iff.mp he).1.le
  have cta : g / L.block = h / L.block := sw.1.2.2
  have lg : g % L.block < 128 := Export.tc_data_lane hp hX hf he tc
  have lh : h % L.block < 128 := by have := sw.2; omega
  have nubh := hu.before t
  obtain ⟨sE, hsE, tiE, invE, nubE, cls⟩ := coll_state hp hX hf he tc
  obtain ⟨tm1, tm2, tm3, tm4⟩ := Export.tc_tmem hp hX hf he tc
  have tbl := reached_table hf hh nubh hs
  have ti := tc_inv hp hX hf hh ht hs nubh
  have vecn : ∀ P ∈ Lib.dataPcs, s.2 (.atPc P) = sE.2 (.atPc P) := fun P hP =>
    (fcount hs (.atPc P)).trans ((hv P hP).trans (fcount hsE (.atPc P)).symm)
  rw [time_at hsE]
  obtain ⟨sh, nh⟩ := s
  rcases sh with st | ⟨r, d⟩
  · have s26 := (siteTime_startup (Q := Q) (L := L) (g := h) st nh).1
    have e26 := siteTime_startup_early (Q := Q) (L := L) (g := h) st nh
    left
    rcases cls with ⟨st0, n0, rfl, hpc0, hpc2⟩ | ⟨w0, ent0, dE, nE, rfl, hpcE, hlE⟩ |
        ⟨w0, ent0, dE, nE, rfl, hpcE, hlE⟩
    · have lowh : h % L.block < 32 := by have := sw.2; have := tm1 (by omega); omega
      have rp := resource_prefix hp hX hf hh lowh ht nubh hs
      change tmemOps _ = Startup.resourceCount (h % L.block) st.site at rp
      have pcs := siteTime_startup_pc (Q := Q) (L := L) (g := g) st0 n0
      rw [← hpc0] at pcs
      rcases hpc2 with h11 | h11
      · have z : Startup.resourceCount (h % L.block) st.site = 0 := by
          rw [← rp, htm]; exact tm2 h11
        have al := Startup.Export.site_no_ops lowh z
        have := e26.1 al
        have := (pcs.1 h11).1
        refine ⟨by omega, fun e he' hnc => ?_⟩
        exact absurd al (start_coll hp hX hu he' hs hnc).1
      · have z : Startup.resourceCount (h % L.block) st.site = 1 := by
          rw [← rp, htm]; exact tm3 h11
        obtain ⟨n1, n2, n3⟩ := Startup.Export.site_one_op lowh z
        have := pcs.2 h11
        by_cases hr : st.site = .relinq
        · exact ⟨by rw [e26.2.1 hr]; omega, fun e he' hnc =>
            absurd hr (start_coll hp hX hu he' hs hnc).2⟩
        · have := e26.2.2 n1 hr n2 n3
          exact ⟨by omega, fun _ _ _ => by omega⟩
    · have := Softmax.Export.time_coll (hpcE ▸ hlE)
      rw [siteTime_soft]
      exact ⟨by omega, fun _ _ _ => by omega⟩
    · have := Epilogue.Export.time_fin dE
      rw [siteTime_epi]
      exact ⟨by omega, fun _ _ _ => by omega⟩
  · rcases r with r | r
    swap
    · exact (no_stub hp hX ht hs).elim
    cases r with
    | dispatch w x => exact absurd (worker_warp hp hX ht hs).1 (by omega)
    | prologue w =>
      have notStart : ¬ ∃ st n, sE = (.inl st, n) ∧ pc = st.site.pc ∧ (pc = 11 ∨ pc = 15) := by
        rintro ⟨st0, n0, rfl, hpc0, hpc2⟩
        have lowh : h % L.block < 32 := by have := sw.2; have := tm1 (by omega); omega
        have rp := resource_prefix hp hX hf hh lowh ht nubh hs
        simp only [resourcePhase] at rp
        rcases hpc2 with h11 | h11
        · have := tm2 h11; omega
        · have := tm3 h11; omega
      rcases cls with h1 | ⟨w0, ent0, dE, nE, rfl, hpcE, hlE⟩ | ⟨w0, ent0, dE, nE, rfl, hpcE, hlE⟩
      · exact absurd h1 notStart
      · have late := Softmax.Export.time_coll (hpcE ▸ hlE)
        rw [siteTime_soft]
        rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
        · have := siteTime_pro (Q := Q) (L := L) (g := h) (w := w) (d := d) (n := nh)
          exact .inl ⟨by omega, fun _ _ _ => by omega⟩
        · have vI := ti
          obtain ⟨cI, vI⟩ := ti
          obtain ⟨cE, vE⟩ := tiE
          have ep := soft_ne_epi_TcLag tbl.1
          have prevE := shfl_previous hp hX hk' hsE nubE
          rcases Softmax.Export.soft_lag (R := nh (.atPc 2326)) (RE := nE (.atPc 2326))
            (hpcE ▸ hlE) (fun P hP => by rw [← cI P hP, ← cE P hP]; exact vecn P hP) vI vE prevE
            ep with ⟨l1, l2⟩ | ⟨c1, c2, c3, c4⟩
          · rw [siteTime_soft]
            refine .inl ⟨l1, fun e he' hnc => l2 ?_⟩
            obtain ⟨p1, p2, -⟩ := site_pc_off hp hX hu he' hs hnc
            intro hl
            apply p2
            change e.pc = _ at p1
            rw [p1]
            simp only [Lib.loopTcPcs, Lib.dataPcs, List.mem_cons, List.not_mem_nil, or_false]
              at hl ⊢
            omega
          · have pos : 0 < dE.i := prevE (by simp [Softmax.needsPrevious, c1])
            refine .inr ⟨by rw [hpcE, c1]; rfl, Softmax.Export.soft_dissent (pc := d.site.pc) hp hX
              sw hu ht nubE hk' (by rcases c2 with s | s <;> simp [s, Softmax.Site.pc])
              ⟨_, _, d, _, hs, rfl, rfl, rfl⟩
              ⟨_, _, dE, _, hsE, by rw [c1]; rfl, c3.symm, c4.symm⟩ (c3 ▸ pos)⟩
        · exfalso
          obtain ⟨cI, -⟩ := ti
          obtain ⟨cE, -⟩ := tiE
          have a := cI 1010 (by simp [Lib.dataPcs])
          have b := cE 1010 (by simp [Lib.dataPcs])
          have c := vecn 1010 (by simp [Lib.dataPcs])
          have l1 := reached_limit hp hX hg hk' hsE
          have l2 := reached_limit hp hX hh ht hs
          have lt := Softmax.Export.coll_i_lt invE.1 (hpcE ▸ hlE)
          simp [Softmax.softCount, Epilogue.epiCount, Softmax.afterTmemWait] at a
          rw [Softmax.Export.count_1010 _ (hpcE ▸ hlE)] at b
          rw [cta] at l1
          change nh (.atPc 1010) = nE (.atPc 1010) at c
          omega
      · have fin := Epilogue.Export.time_fin dE
        rw [siteTime_epi]
        rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
        · have := siteTime_pro (Q := Q) (L := L) (g := h) (w := w) (d := d) (n := nh)
          exact .inl ⟨by omega, fun _ _ _ => by omega⟩
        · have lf := (Softmax.Export.time_le_finish tbl.1.1).2 (soft_ne_epi_TcLag tbl.1)
          rw [siteTime_soft]
          exact .inl ⟨by omega, fun _ _ _ => by omega⟩
        · obtain ⟨cI, liveH⟩ := ti
          obtain ⟨cE, liveE⟩ := tiE
          have l1 := reached_loop hp hX hg hk' hsE
          have l2 := reached_loop hp hX hh ht hs
          have lim : ent0.limit = ent.limit := by rw [l1.1, l2.1, cta]
          have sk : (epiEntry ent (h % L.block)).skip = (epiEntry ent0 (g % L.block)).skip := by
            have a : (epiEntry ent (h % L.block)).skip = decide (ent.limit = 0) := l2.2
            have b : (epiEntry ent0 (g % L.block)).skip = decide (ent0.limit = 0) := l1.2
            rw [a, b, lim]
          have hE : dE.site = .load ∨ dE.site = .waitLd ∨ dE.site = .dealloc := by
            obtain ⟨sE', vE'⟩ := dE
            cases sE' <;> simp [Epilogue.Site.pc, Epilogue.storePc] at hpcE hlE ⊢ <;> omega
          have vc (P : Nat) (hP : P = 2607 ∨ P = 2608) :
              Epilogue.epiCount (epiEntry ent (h % L.block)).skip d.site P =
                Epilogue.epiCount (epiEntry ent (h % L.block)).skip dE.site P := by
            have hP' : P ∈ Lib.dataPcs := by simp only [Lib.dataPcs]; simp; omega
            have a := cI P hP'
            have b := cE P hP'
            have c := vecn P hP'
            change nh (.atPc P) = nE (.atPc P) at c
            simp only [epiEntry5_eq_legacy] at a b
            rw [← sk] at b
            have z (l r : Nat) : Softmax.softCount .epilogue l r P = 0 := by
              rcases hP with rfl | rfl <;> simp [Softmax.softCount]
            have := z ent.limit (nh (.atPc 2326))
            have := z ent0.limit (nE (.atPc 2326))
            omega
          have nex : d.site = .exit → dE.site ≠ .dealloc := by
            intro hx hd
            have p2851 : pc = 2851 := by rw [hpcE, hd]; rfl
            have lowg : g % L.block / 32 = 0 := tm1 (by omega)
            have lowh : h % L.block < 32 := by have := sw.2; omega
            have rp := resource_prefix hp hX hf hh lowh ht nubh hs
            have o2 := tm4 (by omega) (by omega)
            simp [resourcePhase, dataEnd, softEnd, hx, Epilogue.Site.pc, lowg] at rp o2
            omega
          obtain ⟨l1', l2'⟩ := Epilogue.Export.epi_lag hE (vc 2607 (.inl rfl)) (vc 2608 (.inr rfl))
            liveH (fun h' => sk.trans (liveE h')) nex
          rw [siteTime_epi]
          refine .inl ⟨l1', fun e he' hnc => l2' ?_⟩
          obtain ⟨p1, p2, p3⟩ := site_pc_off hp hX hu he' hs hnc
          have dr := data_resource hp hX he' (hu.kind he') hs
          rw [p3] at dr
          change e.pc = d.site.pc at p1
          simp only [Lib.dataPcs, List.mem_cons, List.not_mem_nil, or_false] at p2
          change false = decide (d.site.pc = 2851) at dr
          simp at dr
          omega
end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarClock -/

section

public section

/-! # The clocks of the whole-CTA barrier's lanes

A lane at a rendezvous of barrier 1 is at the clock of its generation (`Lib.barCap` of the number
of earlier rendezvous, at most three). A lane of the CTA with no more rendezvous than that number
has not exited and is no later. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress
open PTX.V5.Core (countP_take_succ)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A lane at a barrier-1 event is at the clock of its generation.** -/
public theorem bar1_event_clock {j pc cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (he : X.get (g, j) = some ⟨pc, .bar 1 cnt md⟩) :
    ((X.tr g).take j).countP (Execution.isBarId 1) ≤ 3 ∧
      timeAt (scheduleV Q L) X g j =
        Lib.barCap (((X.tr g).take j).countP (Execution.isBarId 1)) := by
  have hg := V5.Frame.lt_of_get hX he
  have nub := Frame5.noUbBefore_of_get hX he
  have nu : ∀ f, (⟨pc, .bar 1 cnt md⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ f h => nu f (congrArg Event.kind h)) (hf g hg j)
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have cap := bar_cap_state hp hX hf words hg hk hs nub
  have hpc : pc = (thread Q L g).pc s :=
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  have pub := publication_prefix hp hX hg nub hs
  obtain ⟨_, one | bad | bad⟩ := Lib.recorded_bar hX hp.block he
  all_goals try cases bad.1
  have hb : (thread Q L g).pc s ∈ Lib.barOneSites := hpc ▸ one.2.2
  rw [pub]
  obtain ⟨h3, hc⟩ := cap
  have h3 := h3 hb
  exact ⟨h3, by rw [time_at hs]; exact (hc h3).2.1 hb⟩

/-- **After a barrier-1 event the lane's clock is later.** -/
public theorem bar1_after {j pc cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (he : X.get (g, j) = some ⟨pc, .bar 1 cnt md⟩) :
    timeAt (scheduleV Q L) X g j < timeAt (scheduleV Q L) X g (j + 1) := by
  have hg := V5.Frame.lt_of_get hX he
  have nub := Frame5.noUbBefore_of_get hX he
  have nu : ∀ f, (⟨pc, .bar 1 cnt md⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ f h => nu f (congrArg Event.kind h)) (hf g hg j)
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have cap := bar_cap_state hp hX hf words hg hk hs nub
  have hpc : pc = (thread Q L g).pc s :=
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  have pub := publication_prefix hp hX hg nub hs
  obtain ⟨_, one | bad | bad⟩ := Lib.recorded_bar hX hp.block he
  all_goals try cases bad.1
  have hb : (thread Q L g).pc s ∈ Lib.barOneSites := hpc ▸ one.2.2
  obtain ⟨h3, hc⟩ := cap
  have h3 := h3 hb
  have teq := (hc h3).2.1 hb
  rw [time_at hs]
  rcases h1 : V5.Frame.stateAt (thread Q L) X g (j + 1) with _ | _ | s1
  · rw [time_dead hs h1]; omega
  · exact absurd h1 ((hf g hg (j + 1)).1)
  · have nub1 := NoUbBefore.succ hX he nu
    have hk1 : j + 1 ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have pub1 := publication_prefix hp hX hg nub1 h1
    have low := bar_low_state hp hX words hk1 h1 nub1
    have step := countP_take_succ (p := Execution.isBarId 1) (g := g) he
      (by simp [Execution.isBarId])
    rw [time_at h1]
    have hp1 : publication s1 = publication s + 1 := by omega
    have := low (by omega) (by omega)
    rw [hp1, Nat.add_sub_cancel] at this
    omega

/-- **A lane with no more barrier-1 events than precede a barrier-1 event has not exited and is
no later than it.** -/
public theorem bar1_lag {y j pc cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hy : y < L.threads) (nuy : NoUbLane X y)
    (he : X.get (g, j) = some ⟨pc, .bar 1 cnt md⟩)
    (hle : (X.tr y).countP (Execution.isBarId 1) ≤
      ((X.tr g).take j).countP (Execution.isBarId 1)) :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (scheduleV Q L) X y ≤ timeAt (scheduleV Q L) X g j := by
  obtain ⟨h3, hT⟩ := bar1_event_clock hp hX hf words he
  generalize ((X.tr g).take j).countP (Execution.isBarId 1) = n at *
  have alive {t : Nat} (ht : t ≤ (X.tr y).length) {s : (thread Q L y).D}
      (hs : V5.Frame.stateAt (thread Q L) X y t = some (some s)) :
      ((X.tr y).take t).countP (Execution.isBarId 1) = publication s ∧
        Lib.BarCapAt (siteTime s) ((thread Q L y).pc s) (publication s) :=
    ⟨publication_prefix hp hX hy (nuy.before t) hs,
      bar_cap_state hp hX hf words hy ht hs (nuy.before t)⟩
  have hle' : (X.tr y).countP (Execution.isBarId 1) ≤ n := hle
  refine ⟨fun k pc' hx => ?_, ?_⟩
  · have hk := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX hx
      (fun _ f h => by cases h) (hf y hy k)
    have pcx := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX hx hs (by simp)
    obtain ⟨_, bad⟩ | ⟨_, _, _, _, hc, fire⟩ := V5.Core.get_source hX hx
    · cases bad
    have ret : pc' = 2855 := by simpa [Lib.retPcs] using Lib.ret_pc' hc fire rfl
    have ph := bar_exit_phase hp hX words hk.le hs (nuy.before k) (pcx.symm.trans ret)
    have pre := publication_prefix hp hX hy (nuy.before k) hs
    have mono := List.Sublist.countP_le (p := Execution.isBarId 1) (List.take_sublist k (X.tr y))
    have := mono
    omega
  · rw [threadTime_eq_timeAt]
    rcases tc_time_cases hf hy (X.tr y).length with hal | h0 | ⟨hpos, hal, hteq⟩
    · obtain ⟨s, hs⟩ := alive_iff.1 hal
      obtain ⟨cnt, cap⟩ := alive le_rfl hs
      rw [List.take_length] at cnt
      have hc : publication s ≤ n := by omega
      have hy3 : publication s ≤ 3 := by omega
      rw [hT, time_at hs]
      exact (cap.2 hy3).1.trans (Lib.barCap_le hc h3)
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := alive_iff.1 hal
      have hlen : (X.tr y).length - 1 < (X.tr y).length := by omega
      obtain ⟨ev, gev⟩ : ∃ ev, X.get (y, (X.tr y).length - 1) = some ev :=
        ⟨_, List.getElem?_eq_getElem hlen⟩
      obtain ⟨cnt, cap⟩ := alive (by omega) hs
      have nu := nuy.kind gev
      have pcx := event_pcU (fun g hg => thread_sound hp hg) hX gev hs nu
      obtain ⟨_, bad⟩ | ⟨_, _, _, _, hc, fire⟩ := V5.Core.get_source hX gev
      · exact absurd bad (nu _)
      have hit := Lib.barOne_fires hp.block hc fire
      have step := countP_take_succ (p := Execution.isBarId 1) (g := y) gev
      rw [hteq, hT, time_at hs]
      have tot : ((X.tr y).take ((X.tr y).length - 1 + 1)).countP (Execution.isBarId 1) ≤ n := by
        rw [Nat.sub_add_cancel (by omega), List.take_length]; exact hle'
      by_cases c : publication s < n
      · have := Lib.barCap_lt c h3
        have := (cap.2 (by omega)).1
        omega
      · have hn : publication s = n := by
          have := List.Sublist.countP_le (p := Execution.isBarId 1)
            (List.take_sublist ((X.tr y).length - 1) (X.tr y))
          omega
        have notb : ¬ (thread Q L y).pc s ∈ Lib.barOneSites := by
          intro hb
          have := step (by rw [hit, pcx]; simpa using hb)
          omega
        have := (cap.2 (by omega)).2.2 notb
        rw [hn] at this
        omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarEarly -/

section

public section

/-! # The first two rendezvous of barrier 0

A lane of the CTA with fewer barrier-0 events than precede a startup rendezvous is in the
startup, and no later than the rendezvous: the startup's clocks are 2, 4, 10 (first rendezvous), 12,
20 (second). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Progress

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private def startT : Startup.Site → Nat
  | .alloc => 2 | .allocWr => 4 | .bar0 => 10 | .ld0 => 12 | _ => 20

private theorem start_time (st : Startup.D) (n : Cls → Nat) (hs : st.site = .alloc ∨
    st.site = .allocWr ∨ st.site = .bar0 ∨ st.site = .ld0 ∨ st.site = .bar1) :
    siteTime (Q := Q) (L := L) (g := g) (.inl st, n) = startT st.site := by
  obtain ⟨s, tm, x, w⟩ := st
  simp only at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [siteTime, siteClock, startupClock, startT]

private theorem alive_bound (st : Startup.D) (nn : Cls → Nat) (hP : EarlyPos (Q := Q) (L := L)
    (g := g) (.inl st, nn)) (h1 : nn (.bar 0) ≤ 1) :
    siteTime (Q := Q) (L := L) (g := g) (.inl st, nn) ≤ 10 + 10 * nn (.bar 0) := by
  obtain ⟨site, tm, x, w⟩ := st
  cases site
  case' enter r => cases r
  all_goals simp [EarlyPos, siteTime, siteClock, startupClock] at hP h1 ⊢
  all_goals omega

/-- **The clock of a lane at a startup rendezvous** is 10 at the first, 20 at the second. -/
private theorem start_rendezvous {j pc md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, j) = some ⟨pc, .bar 0 none md⟩) (hlt : c0 X g j < 2) :
    timeAt (scheduleV Q L) X g j = 10 + 10 * c0 X g j := by
  have nu : ∀ f, (⟨pc, .bar 0 none md⟩ : Event).kind ≠ .ub f := by simp
  obtain ⟨st, n, hs, five, hn, ev⟩ := early_at hp hX he nu (by omega)
  have hP : EarlyPos (Q := Q) (L := L) (g := g) (.inl st, n) := by
    rcases early hp hX j (noUb_before hX he) with h0 | ⟨h0, -⟩ | ⟨σ, hσ, hP⟩
    · rw [hs] at h0; cases h0
    · rw [hs] at h0; cases h0
    · rw [hs] at hσ; cases hσ; exact hP
  rw [time_at hs, ← hn]
  rw [start_time _ _ five]
  obtain ⟨s, tm, x, w⟩ := st
  simp only at five
  rcases five with rfl | rfl | rfl | rfl | rfl <;> simp [Startup.Ev] at ev <;>
    simp [EarlyPos] at hP <;> simp [startT, hP]

/-- **A lane with fewer barrier-0 events than precede a startup rendezvous has not exited and is
no later than it.** -/
public theorem bar0_early_lag {j pc md y} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, j) = some ⟨pc, .bar 0 none md⟩) (hlt : c0 X g j < 2)
    (hy : y < L.threads) (nuy : NoUbLane X y)
    (hle : (X.tr y).countP (Execution.isBarId 0) ≤ c0 X g j) :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (scheduleV Q L) X y ≤ timeAt (scheduleV Q L) X g j := by
  rw [start_rendezvous hp hX he hlt]
  have tot : c0 X y (X.tr y).length = (X.tr y).countP (Execution.isBarId 0) := by
    unfold c0; rw [List.take_length]
  have noub (k : Nat) : ∀ j < k, ∀ pc f, X.get (y, j) ≠ some ⟨pc, .ub f⟩ :=
    fun j hj pc f h => nuy.before k j hj _ h f rfl
  refine ⟨fun k pc' hx => ?_, ?_⟩
  · have a := bar0_exit hp hX hx
    have hk : k ≤ (X.tr y).length := (List.getElem?_eq_some_iff.mp hx).1.le
    have b := c0_mono (X := X) (g := y) hk
    omega
  · rw [threadTime_eq_timeAt]
    rcases tc_time_cases hf hy (X.tr y).length with hal | h0 | ⟨hpos, hal, hteq⟩
    · obtain ⟨s, hs⟩ := alive_iff.1 hal
      rw [time_at hs]
      rcases early hp hX (X.tr y).length (noub _) with h0 | ⟨h0, -⟩ | ⟨σ, hσ, hP⟩
      · rw [hs] at h0; cases h0
      · rw [hs] at h0; cases h0
      · rw [hs] at hσ; cases hσ
        obtain ⟨st, nn⟩ := s
        have cnt : nn (.bar 0) = c0 X y (X.tr y).length := by
          have := fcount hs (.bar 0)
          simpa only [cls_bar0] using this
        rcases st with st | r
        · have := alive_bound st nn hP (by omega)
          omega
        · simp only [EarlyPos] at hP
          omega
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨s', hs'⟩ := alive_iff.1 hal
      have hu : (X.tr y).length - 1 < (X.tr y).length := by omega
      obtain ⟨e, ge⟩ : ∃ e, X.get (y, (X.tr y).length - 1) = some e :=
        ⟨_, List.getElem?_eq_getElem hu⟩
      have nu := nuy.kind ge
      have mono := c0_mono (X := X) (g := y) (show (X.tr y).length - 1 ≤ (X.tr y).length by omega)
      have succ := c0_succ (X := X) (g := y) (k := (X.tr y).length - 1) (e := e) ge
      rw [Nat.sub_add_cancel hpos] at succ
      obtain ⟨st, n', hs2, five, hn', ev⟩ := early_at hp hX ge nu (by omega)
      have hP : EarlyPos (Q := Q) (L := L) (g := y) (.inl st, n') := by
        rcases early hp hX ((X.tr y).length - 1) (noub _) with h0 | ⟨h0, -⟩ | ⟨σ, hσ, hP⟩
        · rw [hs2] at h0; cases h0
        · rw [hs2] at h0; cases h0
        · rw [hs2] at hσ; cases hσ; exact hP
      rw [hteq, time_at hs2, start_time _ _ five]
      obtain ⟨site, tm, x, w⟩ := st
      simp only at five
      rcases five with rfl | rfl | rfl | rfl | rfl <;> simp [Startup.Ev] at ev <;>
        simp [EarlyPos] at hP <;> simp [Execution.isBarId, ev, startT] at succ ⊢ <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarFinal -/

section

public section

/-! # The last generation of barrier 0

A lane without a last-generation arrival is no later than the final rendezvous, whose clock is
`finish + 292`, and has not exited. A lane has one last-generation arrival. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Progress
open PTX.V5.Core (countP_take_succ)
open PTX.V5.Descent (BarFinalArr)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A lane has at most one last-generation arrival.** -/
public theorem final_one {j pc j'} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, j) = some ⟨pc, .bar 0 none .sync⟩) (hord : 2 ≤ c0 X g j)
    (h' : BarFinalArr X 0 2 g j') : j' = j := by
  obtain ⟨pc', md', he', hord'⟩ := h'
  obtain rfl : md' = .sync := (Lib.recorded_bar hX hp.block he').1
  have fin := (final_late hp hX he).mpr hord
  have fin' := (final_late hp hX he').mpr hord'
  have mem (a b : Nat) (pa pb : Nat) (ha : X.get (g, a) = some ⟨pa, .bar 0 none .sync⟩)
      (hb : X.get (g, b) = some ⟨pb, .bar 0 none .sync⟩) (ab : a < b)
      (fa : Lib.finalSync pa = true) (fb : Lib.finalSync pb = true) : False := by
    have first := final_first hp hX hb fb
    have mem : (⟨pa, .bar 0 none .sync⟩ : Event) ∈ (X.tr g).take b :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt ab]; exact ha)
    exact List.countP_eq_zero.mp first _ mem fa
  rcases Nat.lt_trichotomy j' j with lt | eq | gt
  · exact (mem j' j pc' pc he' he lt fin' fin).elim
  · exact eq
  · exact (mem j j' pc pc' he he' gt fin fin').elim

/-- A last-generation arrival is in any prefix with a final-rendezvous event. -/
private theorem arrival_of {y t} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (nuy : NoUbLane X y)
    (h : 0 < ((X.tr y).take t).countP (fun e => Lib.finalSync e.pc)) :
    ∃ j, BarFinalArr X 0 2 y j := by
  obtain ⟨u, ev, get, hit, -⟩ := MbarRing.Slot.exists_nth_countP
    (fun e : Event => Lib.finalSync e.pc) (c := 0) h
  have ub := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_take] at ub
  have ut : u < t := by omega
  rw [List.getElem?_take_of_lt ut] at get
  have kind := Lib.final_kind hX (i := (y, u)) get hit (nuy.kind get)
  obtain ⟨p, kd⟩ := ev
  cases kind
  exact ⟨u, p, .sync, get, (final_late hp hX get).mp hit⟩

/-- **A lane without a last-generation arrival has not exited and is no later than the final
rendezvous.** -/
public theorem bar0_final_lag {j pc y} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g, j) = some ⟨pc, .bar 0 none .sync⟩) (hord : 2 ≤ c0 X g j)
    (hy : y < L.threads) (nuy : NoUbLane X y) (hno : ∀ j', ¬ BarFinalArr X 0 2 y j') :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (scheduleV Q L) X y ≤ timeAt (scheduleV Q L) X g j := by
  have hg := V5.Frame.lt_of_get hX he
  have fin := (final_late hp hX he).mpr hord
  have zero (t : Nat) : ((X.tr y).take t).countP (fun e => Lib.finalSync e.pc) = 0 := by
    rcases Nat.eq_zero_or_pos (((X.tr y).take t).countP (fun e => Lib.finalSync e.pc)) with h | h
    · exact h
    · exact absurd (arrival_of hp hX nuy h) (fun ⟨j', h'⟩ => hno j' h')
  have tg : timeAt (scheduleV Q L) X g j = Lib.Slots.finish + 292 := by
    obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
      (fun _ f h => by simp at h) (hf g hg j)
    have hk := (List.getElem?_eq_some_iff.mp he).1.le
    have cap := final_cap_state hp hX hf words hg hk hs (Frame5.noUbBefore_of_get hX he)
    have hpc : pc = (thread Q L g).pc s :=
      Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
    rw [time_at hs]
    rw [← hpc] at cap
    exact (cap (by simp [Lib.afterFinal, Lib.finalSync] at fin ⊢; omega)).2.2 fin
  rw [tg]
  refine ⟨fun k pc' hx => ?_, ?_⟩
  · obtain ⟨u, p, -, hu, ho⟩ := exit_final_bar hp hX hx
    exact hno u ⟨p, .sync, hu, ho⟩
  · rw [threadTime_eq_timeAt]
    rcases tc_time_cases hf hy (X.tr y).length with hal | h0 | ⟨hpos, hal, hteq⟩
    · obtain ⟨s, hs⟩ := alive_iff.1 hal
      rw [time_at hs]
      have pre := final_prefix hp hX hy (nuy.before _) hs
      rw [zero] at pre
      have cap := final_cap_state hp hX hf words hy le_rfl hs (nuy.before _)
      exact (cap pre.symm).1
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := alive_iff.1 hal
      have hu : (X.tr y).length - 1 < (X.tr y).length := by omega
      obtain ⟨e, ge⟩ : ∃ e, X.get (y, (X.tr y).length - 1) = some e :=
        ⟨_, List.getElem?_eq_getElem hu⟩
      have pre := final_prefix hp hX hy (nuy.before _) hs
      rw [zero] at pre
      have cap := final_cap_state hp hX hf words hy (by omega) hs (nuy.before _)
      have hpc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX ge hs (nuy.kind ge)
      have nf : Lib.finalSync ((thread Q L y).pc s) = false := by
        by_contra hb
        simp only [Bool.not_eq_false] at hb
        have := arrival_of hp hX nuy (t := (X.tr y).length) (by
          obtain ⟨p, k⟩ := e
          have step := countP_take_succ (p := fun e : Event => Lib.finalSync e.pc) (g := y) ge
            (by rw [hpc] at *; exact hb)
          rw [Nat.sub_add_cancel hpos, List.take_length] at step
          have z0 := zero ((X.tr y).length - 1)
          rw [List.take_length]
          omega)
        exact absurd this (fun ⟨j', h'⟩ => hno j' h')
      rw [hteq, time_at hs]
      have := (cap pre.symm).2.1 nf
      omega

/-- **A worker lane's last-generation arrival follows exactly the two startup rendezvous.** -/
public theorem worker_final_c0 {j pc y} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (y, j) = some ⟨pc, .bar 0 none .sync⟩) (hord : 2 ≤ c0 X y j)
    (lw : 128 ≤ y % L.block) : c0 X y j = 2 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (fun g h => thread_sound hp h) hX he
    (fun _ f h => by simp at h) (hf y hg j)
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have hpc : pc = (thread Q L y).pc s :=
    Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  have fin := (final_late hp hX he).mpr hord
  have a := worker_final_count hp hX words hk hs (Frame5.noUbBefore_of_get hX he) lw
    (by rw [← hpc]; exact fin)
  have b := fcount hs (.bar 0)
  simp only [cls_bar0] at b
  exact b.symm.trans a

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarLoop -/

section

public section

/-! # A data lane with no more barrier-0 events is no later than a half-CTA rendezvous

The lane's count of barrier-0 events and its count of optional rendezvous (pc 2326) compare with
the rendezvous lane's (`hV`: the lane's fixed rendezvous are no more). Then its clock is no
later, equal only at the same site, or the lane has just passed the rescale decision of the
round of an optional rendezvous (`Lib.PostVisit`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.V5.Progress TcState

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The outcome: the lane `y` at `t` is no later than the lane `g` at its event `j` of pc `pc`,
and equal only at the site of the event with the same fixed count; or, at an optional rendezvous,
it is past the decision of its round. -/
@[expose]
public def LoopLe (Q : Params) (L : Launch) (X : Execution) (g j y t pc : Nat) : Prop :=
  (timeAt (scheduleV Q L) X y t ≤ timeAt (scheduleV Q L) X g j ∧
    (timeAt (scheduleV Q L) X y t = timeAt (scheduleV Q L) X g j →
      (∀ e, X.get (y, t) = some e → e.pc = pc) ∧
      ((X.tr g).take j).countP (Execution.isBarId 0) +
        ((X.tr y).take t).countP (fun e => e.pc == 2326) =
      ((X.tr y).take t).countP (Execution.isBarId 0) +
        ((X.tr g).take j).countP (fun e => e.pc == 2326))) ∨
  (pc = 2326 ∧ ((X.tr g).take j).countP (Execution.isBarId 0) +
        ((X.tr y).take t).countP (fun e => e.pc == 2326) =
      ((X.tr y).take t).countP (Execution.isBarId 0) +
        ((X.tr g).take j).countP (fun e => e.pc == 2326) ∧ Lib.PostVisit L X y t)

/-- The counts of a followed state, as counts of the prefix. -/
private theorem counts {Q L X y t s} (hs : V5.Frame.stateAt (thread Q L) X y t = some (some s)) :
    s.2 (.bar 0) = ((X.tr y).take t).countP (Execution.isBarId 0) ∧
      s.2 (.atPc 2326) = ((X.tr y).take t).countP (fun e => e.pc == 2326) := by
  refine ⟨?_, fcount hs (.atPc 2326)⟩
  simpa [cls_bar0] using fcount hs (.bar 0)

private theorem soft_ne_epi_BarLoop {Q L g w ent d n}
    (inv : (thread Q L g).inv (softState w ent d n)) :
    d.site ≠ .epilogue := by
  intro e
  have pl := state_role (Q := Q) (L := L) (g := g) (softState w ent d n)
  have hpc : (thread Q L g).pc (softState w ent d n) = 2565 := by
    change d.site.pc = _
    rw [e]; rfl
  rw [hpc] at pl
  obtain ⟨_, _, _, _, h⟩ := pl.epilogue (by omega) (by omega) inv
  cases h

/-- The comparison of any data lane's state with a Softmax state at a half-CTA rendezvous. -/
private theorem y_vs_soft {j t y w ent dg ng} {s : (thread Q L y).D}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hg : g < L.threads) (hy : y < L.threads) (nug : NoUbBefore X g j) (nuy : NoUbLane X y)
    (cta : y / L.block = g / L.block) (ly : y % L.block < 128) (hj : j ≤ (X.tr g).length)
    (hsg : V5.Frame.stateAt (thread Q L) X g j = some (some (softState w ent dg ng)))
    (siteE : dg.site = .bar20 ∨ dg.site = .bar21 ∨ dg.site = .bar22 ∨ dg.site = .bar23 ∨
      dg.site = .bar24)
    (ht : t ≤ (X.tr y).length) (hs : V5.Frame.stateAt (thread Q L) X y t = some (some s))
    (hV : ((X.tr y).take t).countP (Execution.isBarId 0) +
        ((X.tr g).take j).countP (fun e => e.pc == 2326) ≤
      ((X.tr g).take j).countP (Execution.isBarId 0) +
        ((X.tr y).take t).countP (fun e => e.pc == 2326)) :
    LoopLe Q L X g j y t dg.site.pc := by
  obtain ⟨cNg, cVg⟩ := counts hsg
  obtain ⟨cNy, cVy⟩ := counts hs
  have tg : timeAt (scheduleV Q L) X g j = Softmax.time dg := by
    rw [time_at hsg]; exact siteTime_soft
  have g1200 : 1200 ≤ Softmax.time dg := by
    rcases siteE with e | e | e | e | e <;>
      simp [Softmax.time, e, Softmax.Site.position, Lib.Slots.softmax, Lib.Slots.frame,
        Lib.Slots.stride] <;> omega
  have og := data_ordinal hp hX hj hsg nug
  obtain ⟨sh, nh⟩ := s
  change nh (.bar 0) = _ at cNy
  change nh (.atPc 2326) = _ at cVy
  change ng (.bar 0) = _ at cNg
  change ng (.atPc 2326) = _ at cVg
  rcases sh with st | ⟨r, d⟩
  · have s26 := (siteTime_startup (Q := Q) (L := L) (g := y) st nh).1
    left
    rw [time_at hs, tg]
    refine ⟨by omega, fun h => by omega⟩
  · rcases r with r | r
    swap
    · exact (no_stub hp hX ht hs).elim
    cases r with
    | dispatch w x => exact absurd (worker_warp hp hX ht hs).1 (by omega)
    | prologue wy =>
      rcases d with d | ⟨enty, d | ⟨u, d⟩⟩
      · have := siteTime_pro (Q := Q) (L := L) (g := y) (w := wy) (d := d) (n := nh)
        left
        rw [time_at hs, tg]
        refine ⟨by omega, fun h => by omega⟩
      · have oy := data_ordinal hp hX ht hs (nuy.before t)
        rw [cta] at oy
        have tbl := reached_table hf hy (nuy.before t) hs
        have tblg := reached_table hf hg nug hsg
        have ne := soft_ne_epi_BarLoop tbl.1
        have loopg : dg.i < ent.limit := by
          have := tblg.1.1.loop
          rcases siteE with e | e | e | e | e <;> exact this (by simp [e]) (by simp [e])
            (by simp [e]) (by simp [e])
        have lim : ent.limit = enty.limit := by
          rw [reached_limit hp hX hg hj hsg, reached_limit hp hX hy ht hs, cta]
        have bnd := tbl.1.1.bound
        have pos : Softmax.needsPrevious dg.site = true → 0 < dg.i :=
          shfl_previous hp hX hj hsg nug
        obtain ⟨sy, iy, vy⟩ := d
        obtain ⟨sg, ig, vg⟩ := dg
        have fc : Softmax.fixedCount ⟨sy, iy, vy⟩ ≤ Softmax.fixedCount ⟨sg, ig, vg⟩ := by
          omega
        rcases Softmax.soft_bar_cmp (by simpa using siteE) fc (fun h => absurd h ne)
          (by simpa [lim] using loopg) with ⟨l1, l2⟩ | ⟨c1, c2, c3, c4⟩
        · left
          rw [time_at hs, tg]
          refine ⟨l1, fun h => ?_⟩
          obtain ⟨e1, e2⟩ := l2 h
          subst e1; subst e2
          refine ⟨fun e he' => ?_, by simp only [Softmax.fixedCount] at *; omega⟩
          have := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he' hs (nuy.kind he')
          exact this
        · right
          subst c1
          have ipos : 0 < ig := pos (by simp [Softmax.needsPrevious])
          have hpc : Softmax.Site.pc sy = 2328 ∨ Softmax.Site.pc sy = 2329 ∨
              Softmax.Site.pc sy = 999 := by
            rcases c3 with rfl | rfl | rfl <;> simp [Softmax.Site.pc]
          refine ⟨rfl, by omega, ?_⟩
          exact Softmax.Export.post_visit hp hX nuy ht hpc
            ⟨wy, enty, ⟨sy, iy, vy⟩, nh, hs, rfl, rfl, rfl⟩ (c2 ▸ ipos)
      · exfalso
        have oy := epilogue_ordinal hp hX ht hs (nuy.before t)
        rw [cta] at oy
        have tblg := reached_table hf hg nug hsg
        have loopg : dg.i < ent.limit := by
          have := tblg.1.1.loop
          rcases siteE with e | e | e | e | e <;> exact this (by simp [e]) (by simp [e])
            (by simp [e]) (by simp [e])
        have lim : ent.limit = enty.limit := by
          rw [reached_limit hp hX hg hj hsg, reached_limit hp hX hy ht hs, cta]
        have far : Softmax.fixedCount ⟨.epilogue, enty.limit, {}⟩ ≥ 4 * enty.limit := by
          simp [Softmax.fixedCount, Softmax.syncPosition]
        have near : Softmax.fixedCount dg ≤ 4 * dg.i + 3 := by
          obtain ⟨sg, ig, vg⟩ := dg
          rcases siteE with e | e | e | e | e <;> simp only at e <;> subst e <;>
            simp [Softmax.fixedCount, Softmax.syncPosition]
        omega

/-- The comparison of any data lane's state with a prologue state at a rendezvous. -/
private theorem y_vs_pro {j t y w dg ng} {s : (thread Q L y).D}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hy : y < L.threads) (nug : NoUbBefore X g j) (nuy : NoUbLane X y)
    (cta : y / L.block = g / L.block) (ly : y % L.block < 128) (hj : j ≤ (X.tr g).length)
    (hsg : V5.Frame.stateAt (thread Q L) X g j = some (some (.inr ⟨.inl (.prologue w), .inl dg⟩,
        ng)))
    (sync : Prologue.preloadSync dg.site = true)
    (ht : t ≤ (X.tr y).length) (hs : V5.Frame.stateAt (thread Q L) X y t = some (some s))
    (hV : ((X.tr y).take t).countP (Execution.isBarId 0) +
        ((X.tr g).take j).countP (fun e => e.pc == 2326) ≤
      ((X.tr g).take j).countP (Execution.isBarId 0) +
        ((X.tr y).take t).countP (fun e => e.pc == 2326)) :
    LoopLe Q L X g j y t dg.site.pc := by
  obtain ⟨cNg, cVg⟩ := counts hsg
  obtain ⟨cNy, cVy⟩ := counts hs
  have pg := preload_ordinal hp hX hj hsg nug
  have clg := preload_clear hp hX hj hsg nug
  have tg : timeAt (scheduleV Q L) X g j = 100 + Prologue.allSites.idxOf dg.site := by
    rw [time_at hsg]; exact siteTime_pro_idx
  have gateg := pro_gate hp hX hg hj hsg nug
  have posg := pro_pos_le (preload_le_three Q L (g / L.block)) gateg sync
  obtain ⟨sh, nh⟩ := s
  change nh (.bar 0) = _ at cNy
  change nh (.atPc 2326) = _ at cVy
  change ng (.bar 0) = _ at cNg
  change ng (.atPc 2326) = _ at cVg
  rcases sh with st | ⟨r, d⟩
  · have s26 := (siteTime_startup (Q := Q) (L := L) (g := y) st nh).1
    left
    rw [time_at hs, tg]
    refine ⟨by omega, fun h => by omega⟩
  · rcases r with r | r
    swap
    · exact (no_stub hp hX ht hs).elim
    cases r with
    | dispatch w x => exact absurd (worker_warp hp hX ht hs).1 (by omega)
    | prologue wy =>
      rcases d with d | ⟨enty, d | ⟨u, d⟩⟩
      · have py := preload_ordinal hp hX ht hs (nuy.before t)
        have cly := preload_clear hp hX ht hs (nuy.before t)
        have gatey := pro_gate hp hX hy ht hs (nuy.before t)
        rw [cta] at gatey
        obtain ⟨c1, c2⟩ := pro_cmp (preload_le_three Q L (g / L.block)) gateg gatey sync (by
          rw [cta] at py; omega)
        left
        rw [time_at hs, tg, siteTime_pro_idx]
        refine ⟨by omega, fun h => ?_⟩
        have same := c2 (by omega)
        refine ⟨fun e he' => ?_, by rw [cta] at py; rw [same] at py; omega⟩
        have := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he' hs (nuy.kind he')
        rw [this]; exact congrArg Prologue.Site.pc same
      · exfalso
        have oy := data_ordinal hp hX ht hs (nuy.before t)
        have fx := soft_fixed_total hp hX ht hs (nuy.before t)
        rw [cta] at oy
        have clg' : ng (.atPc 2326) = 0 := clg
        omega
      · exfalso
        have oy := epilogue_ordinal hp hX ht hs (nuy.before t)
        rw [cta] at oy
        have far : Softmax.fixedCount ⟨.epilogue, enty.limit, {}⟩ ≥ 2 := by
          simp only [Softmax.fixedCount, Softmax.syncPosition]
          split <;> omega
        have clg' : ng (.atPc 2326) = 0 := clg
        omega

private theorem soft_bar_site (s : Softmax.Site) (h : s.pc ∈ BarRow.halfZeroSites)
    (hi : 574 < s.pc) : s = .bar20 ∨ s = .bar21 ∨ s = .bar22 ∨ s = .bar23 ∨ s = .bar24 := by
  revert h hi
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A data lane with no more fixed rendezvous than a half-CTA rendezvous is no later than it.**
The lane `y` at `t` has made no more barrier-zero events than the lane `g` before its event `j`,
counting the optional rendezvous aside (`hV`). -/
public theorem loop_cmp {j t y pc cnt md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hy : y < L.threads)
    (nuy : NoUbLane X y) (cta : y / L.block = g / L.block) (ly : y % L.block < 128)
    (he : X.get (g, j) = some ⟨pc, .bar 0 cnt md⟩) (hh : pc ∈ BarRow.halfZeroSites)
    (ht : t ≤ (X.tr y).length) (hal : TcAlive Q L X y t)
    (hV : ((X.tr y).take t).countP (Execution.isBarId 0) +
        ((X.tr g).take j).countP (fun e => e.pc == 2326) ≤
      ((X.tr g).take j).countP (Execution.isBarId 0) +
        ((X.tr y).take t).countP (fun e => e.pc == 2326)) :
    LoopLe Q L X g j y t pc := by
  have hg := V5.Frame.lt_of_get hX he
  have nug := Frame5.noUbBefore_of_get hX he
  have hj := (List.getElem?_eq_some_iff.mp he).1.le
  have clean : ∀ f, (⟨pc, .bar 0 cnt md⟩ : Event).kind ≠ .ub f := by simp
  have hh' := hh
  simp only [BarRow.halfZeroSites, List.mem_cons, List.not_mem_nil, or_false] at hh'
  obtain ⟨s, hs⟩ := alive_iff.1 hal
  by_cases pro : pc < 574
  · obtain ⟨st, hst, -⟩ := Frame5.good_stateU (J := fun _ _ => True)
      (fun g hg => thread_sound hp hg) hX he (fun _ f eq => clean f (congrArg Event.kind eq))
      ⟨control_tracked hp hX g j hg, fun _ _ => trivial⟩
    have pos := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hst clean
    change pc = _ at pos
    obtain ⟨w, d, n, rfl⟩ := (pos ▸ state_role st).prologue (by omega) pro
    change pc = d.site.pc at pos
    subst pos
    exact y_vs_pro hp hX hg hy nug nuy cta ly hj hst (sync_of_half hh) ht hs hV
  · obtain ⟨w, ent, d, n, hst, pc'⟩ :=
      at_site hp hX he clean (show 574 < pc by omega) (show pc < 2331 by omega)
    have pc2 : pc = d.site.pc := pc'
    have gt : 574 < d.site.pc := by omega
    have site := soft_bar_site d.site (pc2 ▸ hh) gt
    subst pc2
    exact y_vs_soft hp hX hf hg hy nug nuy cta ly hj hst site ht hs hV

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarSteps -/

section

public section

/-! # A lane blocked at a rendezvous of a named barrier steps

The clock facts of the barriers (`bar1_after`, `bar0_after`, `bar1_lag`) in the form the
progress tools ask for. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.V5.Progress
open PTX.V5.Descent (BarFinalArr)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The clock rises after a recorded barrier event, or the lane stops. -/
private theorem after_of {j} (hf : Follow Q L X) (hg : g < L.threads)
    (h : timeAt (scheduleV Q L) X g j < timeAt (scheduleV Q L) X g (j + 1)) {d}
    (hd : V5.Frame.stateAt (thread Q L) X g j = some (some d)) :
    (∃ d', V5.Frame.stateAt (thread Q L) X g (j + 1) = some (some d') ∧
      siteTime d < siteTime d') ∨ V5.Frame.stateAt (thread Q L) X g (j + 1) = none := by
  rcases h1 : V5.Frame.stateAt (thread Q L) X g (j + 1) with _ | _ | d'
  · exact .inr rfl
  · exact absurd h1 ((hf g hg (j + 1)).1)
  · refine .inl ⟨d', rfl, ?_⟩
    rw [time_at hd, time_at h1] at h
    exact h

/-- The lane is later than its state before its last event, a barrier event after which its
clock rises. -/
private theorem last_gt (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hpd : V5.Frame.Pending L X g) (hlen : 0 < (X.tr g).length) {e : Event}
    (hget : X.get (g, (X.tr g).length - 1) = some e)
    (h : timeAt (scheduleV Q L) X g ((X.tr g).length - 1) <
      timeAt (scheduleV Q L) X g ((X.tr g).length - 1 + 1)) :
    ∃ d, V5.Frame.stateAt (thread Q L) X g ((X.tr g).length - 1) = some (some d) ∧
      siteTime d < V5.Progress.threadTime (scheduleV Q L) X g := by
  obtain ⟨d, hd⟩ := V5.Frame.state_of_noUb (fun _ hg => thread_sound hp hg) hX
    (fun h k hh => (hf h hh k).1) (V5.Progress.safe_noUb (hs.2 X hX)) hget
  exact ⟨d, hd, V5.Progress.threadTime_after (M := scheduleV Q L) hlen hd
    (after_of hf hpd.1 h hd)⟩

/-- A lane no later than the state before the last event of a lane that is later is earlier. -/
private theorem lag_lt {y d} (hd : V5.Frame.stateAt (thread Q L) X g ((X.tr g).length - 1) =
      some (some d)) (hgt : siteTime d < V5.Progress.threadTime (scheduleV Q L) X g)
    (hle : threadTime (scheduleV Q L) X y ≤ timeAt (scheduleV Q L) X g ((X.tr g).length - 1)) :
    V5.Progress.threadTime (scheduleV Q L) X y < V5.Progress.threadTime (scheduleV Q L) X g := by
  rw [time_at hd] at hle
  omega

/-- A pending lane earlier than a blocked lane is an obligation of smaller rank. -/
private theorem low_of {y} (hnr : ¬ Step.Released L X g) (hpy : V5.Frame.Pending L X y)
    (hlt : V5.Progress.threadTime (scheduleV Q L) X y <
      V5.Progress.threadTime (scheduleV Q L) X g) :
    ∃ o', PTX.Descent.Obl L X o' ∧
      V5.Progress.rank (scheduleV Q L) X o' < V5.Progress.rank (scheduleV Q L) X (.thread g) := by
  refine ⟨.thread y, hpy, ?_⟩
  rw [V5.Progress.rank_unreleased hnr]
  have := V5.Progress.rank_lt_of_time_lt (M := scheduleV Q L) (Y := X) hlt
  omega

/-- A blocked lane that an execution with the same traces releases ranks lower there. -/
private theorem relY_of (hpd : V5.Frame.Pending L X g) (hlen : 0 < (X.tr g).length)
    (hnr : ¬ Step.Released L X g) {Y : Execution} (htr : Y.tr = X.tr)
    (hrel : Step.Released L Y g) :
    ∃ o', PTX.Descent.Obl L Y o' ∧
      V5.Progress.rank (scheduleV Q L) Y o' < V5.Progress.rank (scheduleV Q L) X (.thread g) := by
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  refine ⟨.thread g, ⟨hpd.1, fun hc => hne ?_, ?_⟩, ?_⟩
  · rw [← htr]; exact hc.1
  · rw [htr]; exact hpd.2.2
  · rw [V5.Progress.rank_released hrel, V5.Progress.rank_unreleased hnr,
      V5.Progress.threadTime_congr (congrFun htr g)]
    omega

/-- **A lane blocked at a rendezvous of barrier 1 steps**, given the group of the barrier: the
whole CTA arrives at the clock of the generation, and the lanes with fewer events are earlier. -/
public theorem bar1_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (nu : ∀ y, NoUbLane X y) {pc : Nat} {p : Finset Nat}
    (hG : NamedBar.Shape L none p 1) (hS : NamedBar.Sources L X none p 1)
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hlen : 0 < (X.tr g).length) (hlast : X.IsBarrier (g, (X.tr g).length - 1) 1 none pc) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar 1 none .sync⟩ := hlast
  obtain ⟨d, hd, hgt⟩ := last_gt hp hs hX hf hpd hlen hget (bar1_after hp hX hf words hget)
  refine V5.Progress.bar_sync_steps Lib.assumptions_step
    (fun Y hY hb => hs.2 Y hY (by unfold Unsafe; simp [hb])) hmax hpd hrel hlen hlast hG hS
    fun y hy _ hle => ?_
  have := bar1_lag hp hX hf words (NamedBar.cta_thread_lt (NamedBar.cta_lt hpd.1) hy)
    (nu _) hget hle
  exact ⟨this.1, lag_lt hd hgt this.2⟩

/-- **A lane blocked at a startup rendezvous steps**, given the group of the barrier. -/
public theorem bar0_early_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X)
    (nu : ∀ y, NoUbLane X y) {D : Finset Nat} {cD : Option Nat} {nD : Nat}
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    (hS : NamedBar.PhSources L X D cD 2 0) {p : Finset Nat} (hG : NamedBar.Shape L none p 0)
    {pc : Nat} (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hlen : 0 < (X.tr g).length) (hlast : X.IsBarrier (g, (X.tr g).length - 1) 0 none pc)
    (hgp : g % L.block / 32 ∈ p)
    (hcnt : ∀ y j pc' cnt' md, y < L.threads → y / L.block = g / L.block →
      y % L.block / 32 ∈ p → X.get (y, j) = some ⟨pc', .bar 0 cnt' md⟩ →
      ((X.tr y).take j).countP (Execution.isBarId 0) =
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId 0) → cnt' = none)
    (hlt : ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId 0) < 2) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar 0 none .sync⟩ := hlast
  obtain ⟨d, hd, hgt⟩ := last_gt hp hs hX hf hpd hlen hget (bar0_after hp hX hf hget)
  refine barPhased_stepsW Lib.assumptions_step
    (fun Y hY hb => hs.2 Y hY (by unfold Unsafe; simp [hb])) hD hcard hnD hcD hS hG hmax hpd.1
    hlast hgp (fun w _ => Or.inr hlt) hcnt (fun y hy hc _ hle => ?_)
    (fun Y _ htr hrY => relY_of hpd hlen hrel htr hrY)
  have := bar0_early_lag hp hX hf hget hlt hy (nu y) hle
  exact low_of hrel (V5.Progress.pending_of_noExit hX hpd.1 (List.ne_nil_of_length_pos hlen) hy
    (by rw [hc]) this.1) (lag_lt hd hgt this.2)

/-- **A lane blocked at the last generation of barrier 0 steps**, given the group of the barrier
and that the lanes of a warp agree on the ordinal of their last-generation arrival. -/
public theorem bar0_final_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (nu : ∀ y, NoUbLane X y) {D : Finset Nat} {cD : Option Nat} {nD : Nat}
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    (hS : NamedBar.PhSources L X D cD 2 0)
    (hG : NamedBar.Shape L none (Finset.range (CtaBarrier.warps L.block)) 0) {pc : Nat}
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hlen : 0 < (X.tr g).length) (hlast : X.IsBarrier (g, (X.tr g).length - 1) 0 none pc)
    (hord : 2 ≤ ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId 0))
    (hlock : ∀ y y' j j', y < L.threads → y' < L.threads → y / L.block = g / L.block →
      y' / L.block = g / L.block → y % L.block / 32 = y' % L.block / 32 →
      BarFinalArr X 0 2 y j → BarFinalArr X 0 2 y' j' →
      ((X.tr y).take j).countP (Execution.isBarId 0) =
        ((X.tr y').take j').countP (Execution.isBarId 0)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar 0 none .sync⟩ := hlast
  obtain ⟨d, hd, hgt⟩ := last_gt hp hs hX hf hpd hlen hget (bar0_after hp hX hf hget)
  refine barFinal_stepsW Lib.assumptions_step
    (fun Y hY hb => hs.2 Y hY (by unfold Unsafe; simp [hb])) hD hcard hnD hcD hS hG hmax hpd.1
    hlast hord (fun j h' => final_one hp hX hget hord h') hlock (fun y hy hc hno => ?_)
    (fun Y _ htr hrY => relY_of hpd hlen hrel htr hrY)
  have := bar0_final_lag hp hX hf words hget hord hy (nu y) hno
  exact low_of hrel (V5.Progress.pending_of_noExit hX hpd.1 (List.ne_nil_of_length_pos hlen) hy
    (by rw [hc]) this.1) (lag_lt hd hgt this.2)

/-- **A lane blocked at a loop rendezvous of barrier 0 steps**, given the group of the barrier and
the lag of the data lanes with no more events. -/
public theorem bar0_loop_steps (hp : Pre Q L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hf : Follow Q L X)
    {D : Finset Nat} {nD : Nat} (hD : D ⊆ Finset.range (CtaBarrier.warps L.block))
    (hcard : D.card = nD) (hnD : nD ≠ CtaBarrier.warps L.block)
    (hcD : CtaBarrier.target L.block (some 128) = .ok nD)
    (hS : NamedBar.PhSources L X D (some 128) 2 0) (hG : NamedBar.Shape L (some 128) D 0)
    {pc : Nat} (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hlen : 0 < (X.tr g).length)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) 0 (some 128) pc)
    (hgp : g % L.block / 32 ∈ D)
    (hcnt : ∀ y j pc' cnt' md, y < L.threads → y / L.block = g / L.block →
      y % L.block / 32 ∈ D → X.get (y, j) = some ⟨pc', .bar 0 cnt' md⟩ →
      ((X.tr y).take j).countP (Execution.isBarId 0) =
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId 0) → cnt' = some 128)
    (hlag : ∀ y, y < L.threads → y / L.block = g / L.block → y % L.block / 32 ∈ D →
      (X.tr y).countP (Execution.isBarId 0) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId 0) →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
        threadTime (scheduleV Q L) X y ≤ timeAt (scheduleV Q L) X g ((X.tr g).length - 1)) :
    V5.Progress.Steps (scheduleV Q L) m X (.thread g) := by
  have hX := hmax.1
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar 0 (some 128) .sync⟩ := hlast
  obtain ⟨d, hd, hgt⟩ := last_gt hp hs hX hf hpd hlen hget (bar0_after hp hX hf hget)
  refine barPhased_stepsW Lib.assumptions_step
    (fun Y hY hb => hs.2 Y hY (by unfold Unsafe; simp [hb])) hD hcard hnD hcD hS hG hmax hpd.1
    hlast hgp (fun w hw => Or.inl hw) hcnt (fun y hy hc hw hle => ?_)
    (fun Y _ htr hrY => relY_of hpd hlen hrel htr hrY)
  have := hlag y hy hc hw hle
  exact low_of hrel (V5.Progress.pending_of_noExit hX hpd.1 (List.ne_nil_of_length_pos hlen) hy
    (by rw [hc]) this.1) (lag_lt hd hgt this.2)

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

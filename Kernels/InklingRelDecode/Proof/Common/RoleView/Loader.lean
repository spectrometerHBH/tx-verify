-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Loader.Machine
public import Kernels.InklingRelDecode.Proof.Loader.Inputs
public import Kernels.InklingRelDecode.Proof.Loader.Ref
public import Kernels.InklingRelDecode.Proof.Loader.PageRef
public import Kernels.InklingRelDecode.Proof.Loader.PollCount
public import Kernels.InklingRelDecode.Proof.Loader.Facts.Election
public import Kernels.InklingRelDecode.Proof.Loader.ElectBalance
public import Kernels.InklingRelDecode.Proof.Loader.CopyPend
public import Kernels.InklingRelDecode.Proof.Loader.Time
public import Kernels.InklingRelDecode.Proof.Loader.Producer
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.Occurs
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.Block
public import Kernels.InklingRelDecode.Proof.Lib.RoleWord
public import Kernels.InklingRelDecode.Proof.Lib.Rounds
public import Kernels.InklingRelDecode.Proof.Lib.Slots
public import Lemmas.Flow.PollRounds
public import Lemmas.Flow.ElectLead
public import Lemmas.Order.ElectOrdinal
import Kernels.InklingRelDecode.Proof.Common.Roles
import Kernels.InklingRelDecode.Proof.Common.BarPc
import Kernels.InklingRelDecode.Proof.Common.WorkerBar
import Kernels.InklingRelDecode.Proof.Common.Where
import Kernels.InklingRelDecode.Proof.Common.WorkerEvent
import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
import Kernels.InklingRelDecode.Proof.Common.WorkerDeadline
import Kernels.InklingRelDecode.Proof.Common.History
import Kernels.InklingRelDecode.Proof.Common.PrologueEvent
import Kernels.InklingRelDecode.Proof.Common.FollowControl
import Kernels.InklingRelDecode.Proof.Common.RankOrder
import Kernels.InklingRelDecode.Proof.Common.NextState
import Kernels.InklingRelDecode.Proof.Common.EndTime
import Kernels.InklingRelDecode.Proof.Common.ClsBuild
import Kernels.InklingRelDecode.Proof.Common.DataOrdinal
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import all Kernels.InklingRelDecode.Proof.Common.Time
import Kernels.InklingRelDecode.Proof.Common.Sound

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.Flow PTX.Frame

private theorem mma_not_loader_pc (s : Mma.Site) : ¬ (2344 ≤ s.pc ∧ s.pc < 2422) := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem loader_at2344 {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (h : (thread Q L g).pc σ = 2344) :
    ∃ w x r d n, σ = workerState w x (.loader r) d n ∧ d.site ≠ .dispatch := by
  obtain ⟨s0, n⟩ := σ
  rcases s0 with st | ⟨r, s⟩
  · exfalso
    simp [Code.gatedExit_none] at inv
    change st.site.pc = 2344 at h
    obtain ⟨site, tm, x, w⟩ := st
    cases site <;> simp [Startup.enterOf, Startup.Site.pc] at inv h
  · rcases r with r | r
    · cases r with
      | prologue w =>
        exfalso
        rcases s with d | ⟨e, d | ⟨u, d⟩⟩
        · have := d.site.pc_range
          change d.site.pc = 2344 at h
          omega
        · have := d.site.pc_range
          change d.site.pc = 2344 at h
          rcases this with h' | h'
          · omega
          · rw [h'] at h; revert h; decide
        · have := d.site.pc_range
          change d.site.pc = 2344 at h
          omega
      | dispatch w x =>
        rcases s with ⟨d, i⟩ | ⟨r, d⟩
        · exfalso
          have := inv
          simp [workerEntry] at this
          change d.pc = 2344 at h
          cases d <;> simp [Dispatch.Site.pc] at h this
        · cases r with
          | loader r =>
            refine ⟨w, x, r, d, n, rfl, fun hd => ?_⟩
            have := inv
            simp [workerBack, hd] at this
          | mma r =>
            exfalso
            change d.site.pc = 2344 at h
            generalize d.site = z at h
            revert h; cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · exact (no_stub hp hX hk.le hs).elim

public section

def AtLoader (Q : Params) (L : Launch) (X : Execution) (g k : Nat) (d : Loader.D) : Prop :=
  ∃ w x r n, Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.loader r) d n))

theorem loader_occ_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 6) (he : Occurs L X g k e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ (w : Value) (rest : Nat → Value) (d : Loader.D) (t : TState) (ins : Instr)
      (o : Option TState),
      (Loader.code L g w (Loader.inputs Q L g rest)).AtD d t ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      pollRound 2374 ((X.tr g).take k) =
        Loader.polls (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      Loader.PageRef (Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x)) d ∧
      Loader.inputs Q L g rest 1949 = Value.ptr 64 true (PtrTarget.param (param "1")) 0 := by
  obtain ⟨w, x, d, t, ins, o, hat, hpc, hc, fire, hr, hq, pg⟩ :=
    loader_occ hp hX hF hg he hu hl hh
  exact ⟨w, dispatchRegs Q L g w x, d, t, ins, o, hat, hpc, hc, fire, hr, hq, pg, rfl⟩

theorem loader_event_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 6) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ (w : Value) (rest : Nat → Value) (d : Loader.D) (t : TState) (ins : Instr)
      (o : Option TState),
      (Loader.code L g w (Loader.inputs Q L g rest)).AtD d t ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      pollRound 2374 ((X.tr g).take k) =
        Loader.polls (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      Loader.PageRef (Lib.PageAt Q ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x)) d ∧
      Loader.inputs Q L g rest 1949 = Value.ptr 64 true (PtrTarget.param (param "1")) 0 :=
  loader_occ_view hp hX hF hg (.inl he) hu hl hh

theorem loader_warp_of_range {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422) : g % L.block / 32 = 6 := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hf he hu hl (by omega) (by omega)
  cases r with
  | loader => exact inv.1
  | mma =>
    have ep := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    change e.pc = d.site.pc at ep
    exact (mma_not_loader_pc d.site (by rw [← ep]; omega)).elim

theorem loader_not_prologue {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 27 < e.pc) (hh : e.pc < 574) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := prologue_event hp hX hf he hu hl hh
  omega

theorem loader_fired_no_follow {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ (w : Value) (rest : Nat → Value) (d : Loader.D) (t : TState) (ins : Instr)
      (o : Option TState),
      (Loader.code L g w (Loader.inputs Q L g rest)).AtD d t ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.inputs Q L g rest 1949 = Value.ptr 64 true (PtrTarget.param (param "1")) 0 := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨s, hs, _⟩ := Frame.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have ep := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨w, v, r, d, n, rfl⟩ := (ep ▸ state_role s).worker hl (by omega) (by omega)
  cases r with
  | mma =>
    change e.pc = d.site.pc at ep
    exact (mma_not_loader_pc d.site (by rw [← ep]; omega)).elim
  | loader =>
    obtain ⟨t, ins, o, ht, _, hc, fire⟩ := Frame.fired_siteU (fun g hg => thread_sound hp hg)
      hX he hs hu
    exact ⟨w, dispatchRegs Q L g w v, d, t, ins, o, ht, ep, hc, fire, rfl⟩

@[expose] def isWinnerEv (L : Launch) (g : Nat) (ev : Event) : Bool :=
  match ev.kind with | .elect _ _ ld => ld == laneOf L g | _ => false

theorem loader_balance_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422) :
    ∃ d : Loader.D, e.pc = d.site.pc ∧
      ((X.tr g).take k).countP isElectEv + Loader.owed d.site =
        4 * pollRound 2374 ((X.tr g).take k) ∧
      ((X.tr g).take k).countP Loader.tensorEv + d.site.pend =
        2 * ((X.tr g).take k).countP (isWinnerEv L g) := by
  obtain ⟨w, x, r, d, n, hs, hpc⟩ := loader_state hp hX hf he hu hl hh
  have hg := Frame.lt_of_get hX he
  have nuB := Frame.noUbBefore_of_get hX he
  have bal := loader_balance hp hX hf hg warp nuB hs
  have cop := loader_copies hp hX hf hg warp nuB hs
  have c1 : n .elect = ((X.tr g).take k).countP isElectEv := fcount hs _
  have c2 : n (.poll 2374) = pollRound 2374 ((X.tr g).take k) := fcount hs _
  have c3 : n .copy = ((X.tr g).take k).countP Loader.tensorEv := fcount hs .copy
  have c4 : n (.winner (laneOf L g)) =
      ((X.tr g).take k).countP (isWinnerEv L g) :=
    (fcount hs (.winner (laneOf L g))).trans (List.countP_congr fun ev _ => by
      cases ev.kind <;> rfl)
  rw [c1, c2] at bal
  rw [c3, c4] at cop
  exact ⟨d, hpc, bal, cop⟩

theorem loader_elect_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2557) (hne : e.pc ≠ 2422) :
    ∃ (d : Loader.D) (t : TState) (ins : Instr) (o : Option TState),
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
      ((X.tr g).take k).countP isElectEv + Loader.owed d.site =
        4 * pollRound 2374 ((X.tr g).take k) := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hf he hu hl hh hne
  cases r with
  | mma =>
    have other : g % L.block / 32 = 7 := inv.1
    omega
  | loader =>
    obtain ⟨t, ins, o, _, _, hc, fire⟩ := Frame.fired_siteU (fun g hg => thread_sound hp hg)
      hX he hs hu
    have bal := loader_balance hp hX hf (Frame.lt_of_get hX he) warp
      (Frame.noUbBefore_of_get hX he) hs
    have cn : n .elect = ((X.tr g).take k).countP isElectEv := fcount hs _
    have cr : n (.poll 2374) = pollRound 2374 ((X.tr g).take k) := fcount hs _
    rw [cn, cr] at bal
    exact ⟨d, t, ins, o, hc, fire, inv.2.1, bal⟩

theorem loader_elected_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422)
    (hwon : ∀ s : Loader.Site, s.pc = e.pc → s.won = true)
    (hpred : ∀ {s s' : Loader.D} {ev : Event},
      Loader.next L g s ev = some (some s') → s'.site.won = true →
      s.site.won = true ∨ ∃ mask inst, ev.kind = .elect mask inst (laneOf L g)) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  obtain ⟨w, x, r, d, n, hs, hd⟩ := loader_state hp hX hf he hu hl hh
  let I := fun (s : Loader.D) (nm : Cls → Nat) =>
    s.site.won = true → 0 < nm (.winner (laneOf L g))
  have hh' := loader_history hp hX hf (Frame.lt_of_get hX he) I
    (fun _ h => by cases h) (fun s n ev s' _ h hn hw => by
      rcases hpred hn hw with hold | ⟨mask, inst, hwin⟩
      · exact Nat.lt_of_lt_of_le (h hold) (Nat.le_add_right ..)
      · simp only [Code.bump, cls, hwin, beq_self_eq_true, ↓reduceIte]
        omega) (Frame.noUbBefore_of_get hX he) hs
  exact elected_of_count hs (hh' (hwon d.site hd.symm))

theorem loader_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2344 ≤ e.pc ∧ e.pc < 2422) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Loader.D, d.site ≠ .dispatch → d.site.pc = e.pc →
      ∃ d', Loader.next L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (Frame.lt_of_get hX he) nu hs).1
  have role : ∃ w x r d n, σ = workerState w x (.loader r) d n ∧ d.site ≠ .dispatch := by
    by_cases h : e.pc = 2344
    · exact loader_at2344 hp hX hs hk inv (pc ▸ h)
    · obtain ⟨w, x, r, d, n, hs', hj⟩ := worker_event hp hX hf he hu (by omega) (by omega)
        (by omega)
      obtain rfl : σ = workerState w x r d n :=
        Option.some.inj (Option.some.inj (hs.symm.trans hs'))
      cases r with
      | mma r =>
        exfalso
        change e.pc = d.site.pc at pc
        exact mma_not_loader_pc d.site (by rw [← pc]; exact ⟨hr.1, hr.2⟩)
      | loader r =>
        refine ⟨w, x, r, d, n, rfl, fun hd => ?_⟩
        have := inv
        simp [workerBack, hd] at this
  obtain ⟨w, x, r, d, n, rfl, hx⟩ := role
  have step := Frame.stateAt_succ (C := thread Q L) (X := X) (show (X.tr g)[k]? = some e from he)
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw'⟩ := hstep d hx pc.symm
  simp only [workerState, thread, Code.roleThread, Code.counted, Code.toMachine, Code.glue,
    workerCode, Code.loopGlue, workerFrag, workerBack, Code.backEnter, Code.withStubs, frag,
    Loader.code, hd', Option.map_some, Option.bind_some] at step
  by_cases hd : d'.site = .dispatch
  · simp only [hd, ↓reduceIte] at step
    have en : (Dispatch.code L g (startRegs Q L g w x) x 0).enter (workerFrag Q L g w x)
        workerEntry ⟨.head, r + 1⟩ = .inl ⟨.head, r + 1⟩ := Code.enter_none rfl
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
        (by show ¬ isWarpAt Dispatch.Site.head.pc = true; decide +kernel))
  · simp only [hd, ↓reduceIte] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw' (collAt_iff_warp.mp h2))

theorem loader_packet_visit {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (warp : g % L.block / 32 = 6) (he : X.get (g, k) = some e) (nu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422)
    (hinfo : ∀ s : Loader.Site, s.pc = e.pc →
      (s = .arrive ∨ ∃ p b, s = .copy p b)) :
    (e.pc = 2378 → laneOf L g = 0) ∧
    ∃ d : Loader.D, AtLoader Q L X g k d ∧ e.pc = d.site.pc ∧
      (d.site = .arrive ∨ ∃ p b, d.site = .copy p b) ∧
      d.counter = b32 (Iface.preloadCount Q L (g / L.block) +
        pollRound 2374 ((X.tr g).take k) - 1) ∧
      d.limit = b32 (Lib.blocksOf Q L (g / L.block)) := by
  obtain ⟨w, x, r, d, n, hs, hi⟩ := worker_event hp hX hf he nu hl (by omega) (by omega)
  cases r with
  | mma =>
    have wrong : g % L.block / 32 = 7 := hi.1
    omega
  | loader call =>
    obtain ⟨_, hr, hct, _⟩ := hi
    have inv := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX he) hs).1
    have good : d.site = .arrive → laneOf L g = 0 := inv.1
    have atpc := event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
    change e.pc = d.site.pc at atpc
    have pack := hinfo d.site atpc.symm
    obtain ⟨s, i, v, a, b⟩ := d
    change s = .arrive ∨ ∃ p b, s = .copy p b at pack
    obtain ⟨j, lo, hi', rfl, rfl⟩ :=
      Loader.ref_loop hr (by rcases pack with rfl | ⟨_, _, rfl⟩ <;> rfl)
    have hn := Lib.iter_range hp (lt_of_get hX he)
    change iterCount Q L (g / L.block) < 2 ^ 31 at hn
    have bitsj : (Loader.bits (b32 j)).toNat = j := by
      rw [Loader.bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have count := (fcount hs (.poll 2374)).symm.trans hct
    change pollRound 2374 _ = Loader.polls _ _ _ at count
    have num : pollRound 2374 ((X.tr g).take k) = j - Iface.preloadCount Q L (g / L.block) + 1 := by
      rcases pack with rfl | ⟨_, _, rfl⟩ <;> simpa only [Loader.polls, bitsj] using count
    constructor
    · intro eq
      apply good
      rcases pack with rfl | ⟨p, b', rfl⟩
      · rfl
      · rw [eq] at atpc
        have neq : ∀ (u : Fin 4) (v : Bool), 2378 ≠ (Loader.Site.copy u v).pc := by decide
        exact False.elim (neq p b' atpc)
    · refine ⟨⟨s, b32 j, b32 (Lib.blocksOf Q L (g / L.block)), a, b⟩,
        ⟨w, x, call, n, hs⟩, atpc, pack, ?_, rfl⟩
      rw [show Iface.preloadCount Q L (g / L.block) + pollRound 2374 ((X.tr g).take k) - 1 = j by
        omega]

theorem loader_unique_by_rank {Q L m X g j k e v d1 d2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (first : X.get (g, j) = some e) (last : X.get (g, k) = some v)
    (ec : e.counts) (vc : v.counts)
    (h1 : AtLoader Q L X g j d1) (h2 : AtLoader Q L X g k d2)
    (hd1 : d1.site = .arrive ∨ ∃ p b, d1.site = .copy p b)
    (hd2 : d2.site = .arrive ∨ ∃ p b, d2.site = .copy p b)
    (heq : Loader.iterationsLeft d1.counter d1.limit = Loader.iterationsLeft d2.counter d2.limit)
    (hpos : d1.site.position = d2.site.position) : j = k := by
  obtain ⟨w1, x1, r1, n1, fst⟩ := h1
  obtain ⟨w2, x2, r2, n2, snd⟩ := h2
  have eq : threadRank (Q := Q) (L := L) (g := g) (workerState w1 x1 (.loader r1) d1 n1) =
      threadRank (Q := Q) (L := L) (g := g) (workerState w2 x2 (.loader r2) d2 n2) := by
    obtain ⟨s1, i1, l1, a1, b1⟩ := d1
    obtain ⟨s2, i2, l2, a2, b2⟩ := d2
    dsimp only at hd1 hd2 heq hpos
    have rk1 : threadRank (Q := Q) (L := L) (g := g)
        (workerState w1 x1 (.loader r1) ⟨s1, i1, l1, a1, b1⟩ n1) =
        8 + (22 * Loader.iterationsLeft i1 l1 + (21 - s1.position)) := by
      rcases hd1 with rfl | ⟨_, _, rfl⟩ <;> rfl
    have rk2 : threadRank (Q := Q) (L := L) (g := g)
        (workerState w2 x2 (.loader r2) ⟨s2, i2, l2, a2, b2⟩ n2) =
        8 + (22 * Loader.iterationsLeft i2 l2 + (21 - s2.position)) := by
      rcases hd2 with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [rk1, rk2, heq, hpos]
  rcases lt_trichotomy j k with lt | hjk | gt
  · exact (eq.not_gt (later_rank hp hX hf words first ec fst lt
      (List.getElem?_eq_some_iff.mp last).1.le snd)).elim
  · exact hjk
  · exact (eq.not_lt (later_rank hp hX hf words last vc snd gt
      (List.getElem?_eq_some_iff.mp first).1.le fst)).elim

theorem loader_deadline_view {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (hg : g < L.threads)
    (warp : g % L.block / 32 = 6) {B : Nat} (hB : 284 < B)
    (P : Loader.D → Prop) (hPinit : P ({} : Loader.D))
    (hPtime : ∀ d, P d → Loader.time d ≤ B)
    (hstep : ∀ d k e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      P d → AtLoader Q L X g k d →
      Loader.Ref (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d →
      (Loader.time d = B → False) ∧
      ∀ d', Loader.next L g d e = some (some d') → P d' ∧ d'.site ≠ .dispatch) :
    Sched.threadTime (schedule Q L) X g ≤ B ∧ ∀ k p, X.get (g, k) ≠ some ⟨p, .exit⟩ := by
  apply worker_deadline hp hX words (hu.worker (by omega)) hg (.inl warp) hB
    P (fun _ => False) (fun _ => hPinit) (by omega) hPtime (fun _ => False.elim)
  · intro w x call d n k e he hs old eq
    have nu (f : Fault) : e.kind ≠ .ub f := by
      obtain ⟨pc, kd⟩ := e; rintro rfl; exact (hu.worker (by omega)).kind he _ rfl
    obtain ⟨_, ref, _, _⟩ := (reached_table hf hg (noUbBefore_of_get hX he) hs).2
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ ref).1 eq
  · intros; contradiction
  · intro w x call d n k e dn he hs nu old step
    obtain ⟨_, ref, _, _⟩ := (reached_table hf hg (noUbBefore_of_get hX he) hs).2
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ ref).2 dn step
  · intros; contradiction

theorem atLoader_fired_info {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hat : AtLoader Q L X g k d) (nu : ∀ f, e.kind ≠ .ub f) :
    e.pc = d.site.pc ∧
    pollRound 2374 ((X.tr g).take k) =
      Loader.polls (Iface.preloadCount Q L (g / L.block)) (Lib.blocksOf Q L (g / L.block)) d ∧
    ∃ (w : Value) (rest : Nat → Value) (t : TState) (ins : Instr) (o : Option TState),
      (Loader.code L g w (Loader.inputs Q L g rest)).AtD d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      Loader.inputs Q L g rest 1949 = Value.ptr 64 true (PtrTarget.param (param "1")) 0 := by
  obtain ⟨w, x, call, n, hs⟩ := hat
  have count := (reached_table hf (lt_of_get hX he) (noUbBefore_of_get hX he) hs).2
  obtain ⟨_, _, ord, _⟩ := count
  have p := event_pcU (fun g hg => thread_sound hp hg) hX he hs nu
  obtain ⟨t, ins, o, hat', _, hc, fire⟩ := fired_siteU (fun g hg => thread_sound hp hg) hX he hs nu
  have hc' := (fcount hs (.poll 2374)).symm.trans ord
  exact ⟨p, hc', w, dispatchRegs Q L g w x, t, ins, o, hat', hc, fire, rfl⟩

theorem loader_next_empty_wait {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : Sched.NextEv L kernel Assumptions.all m X g ⟨2374, .wait l q ok ac sc⟩) :
    let block := Iface.preloadCount Q L (g / L.block) + pollRound 2374 (X.tr g)
    block < Lib.blocksOf Q L (g / L.block) ∧
      Sched.threadTime (schedule Q L) X g = Lib.Slots.emptyWait block := by
  obtain ⟨s, hs, inv, pc, _⟩ := next_state hp hf hn (fun _ => nofun)
  change 2374 = _ at pc
  obtain ⟨w, x, r, d, n, rfl⟩ := (pc ▸ state_role s).worker (by decide : 2344 < 2374)
    (by decide) (by decide)
  cases r with
  | mma =>
    change 2374 = d.site.pc at pc
    exact (mma_not_loader_pc d.site (by rw [← pc]; omega)).elim
  | loader =>
    obtain ⟨_, ref, ord, _⟩ := inv.2
    obtain ⟨site, i, limit, a, b⟩ := d
    have only (s : Loader.Site) : 2374 = s.pc → s = .poll := by
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    obtain rfl := only site pc
    obtain ⟨j, low, high, word, _⟩ := Loader.ref_loop ref (by rfl)
    have hlim := Lib.blocksOf_lt hp hn.lt
    change j < Lib.blocksOf Q L (g / L.block) at high
    change i = _ at word
    subst i
    have bits : (Loader.bits (Proof.b32 j)).toNat = j := by
      rw [Loader.bits_b32 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have counted := fcount hs (.poll 2374)
    change n (.poll 2374) = pollRound 2374 ((X.tr g).take (X.tr g).length) at counted
    rw [List.take_length] at counted
    change n (.poll 2374) = (Loader.bits (Proof.b32 j)).toNat - _ at ord
    rw [bits, counted] at ord
    have index : Iface.preloadCount Q L (g / L.block) + pollRound 2374 (X.tr g) = j := by omega
    dsimp only
    rw [index]
    refine ⟨high, ?_⟩
    rw [loader_end hs, Loader.poll_time, bits]
    rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Epilogue.Control.Machine
public import Kernels.InklingRelDecode.Proof.Epilogue.Ledger
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.Occurs
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Lib.Block
public import Kernels.InklingRelDecode.Proof.Lib.SoftLane
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Common.Roles
import Kernels.InklingRelDecode.Proof.Common.BarPc
import Kernels.InklingRelDecode.Proof.Common.Where
import Kernels.InklingRelDecode.Proof.Common.WorkerEvent
import Kernels.InklingRelDecode.Proof.Common.ClsBuild
import Kernels.InklingRelDecode.Proof.Common.Data
import Kernels.InklingRelDecode.Proof.Common.DataOrdinal
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Kernels.InklingRelDecode.Proof.Common.LaunchRounds
import Kernels.InklingRelDecode.Proof.Common.FollowControl
import Kernels.InklingRelDecode.Proof.Common.RankOrder
import Kernels.InklingRelDecode.Proof.Common.EpilogueEvent
import Kernels.InklingRelDecode.Proof.Common.EpiPrev
import Kernels.InklingRelDecode.Proof.Common.NextState
import Kernels.InklingRelDecode.Proof.Common.EndTime
import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
import all Kernels.InklingRelDecode.Proof.Common.Time
import Kernels.InklingRelDecode.Proof.Common.Sound
import Lemmas.Kernel.Safety.TableU

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.Flow PTX.Frame

private theorem epi_exit_shape {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (lane : g % L.block < 128) (hk : k ≤ (X.tr g).length) {s : (thread Q L g).D}
    (hs : stateAt (thread Q L) X g k = some (some s)) (hpc : (thread Q L g).pc s = 2855) :
    ∃ w ent d n, s = epiState w ent d n ∧ d.site = Epilogue.Site.exit := by
  obtain ⟨σ, n⟩ := s
  rcases σ with ⟨st, tm, x, w⟩ | ⟨r, sub⟩
  · exfalso
    change st.pc = 2855 at hpc
    revert hpc
    cases st <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases sub with s | ⟨e, s | ⟨⟨⟩, s⟩⟩
        · exfalso
          have range := s.site.pc_range
          change s.site.pc = 2855 at hpc
          omega
        · exfalso
          have range := s.site.pc_range
          change s.site.pc = 2855 at hpc
          rcases range with h | h
          · omega
          · rw [h] at hpc
            exact absurd hpc (by decide)
        · refine ⟨w, e, s, n, rfl, ?_⟩
          obtain ⟨site, v⟩ := s
          change site.pc = 2855 at hpc
          change site = Epilogue.Site.exit
          cases site <;> first | rfl | (exfalso; revert hpc; decide) |
            (simp only [Epilogue.Site.pc, Epilogue.storePc] at hpc; omega)
      | dispatch w x =>
        exfalso
        have := (worker_warp hp hX hk hs).1
        omega
    · exact (no_stub hp hX hk hs).elim

public section

def AtEpilogue (Q : Params) (L : Launch) (X : Execution) (g k : Nat)
    (ent : Epilogue.Control.Entry) (d : Epilogue.Control.D) : Prop :=
  ∃ w e n, ent = epiEntry e (g % L.block) ∧
    Frame.stateAt (thread Q L) X g k = some (some (epiState w e d n))

theorem epilogue_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2565 ≤ e.pc ∧ e.pc < 2853) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ (ent : Epilogue.Control.Entry) (d : Epilogue.Control.D), d.site.pc = e.pc →
      ∃ d', Epilogue.Control.next ent L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have inv := (reached_table hf (Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, ent, d, n, rfl⟩ := (state_role σ).epilogue (by omega) (by omega) inv
  have step := Frame.stateAt_succ (C := thread Q L) (X := X) (show (X.tr g)[k]? = some e from he)
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw⟩ := hstep (epiEntry ent (g % L.block)) d pc.symm
  simp only [epiState, thread, Code.roleThread, Code.counted, Code.toMachine, Code.glue, hd',
    Option.map_some, Option.bind_some] at step
  exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
    (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

theorem epilogue_final_first {Q L m X g k obj p ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g, k) = some ⟨2565, .wait obj p ok ac sc⟩)
    (honly : ∀ s : Epilogue.Site, s ≠ .wait → s.pc ≠ 2565) :
    pollRound 2565 ((X.tr g).take k) = 0 := by
  have wait_rank : ∀ {k' obj' p' ok' ac' sc'},
      X.get (g, k') = some ⟨2565, .wait obj' p' ok' ac' sc'⟩ →
      ∃ d, stateAt (thread Q L) X g k' = some (some d) ∧ threadRank d = 75 := by
    intro k' obj' p' ok' ac' sc' get'
    have hg := lt_of_get hX get'
    obtain ⟨s, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
      hX get' (by simp) ⟨control_tracked hp hX g k' hg, fun _ _ => trivial⟩
    have pc := event_pcU (fun g hg => thread_sound hp hg) hX get' hs (by simp)
    have inv := (reached_table hf hg (noUbBefore_of_get hX get') hs).1
    obtain ⟨w, ent, d, n, rfl⟩ := (pc ▸ state_role s).epilogue (by decide : 2565 ≤ 2565)
      (by decide : 2565 < 2853) inv
    obtain ⟨site, v⟩ := d
    have eq : site = .wait := by
      by_contra ne
      exact honly _ ne pc.symm
    subst site
    exact ⟨_, hs, rfl⟩
  obtain ⟨d, hs, rank⟩ := wait_rank get
  apply no_earlier_at_rank hp hX hf words get hs rank
  rintro j ⟨pc, kd⟩ first use
  cases kd <;> simp [okPollAt] at use
  rename_i l q ok' ac' sc'
  cases ok' <;> simp at use
  subst pc
  exact ⟨rfl, wait_rank first⟩

theorem epilogue_occ_view {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind ≠ .ub f) (lo : 2565 ≤ ev.pc) (hi : ev.pc < 2853) :
    ∃ (ent : Epilogue.Control.Entry) (d : Epilogue.Control.D) (t : TState) (ins : Instr)
      (u : Option TState),
      (Epilogue.Control.code ent L g).AtD d t ∧ ev.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u := by
  obtain ⟨ent, d, t, ins, u, ht, eq, hc, fire⟩ := epilogue_occ hp hX hf he nu lo hi
  exact ⟨ent, d, t, ins, u, ht, eq, hc, fire⟩

theorem atEpilogue_of_pc {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g, k) = some ev)
    (clean : ∀ f, ev.kind ≠ .ub f) (lo : 2565 ≤ ev.pc) (hi : ev.pc < 2853) :
    ∃ ent d, AtEpilogue Q L X g k ent d ∧ ev.pc = d.site.pc := by
  obtain ⟨s, hs, _⟩ := Frame.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (Frame.lt_of_get hX get), fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, inv, _, fire⟩ := Frame.fired_siteU (fun g hg => thread_sound hp hg) hX get hs
    clean
  have pc := EventFrame.fires_source_pc fire
  obtain ⟨w, ent, d, n, rfl⟩ := (pc ▸ state_role s).epilogue lo hi inv
  exact ⟨epiEntry ent (g % L.block), d, ⟨w, ent, n, rfl, hs⟩, pc⟩

theorem atEpilogue_prev {Q L X g k ent d}
    (hk : k ≤ (X.tr g).length) (hd : d ≠ ({} : Epilogue.Control.D))
    (hat : AtEpilogue Q L X g k ent d) :
    ∃ u old ev, u + 1 = k ∧ AtEpilogue Q L X g u ent old ∧ X.get (g, u) = some ev ∧
      Epilogue.Control.next ent L g old ev = some (some d) := by
  obtain ⟨w, e, n, rfl, hs⟩ := hat
  obtain ⟨u, old, cnt, ev, eq, live, get, mv⟩ := epi_prev hk hd hs
  exact ⟨u, old, ev, eq, ⟨w, e, cnt, rfl, live⟩, get, mv⟩

theorem atEpilogue_fired {Q L m X g k ent d ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hat : AtEpilogue Q L X g k ent d) (get : X.get (g, k) = some ev)
    (clean : ∀ f, ev.kind ≠ .ub f) :
    ev.pc = d.site.pc ∧
    ∃ (t : TState) (ins : Instr) (o : Option TState),
      t.sub = 0 ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  obtain ⟨w, e, n, -, hs⟩ := hat
  have hpc := event_pcU (fun g h => thread_sound hp h) hX get hs clean
  obtain ⟨t, ins, o, ht, -, hc, hf⟩ :=
    Frame.fired_siteU (fun g h => thread_sound hp h) hX get hs clean
  exact ⟨hpc, t, ins, o, ht.2.1, hc, hf⟩

theorem epilogue_next_wait_time {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : Sched.NextEv L kernel Assumptions.all m X g ⟨2565, .wait l q ok ac sc⟩) :
    ∃ d : Epilogue.Control.D, 2565 = d.site.pc ∧
      Sched.threadTime (schedule Q L) X g = Epilogue.time d := by
  obtain ⟨s, hs, inv, pc, _⟩ := next_state hp hf hn (fun _ => nofun)
  change 2565 = _ at pc
  obtain ⟨w, ent, d, n, rfl⟩ := (pc ▸ state_role s).epilogue (by decide : 2565 ≤ 2565)
    (by decide) inv.1
  exact ⟨d, pc, epilogue_end hs⟩

theorem atEpilogue_exit_valid {Q L m X g k pc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (lane : g % L.block < 128) (valid : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)))
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    pc = 2855 ∧ ∃ ent d, AtEpilogue Q L X g k ent d ∧ d.site = .exit ∧ ent.valid = true := by
  obtain ⟨s, hs, -⟩ := Frame.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ _ h => by cases h) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  obtain ⟨t, ins, o, -, -, hins, hf⟩ := Frame.fired_siteU (fun g hg => thread_sound hp hg) hX he hs
    (fun _ => nofun)
  have ret := Lib.ret_pc' hins hf rfl
  have hpc := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs (fun _ => nofun)
  have p2855 : (thread Q L g).pc s = 2855 := by simpa [Lib.retPcs] using ret
  obtain rfl : pc = 2855 := hpc.trans p2855
  have hkx : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨w, ent, d, n, rfl, hsite⟩ := epi_exit_shape hp hX lane hkx hs p2855
  have nums := reached_numbers hp hX hg hkx hs
  have hv : (epiEntry ent (g % L.block)).valid = true := by
    obtain ⟨-, -, hq⟩ := nums
    have h10 := hp.qLenLe _ (Lib.coordinate_bounds hp hg).2.2
    obtain ⟨h60, htok⟩ := valid
    have e1 : Softmax.Control.row (g % L.block) = Lib.rowM (g % L.block) := Lib.rowM_eq _
    have e2 : Softmax.Control.token (g % L.block) = Lib.tokM (g % L.block) := Lib.tokOf_eq _
    simp only [epiEntry, Softmax.Control.validRow, Softmax.Control.tokenFits, e1, e2, hq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h60, htok, by omega⟩
  exact ⟨rfl, epiEntry ent (g % L.block), d, ⟨w, ent, n, rfl, hs⟩, hsite, hv⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

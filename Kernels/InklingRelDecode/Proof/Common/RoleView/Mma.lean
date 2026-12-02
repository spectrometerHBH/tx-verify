-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.TimeHistory
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance

/-! ## Common.RoleView.Mma -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem loader_lt_2422 (s : Loader.Site) : s.pc < 2422 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem mma_at2422 {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (h : (thread Q L g).pc σ = 2422) :
    ∃ w x r d n, σ = workerState w x (.mma r) d n ∧ d.site ≠ .dispatch := by
  obtain ⟨s0, cn⟩ := σ
  rcases s0 with ss | ⟨rr, ts⟩
  · exfalso
    simp [T5.gatedExit_none] at inv
    change ss.site.pc = 2422 at h
    obtain ⟨sit, tt, xx, ww⟩ := ss
    cases sit <;> simp [Startup.enterOf, Startup.Site.pc] at inv h
  · rcases rr with rr | rr
    · cases rr with
      | prologue ww =>
        exfalso
        rcases ts with dm | ⟨ev, dm | ⟨uu, dm⟩⟩
        · have := dm.site.pc_range
          change dm.site.pc = 2422 at h
          omega
        · have := dm.site.pc_range
          change dm.site.pc = 2422 at h
          rcases this with h' | h'
          · omega
          · rw [h'] at h; revert h; decide
        · have := dm.site.pc_range
          change dm.site.pc = 2422 at h
          omega
      | dispatch ww xx =>
        rcases ts with ⟨dm, ii⟩ | ⟨rr, dm⟩
        · exfalso
          have := inv
          simp [workerEntry] at this
          change dm.pc = 2422 at h
          cases dm <;> simp [Dispatch.Site.pc] at h this
        · cases rr with
          | loader =>
            exfalso
            change dm.site.pc = 2422 at h
            have := loader_lt_2422 dm.site
            omega
          | mma rr =>
            refine ⟨ww, xx, rr, dm, cn, rfl, fun hdm => ?_⟩
            have := inv
            simp [workerBack5, hdm] at this
    · exact (no_stub hp hX hk.le hs).elim

public section

def AtMma (Q : Params) (L : Launch) (X : Execution) (g k : Nat) (d : Mma.D) : Prop :=
  ∃ w x r n, V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma r) d n))

theorem mma_occ_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 7) (he : Occurs L X g k e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ (R : Nat → Option Value) (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧ Mma.Inv d ∧ e.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 := by
  obtain ⟨w, x, d, t, ins, o, hat, inv, hpc, hc, fire, hq, hp'⟩ :=
    mma_occ hp hX hF hg he hu hl hh
  exact ⟨workerRegs5 Q L g w x, d, t, ins, o, hat, inv, hpc, hc, fire, hq, hp'⟩

theorem mma_event_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 7) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ (R : Nat → Option Value) (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧ Mma.Inv d ∧ e.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 :=
  mma_occ_view hp hX hF hg (.inl he) hu hl hh

theorem mma_event_warp_reg {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hF : Follow Q L X)
    (hg : g % L.block / 32 = 7) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ (d : Mma.D) (t : TState) (ins : Instr) (o : Option TState),
      t.regs 464 = some (b32 (g % L.block / 32)) ∧
      e.pc = d.site.pc ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hF he hu (by omega) hh (by omega)
  cases r with
  | loader =>
    have hw : g % L.block / 32 = 6 := inv.1
    omega
  | mma =>
    have hpc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    obtain ⟨t, ins, o, ⟨-, -, -, -, keep, -⟩, -, hc, fire⟩ := thread_fired hp hX he hs hu
    have reg : t.regs 464 = some (b32 (g % L.block / 32)) := keep 464 (by decide +kernel)
    exact ⟨d, t, ins, o, reg, hpc, hc, fire⟩

theorem mma_warp_of_range {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2422 < e.pc) (hh : e.pc < 2557) : g % L.block / 32 = 7 := by
  obtain ⟨w, x, r, d, n, hs, inv⟩ := worker_event hp hX hf he hu (by omega) hh (by omega)
  cases r with
  | mma => exact inv.1
  | loader =>
    have eq := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
    change e.pc = d.site.pc at eq
    have := loader_lt_2422 d.site
    omega

theorem mma_state_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2422 < e.pc) (hh : e.pc < 2557) :
    ∃ d : Mma.D, AtMma Q L X g k d ∧ e.pc = d.site.pc ∧ g % L.block / 32 = 7 ∧
      Mma.Inv d ∧ Mma.Ref (Lib.blocksOf Q L (g / L.block)) d ∧
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 ∧
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 ∧
      ((X.tr g).take k).countP Execution.isShfl + Mma.owed d.site =
        1 + V5.pollRound 2462 ((X.tr g).take k) + V5.pollRound 2510 ((X.tr g).take k) := by
  obtain ⟨w, x, r, d, n, hs, hpc⟩ := mma_state hp hX hf he hu hl hh
  have hg := lt_of_get hX he
  have nu := noUbBefore_of_get hX he
  have tab := reached_table hf hg nu hs
  obtain ⟨warp, ref, hq, hp', -⟩ := tab.2
  have bal := mma_balance hp hX hf hg warp nu hs
  have csh : n .shfl = ((X.tr g).take k).countP Execution.isShfl := fcount hs .shfl
  have cq : n (.poll 2462) = V5.pollRound 2462 ((X.tr g).take k) := fcount hs (.poll 2462)
  have cp : n (.poll 2510) = V5.pollRound 2510 ((X.tr g).take k) := fcount hs (.poll 2510)
  have cqr := cq.symm.trans hq
  have cpr := cp.symm.trans hp'
  rw [csh, cq, cp] at bal
  exact ⟨d, ⟨w, x, r, n, hs⟩, hpc, warp, tab.1.1, ref, cqr, cpr, bal⟩

theorem atMma_fired {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hat : AtMma Q L X g k d) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) :
    e.pc = d.site.pc ∧
    ∃ (R : Nat → Option Value) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨w, x, r, n, hs⟩ := hat
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨t, ins, o, ht, -, hc, ff⟩ := thread_fired hp hX he hs hu
  exact ⟨pc, workerRegs5 Q L g w x, t, ins, o, ht, hc, ff⟩

theorem atMma_fired_zero {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (b32 0).toBytes.map some)
    (hat : AtMma Q L X g k d) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) :
    e.pc = d.site.pc ∧
    ∃ (R : Nat → Option Value) (t : TState) (ins : Instr) (o : Option TState),
      Ref.Mma.AtD L R d t ∧ t.regs 463 = some (b32 0) ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨w, x, r, n, hs⟩ := hat
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have zero : w = b32 0 := recorded_zero hp hX base hk (noUbBefore_of_get hX he) hs
  subst zero
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨t, ins, o, ht, -, hc, ff⟩ := thread_fired hp hX he hs hu
  have tmem : t.regs 463 = some (b32 0) := ht.2.2.2.2.1 463 (by decide +kernel)
  exact ⟨pc, workerRegs5 Q L g (b32 0) x, t, ins, o, ht, tmem, hc, ff⟩

theorem atMma_succ {Q L m X g k e ev d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hat : AtMma Q L X g k d) (he : X.get (g, k) = some e)
    (hn : X.get (g, k + 1) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ d' : Mma.D, Mma.next L g d e = some (some d') ∧
      (d'.site ≠ .dispatch → AtMma Q L X g (k + 1) d') := by
  obtain ⟨w, x, r, n, hs⟩ := hat
  obtain ⟨d', hd, keep⟩ := mma_successor hp hX hf hs he hn hu
  exact ⟨d', hd, fun hne => ⟨w, x, r, _, keep hne⟩⟩

theorem atMma_later_measure {Q L m X g j k e d1 d2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (first : X.get (g, j) = some e) (ec : e.counts)
    (h1 : AtMma Q L X g j d1) (h2 : AtMma Q L X g k d2)
    (hlt : j < k) (hle : k ≤ (X.tr g).length) :
    Mma.measure d2 < Mma.measure d1 := by
  obtain ⟨w1, x1, r1, n1, hs1⟩ := h1
  obtain ⟨w2, x2, r2, n2, hs2⟩ := h2
  have lr := later_rank hp hX hf words first ec hs1 hlt hle hs2
  change 8 + Mma.measure d2 < 8 + Mma.measure d1 at lr
  omega

theorem mma_elected_view {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2422 < e.pc) (hh : e.pc < 2557)
    (hwon : ∀ s : Mma.Site, s.pc = e.pc → s.won = true)
    (hpred : ∀ {s s' : Mma.D} {ev : Event},
      Mma.next L g s ev = some (some s') → s'.site.won = true →
      s.site.won = true ∨ ∃ mask inst, ev.kind = .elect mask inst (laneOf L g)) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  obtain ⟨w, x, r, d, n, hs, hd⟩ := mma_state hp hX hf he hu hl hh
  let I := fun (s : Mma.D) (nm : Cls → Nat) =>
    s.site.won = true → 0 < nm (.winner (laneOf L g))
  have hh' := mma_history hp hX hf (V5.Frame.lt_of_get hX he) I
    (fun _ h => by cases h) (fun s n ev s' _ h hn hw => by
      rcases hpred hn hw with hold | ⟨mask, inst, hwin⟩
      · exact Nat.lt_of_lt_of_le (h hold) (Nat.le_add_right ..)
      · simp only [V5.SiteMachine.bump, cls, hwin, beq_self_eq_true, ↓reduceIte]
        omega) (Frame5.noUbBefore_of_get hX he) hs
  exact elected_of_count hs (hh' (hwon d.site hd.symm))

theorem mma_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2422 ≤ e.pc ∧ e.pc < 2557) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Mma.D, d.site ≠ .dispatch → d.site.pc = e.pc →
      ∃ d', Mma.next L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  have role : ∃ w x r d n, σ = workerState w x (.mma r) d n ∧ d.site ≠ .dispatch := by
    by_cases h : e.pc = 2422
    · exact mma_at2422 hp hX hs hk inv (pc ▸ h)
    · obtain ⟨w, x, r, d, n, hs', hj⟩ := worker_event hp hX hf he hu (by omega) hr.2 h
      obtain rfl : σ = workerState w x r d n :=
        Option.some.inj (Option.some.inj (hs.symm.trans hs'))
      cases r with
      | loader r =>
        exfalso
        change e.pc = d.site.pc at pc
        have := loader_lt_2422 d.site
        omega
      | mma r =>
        refine ⟨w, x, r, d, n, rfl, fun hd => ?_⟩
        have := inv
        simp [workerBack5, hd] at this
  obtain ⟨w, x, r, d, n, rfl, hx⟩ := role
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw'⟩ := hstep d hx pc.symm
  change _ = ((Mma.next L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some, workerBack5, V5.SiteMachine.backEnter] at step
  by_cases hd : d'.site = .dispatch
  · simp only [hd, ↓reduceIte] at step
    have en : (dispatchHead5 Q L g w x).enter (workerFrag5 Q L g w x)
        workerEntry ⟨.head, r + 1⟩ = .inl ⟨.head, r + 1⟩ := V5.SiteMachine.enter_none rfl
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
        (by show ¬ isWarpAt Dispatch.Site.head.pc = true; decide +kernel))
  · simp only [hd, ↓reduceIte] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw' (collAt_iff_warp.mp h2))

theorem mma_shfl_region {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (warp : g % L.block / 32 = 7)
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩)
    (pos : 0 < ((X.tr g).take k).countP Execution.isShfl) : pc = 2464 ∨ pc = 2512 := by
  have static : kernel.code.zipIdx.all (fun (i, p) => !i.op.isShfl ||
      (p == 17 || (27 < p && p < 574) || (574 < p && p < 2331) || (2565 ≤ p && p < 2853) ||
        p == 2464 || p == 2512)) := by decide +kernel
  have hg := lt_of_get hX he
  obtain ⟨st, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg) hX he
    (by simp) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  obtain ⟨_, ins, _, _, inv, hc, fire⟩ :=
    fired_siteU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  have loc : pc = (thread Q L g).pc st := EventFrame.fires_source_pc fire
  have code := loc ▸ hc
  have sh := Lib.fires_shfl_op fire (by rfl)
  have allowed := List.all_eq_true.mp static (ins, pc) (List.mem_zipIdx_iff_getElem?.mpr code)
  simp only [sh, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at allowed
  have fits := loc ▸ state_role st
  have len : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases allowed with ((((rfl | pro) | soft) | epi) | qk) | pv
  · obtain ⟨d, n, rfl⟩ := fits.startup (by decide)
    have atpc : 17 = d.site.pc := loc
    have only (s : Startup.Site) : 17 = s.pc → s = .shfl := by
      cases s <;> first | decide | (rename_i e; cases e <;> decide)
    have active : Startup.enterOf d = none := by simp [Startup.enterOf, only _ atpc]
    have zero := startup_ordinal hp hX len.le active hs
    omega
  · obtain ⟨_, _, _, rfl⟩ := fits.prologue pro.1 pro.2
    have low : g % L.block < 128 := (reached_table hf hg (noUbBefore_of_get hX he) hs).2.1
    omega
  · obtain ⟨_, _, _, _, rfl⟩ := fits.softmax soft.1 soft.2
    have low := data_lane hp hX hf hg (noUbBefore_of_get hX he) hs; omega
  · obtain ⟨_, _, _, _, rfl⟩ := fits.epilogue epi.1 epi.2 inv
    have low := data_lane hp hX hf hg (noUbBefore_of_get hX he) hs; omega
  · exact .inl qk
  · exact .inr pv

theorem mma_next_wait_time {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p, .wait l q ok ac sc⟩)
    (pcs : p = 2462 ∨ p = 2510) :
    let r := V5.pollRound p (X.tr g)
    r < Lib.blocksOf Q L (g / L.block) ∧ V5.Progress.threadTime (scheduleV Q L) X g =
      (if p = 2462 then Lib.Slots.readyWait r else Lib.Slots.probWait r) := by
  obtain ⟨s, hs, inv, pc, _⟩ := next_state hp hf hn (fun _ => nofun)
  change p = _ at pc
  obtain ⟨w, x, r, d, n, rfl⟩ := (pc ▸ state_role s).worker (by omega) (by omega) (by omega)
  cases r with
  | loader =>
    change p = d.site.pc at pc
    have := loader_lt_2422 d.site
    omega
  | mma =>
    obtain ⟨_, ref, ready, prob, -⟩ := inv.2
    have mach : Mma.Inv d := inv.1.1
    obtain ⟨site, i, v⟩ := d
    have only (s : Mma.Site) : (2462 = s.pc → s = .kvWait) ∧ (2510 = s.pc → s = .pWait) := by
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    have counted (p) : n (.poll p) = V5.pollRound p (X.tr g) := by
      simpa only [List.take_length, cls, V5.pollRound] using fcount hs (.poll p)
    rw [mma_end hs]
    rcases pcs with rfl | rfl
    · obtain rfl := (only site).1 pc
      have lim := Mma.ref_count ref (by rfl)
      change Mma.low v = Lib.blocksOf Q L (g / L.block) at lim
      change i < Mma.low v ∧ _ at mach
      change n (.poll 2462) = i at ready
      rw [counted] at ready
      simp only [ready, ↓reduceIte]
      exact ⟨lim ▸ mach.1, rfl⟩
    · obtain rfl := (only site).2 pc
      have lim := Mma.ref_count ref (by rfl)
      change Mma.low v = Lib.blocksOf Q L (g / L.block) at lim
      change 0 < i ∧ i ≤ Mma.low v ∧ _ at mach
      change n (.poll 2510) = i - 1 at prob
      rw [counted] at prob
      simp only [prob, show ¬ 2510 = 2462 by decide, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      change Lib.Slots.mma i + 15 = Lib.Slots.mma (i - 1 + 1) + 15
      rw [show i - 1 + 1 = i by omega]

theorem mma_deadline_view {Q L m X g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (words : RoleBytes L X) (hu : NoUbLane X g) (hg : g < L.threads)
    (warp : g % L.block / 32 = 7) {B : Nat} (hB : 284 < B)
    (P : Mma.D → Prop) (hPinit : P ({} : Mma.D))
    (hPtime : ∀ d, P d → Mma.time d ≤ B)
    (hstep : ∀ d k e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
      P d → AtMma Q L X g k d → Mma.Inv d →
      Mma.Ref (Lib.blocksOf Q L (g / L.block)) d →
      V5.pollRound 2462 ((X.tr g).take k) = (Mma.polls d).1 →
      V5.pollRound 2510 ((X.tr g).take k) = (Mma.polls d).2 →
      ((X.tr g).take k).countP Execution.isShfl + Mma.owed d.site =
        1 + V5.pollRound 2462 ((X.tr g).take k) + V5.pollRound 2510 ((X.tr g).take k) →
      (Mma.time d = B → False) ∧
      ∀ d', Mma.next L g d e = some (some d') → P d' ∧ d'.site ≠ .dispatch) :
    V5.Progress.threadTime (scheduleV Q L) X g ≤ B ∧ ∀ k p, X.get (g, k) ≠ some ⟨p, .exit⟩ := by
  apply worker_deadline hp hX words hu hg (.inr warp) hB
    (fun _ => False) P (by omega) (fun _ => hPinit) (fun _ => False.elim) hPtime
  · intros; contradiction
  · intro w x call d n k e he hs old eq
    have nu (f : Fault) : e.kind ≠ .ub f := by
      cases e with | mk p kd => rintro rfl; exact hu.kind he _ rfl
    have nuB := noUbBefore_of_get hX he
    obtain ⟨machine, _, ref, hq, hp', -⟩ := reached_table hf hg nuB hs
    have bal := mma_balance hp hX hf hg warp nuB hs
    have csh : n .shfl = ((X.tr g).take k).countP Execution.isShfl := fcount hs .shfl
    have cq : n (.poll 2462) = V5.pollRound 2462 ((X.tr g).take k) := fcount hs (.poll 2462)
    have cp : n (.poll 2510) = V5.pollRound 2510 ((X.tr g).take k) := fcount hs (.poll 2510)
    rw [csh, cq, cp] at bal
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ machine.1 ref
      (cq.symm.trans hq) (cp.symm.trans hp') bal).1 eq
  · intros; contradiction
  · intro w x call d n k e dn he hs nu old step
    have nuB := noUbBefore_of_get hX he
    obtain ⟨machine, _, ref, hq, hp', -⟩ := reached_table hf hg nuB hs
    have bal := mma_balance hp hX hf hg warp nuB hs
    have csh : n .shfl = ((X.tr g).take k).countP Execution.isShfl := fcount hs .shfl
    have cq : n (.poll 2462) = V5.pollRound 2462 ((X.tr g).take k) := fcount hs (.poll 2462)
    have cp : n (.poll 2510) = V5.pollRound 2510 ((X.tr g).take k) := fcount hs (.poll 2510)
    rw [csh, cq, cp] at bal
    exact (hstep d k e he nu old ⟨w, x, call, n, hs⟩ machine.1 ref
      (cq.symm.trans hq) (cp.symm.trans hp') bal).2 dn step

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

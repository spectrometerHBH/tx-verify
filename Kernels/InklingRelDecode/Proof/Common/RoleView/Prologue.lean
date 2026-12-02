-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Cert.Shard1
public import Kernels.InklingRelDecode.Proof.Common.Staged.PrologueEvent
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Common.RoleView.Prologue -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem pro_role_at {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {σ : (thread Q L g).D}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some σ)) (hk : k < (X.tr g).length)
    (inv : (thread Q L g).inv σ) (hr : 27 ≤ ((thread Q L g).pc σ) ∧ (thread Q L g).pc σ < 574) :
    ∃ w s n, σ = proState w s n := by
  by_cases h27 : (thread Q L g).pc σ = 27
  · obtain ⟨s0, n⟩ := σ
    rcases s0 with st | ⟨r, s⟩
    · exfalso
      simp [T5.gatedExit_none] at inv
      change st.site.pc = 27 at h27
      obtain ⟨site, tm, x, w⟩ := st
      cases site <;> simp [Startup.enterOf, Startup.Site.pc] at inv h27
    · rcases r with r | r
      · cases r with
        | prologue w =>
          rcases s with d | ⟨e, d | ⟨u, d⟩⟩
          · exact ⟨w, d, n, rfl⟩
          · exfalso
            have := d.site.pc_range
            change d.site.pc = 27 at h27
            rcases this with h' | h'
            · omega
            · rw [h'] at h27; revert h27; decide
          · exfalso
            have := d.site.pc_range
            change d.site.pc = 27 at h27
            omega
        | dispatch w x =>
          exfalso
          rcases s with ⟨d, i⟩ | ⟨r, d⟩
          · change d.pc = 27 at h27
            revert h27; cases d <;> decide
          · cases r <;> change d.site.pc = 27 at h27 <;> generalize d.site = z at h27 <;>
              revert h27 <;> cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
      · exact (no_stub hp hX hk.le hs).elim
  · exact (state_role σ).prologue (by omega) hr.2

public section

def AtPrologue (Q : Params) (L : Launch) (X : Execution) (g k : Nat)
    (w : Value) (d : Prologue.Control.D) : Prop :=
  ∃ n, V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d n))

@[expose] def proTraceCounts (L : Launch) (g : Nat) (es : List Event) : Prologue.Counts :=
  let l := fun b => MbarRow.loc L g (Iface.kvReady b)
  ⟨fun p => es.countP (fun e => e.pc == p),
   fun p => es.countP (fun e => e.pc == p && match e.kind with
     | .elect _ _ lead => lead == laneOf L g | _ => false),
   fun b => es.countP (V5.arrivesOn (l b)),
   fun b => es.countP (V5.Domain.issuesTo (l b)),
   fun i => es.countP (fun e => match e.kind with | .bar j _ _ => j == i | _ => false)⟩

private theorem proTraceCounts_eq (L : Launch) (g : Nat) (es : List Event) :
    proCounts L g (fun c => es.countP (cls c)) = proTraceCounts L g es := by
  unfold proCounts proTraceCounts
  congr 1

/-- The prologue state that fires an occurring event, with the history of its trace prefix:
the concrete state is `Ref.Prologue.AtD`. -/
theorem prologue_occ_view5 {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Control.D) (t : TState) (ins : Instr) (u : Option TState),
      Ref.Prologue.AtD Q L g w d t ∧
      Prologue.Control.Inv (g % L.block) d ∧ ev.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧ g % L.block < 128 ∧
      Prologue.History Q L g d (proTraceCounts L g ((X.tr g).take k)) := by
  obtain ⟨w, d, t, ins, u, hat, inv, pc, hc, fire, lane, hist⟩ :=
    prologue_occ5 hp hX hf he hu lo hi
  rw [proTraceCounts_eq] at hist
  exact ⟨w, d, t, ins, u, hat, inv, pc, hc, fire, lane, hist⟩

/-- `prologue_occ_view5` for a recorded event. -/
theorem prologue_event_view5 {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g, k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Control.D) (t : TState) (ins : Instr) (u : Option TState),
      Ref.Prologue.AtD Q L g w d t ∧
      Prologue.Control.Inv (g % L.block) d ∧ ev.pc = d.site.pc ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧ g % L.block < 128 ∧
      Prologue.History Q L g d (proTraceCounts L g ((X.tr g).take k)) :=
  prologue_occ_view5 hp hX hf (.inl he) hu lo hi

theorem atPrologue_of_pc {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Control.D), AtPrologue Q L X g k w d ∧ ev.pc = d.site.pc := by
  have hg := lt_of_get hX he
  obtain ⟨st, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => hu f (congrArg Event.kind eq))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨w, d, n, rfl⟩ := (pc ▸ state_role st).prologue lo hi
  exact ⟨w, d, ⟨n, hs⟩, pc⟩

theorem atPrologue_prev {Q L g X w k d} (hk : k ≤ (X.tr g).length)
    (later : d ≠ ({} : Prologue.Control.D)) (hs : AtPrologue Q L X g k w d) :
    ∃ u old ev, u + 1 = k ∧ AtPrologue Q L X g u w old ∧ X.get (g, u) = some ev ∧
      Prologue.Control.next Q L g old ev = some (some d) := by
  obtain ⟨n, hst⟩ := hs
  obtain ⟨u, old, cnt, ev, eq, prev, get, step⟩ := pro_prev hk later hst
  exact ⟨u, old, ev, eq, ⟨cnt, prev⟩, get, step⟩

/-- The native concrete state at a prologue event: `Ref.Prologue.AtD` (entry contract, frame
and the registers of `Ref.Prologue.Regs`). -/
theorem atPrologue_fired5 {Q L m X g k w d ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hs : AtPrologue Q L X g k w d) (he : X.get (g, k) = some ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ev.pc = d.site.pc ∧
    ∃ (t : TState) (ins : Instr) (o : Option TState),
      Ref.Prologue.AtD Q L g w d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  obtain ⟨n, hst⟩ := hs
  have pc := event_pcU (fun g hg => thread_sound hp hg) hX he hst hu
  obtain ⟨t, ins, o, hat, _, hc, fire⟩ := thread_fired hp hX he hst hu
  exact ⟨pc, t, ins, o, hat, hc, fire⟩

/-- **The published pair from the native concrete state**: at the two substeps of the shared
vector store (pc 571) the store writes the preload count (`%r493`) and the iteration count
(`%r487`), the registers `Ref.Prologue.Preload` and `Ref.Prologue.Request` name. -/
theorem pair_store5 {Q L g w d t u m e} (hp : Pre Q L m) (hg : g < L.threads)
    (j : Fin 2) (site : d.site = .st9 j) (ht : Ref.Prologue.AtD Q L g w d t)
    (known : Prologue.Known Q ((L.ctaidOf (g / L.block)).get .z) d)
    {ins : Instr} (hc : kernel.code[571]? = some ins)
    (hf : Fires 571 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    e = ⟨571, .wr (Lib.wordAcc ⟨.shared, g / L.block, L.sharedBase + 212992 + 4 * j.val⟩ j.val)
      (b32 (Prologue.publishValue Q L (g / L.block) j)).toBytes⟩ := by
  obtain ⟨_, -, sub, -, -, -, -, hr⟩ := ht
  have sub : t.sub = j.val := by
    change t.sub = Prologue.Site.sub d.site at sub
    rw [site] at sub
    exact sub
  unfold Ref.Prologue.Regs at hr
  rw [site] at hr
  obtain ⟨-, req, -, pre, -⟩ := hr
  have r487 := req.2.2.2.2.2.2.2.2.1
  have r493 := pre.2.1
  rw [Ref.Prologue.rLimit] at r487
  rw [Ref.Prologue.rN3] at r493
  let reg := fun i : Fin 2 => if i = 0 then 493 else 487
  have read : t.regs (reg j) = some (Prologue.Control.valueOf Q L g w d (reg j)) := by
    fin_cases j
    · exact r493
    · exact r487
  have later : 41 < d.site.pc := by rw [site]; change 41 < 571; decide
  have val : Prologue.Control.valueOf Q L g w d (reg j) =
      b32 (Prologue.publishValue Q L (g / L.block) j) := by
    fin_cases j
    · apply congrArg b32
      exact Prologue.preload_count hp hg (known.first (by omega)) (known.last (by omega))
        (known.seq later)
    · exact Prologue.published_iters hp hg (known.seq later)
  have op : ([Opnd.reg 493, .reg 487] : List Opnd)[j.val]? = some (.reg (reg j)) := by
    fin_cases j <;> rfl
  let v := b32 (Prologue.publishValue Q L (g / L.block) j)
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_store_9)
  change Fires 571 (eventTmpl Assumptions.all L g t
    (.mem (Lib.symStore 2 212992 [.reg 493, .reg 487]))) e (some u) at hf
  generalize Assumptions.all = A at hf
  have get := Lib.fires_st_sym (A := A) (L := L) (g := g)
    (pc := 571) (e := e) (u := u) (op := .mem (Lib.symStore 2 212992 [.reg 493, .reg 487]))
    (vec := 2) (off := 212992) (srcs := [.reg 493, .reg 487]) (t := t) rfl (by decide) sub op
    (v := v) (by simp [readValue, readReg, read, val, v, pure, Except.pure]) rfl
    (Or.inr (Or.inl rfl))
  generalize eventTmpl A L g t (.mem (Lib.symStore 2 212992 [.reg 493, .reg 487])) = tpl
    at hf get
  obtain ⟨v', hv, eq⟩ := get (by assumption)
  rw [storeValue_of_bytes (by rfl)] at hv
  cases hv
  have bound := hp.sharedRange
  change L.sharedBase + 213340 ≤ 2^18 at bound
  change e = ⟨571, .wr (Lib.wordAcc ⟨.shared, g / L.block,
    (L.sharedBase + 212992) % 2^32 + 4 * j.val⟩ j.val) v.toBytes⟩ at eq
  rw [Nat.mod_eq_of_lt (show L.sharedBase + 212992 < 2^32 by omega)] at eq
  exact eq

theorem atPrologue_known {Q L m X g k w d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hk : k ≤ (X.tr g).length)
    (hs : AtPrologue Q L X g k w d) :
    Prologue.Known Q ((L.ctaidOf (g / L.block)).get .z) d := by
  obtain ⟨n, hst⟩ := hs
  exact pro_known hp hX hk hst

theorem atPrologue_history {Q L m X g k w d} (_hp : Pre Q L m)
    (_hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g < L.threads)
    (nu : NoUbBefore X g k) (hs : AtPrologue Q L X g k w d) :
    g % L.block < 128 ∧ Prologue.History Q L g d (proTraceCounts L g ((X.tr g).take k)) := by
  obtain ⟨n, hst⟩ := hs
  obtain ⟨warp, hist⟩ := (reached_table hf hg nu hst).2
  have eq : n = fun c => ((X.tr g).take k).countP (cls c) := funext (fcount hst)
  rw [eq, proTraceCounts_eq] at hist
  exact ⟨warp, hist⟩

theorem atPrologue_bar0_ge2 {Q L m X g k w d e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (clean : ∀ f, e.kind ≠ .ub f)
    (hs : AtPrologue Q L X g k w d) :
    2 ≤ ((X.tr g).take k).countP (Execution.isBarId 0) := by
  by_contra! lt
  have hlt : c0 X g k ≤ 1 := by change c0 X g k < 2 at lt; omega
  obtain ⟨_, _, earlyState, _⟩ := early_at hp hX he (fun f bad => clean f (by
    cases e; cases bad; rfl)) hlt
  obtain ⟨_, hst⟩ := hs
  rw [hst] at earlyState
  cases earlyState

theorem atPrologue_later_measure {Q L m X g j k e w1 w2 d1 d2} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (first : X.get (g, j) = some e) (ec : e.counts)
    (h1 : AtPrologue Q L X g j w1 d1) (h2 : AtPrologue Q L X g k w2 d2)
    (hlt : j < k) (hle : k ≤ (X.tr g).length) :
    Prologue.measure d2 < Prologue.measure d1 := by
  obtain ⟨n1, hs1⟩ := h1
  obtain ⟨n2, hs2⟩ := h2
  have lr := later_rank hp hX hf words first ec hs1 hlt hle hs2
  change 75 + softMaxRank + Prologue.measure d2 < 75 + softMaxRank + Prologue.measure d1 at lr
  omega

theorem prologue_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 27 ≤ e.pc ∧ e.pc < 574) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ d : Prologue.Control.D, d.site ≠ .exit → d.site.pc = e.pc →
      ∃ d', Prologue.Control.next Q L g d e = some (some d') ∧
        (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have inv := (reached_table hf (V5.Frame.lt_of_get hX he) nu hs).1
  obtain ⟨w, d, n, rfl⟩ := pro_role_at hp hX hs hk inv (by rw [← pc]; exact hr)
  have hx : d.site ≠ .exit := fun h => by
    simp [dataExit5, h] at inv
  have step := V5.Frame.stateAt_succ (C := thread Q L) (X := X) he
  rw [hs] at step
  change e.pc = d.site.pc at pc
  obtain ⟨d', hd', hw⟩ := hstep d hx pc.symm
  change _ = ((Prologue.Control.next Q L g d e).map _ |>.map _ |>.map _) at step
  rw [hd'] at step
  simp only [Option.map_some] at step
  by_cases hxd : d'.site = .exit
  · have en := V5.SiteMachine.enter_some (P := Ref.Prologue.machine Q L g w)
      (R := fun e => softCode5 e L g) (exit := dataExit5 Q L g w) (d := d')
      (i := dataEntry5 Q L g w d') (by simp [dataExit5, hxd])
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => absurd (collAt_iff_warp.mp h2)
        (by show ¬ isWarpAt (Softmax.Site.pc (({} : Softmax.Control.D).site)) = true
            decide +kernel))
  · have en : (Ref.Prologue.machine Q L g w).enter (fun e => softCode5 e L g)
        (dataExit5 Q L g w) d' = .inl d' := V5.SiteMachine.enter_none (by simp [dataExit5, hxd])
    rw [en] at step
    exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
      (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

theorem prologue_preload_ordinal_bound {Q L m X g k pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.IsBarrier (g, k) 0 cnt pc)
    (lo : 180 ≤ pc) (hi : pc < 574) :
    ((X.tr g).take k).countP (Execution.isBarId 0) ≤
      3 + 5 * Iface.preloadCount Q L (g / L.block) := by
  change X.get (g, k) = some ⟨pc, .bar 0 cnt .sync⟩ at get
  have hg := lt_of_get hX get
  obtain ⟨s, hs, _⟩ := good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX get (by simp) ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pos := event_pcU (fun g hg => thread_sound hp hg) hX get hs (by simp)
  change pc = _ at pos
  obtain ⟨w, d, n, rfl⟩ := (pos ▸ state_role s).prologue (by omega) hi
  change pc = d.site.pc at pos
  have len := (List.getElem?_eq_some_iff.mp get).1.le
  have nu := noUbBefore_of_get hX get
  have before := preload_ordinal hp hX len hs nu
  have hist := (data_reference hp hX len hs (prefix_ub_zero hs nu)).1
  have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
    (hist.known.last (by omega)) (hist.known.seq (by omega))
  have upper (p : Nat) (st : Prologue.Site) (gate : ∀ b, st.block = some b → b.val < p) :
      Prologue.preloadPosition p st ≤ 3 + 5 * p := by
    cases st
    all_goals try exact Nat.le_refl _
    all_goals try exact (by change 2 ≤ _; omega)
    all_goals have lt := gate _ rfl
    all_goals first
      | (rename_i b j; fin_cases j <;> simp [Prologue.preloadPosition] <;> omega)
      | (simp [Prologue.preloadPosition]; omega)
  have le := upper (Iface.preloadCount Q L (g / L.block)) d.site (fun b block => by
    rw [← cap]
    exact lt_min b.isLt (hist.block b block))
  have count : n (.bar 0) = _ := (fcount hs (.bar 0)).trans (by rw [cls_bar0])
  exact count ▸ before ▸ le

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView

end

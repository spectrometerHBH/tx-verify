-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.WindowEntry

/-! ## Lib.WinInduct -/

section

public section

/-! # A fact about the registers `R` of a window, carried along the lane

The window `S` is left by no local step (`fwdOk S R`: it keeps `R`) and entered by local steps
only at `lo`. A predicate `P` of the registers `R` that holds at the states entering it (at `lo`
by local steps, after an event from outside) holds at every state of the lane in the window: the
events inside the window write none of `R` (`evKeep`). The induction is on the length of the
trace prefix the state follows. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- The local steps from `u` to `v`: the path of a lane between two events. -/
abbrev TauPath (L : Launch) (g : Nat) (u v : TState) : Prop :=
  Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v

/-- **The events scan**: an event at a position of `S` writes none of `R`. -/
@[expose] def evKeep (S : List (Nat × Nat)) (R : List Nat) : Bool :=
  scanCode (fun pc ins => !inS S pc || ins.op.isLocal ||
    R.all (fun r => !(EventFrame.eventWrites ins.op).contains r)) kernel.code 0

/-- The state before the last event of a run, with the prefix it follows. -/
theorem pre_idx {X : Execution} {k : Nat} {e : Event} {t : TState}
    (hk : (X.tr g)[k]? = some e)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t)) :
    ∃ u s, Run kernel Assumptions.all L g {} ((X.tr g).take k) (some u) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s ∧
      EStep kernel Assumptions.all L g s e (some t) := by
  rw [List.take_add_one, hk, Option.toList_some] at hr
  obtain ⟨u, s, hu, hus, hes⟩ := Frame5.run_unsnoc _ e hr
  exact ⟨u, s, hu, hus, hes⟩

/-- **The predecessor scan**: every instruction that a local step of can land at `lo` (by its
branch, its fall-through or a skipped guard) is at a position of `preds`. -/
@[expose] def predOk (lo : Nat) (preds : List Nat) : Bool :=
  scanCode (fun pc ins => !((ins.guard.isSome && pc + 1 == lo) ||
    (ins.op.isLocal && (succs pc ins.op).contains lo)) || preds.contains pc) kernel.code 0

theorem pred_of_tau {lo preds} (h : predOk lo preds = true) {c w : TState}
    (ht : Tau kernel Assumptions.all L g c w) (hw : w.pc = lo) : c.pc ∈ preds := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get h hc
  rw [Nat.zero_add] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with hn | hm
  · exfalso
    rcases hk with ⟨hs, hp, -⟩ | ⟨hl, hp, -⟩
    · have key : (ins.guard.isSome && c.pc + 1 == lo || ins.op.isLocal &&
          (succs c.pc ins.op).contains lo) = true := by simp [hs]; omega
      rw [key] at hn
      cases hn
    · have key : (ins.guard.isSome && c.pc + 1 == lo || ins.op.isLocal &&
          (succs c.pc ins.op).contains lo) = true := by
        simp [hl]
        exact .inr (hw ▸ hp)
      rw [key] at hn
      cases hn
  · exact List.contains_iff_mem.mp hm

theorem pred_tail {S} {u w : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u w) (hu : inS S u.pc = false)
    (hw : inS S w.pc = true) : ∃ c, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u c ∧
      Tau kernel Assumptions.all L g c w := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, hc, ht⟩
  · rw [hu] at hw
    cases hw
  · exact ⟨c, hc, ht⟩

theorem win_induct {S R lo} {P : TState → Prop} {X : Execution}
    {preds : List Nat} (hf : fwdOk S R = true) (hev : evKeep S R = true)
    (hb : enterOk S lo = true) (hpr : predOk lo preds = true)
    (h0 : inS S 0 = false) (hP : ∀ t t', (∀ r ∈ R, t'.regs r = t.regs r) → P t → P t')
    (hlo : ∀ c w, Iface.LaneState L X g c → Tau kernel Assumptions.all L g c w → c.pc ∈ preds →
      w.pc = lo → P w)
    (hin : ∀ s e t0, Iface.LaneState L X g s → EStep kernel Assumptions.all L g s e (some t0) →
      inS S s.pc = false → inS S t0.pc = true → P t0) :
    ∀ t, Iface.LaneState L X g t → inS S t.pc = true → P t := by
  have key : ∀ k t0 t, Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t → inS S t.pc = true → P t := by
    intro k
    induction k with
    | zero =>
      intro t0 t hr hrt ht
      rw [List.take_zero] at hr
      cases hr
      by_cases h : inS S 0 = true
      · simp [h0] at h
      · obtain ⟨w, h1, h2, hw, hwS⟩ := first_entry hb hrt (by simpa using h) ht
        refine hP w t (fun r hr => (win_keep hf h2 hwS |>.2 r hr)) ?_
        obtain ⟨c, hc1, hc2⟩ := pred_tail h1 (by simpa using h) hwS
        exact hlo c w ⟨0, _, by simp [Run.nil], hc1⟩ hc2 (pred_of_tau hpr hc2 hw) hw
    | succ k ih =>
      intro t0 t hr hrt ht
      by_cases hk : k < (X.tr g).length
      swap
      · refine ih t0 t ?_ hrt ht
        rw [List.take_of_length_le (by omega)] at hr ⊢
        exact hr
      by_cases h : inS S t0.pc = true
      · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
        obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he hr
        have hs : Iface.LaneState L X g s := ⟨k, u, hu, hus⟩
        obtain ⟨-, hkeep⟩ := win_keep hf hrt h
        refine hP t0 t (fun r hr' => hkeep r hr') ?_
        by_cases hsS : inS S s.pc = true
        · have hPs := ih u s hu hus hsS
          obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
          refine hP s t0 (fun r hr' => estep_keeps hes ins hc r ?_) hPs
          have := scanCode_get hev hc
          rw [Nat.zero_add] at this
          simp only [hsS, Bool.not_true, hnl, Bool.false_or, Bool.or_false,
            List.all_eq_true, Bool.not_eq_true'] at this
          simpa using this r hr'
        · exact hin s e t0 hs hes (by simpa using hsS) h
      · obtain ⟨w, h1, h2, hw, hwS⟩ := first_entry hb hrt (by simpa using h) ht
        refine hP w t (fun r hr => (win_keep hf h2 hwS |>.2 r hr)) ?_
        obtain ⟨c, hc1, hc2⟩ := pred_tail h1 (by simpa using h) hwS
        exact hlo c w ⟨k + 1, t0, hr, hc1⟩ hc2 (pred_of_tau hpr hc2 hw) hw
  intro t ⟨k, t0, hr, hrt⟩ ht
  exact key k t0 t hr hrt ht

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinBack -/

section

public section

/-! # A state in a window without events comes from the window's entry

In a window `S` that holds no event, a state of the lane at a position of `S` follows by local steps
a state at the entry `lo`, a state of the lane too. Local steps from the epilogue's positions from
2567 on only go forward, so two states of the same position that follow each other are one. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- **The window holds no event.** -/
@[expose] def noEv (S : List (Nat × Nat)) : Bool :=
  scanCode (fun pc ins => !inS S pc || ins.op.isLocal) kernel.code 0

/-- **The event entry scan**: an event just before `S` continues at `lo`. -/
@[expose] def evEnterOk (S : List (Nat × Nat)) (lo : Nat) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || inS S pc || !inS S (pc + 1) || pc + 1 == lo)
    kernel.code 0

/-- A run of a prefix, as one of at most the whole trace. -/
theorem run_norm {X : Execution} {k : Nat} {t0 : TState}
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0)) :
    ∃ k0 ≤ (X.tr g).length, Run kernel Assumptions.all L g {} ((X.tr g).take k0) (some t0) := by
  by_cases h : k ≤ (X.tr g).length
  · exact ⟨k, h, hr⟩
  · refine ⟨_, le_rfl, ?_⟩
    rw [List.take_length]
    rwa [List.take_of_length_le (by omega)] at hr

theorem back_entry {S lo} (hn : noEv S = true) (hb : enterOk S lo = true)
    (he : evEnterOk S lo = true) (h0 : inS S 0 = false) {X : Execution} {c : TState}
    (hl : Iface.LaneState L X g c) (hc : inS S c.pc = true) :
    ∃ w, Iface.LaneState L X g w ∧ w.pc = lo ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) w c := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  by_cases h : inS S t0.pc = true
  · refine ⟨t0, ⟨k0, t0, hr0, .refl⟩, ?_, hrt⟩
    cases k0 with
    | zero =>
      rw [List.take_zero] at hr0
      cases hr0
      simp [h0] at h
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsp := EventFrame.estep_source_pc hes
      have hscan := scanCode_get he hci
      have hnn := scanCode_get hn hci
      rw [Nat.zero_add] at hscan hnn
      have hs : inS S s.pc = false := by
        by_contra hs
        have h3 : inS S s.pc = true := by simpa using hs
        simp [h3, hnl] at hnn
      simp only [hnl, hs, Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hscan
      rcases hscan with h1 | h1
      · exfalso
        rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with h2 | h2 <;> rw [h2] at h <;>
          simp_all
      · rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with h2 | h2
        · rw [h2] at h
          simp_all
        · omega
  · obtain ⟨w, h1, h2, hw, -⟩ := first_entry hb hrt (by simpa using h) hc
    exact ⟨w, ⟨k0, t0, hr0, h1⟩, hw, h2⟩

/-- **The forward scan**: from `lo` on every local step lands at a larger position. -/
@[expose] def fwdAll (lo : Nat) : Bool :=
  scanCode (fun pc ins => decide (pc < lo) || !ins.op.isLocal ||
    (succs pc ins.op).all (fun q => decide (pc < q))) kernel.code 0

theorem tau_forward {lo} (h : fwdAll lo = true) {u v : TState} (hu : lo ≤ u.pc)
    (p : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) : u = v ∨ u.pc < v.pc := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | @head a b ht _ ih =>
    obtain ⟨ins, hc, -, hk⟩ := win_cases ht
    have hsc := scanCode_get h hc
    rw [Nat.zero_add] at hsc
    have hab : a.pc < b.pc := by
      rcases hk with ⟨-, hp, -⟩ | ⟨hl, hp, -⟩
      · omega
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hsc
        rcases hsc with (hlt | hn) | hall
        · omega
        · simp [hl] at hn
        · simpa using hall _ hp
    rcases ih (by omega) with rfl | h2
    · exact .inr hab
    · exact .inr (by omega)

theorem tau_same {lo} (h : fwdAll lo = true) {u v : TState} (hu : lo ≤ u.pc)
    (p : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hpc : v.pc = u.pc) :
    u = v := by
  rcases tau_forward h hu p with h1 | h1
  · exact h1
  · omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinFacts -/

section

public section

/-! # A register fact in a window that no event enters

`win_induct` for a window that events enter nowhere (no event outside the window continues inside
it): the fact is given at the states entering by a local step at `lo`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- **The window is entered by no event.** -/
@[expose] def evOut (S : List (Nat × Nat)) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || inS S pc || !inS S (pc + 1)) kernel.code 0

theorem no_event_in {S} (h : evOut S = true) {s t0 : TState} {e : Event}
    (hes : EStep kernel Assumptions.all L g s e (some t0)) (hs : inS S s.pc = false)
    (ht : inS S t0.pc = true) : False := by
  obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
  have hp := post_pc hes
  have hsc := scanCode_get h hc
  rw [Nat.zero_add] at hsc
  simp only [hnl, hs, Bool.false_or, Bool.or_false, Bool.not_eq_true'] at hsc
  rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with e1 | e1 <;> rw [e1] at ht <;>
    simp_all

/-- **A fact of the registers `R` of a window that no event enters**, from its entry. -/
theorem win_ind {S R lo} {P : TState → Prop} {X : Execution} {preds : List Nat}
    (hf : fwdOk S R = true) (hev : evKeep S R = true) (hb : enterOk S lo = true)
    (hpr : predOk lo preds = true) (h0 : inS S 0 = false) (ho : evOut S = true)
    (hP : ∀ t t', (∀ r ∈ R, t'.regs r = t.regs r) → P t → P t')
    (hlo : ∀ c w, Iface.LaneState L X g c → Tau kernel Assumptions.all L g c w →
      c.pc ∈ preds → w.pc = lo → P w) :
    ∀ t, Iface.LaneState L X g t → inS S t.pc = true → P t :=
  win_induct hf hev hb hpr h0 hP hlo fun _ _ _ _ hes hs ht => (no_event_in ho hes hs ht).elim

/-- A local step extends a state of the lane. -/
theorem lane_tail {X : Execution} {c w : TState} (hc : Iface.LaneState L X g c)
    (ht : Tau kernel Assumptions.all L g c w) : Iface.LaneState L X g w := by
  obtain ⟨k, t0, hr, hrt⟩ := hc
  exact ⟨k, t0, hr, hrt.tail ht⟩

/-- No event continues at `P`. -/
@[expose] def evLand (P : Nat) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || (pc != P && pc + 1 != P)) kernel.code 0

/-- **A state of the lane at `P`, entered by no event, follows a local step** from a state at one
of `preds`. -/
theorem tau_before {P preds} (hpr : predOk P preds = true) (hev : evLand P = true) (hP : P ≠ 0)
    {X : Execution} {w : TState} (hl : Iface.LaneState L X g w) (hw : w.pc = P) :
    ∃ c, Iface.LaneState L X g c ∧ c.pc ∈ preds ∧ Tau kernel Assumptions.all L g c w := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨c, hc, ht⟩
  · exfalso
    cases k0 with
    | zero =>
      rw [List.take_zero] at hr0
      cases hr0
      simp at hw
      omega
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsc := scanCode_get hev hci
      rw [Nat.zero_add] at hsc
      simp only [hnl, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hsc
      omega
  · exact ⟨c, ⟨k, t0, hr, hc⟩, pred_of_tau hpr ht hw, ht⟩

/-- **A guarded local step**: the guard predicate false skips the instruction, true runs it. -/
theorem tau_guard {c w : TState} (ht : Tau kernel Assumptions.all L g c w) {p : Nat} {neg : Bool}
    {op : Op} (hc : kernel.code[c.pc]? = some ⟨some (p, neg), op⟩) {b : Bool}
    (hp : c.regs p = some (.pred b)) :
    ((b != neg) = false ∧ w.pc = c.pc + 1 ∧ ∀ r, w.regs r = c.regs r) ∨
    ((b != neg) = true ∧ op.isLocal = true ∧ execLocalA Assumptions.all L g c op = .ok w) := by
  unfold Tau out at ht
  cases hf : c.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf, hc, guardHolds, readReg, hp, bind, Except.bind, pure, Except.pure] at ht
    cases hg : (b != neg) with
    | false =>
      simp only [hg, Out.tau.injEq] at ht
      subst ht
      exact .inl ⟨rfl, rfl, fun _ => rfl⟩
    | true =>
      simp only [hg] at ht
      by_cases hl : op.isLocal = true
      · simp only [hl, ↓reduceIte] at ht
        cases he : execLocalA Assumptions.all L g c op with
        | error e => simp [he] at ht
        | ok u =>
          simp only [he, Out.tau.injEq] at ht
          subst ht
          exact .inr ⟨rfl, hl, rfl⟩
      · simp [hl] at ht

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

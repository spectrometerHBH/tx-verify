-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Arith
public import Lemmas.V5.Step.OutRun
public import Lemmas.Protocol.Poller
public import Lemmas.Protocol.ReachJoint
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Kernels.InklingRelDecode.Proof.Ref.PrologueValsFrame

/-! ## Lib.WindowEntry -/

section

public section

/-! # A local path inside a window starts at the event before it

A state of a lane between two events that reaches a pc of the straight window `[lo, hi)` is
reached by local steps from the state after the event at `lo - 1` (`win_entry`): no jump lands in
the window, the only events of the code near it are at `lo - 1` and `hi`, and the state after
an event is at its pc or the next one (`post_pc`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- A jump of the instruction does not land in `[a, b]`. -/
@[expose] def jumpsAvoid (a b : Nat) (ins : Instr) : Bool :=
  match ins.op with
  | .bra tgt _ => decide (tgt < a ∨ b < tgt)
  | .brx _ ts _ => ts.all fun q => decide (q < a ∨ b < q)
  | _ => true

/-- The window `[lo, hi)` is entered only after the event at `lo - 1`. -/
@[expose] def entryOk (lo hi : Nat) : Bool :=
  fwdWin lo hi && kernel.code.all (jumpsAvoid lo hi) && Assumptions.emuSites.all (lo ≤ ·) &&
    match kernel.code[lo - 1]? with
    | some ins => ins.guard.isNone && !ins.op.isLocal
    | none => false

theorem entryOk_fwd {lo hi : Nat} (hw : entryOk lo hi = true) : fwdWin lo hi = true := by
  simp only [entryOk, Bool.and_eq_true] at hw
  exact hw.1.1.1

/-- **The state after an event is at its pc or the next one.** -/
theorem post_pc {s u : TState} {e : Event}
    (he : EStep kernel Assumptions.all L g s e (some u)) :
    s.pc ≤ u.pc ∧ u.pc ≤ s.pc + 1 := by
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source he
  have hemu : Assumptions.emuSites.contains s.pc = false := by
    cases h : Assumptions.emuSites.contains s.pc
    · rfl
    · exfalso
      have := List.all_eq_true.mp (emu_local) s.pc (by simpa using h)
      simp [hc] at this
      simp [this] at hnl
  have hS := segFree hemu
  have := EventFrame.callbackFrame_fires (Ref.PrologueVals.eventTmpl_return_frame_at
    (fun op u' h => execLocalA_frame rulesFrame h hS)) hf
  omega

/-- **A local step into the window comes from the window.** -/
theorem tau_pred {lo hi : Nat} (hw : entryOk lo hi = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h1 : lo ≤ u1.pc) (h2 : u1.pc ≤ hi) :
    lo ≤ u.pc ∧ u.pc ≤ hi := by
  simp only [entryOk, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨⟨⟨-, hj⟩, hemus⟩, hprev⟩ := hw
  unfold Tau out at ht
  cases hf : u.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[u.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      have hne : u.pc ≠ lo - 1 := by
        intro e
        rw [e] at hc
        rw [hc] at hprev
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hprev
        obtain ⟨hg, hl⟩ := hprev
        simp [hg, hl, guardHolds, pure, Except.pure] at ht
      have hja := hj ins (List.mem_of_getElem? hc)
      cases hg : guardHolds u ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          simp only [skip] at h1 h2
          omega
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g u ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              rcases localA_pc_emu he with (h | h) | ⟨h, hs⟩
              · cases hop : ins.op <;> simp only [hop, nextPc, jumpsAvoid] at h hja <;>
                  first | omega | (simp only [decide_eq_true_eq] at hja; omega)
              · cases hop : ins.op <;> simp only [hop, BrxTarget, jumpsAvoid] at h hja
                case brx a ts b =>
                  have := List.all_eq_true.mp hja _ h
                  simp only [decide_eq_true_eq] at this
                  omega
              · have := hemus u.pc (by simpa using hs)
                simp only [decide_eq_true_eq] at this
                omega
          · simp [hl] at ht

/-- Local steps into the window come from states of the window. -/
theorem rtg_pred {lo hi : Nat} (hw : entryOk lo hi = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (h1 : lo ≤ v.pc)
    (h2 : v.pc ≤ hi) : lo ≤ u.pc ∧ u.pc ≤ hi := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨h1, h2⟩
  | head ht _ ih => exact tau_pred hw ht ih.1 ih.2

/-- **Entering the window**: a local path from the state after an event that reaches a pc of the
window below its end starts at the event before the window, at the window's first pc. -/
theorem win_entry {lo hi : Nat} (hw : entryOk lo hi = true) {s t0 v : TState} {e : Event}
    (he : EStep kernel Assumptions.all L g s e (some t0))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 v) (h1 : lo ≤ v.pc)
    (h2 : v.pc < hi) : s.pc + 1 = lo ∧ t0.pc = lo := by
  have hfw := entryOk_fwd hw
  obtain ⟨a1, a2⟩ := rtg_pred hw hr h1 h2.le
  obtain ⟨b1, -⟩ := rtg_fwd hfw hr a1 a2
  have hp := post_pc he
  obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source he
  by_cases hs : lo ≤ s.pc ∧ s.pc < hi
  · obtain ⟨-, hl⟩ := fwdWin_at hfw hs.1 hs.2 hc
    simp [hl] at hnl
  · omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinSet -/

section

public section

/-! # Windows given as lists of intervals

A set `S` of positions (a list of intervals) that local steps enter only from inside (a position
outside `S` has no local step and no skipped guard that lands in it) and never leave, and whose
instructions write no register of `R`: `winOk S R` is a Boolean scan of the code. A state of a lane
at a position of `S` is then reached from a state after an event at a position of `S` or just
before it, and the registers `R` are those of that state (`win_back`, `win_keep`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- The position is in one of the intervals. -/
@[expose]
def inS (S : List (Nat × Nat)) (pc : Nat) : Bool := S.any fun p => decide (p.1 ≤ pc ∧ pc ≤ p.2)

/-- A check of every instruction of the code, in one pass. -/
@[expose] def scanCode (f : Nat → Instr → Bool) : List Instr → Nat → Bool
  | [], _ => true
  | i :: is, n => f n i && scanCode f is (n + 1)

theorem scanCode_get {f : Nat → Instr → Bool} : ∀ {l : List Instr} {n k : Nat} {ins : Instr},
    scanCode f l n = true → l[k]? = some ins → f (n + k) ins = true
  | [], _, _, _, _, h => by simp at h
  | i :: is, n, 0, ins, h, hk => by
    simp only [scanCode, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact h.1
  | i :: is, n, k + 1, ins, h, hk => by
    simp only [scanCode, Bool.and_eq_true] at h
    have := scanCode_get h.2 (by simpa using hk)
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

/-- The positions a local step of the instruction may land at. -/
@[expose] def succs (pc : Nat) (op : Op) : List Nat :=
  (match op with
    | .bra tgt _ => [tgt]
    | .brx _ ts _ => (pc + 1) :: ts
    | _ => [pc + 1]) ++ (if Assumptions.emuSites.contains pc then [pc + 11] else [])

/-- **The forward scan**: inside `S` local steps stay in `S`, write no register of `R` (and no
software `exp2` block is inside) and a skipped guard lands in `S`. -/
@[expose] def fwdOk (S : List (Nat × Nat)) (R : List Nat) : Bool :=
  scanCode (fun pc ins =>
      !inS S pc || ((ins.guard.isNone || inS S (pc + 1)) && (!ins.op.isLocal ||
        ((succs pc ins.op).all (inS S) && R.all (fun r => !(writesRegs ins.op).contains r) &&
          !Assumptions.emuSites.contains pc)))) kernel.code 0

/-- **The entry scan**: outside `S` a local step or a skipped guard lands in `S` only at `lo`. -/
@[expose] def enterOk (S : List (Nat × Nat)) (lo : Nat) : Bool :=
  scanCode (fun pc ins =>
      inS S pc || ((ins.guard.isNone || !inS S (pc + 1) || pc + 1 == lo) &&
        (!ins.op.isLocal || (succs pc ins.op).all (fun q => !inS S q || q == lo)))) kernel.code 0

/-- **The window scan**: `S` is left by no local step and entered by none (`lo = 0` is no
position of the code that a step reaches: there is none). -/
@[expose] def winOk (S : List (Nat × Nat)) (R : List Nat) : Bool := fwdOk S R && enterOk S 0

/-- The positions of events whose continuation is in `S` or whose own position is. -/
@[expose] def eventsOf (S : List (Nat × Nat)) : List Instr → Nat → List Nat
  | [], _ => []
  | i :: is, n => (if !i.op.isLocal && (inS S n || inS S (n + 1)) then [n] else []) ++
      eventsOf S is (n + 1)

/-- The positions of events whose continuation is in `S` or whose own position is. -/
@[expose] def entryEvents (S : List (Nat × Nat)) : List Nat := eventsOf S kernel.code 0

theorem mem_eventsOf {S} : ∀ {l : List Instr} {n k : Nat} {ins : Instr}, l[k]? = some ins →
    ins.op.isLocal = false → (inS S (n + k) = true ∨ inS S (n + k + 1) = true) →
    n + k ∈ eventsOf S l n
  | [], _, _, _, h, _, _ => by simp at h
  | i :: is, n, 0, ins, h, hl, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [eventsOf, hl, Bool.not_false, Bool.true_and, Bool.or_eq_true,
      List.mem_append]
    exact .inl (by simpa using hs)
  | i :: is, n, k + 1, ins, h, hl, hs => by
    simp only [eventsOf, List.mem_append]
    exact .inr (by
      have := mem_eventsOf (S := S) (n := n + 1) (k := k) (by simpa using h) hl (by
        rwa [show n + 1 + k = n + (k + 1) by omega])
      rwa [show n + 1 + k = n + (k + 1) by omega] at this)

/-- **A local step, by cases**: a skipped guard, or a local instruction landing at one of its
positions and writing only its registers. -/
theorem win_cases {u u1 : TState} (ht : Tau kernel Assumptions.all L g u u1) :
    ∃ ins, kernel.code[u.pc]? = some ins ∧
      u.fault = none ∧
      ((ins.guard.isSome = true ∧ u1.pc = u.pc + 1 ∧ ∀ r, u1.regs r = u.regs r) ∨
       (ins.op.isLocal = true ∧ u1.pc ∈ succs u.pc ins.op ∧
        ∀ r, r ∉ writesRegs ins.op → (Assumptions.emuSites.contains u.pc = true → r ∉ emuW u.pc) →
          u1.regs r = u.regs r)) := by
  unfold Tau out at ht
  cases hf : u.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[u.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      refine ⟨ins, rfl, rfl, ?_⟩
      cases hg : guardHolds u ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          refine .inl ⟨?_, rfl, fun _ => rfl⟩
          cases hq : ins.guard with
          | none => simp [hq, guardHolds, pure, Except.pure] at hg
          | some _ => rfl
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g u ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              refine .inr ⟨hl, ?_, localA_regs he⟩
              rcases localA_pc_emu he with (h | h) | ⟨h, hs⟩
              · cases hop : ins.op <;> simp_all [succs, nextPc]
              · cases hop : ins.op <;> simp_all [succs, BrxTarget]
              · rw [h]
                exact List.mem_append_right _ (by simp; exact List.contains_iff_mem.mp hs)
          · simp [hl] at ht

/-- **A local step from inside the window stays inside and keeps the registers `R`.** -/
theorem win_fwd {S R} (hw : fwdOk S R = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h : inS S u.pc = true) :
    inS S u1.pc = true ∧ ∀ r ∈ R, u1.regs r = u.regs r := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get hw hc
  rw [Nat.zero_add] at this
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, Option.isNone_iff_eq_none] at this
  obtain ⟨hg, hl⟩ := this
  rcases hk with ⟨hs, hp, hr⟩ | ⟨hl', hp, hr⟩
  · have hs' : ins.guard ≠ none := by simpa [Option.isSome_iff_ne_none] using hs
    exact ⟨by rw [hp]; exact hg.resolve_left hs', fun r _ => hr r⟩
  · rcases hl with hl | ⟨⟨hs, hR⟩, hemu⟩
    · simp [hl'] at hl
    · refine ⟨by simpa using hs _ hp, fun r hrR => hr r ?_ fun hq => absurd
        (List.contains_iff_mem.mp hq) (by simpa using hemu)⟩
      have := hR r hrR
      simpa using this

/-- **Local steps from inside the window stay inside and keep the registers `R`.** -/
theorem win_keep {S R} (hw : fwdOk S R = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hu : inS S u.pc = true) :
    inS S v.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r := by
  induction h with
  | refl => exact ⟨hu, fun _ _ => rfl⟩
  | tail _ ht ih =>
    obtain ⟨a, b⟩ := win_fwd hw ht ih.1
    exact ⟨a, fun r hr => (b r hr).trans (ih.2 r hr)⟩

/-- **A local step into the window comes from the window** (or lands at `lo`, from outside). -/
theorem win_back {S lo} (hw : enterOk S lo = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h : inS S u1.pc = true) (hn : inS S u.pc = false) :
    u1.pc = lo := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get hw hc
  rw [Nat.zero_add] at this
  simp only [hn, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at this
  obtain ⟨hg, hl⟩ := this
  rcases hk with ⟨hs, hp, hr⟩ | ⟨hl', hp, hr⟩
  · rw [hp] at h ⊢
    rcases hg with (hg | hg) | hg
    · simp [hg] at hs
    · rw [hg] at h; cases h
    · exact hg
  · rcases hl with hl | hl
    · simp [hl'] at hl
    · rcases hl _ hp with hq | hq
      · rw [h] at hq; cases hq
      · exact hq

/-- **The first entry into the window** lands at `lo`. -/
theorem first_entry {S lo} (hw : enterOk S lo = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hu : inS S u.pc = false)
    (hv : inS S v.pc = true) : ∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u w ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) w v ∧ w.pc = lo ∧
      inS S w.pc = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [hu] at hv; cases hv
  | head ht hr ih =>
    rename_i a b
    by_cases hb : inS S b.pc = true
    · exact ⟨b, .single ht, hr, win_back hw ht hb hu, hb⟩
    · obtain ⟨w, h1, h2, h3, h4⟩ := ih (by simpa using hb)
      exact ⟨w, .head ht h1, h2, h3, h4⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinLane -/

section

public section

/-! # A state of a lane inside a window comes from an event at its edge

A state between two events at a position of a window `S` (`winOk S R`, a scan of the code) is
reached by local steps from the state after the last event of the lane, which is an event of
`entryEvents S`; the registers `R` are those of that state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

theorem win_start {S R} (hf : fwdOk S R = true) (hb : enterOk S 0 = true) (h0 : inS S 0 = false)
    {u v : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v)
    (hv : inS S v.pc = true) : inS S u.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r := by
  have hu : inS S u.pc = true := by
    by_contra hn
    obtain ⟨w, -, -, e, hw⟩ := first_entry hb h (by simpa using hn) hv
    rw [e, h0] at hw
    cases hw
  exact ⟨hu, (win_keep hf h hu).2⟩

/-- **An event keeps the registers its instruction does not write.** -/
theorem estep_keeps {s t0 : TState} {e : Event}
    (hes : EStep kernel Assumptions.all L g s e (some t0)) :
    ∀ ins, kernel.code[s.pc]? = some ins → ∀ r, r ∉ EventFrame.eventWrites ins.op →
      t0.regs r = s.regs r := by
  intro ins hc r hr
  obtain ⟨ins', hc', hnl, hf⟩ := EventFrame.estep_event_source hes
  have e : ins' = ins := Option.some.inj (hc'.symm.trans hc)
  subst e
  have he : Assumptions.emuSites.contains s.pc = false := by
    cases h : Assumptions.emuSites.contains s.pc
    · rfl
    · have := List.all_eq_true.mp emu_local s.pc (by simpa using h)
      simp [hc] at this
      simp [this] at hnl
  have hloc : ∀ op u, execLocalA Assumptions.all L g s op = .ok u → LocalFrame op s u :=
    fun op u hx => execLocalA_frame rulesFrame hx (segFree he)
  have hframe := Ref.PrologueVals.eventTmpl_kept_at (op := ins'.op) hloc
  exact EventFrame.callbackFrame_fires hframe hf r hr

/-- **The last event before a state in the window**: its position is at the window's edge, the
state after it is in the window, and the window keeps the registers `R`. -/
theorem lane_set_gen {S : List (Nat × Nat)} {R : List Nat}
    (hst : ∀ {u v : TState}, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v →
      inS S v.pc = true → inS S u.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r)
    (h0 : inS S 0 = false) {X : Execution}
    {t : TState} (hl : Iface.LaneState L X g t) (ht : inS S t.pc = true) :
    ∃ k e t0, (X.tr g)[k]? = some e ∧ Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1))
      (some t0) ∧ (∃ s, EStep kernel Assumptions.all L g s e (some t0)) ∧
      e.pc ∈ entryEvents S ∧ inS S t0.pc = true ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t ∧
      ∀ r ∈ R, t.regs r = t0.regs r := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ : ∃ k0 ≤ (X.tr g).length,
      Run kernel Assumptions.all L g {} ((X.tr g).take k0) (some t0) := by
    by_cases h : k ≤ (X.tr g).length
    · exact ⟨k, h, hr⟩
    · refine ⟨_, le_rfl, ?_⟩
      rw [List.take_length]
      rwa [List.take_of_length_le (by omega)] at hr
  obtain ⟨hin, hkeep⟩ := hst hrt ht
  cases k0 with
  | zero =>
    rw [List.take_zero] at hr0
    cases hr0
    exact absurd hin (by simp [h0])
  | succ k' =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k']? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hr1 := hr0
    rw [List.take_add_one, he, Option.toList_some] at hr0
    obtain ⟨u, s, -, -, hes⟩ := Frame5.run_unsnoc _ e hr0
    obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
    have hp := post_pc hes
    have hpe := EventFrame.estep_source_pc hes
    refine ⟨k', e, t0, he, hr1, ⟨s, hes⟩, ?_, hin, hrt, hkeep⟩
    rw [hpe]
    have hdis : inS S s.pc = true ∨ inS S (s.pc + 1) = true := by
      have : t0.pc = s.pc ∨ t0.pc = s.pc + 1 := by omega
      rcases this with h | h <;> rw [h] at hin
      · exact .inl hin
      · exact .inr hin
    simpa [entryEvents] using mem_eventsOf (S := S) (n := 0) (k := s.pc) hc (by simpa using hnl)
      (by simpa using hdis)

/-- **The last event before a state in the window** (the scan `winOk`). -/
theorem lane_set {S R} (hf : fwdOk S R = true) (hb : enterOk S 0 = true)
    (h0 : inS S 0 = false) {X : Execution}
    {t : TState} (hl : Iface.LaneState L X g t) (ht : inS S t.pc = true) :
    ∃ k e t0, (X.tr g)[k]? = some e ∧ Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1))
      (some t0) ∧ (∃ s, EStep kernel Assumptions.all L g s e (some t0)) ∧
      e.pc ∈ entryEvents S ∧ inS S t0.pc = true ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t ∧
      ∀ r ∈ R, t.regs r = t0.regs r :=
  lane_set_gen (fun h hv => win_start hf hb h0 h hv) h0 hl ht

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

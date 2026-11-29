-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Lib.WinFacts
public import Kernels.InklingRelDecode.Proof.Lib.WinLane
public import Kernels.InklingRelDecode.Proof.Lib.WinSet

@[expose] public section

/-! # A state entered by an event is the state after it

A state of the lane at a position that no local step reaches and only the event just before it
continues at is the state after that event, which is an event of the trace. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Flow

variable {L : Launch} {g : Nat}

/-- No event is at `P`. -/
def evPre (P : Nat) : Bool := scanCode (fun pc ins => ins.op.isLocal || pc != P) kernel.code 0

/-- **The state at `P` is the state after the event before it.** -/
theorem ev_before {P} (hpr : predOk P [] = true) (hev : evPre P = true) (hP : P ≠ 0)
    {X : Execution} {c : TState} (hl : Iface.LaneState L X g c) (hpc : c.pc = P) :
    ∃ k e, (X.tr g)[k]? = some e ∧ e.pc + 1 = P ∧
      Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some c) := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨x, hx, ht⟩
  · cases k0 with
    | zero =>
      exfalso
      rw [List.take_zero] at hr0
      cases hr0
      simp at hpc
      omega
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine ⟨k, e, he', ?_, hr0⟩
      obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsp := EventFrame.estep_source_pc hes
      have hsc := scanCode_get hev hci
      rw [Nat.zero_add] at hsc
      simp only [hnl, Bool.false_or, bne_iff_ne, ne_eq] at hsc
      omega
  · have := pred_of_tau hpr ht hpc
    simp at this

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

@[expose] public section

/-! # A window that only keeps registers

The window `S` need not be closed under the local steps: states that leave it never come back
(`enterOk S 0`), and a step from a position of `S` writes none of `R` (`keepOk`). A state in the
window is then reached from the last event with the registers `R` unchanged. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Flow

variable {L : Launch} {g : Nat}

/-- **The keeping scan**: a local instruction at a position of `S` writes none of `R`. -/
def keepOk (S : List (Nat × Nat)) (R : List Nat) : Bool :=
  scanCode (fun pc ins => !inS S pc || (!ins.op.isLocal ||
    (R.all (fun r => !(writesRegs ins.op).contains r) && !Assumptions.emuSites.contains pc)))
    kernel.code 0

theorem keep_step {S R} (hw : keepOk S R = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h : inS S u.pc = true) :
    ∀ r ∈ R, u1.regs r = u.regs r := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get hw hc
  rw [Nat.zero_add] at this
  simp only [h, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, List.all_eq_true] at this
  rcases hk with ⟨-, -, hr⟩ | ⟨hl', -, hr⟩
  · exact fun r _ => hr r
  · rcases this with hl | ⟨hR, hemu⟩
    · simp [hl'] at hl
    · exact fun r hrR => hr r (by simpa using hR r hrR) fun hq =>
        absurd (List.contains_iff_mem.mp hq) (by simpa using hemu)

/-- **A state in the window comes from a state in the window with the registers `R`.** -/
theorem win_start_keep {S R} (hf : keepOk S R = true) (hb : enterOk S 0 = true)
    (h0 : inS S 0 = false) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v)
    (hv : inS S v.pc = true) : inS S u.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r := by
  induction h with
  | refl => exact ⟨hv, fun _ _ => rfl⟩
  | tail hab hbc ih =>
    rename_i b c
    have hb' : inS S b.pc = true := by
      by_contra hn
      have := win_back hb hbc hv (by simpa using hn)
      rw [this, h0] at hv
      cases hv
    obtain ⟨hu, hk⟩ := ih hb'
    exact ⟨hu, fun r hr => (keep_step hf hbc hb' r hr).trans (hk r hr)⟩

/-- **The last event before a state in a keeping window** (`lane_set` for `keepOk`). -/
theorem lane_set_keep {S R} (hf : keepOk S R = true) (hb : enterOk S 0 = true)
    (h0 : inS S 0 = false) {X : Execution}
    {t : TState} (hl : Iface.LaneState L X g t) (ht : inS S t.pc = true) :
    ∃ k e t0, (X.tr g)[k]? = some e ∧ Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1))
      (some t0) ∧ (∃ s, EStep kernel Assumptions.all L g s e (some t0)) ∧
      e.pc ∈ entryEvents S ∧ inS S t0.pc = true ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t ∧
      ∀ r ∈ R, t.regs r = t0.regs r :=
  lane_set_gen (fun h hv => win_start_keep hf hb h0 h hv) h0 hl ht

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

@[expose] public section

/-! # The sum register from pc 2562 to the epilogue's wait

The three local instructions from 2562 to the wait of pc 2565 do not write register 1915. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof PTX.Flow

variable {L : Launch} {g : Nat}

def emS : List (Nat × Nat) := [(2562, 2565)]

theorem em_fwd : fwdOk emS [1915] = true := by decide +kernel

/-- **A state at pc 2562 and the wait's state agree on register 1915.** -/
theorem em_keep {t s : TState} (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t s)
    (hpc : t.pc = 2562) : s.regs 1915 = t.regs 1915 :=
  (win_keep em_fwd ht (by rw [hpc]; decide)).2 1915 (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

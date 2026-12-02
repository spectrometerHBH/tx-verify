-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.DataStart
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.TypedWindow

/-! ## Softmax.Data.LaneStopV -/

section

/-! # The native machine state before the last event of a lane

`lane_stop5` is `lane_stop` on the native value thread `lateThread`: the softmax value state `y`
before an event of a data lane, its native facts (`softValEx`) at the state where the event
fired, and the typing of its words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption Control Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The stop before an event** on the native value thread, with the induction of the value
machine. -/
public theorem lane_stop_core5 {m : Mem0} {X : Execution} {k : Nat} {e : Event} {t0 : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some e)
    (hr1 : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t0))
    (lo : 574 < e.pc) (hi : e.pc < 2331) :
    ∃ ent y sp, y.c.site.pc = e.pc ∧ (softValEx ent L g).AtD y sp ∧
      EStep kernel Assumptions.all L g sp e (some t0) ∧
      ∀ J : Nat → Data.D → Prop, (∀ k, J k {}) →
        (∀ k ent old y e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
          e.pc = old.c.site.pc → succ ent L g old e = some (some y) → J k old → J (k + 1) y) →
        J k y := by
  have hk : (X.tr g)[k]? = some e := get
  have len : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hk).1.le
  obtain ⟨u, s, -, -, hes⟩ := Frame5.run_unsnoc _ e (by
    rw [List.take_add_one, hk, Option.toList_some] at hr1
    exact hr1)
  have clean : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨ins1, hc1, -, hf1⟩ := EventFrame.estep_event_source hes
    exact fires_some_not_ub hf1 e.pc f (by cases e; simp_all)
  obtain ⟨w, ent, d, n, hsc, atpc⟩ := at_site hp hX get clean lo hi
  obtain ⟨y, hy, hs0⟩ := lateSoft_of_control hsc
  have nub := Frame5.noUbBefore_of_get hX get
  obtain ⟨sp, ins0, hat, -, -, hes'⟩ := Frame5.post_event (C := lateThread Q L)
    (fun g h => lateThread_sound hp h) hX get hr1 hs0
  change (softValEx ent L g).AtD y sp at hat
  exact ⟨ent, y, sp, by rw [hy]; exact atpc.symm, hat, hes', fun J init step =>
    soft_induct hp hX J init step k len _ hs0 nub w ent y n rfl⟩

/-- **The stop before an event** on the native value thread, with the typing of `y`'s words. -/
public theorem lane_stop5 {m : Mem0} {X : Execution} {k : Nat} {e : Event} {t0 : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (lane : g % L.block < 128) (get : X.get (g, k) = some e)
    (hr1 : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t0))
    (lo : 574 < e.pc) (hi : e.pc < 2331) :
    ∃ ent y sp, y.c.site.pc = e.pc ∧ (softValEx ent L g).AtD y sp ∧
      EStep kernel Assumptions.all L g sp e (some t0) ∧ VTyp y.v ∧ NiVals y.v := by
  obtain ⟨ent, y, sp, h1, h2, h3, ind⟩ := lane_stop_core5 hp hX get hr1 lo hi
  exact ⟨ent, y, sp, h1, h2, h3, ind (fun _ y => VTyp y.v ∧ NiVals y.v)
    (fun _ => ⟨⟨fun _ => bw_dflt, fun _ => bw_dflt, fun x hx => by simp at hx⟩, ni_init⟩)
    fun k ent old y e he hu pc hn hv => soft_ni_step hp hX hf hS (h5 lane) he hu pc hn hv⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end

/-! ## Softmax.Data.LaneStopO -/

section

public section

/-! # The accumulator words of the value state are numbers

The words the accumulator load of pc 2260 returned (`Vals.ov`) are numbers when the loads of the
lane are: `lane_stop_o` is `lane_stop5` with that fact about the machine state `y`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption Control Soft

variable {Q : Params} {L : Launch} {g : Nat}

/-- The accumulator words of the value state are numbers. -/
@[expose] def OTyp (v : Vals) : Prop := ∀ x ∈ v.ov, SK.fl.Has x

/-- **The step keeps the accumulator words numbers**, given the words of the load of pc 2260. -/
theorem otyp_step {d : D} {ev : Event} {s : Site} (hv : OTyp d.v)
    (ho : d.c.site = .ldO → ∀ a vals sh, ev.kind = .tc (.ld a vals sh) → ∀ x ∈ vals,
      SK.fl.Has x) : OTyp (record L d ev s) := by
  unfold record
  split <;> (try dsimp only) <;> (try split) <;> first | exact hv | exact ho ‹_› _ _ _ ‹_›

/-- **The stop before an event**, with the typing of the value state and of its accumulator
words: the loads of pc 2260 of the lane return numbers (`hO`). -/
public theorem lane_stop_o {m : Mem0} {X : Execution} {k : Nat} {e : Event} {t0 : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hO : ∀ k a vals sh, X.get (g, k) = some ⟨2260, .tc (.ld a vals sh)⟩ → ∀ x ∈ vals,
      SK.fl.Has x)
    (lane : g % L.block < 128) (get : X.get (g, k) = some e)
    (hr1 : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t0))
    (lo : 574 < e.pc) (hi : e.pc < 2331) :
    ∃ ent y sp, y.c.site.pc = e.pc ∧ (softValEx ent L g).AtD y sp ∧
      EStep kernel Assumptions.all L g sp e (some t0) ∧ NiVals y.v ∧ OTyp y.v := by
  obtain ⟨ent, y, sp, h1, h2, h3, ind⟩ := lane_stop_core5 hp hX get hr1 lo hi
  obtain ⟨⟨-, ni⟩, ot⟩ := ind (fun _ y => (VTyp y.v ∧ NiVals y.v) ∧ OTyp y.v)
    (fun _ => ⟨⟨⟨fun _ => bw_dflt, fun _ => bw_dflt, fun x hx => by simp at hx⟩, ni_init⟩,
      fun x hx => by simp at hx⟩)
    fun k ent old y e he hu pc hn hv => by
      refine ⟨soft_ni_step hp hX hf hS (h5 lane) he hu pc hn hv.1, ?_⟩
      obtain ⟨c', -, rfl⟩ := succ_inv hn
      refine otyp_step hv.2 fun hs a vals sh hk x hx => ?_
      have e1 : e.pc = 2260 := by rw [pc, hs]; rfl
      obtain ⟨pc0, kind⟩ := e
      change pc0 = 2260 at e1
      subst e1
      change kind = _ at hk
      subst hk
      exact hO k a vals sh he x hx
  exact ⟨ent, y, sp, h1, h2, h3, ni, ot⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

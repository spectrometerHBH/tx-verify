-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Ld
import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Preload
public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Scan
import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Store
import Kernels.InklingRelDecode.Proof.Ref.PrologueV5Init

public section

/-! # The prologue as a native V5 site machine: the step obligation and the hand-offs

`Ref.Prologue.machine Q L g w` (`Ref/Prologue.lean`) meets the site-machine step obligation at
every state (`stepAt`); its first state is the startup's `.dp` exit (`atD_init`, `inv_init`) and
its exit at pc 574 hands the thread to the softmax (`next_exit`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-- **Every prologue state meets the site-machine step obligation**, with its post-event
obligation. -/
theorem stepR_all (hp : Pre Q L m) (d : D) : StepAtR Q L g w d := by
  obtain ⟨s, a, b, c, e, f⟩ := d
  cases s with
  | sMax => exact step_sMax a b c e f
  | ld k =>
    match k with
    | 0 => exact step_ld0 a b c e f
    | 1 => exact step_ld1 a b c e f
    | 2 => exact step_ld2 hp a b c e f
  | el i => exact step_el i a b c e f
  | init i => exact step_init i a b c e f
  | fnc0 => exact step_fnc0 a b c e f
  | bar2 => exact step_bar2 hp a b c e f
  | pb k j => exact step_pb hp k j a b c e f
  | arr k => exact step_arr hp k a b c e f
  | lb k h => exact step_lb hp k h a b c e f
  | psh k => exact step_psh hp k a b c e f
  | pel k j => exact step_pel hp k j a b c e f
  | ptc k j => exact step_ptc hp k j a b c e f
  | ldq j => exact step_ldq hp j a b c e f
  | stq i j => exact step_stq i j a b c e f
  | fnc1 => exact step_fnc1 a b c e f
  | st8 => exact step_st8 a b c e f
  | st9 j => exact step_st9 j a b c e f
  | bar18 => exact step_bar18 a b c e f
  | exit => exact step_exit a b c e f

/-- **Every prologue state meets the site-machine step obligation.** -/
theorem stepAt_all (hp : Pre Q L m) (d : D) : (machine Q L g w).StepAt d :=
  (stepR_all hp d).step

/-- **The step obligation of the prologue's states other than its exit** (the shape the
composition of the data threads uses). -/
theorem stepAt (hp : Pre Q L m) (d : D) (_hx : d.site ≠ .exit) : (machine Q L g w).StepAt d :=
  stepAt_all hp d

/-- **Entry hand-off**: a thread at pc 27 with no pending access or fault, whose registers meet
the entry contract and the frame, is at the machine's first state. -/
theorem atD_init {R0 : Nat → Option Value} {t : TState} (hpc : t.pc = 27) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hf : t.fault = none) (hR : Entry Q L g w R0) (hF : Frame R0 t) :
    (machine Q L g w).AtD (machine Q L g w).init t :=
  ⟨R0, hpc, hsub, hacc, hf, hR, hF, trivial⟩

/-- The first state satisfies the invariant. -/
theorem inv_init : (machine Q L g w).inv (machine Q L g w).init :=
  ⟨⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide : ¬41 ≤ Site.pc .sMax),
    fun h => absurd h (by decide : ¬130 ≤ Site.pc .sMax)⟩

/-- **Exit**: at `.exit` (pc 574) the machine hands the thread over. -/
theorem next_exit {d : D} {ev : Event} (hd : d.site = .exit) :
    (machine Q L g w).next d ev = some none := by
  obtain ⟨s, a, b, c, e, f⟩ := d
  subst hd
  rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

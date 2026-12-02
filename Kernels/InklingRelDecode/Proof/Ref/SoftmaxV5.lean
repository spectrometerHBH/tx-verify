-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Base

public section

/-! # The softmax warps as a pure-PCC V5 site machine (`Ref/SoftmaxV5.lean`)

`machine e L g R0` (`Ref/Softmax.lean`) is the softmax role as a `.deferred` `SiteMachine` of
the kernel under `Assumptions.all`, with the transition system of the legacy
`Softmax.Control.code`. `stepAt' proves its step obligation at every state, given the hand-off
registers `EntryRegs`. A crossing between two sites runs the control instructions symbolically
(`Ref/SoftmaxV5Head.lean`, `Ref/SoftmaxV5Loop.lean`) and the float, conversion and address code
as havoc stretches that keep the control registers (`Ref/SoftmaxV5Seg.lean`); a fault of the
float code ends the crossing in undefined behaviour, which the deferred machine allows.
`postL` strengthens the step: every undefined behaviour a crossing ends in is local (`LocUb`,
`Ref/SoftmaxV5SegL.lean`), so it is never the next site's event.

* **Entry contract** (`atD_init`): at pc 574 the state predicate of the initial state asks only
  the pc, no pending access or fault and the frame `Frame R0 t`; `stepAt` needs `EntryRegs`.
* **Exit contract** (`atD_epilogue`): at the first epilogue poll (pc 2565) the frame holds, and the
  row predicate, skip predicate, token, head, column offset and poll parity have their values. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The step obligation and the strict post of the softmax machine at every state.** -/
theorem stepAtL (hE : EntryRegs e L g R0) : ∀ d, StepAtL e L g R0 d := by
  rintro ⟨s, i, v⟩
  cases s with
  | setMaxReg => exact step_setMaxReg
  | bar0 => exact step_bar0 hE
  | pre j => exact step_pre hE j
  | nxt j => exact step_nxt hE j
  | waitS => exact step_waitS hE
  | shfl4 => exact step_shfl4
  | ldS => exact step_ldS
  | waitLd => exact step_waitLd
  | shfl5 => exact step_shfl5
  | shfl6 => exact step_shfl6 hE
  | waitO => exact step_waitO
  | bar22 => exact step_bar22
  | shfl7 => exact step_shfl7
  | shfl8 => exact step_shfl8
  | shfl9 => exact step_shfl9
  | shfl10 => exact step_shfl10
  | store10 => exact step_store10
  | bar23 => exact step_bar23
  | ldL => exact step_ldL
  | shfl11 => exact step_shfl11
  | shfl12 => exact step_shfl12 hE i v
  | ldO => exact step_ldO
  | waitLdO => exact step_waitLdO
  | bar24 => exact step_bar24
  | stO => exact step_stO
  | waitStO => exact step_waitStO
  | bar20 => exact step_bar20
  | tmemSt => exact step_tmemSt
  | tmemWait => exact step_tmemWait
  | bar21 => exact step_bar21 hE
  | arrive => exact step_arrive hE
  | epilogue => exact step_epilogue

/-- **The step obligation of the softmax machine at every state**, given the step at the rescale
decision (`.shfl12`, see `step_shfl12`). -/
theorem stepAt (hE : EntryRegs e L g R0)
    (_h12 : ∀ i v, (machine e L g R0).StepAt ⟨.shfl12, i, v⟩) :
    ∀ d, (machine e L g R0).StepAt d :=
  fun d => (stepAtL hE d).1

/-- **The step obligation of the softmax machine at every state**, the rescale decision
included (`step_shfl12`, `Ref/SoftmaxV5Shfl12.lean`). -/
theorem stepAt' (hE : EntryRegs e L g R0) : ∀ d, (machine e L g R0).StepAt d :=
  fun d => (stepAtL hE d).1

/-- **The strict post of the softmax machine at every state**: a continuing firing of a site
reaches the successor's state predicate or a state whose undefined behaviour is local. -/
theorem postL (hE : EntryRegs e L g R0) : ∀ d, PostL e L g R0 d :=
  fun d => (stepAtL hE d).2

/-- **Entry contract**: the state predicate of the initial state at the prologue hand-off. -/
theorem atD_init {t : TState} :
    (machine e L g R0).AtD (machine e L g R0).init t ↔
      t.pc = 574 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Frame R0 t :=
  ⟨fun ⟨h1, h2, h3, h4, h5, _, _⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5, trivial, fun h => h.elim⟩⟩

/-- **Exit contract**: what the softmax code hands to the epilogue at its first poll. -/
theorem atD_epilogue {i : Nat} {v : Carry} {t : TState}
    (h : (machine e L g R0).AtD ⟨.epilogue, i, v⟩ t) :
    t.pc = 2565 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Frame R0 t ∧
      t.regs rValid = some (.pred (validRow e (g % L.block))) ∧
      t.regs rSkip = some (.pred (decide (e.blocks = 0 ∨ 2 ^ 31 ≤ e.blocks))) ∧
      t.regs rTok = some (b32 (token (g % L.block))) ∧
      t.regs rHeadRow = some (u32 (e.head + headInGroup (g % L.block))) ∧
      t.regs rCol = some (b64 (g % L.block / 16 % 2 * 64)) ∧
      t.regs rPar0 = some (b32 0) := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨⟨e1, e2, e3, e4⟩, h6, h7⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, e3, h6, e1, e2, e4, h7⟩

end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

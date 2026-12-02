-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5SegL

/-! ## Ref.SoftmaxV5Base -/

section

public section

/-! # The softmax machine's registers and site steps (`Ref/SoftmaxV5Base.lean`)

The register anchors of `Ref/Softmax.lean` as numbers, the write set of the softmax code, the
register part `AtR` of the state predicate, and the combinator `stepAt_of` that turns a site
event and a crossing to the successor into the machine's step obligation. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

noncomputable section

/-! ## Anchors -/

theorem regs_in : rTid = 462 ∧ rQlen = 481 ∧ rSplit = 478 ∧ rNbias = 483 ∧ rBlocks = 486 ∧
    rLimitW = 487 ∧ rSplits = 532 ∧ rHead = 490 ∧ rLead = 177 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem regs_early : rTok = 496 ∧ rHeadRow = 497 ∧ rValid = 175 ∧ rCol = 1956 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem regs_loop : rBlk = 1958 ∧ rLim = 1959 ∧ rI = 2446 ∧ rN = 1913 ∧ rN1 = 502 ∧
    rI1 = 1993 ∧ rSkip = 173 ∧ rPar0 = 1760 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

/-- Rewrite the register anchors to numbers. -/
macro "soft_regs" : tactic => `(tactic|
  simp only [regs_in, regs_early, regs_loop] at *)

/-! ## The write set -/

theorem mem_writes {pc r : Nat} (hpc : pc ∈ regionPcs) (hr : r ∈ writesOf (instrAt pc).op) :
    r ∈ softmaxWrites :=
  List.mem_flatMap.mpr ⟨pc, hpc, hr⟩

theorem mem_region {pc : Nat} (h : (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566)) :
    pc ∈ regionPcs := by
  simp only [regionPcs, List.mem_append, List.mem_range'_1]
  omega

/-- The local writes of a stretch of the softmax code are softmax writes. -/
theorem writes_of {a b : Nat} (h : (574 ≤ a ∧ b ≤ 2332) ∨ (2560 ≤ a ∧ b ≤ 2566)) :
    ∀ pc, a ≤ pc → pc < b → ∀ r ∈ Proof.writesRegs (instrAt pc).op, r ∈ softmaxWrites :=
  fun _ h1 h2 _ hr => mem_writes (mem_region (by omega)) (List.mem_append_left _ hr)

/-- The writes of a site event are softmax writes. -/
theorem event_writes {pc : Nat} (h : (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566)) :
    ∀ r ∈ writesOf (instrAt pc).op, r ∈ softmaxWrites :=
  fun _ hr => mem_writes (mem_region h) hr

/-! ## The register part of the state predicate -/

/-- The register part of `AtD`. -/
@[expose] def AtR (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D)
    (R : Nat → Option Value) : Prop :=
  Frame R0 { regs := R } ∧ Ctl e L g d { regs := R } ∧
    (Guarded d.site → R (guardAt (Site.pc d.site)) = some (.pred true))

theorem atD_of {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (hpc : t.pc = Site.pc d.site) (hs : t.sub = 0) (ha : t.acc = [])
    (hf : t.fault = none) (h : AtR e L g R0 d t.regs) : AtD e L g R0 d t :=
  ⟨hpc, hs, ha, hf, h⟩

theorem atR_of {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value} {d : D}
    {t : TState} (h : AtD e L g R0 d t) : AtR e L g R0 d t.regs :=
  h.2.2.2.2

/-! ## Site steps -/

section Steps
variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The strict post of a site**: every continuing firing of the site instruction stops the
machine or reaches its successor's state predicate, or a state whose undefined behaviour is local
(`LocUb`), never a site event. -/
@[expose] def PostL (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ {t ev u} (ins : Instr), AtD e L g R0 d t → Inv e (g % L.block) d →
    kernel.code[Site.pc d.site]? = some ins →
    Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    Proof.Softmax.Control.next e L g d ev = some none ∨
    ∃ d', Proof.Softmax.Control.next e L g d ev = some (some d') ∧ Inv e (g % L.block) d' ∧
      ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧
        (AtD e L g R0 d' u' ∨ ∃ f, out kernel Assumptions.all L g u' = .ev (.ub f) ∧ LocUb u')

/-- The machine's step obligation at a site together with its strict post. -/
@[expose] def StepAtL (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  (machine e L g R0).StepAt d ∧ PostL e L g R0 d

/-- **The site combinator**: a non-local site whose every continuing firing stops the machine or
reaches its successor's registers. -/
theorem stepAt_of {d : D} {ins : Instr} (hcode : kernel.code[Site.pc d.site]? = some ins)
    (hloc : ins.op.isLocal = false) (hg : guardOk d ins.guard)
    (hpost : ∀ {t ev u}, AtD e L g R0 d t → Inv e (g % L.block) d →
      Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
      Proof.Softmax.Control.next e L g d ev = some none ∨
      ∃ d', Proof.Softmax.Control.next e L g d ev = some (some d') ∧ Inv e (g % L.block) d' ∧
        ReachesL L g u (Site.pc d'.site) (AtR e L g R0 d')) :
    StepAtL e L g R0 d := by
  refine ⟨⟨fun _ => ⟨ins, hcode, hloc, hg⟩, ?_⟩, ?_⟩
  · intro t ev u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', hn, hi', u', hu, hr⟩
    · exact .inl (.inl hn)
    · refine .inl (.inr ⟨d', u', hn, hu, ?_⟩)
      rcases hr with ⟨h1, h2, h3, h4, h5⟩ | ⟨f, hub, -⟩
      · exact .inl ⟨atD_of h1 h2 h3 h4 h5, hi'⟩
      · exact .inr ⟨f, hub⟩
  · intro t ev u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', hn, hi', u', hu, hr⟩
    · exact .inl hn
    · refine .inr ⟨d', hn, hi', u', hu, ?_⟩
      rcases hr with ⟨h1, h2, h3, h4, h5⟩ | hub
      · exact .inl (atD_of h1 h2 h3 h4 h5)
      · exact .inr hub

/-- The continuation of a site event either faults or keeps the registers outside the event's
writes. -/
theorem event_post {d : D} {ins : Instr} {t u : TState} {evt : Event}
    (hframe : CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hf : Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) evt (some u)) :
    EvPost t (writesOf ins.op) u :=
  callbackFrame_fires hframe hf

/-- From a site event's continuation, a crossing from the next pc reaches the successor. -/
theorem reaches_of_post {t u : TState} {W : List Nat} {b : Nat}
    {P Q : (Nat → Option Value) → Prop} (hev : EvPost t W u)
    (hP : ∀ R, (∀ r, r ∉ W → R r = t.regs r) → P R) (hseg : SegL L g (t.pc + 1) b P Q) :
    ReachesL L g u b Q := by
  rcases hev with ⟨f, hf⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact reachesL_fault hf
  · exact hseg u h1 h2 h3 h4 (hP _ h5)

end Steps

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

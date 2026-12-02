-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Softmax.Data.BiasAt
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.RescaleState

/-! ## Softmax.Soft.Typed -/

section

/-! # The words of the value state are typed along the trace

The bias words a thread's loads return are `bf16` numbers (`bias_half`), so the words its value
state holds are bias words; given that the scores its score load returns are numbers, the state is
typed (`VTyp`) at every softmax state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The step keeps the value state typed**, when the score loads return numbers. -/
public theorem vtyp_succ {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    {k : Nat} {ent : Control.Entry} {old y : Data.D} {e : Event} (he : X.get (g, k) = some e)
    (pc : e.pc = old.c.site.pc) (hn : succ ent L g old e = some (some y)) (hv : VTyp old.v) :
    VTyp y.v := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨pc0, kind⟩ := e
  refine vtyp_step hv (fun ⟨j, hj⟩ a bs hk => ?_) (fun hs a vals sh hk => ?_)
  · have site : (∃ j : Fin 64, pc0 = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc0 = 1124 + 2 * j.val := by
      rcases hj with h | h <;> rw [h] at pc
      · exact .inl ⟨j, pc⟩
      · exact .inr ⟨j, pc⟩
    cases hk
    obtain ⟨x, hx⟩ := bias_half hp hX hf he site
    show Bw ((rebuild 3 bs).toOption.getD (b32 0))
    rw [hx]
    exact Or.inl ⟨x, rfl⟩
  · cases hk
    have h0 : pc0 = 1265 := pc.trans (by rw [hs]; rfl)
    subst h0
    exact hS k a vals sh he

/-- **The value state is typed at every softmax state**, when the score loads return numbers. -/
public theorem soft_vtyp {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n → VTyp y.v := by
  refine soft_induct hp hX (fun _ y => VTyp y.v) (fun _ => ⟨fun _ => bw_dflt, fun _ => bw_dflt,
    fun x hx => by simp at hx⟩) ?_
  intro k ent old y e he hu pc hn hv
  exact vtyp_succ hp hX hf hS he pc hn hv

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

/-! ## Softmax.Soft.Ni -/

section

/-! # The maxima of the value state are typed along the trace

Given that the score loads return numbers and that the shuffles of pc 1838 send and bring numbers
or `-inf`, the value state is typed and its running maxima are numbers or `-inf` at every softmax
state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **A step of the value machine keeps the typing and the maxima.** -/
public theorem soft_ni_step {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      SK.ni.Has sent ∧ SK.ni.Has recv) {k : Nat} {ent : Control.Entry} {old y : Data.D}
    {e : Event} (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (pc : e.pc = old.c.site.pc) (hn : succ ent L g old e = some (some y))
    (hv : VTyp old.v ∧ NiVals old.v) : VTyp y.v ∧ NiVals y.v := by
  refine ⟨vtyp_succ hp hX hf hS he pc hn hv.1, ?_⟩
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  refine ni_step hv.2 fun hs mode a b c r ok hk => ?_
  have e1 : e.pc = 1838 := by rw [pc, hs]; rfl
  obtain ⟨pc0, kind⟩ := e
  change pc0 = 1838 at e1
  subst e1
  change kind = _ at hk
  subst hk
  exact h5 k mode a b c r ok he

/-- **The value state is typed and its maxima are numbers or `-inf`** at every softmax state. -/
public theorem soft_ni {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : ∀ k mode sent b c recv ok, X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ →
      SK.ni.Has sent ∧ SK.ni.Has recv) :
    ∀ k, k ≤ (X.tr g).length → ∀ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) →
      Frame5.NoUbBefore X g k → ∀ w ent y n, s = softVState w ent y n →
        VTyp y.v ∧ NiVals y.v := by
  refine soft_induct hp hX (fun _ y => VTyp y.v ∧ NiVals y.v) (fun _ => ⟨⟨fun _ => bw_dflt,
    fun _ => bw_dflt, fun x hx => by simp at hx⟩, ni_init⟩) ?_
  intro k ent old y e he hu pc hn hv
  exact soft_ni_step hp hX hf hS h5 he hu pc hn hv

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end

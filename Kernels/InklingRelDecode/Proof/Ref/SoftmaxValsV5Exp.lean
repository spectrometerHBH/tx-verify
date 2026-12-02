-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

/-! ## Ref.SoftmaxValsV5Exp -/

section

public section

/-! # The round keeps the exponent window's registers (`Ref/SoftmaxValsV5Exp.lean`)

From the shuffle of pc 2234 to the barrier of pc 999 the events of the round's sites and the code
between them (the round's local pcs and the pack of pcs 949 to 998, `xIvs`) write none of the
registers the exponent window leaves (`xKeys5`): `x_frame`. The words the window's inputs are made
of (`xKey`) do not change between the sites of the round (`xKey_step`). A state that performs the
event of an unguarded event instruction stops without undefined behaviour (`fired_stop`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt slook)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- The local pcs of the round after its sites, and the update and pack (pcs 949 to 998). -/
@[expose] def xIvs : List (Nat × Nat) := [(2235, 96), (949, 50)]

/-- The pcs of the sites of the round. -/
@[expose] def xPcs : List Nat :=
  [2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251, 2252, 2253, 2255, 2260, 2261, 2326,
    2328, 2329]

/-- The checks of a site of the round. -/
@[expose] def xOk (pc : Nat) : Bool :=
  (slook pc).isSome && evB (insAt pc).op && okPc xIvs (pc + 1) &&
    xKeys5.all (fun r => !(writesOf (insAt pc).op).contains r)

private theorem x_closed : Closed xIvs xKeys5 = true := by decide +kernel
private theorem x_oks : xPcs.all xOk = true := by decide +kernel

theorem xPc_mem {s : Site} (h : inRound s = true) : Ref.Softmax.Site.pc s ∈ xPcs := by
  cases s <;> first | (simp [inRound] at h; done) | decide +kernel

theorem fault_run {u t' : TState} {f : Fault} (hu : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') : t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
  · exact h.symm
  · unfold Tau out at hc
    simp [hu] at hc

/-- **The round keeps the exponent window's registers**: from a state of a site of the round, a
fault-free state the local steps reach after its event holds the state's `xKeys5`. -/
theorem x_frame {d : D} {t u t' : TState} {ev : Event} {ins : Instr}
    (hr : inRound d.c.site = true) (hat : Ref.Softmax.AtD e L g R0 d.c t)
    (hc : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hrun : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hft : t'.fault = none) : ∀ r ∈ xKeys5, t'.regs r = t.regs r := by
  have hok := List.all_eq_true.mp x_oks _ (xPc_mem hr)
  simp only [xOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain rfl : ins = insAt _ := Option.some.inj (hc.symm.trans (Ref.Softmax.code_at h1))
  obtain ⟨hpc, hs, ha, hft0, -⟩ := hat
  rcases callbackFrame_fires (ev_of h2 ⟨hs, ha, hft0⟩) hf with ⟨f, hfu⟩ |
    ⟨hupc, hus, hua, -, hreg⟩
  · obtain rfl := fault_run hfu hrun
    rw [hft] at hfu
    cases hfu
  · intro r hr'
    have hok : okPc xIvs u.pc = true := by rw [hupc, hpc]; exact h3
    have hnw : r ∉ writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op := by
      simpa using List.all_eq_true.mp h4 r hr'
    rw [closed_run x_closed hok hus hua hrun r hr', hreg r hnw]

theorem next_i_round {c c' : Control.D} {ev : Event} (hr : inRound c.site = true)
    (hn : Control.next e L g c ev = some (some c')) : c'.i = c.i := by
  cases hs : c.site <;> simp only [inRound, hs, Bool.false_eq_true] at hr <;>
    simp only [Control.next, hs] at hn <;> (try split at hn) <;> (try split at hn) <;>
    simp only [Option.some.injEq, reduceCtorEq] at hn <;> (try subst hn) <;> simp_all

/-- **The words of the window's inputs do not change** between the sites of the round. -/
theorem xKey_step {d d' : D} {ev : Event} (hr : inRound d.c.site = true)
    (hn : succ e L g d ev = some (some d')) (hr' : inRound d'.c.site = true) :
    xKey d' = xKey d := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hi := next_i_round hr hnc
  have h1 : c'.site ≠ .bar20 ∧ c'.site ≠ .tmemSt := by
    constructor <;> intro h <;> simp [h, inRound] at hr'
  have h2 : d.c.site ≠ .bar20 ∧ d.c.site ≠ .tmemSt := by
    constructor <;> intro h <;> simp [h, inRound] at hr
  simp only [xKey, m0, h1.1, h1.2, h2.1, h2.2, or_self, ↓reduceIte, hi]
  unfold record
  split <;> simp_all [inRound]

/-- The predecessors of the sites of the round, the barrier of pc 999 and the store of pc 1009:
the shuffle of pc 1838 or a site of the round, a site of the round, the barrier. -/
@[expose] def xPred (s z : Site) : Bool :=
  (!inRound z || decide (s = .shfl5) || inRound s) && (decide (z ≠ .bar20) || inRound s) &&
    (decide (z ≠ .tmemSt) || decide (s = .bar20))

theorem next_xPred {c c' : Control.D} {ev : Event} (h : Control.next e L g c ev = some (some c')) :
    xPred c.site c'.site = true := by
  have hloop : ∀ s t i, xPred s (Control.loopSite e t i) = true := by
    intro s t i
    unfold Control.loopSite
    split_ifs <;> simp [xPred, inRound]
  cases hs : c.site <;> simp only [Control.next, hs] at h <;> (try split at h) <;>
    (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;>
    first | rfl | exact hloop _ _ _

/-- **A state that performs the event of an unguarded event instruction** stops, without
undefined behaviour. -/
theorem fired_stop {pc : Nat} {t u : TState} {ev : Event} {ins : Instr} (he : evAt pc = true)
    (hpc : t.pc = pc) (hft : t.fault = none) (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev (some u)) :
    Stops kernel Assumptions.all L g t ∧
      ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f) := by
  simp only [evAt, hc, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at he
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    simp [out, hft, hpc, hc, he.1, he.2, guardHolds, pure, Except.pure]
  refine ⟨⟨_, hout⟩, fun f h => ?_⟩
  rw [hout] at h
  rw [Out.ev.inj h] at hf
  simp [Fires] at hf

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

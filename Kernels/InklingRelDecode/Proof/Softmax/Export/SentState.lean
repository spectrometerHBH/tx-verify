-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.DataStart
public import Kernels.InklingRelDecode.Proof.Common.Staged.LateThread
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentInputs
import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowSnapshot
import Kernels.InklingRelDecode.Proof.Cert.Shard3

/-! ## Softmax.Soft.SentState -/

section

/-! # The state of a lane at its shuffle of pc 1838

The word a lane sends at pc 1838 is register 1520 of its value state at the site of the shuffle,
which is the first window's result on the registers of the state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control
open PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

variable {Q : Params} {L : Launch} {g : Nat}

/-- **The word a lane sends at pc 1838** is the first window's result on its value state's
registers; the state is a softmax state at the site of the shuffle. -/
public theorem sent_state {m : Mem0} {X : Execution} {k : Nat} {mode : ShflMode} {b c : Nat}
    {recv : Value} {ok : Bool} {sent : Value} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (_hf : Follow Q L X)
    (get : X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩) :
    ∃ (w : Value) (ent : Control.Entry) (d : Control.D) (y : Data.D) (n : Cls → Nat),
      V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n)) ∧
      Control.Inv ent (g % L.block) d ∧
      V5.Frame.stateAt (lateThread Q L) X g k =
        some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)) ∧
      y.c = d ∧ y.c.site = .shfl5 ∧ sent = vFin (w1V ent L g y) 1520 := by
  have clean : ∀ f, (Event.mk 1838 (.shfl mode sent b c recv ok)).kind ≠ .ub f := fun _ => nofun
  obtain ⟨w, ent, d, n, hsc, hinv, atpc⟩ := at_site_inv hp hX get clean
    (by show 574 < 1838; omega) (by show 1838 < 2331; omega)
  obtain ⟨y, hy, hs⟩ := lateSoft_of_control hsc
  have site : y.c.site = .shfl5 := by
    have h7 : y.c.site.pc = 1838 := by
      have := atpc
      rw [← hy] at this
      exact this.symm
    revert h7
    cases y.c.site <;> repeat' first | decide +kernel | (rename_i i; revert i)
  refine ⟨w, ent, d, y, n, hsc, hinv, hs, hy, site, ?_⟩
  obtain ⟨t, ins, o, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX get hs (fun f h => by cases h)
  change (softValEx ent L g).AtD y t at ht
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) (eventTmpl Assumptions.all L g t ins.op) _ o at fire
  have h7 : Ref.Softmax.Site.pc y.c.site = 1838 := by rw [site]; rfl
  rw [h7] at hc fire
  have hins := Option.some.inj (hc.symm.trans (code_at% 1838))
  obtain ⟨hpc, -, -, hft⟩ : t.pc = 1838 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none := by
    obtain ⟨⟨-, -, -, ⟨⟨hpc, hsub, hacc, hft, -⟩, -⟩, -⟩, -⟩ := ht
    exact ⟨hpc.trans (by rw [show Ref.Softmax.Site.pc y.c.site = 1838 by rw [site]; rfl]),
      hsub, hacc, hft⟩
  have hc' : kernel.code[t.pc]? = some ins := by rw [hpc]; exact hc
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    subst hins
    simp [out, hft, hc', guardHolds, pure, Except.pure, Op.isLocal]
  have reg : t.regs 1520 = some (vFin (w1V ent L g y) 1520) := by
    refine w1_snap site (softVal_w1 ht) ⟨_, hout⟩ fun f hf' => ?_
    rw [hout] at hf'
    rw [Out.ev.inj hf'] at fire
    simp [Fires] at fire
  subst hins
  obtain ⟨same, -, -, -⟩ := Lib.shfl_operand (n := 16) (m := (16 : Nat)) (bv := 16) rfl rfl fire rfl
  exact Option.some.inj (same.symm.trans reg)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

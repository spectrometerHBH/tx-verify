-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Exp
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsSteps
public import Kernels.InklingRelDecode.Proof.Softmax.Data.SoftFired
import Kernels.InklingRelDecode.Proof.Cert.Shard4

/-! ## Softmax.Data.HeldSnap -/

section

/-! # The reduction's words at the native snapshots

The words a state after a reduction shuffle sends (the minimum of the previous shuffle's operand
and received word, `held_min5`) and the scratch word the first decision shuffle sends
(`held_word5`), read off the snapshots `HeldAt` of the native value machine. -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

variable {L : Launch} {g : Nat}

/-- A state at an unguarded event instruction stops. -/
private theorem stops_at {t : TState} (he : Ref.SoftmaxVals.evAt t.pc = true)
    (hft : t.fault = none) : V5.Core.Stops kernel Assumptions.all L g t := by
  unfold Ref.SoftmaxVals.evAt at he
  cases hc : kernel.code[t.pc]? with
  | none => exact ⟨Tmpl.ub .pcOutOfRange, by simp [out, hft, hc]⟩
  | some ins =>
    rw [hc] at he
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at he
    exact ⟨eventTmpl Assumptions.all L g t ins.op,
      by simp [out, hft, hc, he.1, he.2, guardHolds, pure, Except.pure]⟩

/-- **A reduction shuffle and the minimum after it**: the run from the shuffle's event to the
next stop leaves the minimum of the sent and received words in `dm`. -/
private theorem min_run {p src dst dm : Nat} {n : Int} {s u t : TState} {ev : Event}
    (hm : kernel.code[p+1]? = some ⟨none,.float (Ref.Softmax.minInstr dm src dst)⟩)
    (hminPc : 2243 ≤ p + 1 ∧ p + 1 ≤ 2257)
    (hev : Ref.SoftmaxVals.evAt (p + 2) = true) (ne : src ≠ dst)
    (hpc : s.pc = p) (hft : s.fault = none)
    (hf : Fires p (eventTmpl Assumptions.all L g s (.warp ⟨.shfl .bfly,some (.int .b 32),
      [some dst],[.reg src,.imm n,.imm 31],some (.imm (-1))⟩)) ev (some u))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (hst : RunStop L g t) :
    ∃ a b c recv ok, ev = ⟨p, .shfl .bfly a b c recv ok⟩ ∧ s.regs src = some a ∧
      t.regs dm = some (Lib.minWord a recv) := by
  obtain ⟨a, b, c, recv, ok, same, rfl, rfl⟩ := fires_shfl_register hf
  refine ⟨a, b, c, recv, ok, rfl, same, ?_⟩
  have upc : (PTX.next (setReg s dst recv)).pc = p + 1 := by simp [PTX.next, setReg, hpc]
  have ufl : (PTX.next (setReg s dst recv)).fault = none := by simp [PTX.next, setReg, hft]
  have mn := Ref.Softmax.exec_min_at (L := L) (g := g) (d := dm) (ra := src) (rb := dst)
    (upc ▸ hminPc) (a := a) (b := recv)
    (by simp [PTX.next, setReg, Function.update_of_ne ne, same]) (by simp [PTX.next, setReg])
  have ci : kernel.code[(PTX.next (setReg s dst recv)).pc]? =
      some ⟨none, .float (Ref.Softmax.minInstr dm src dst)⟩ := upc ▸ hm
  cases hmin : Ref.Softmax.minV a recv with
  | error f =>
    rw [hmin] at mn
    have hout : out kernel Assumptions.all L g (PTX.next (setReg s dst recv)) = .ev (.ub f) := by
      exact V5.Core.out_ub ufl ci rfl rfl mn
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
    · exact absurd hout (hst.2 f)
    · exact absurd hx (V5.Core.not_tau_of_stops ⟨_, hout⟩)
  | ok x =>
    rw [hmin] at mn
    have hτ := V5.Core.out_tau ufl ci rfl rfl mn
    have s2 : V5.Core.Stops kernel Assumptions.all L g
        (PTX.next (setReg (PTX.next (setReg s dst recv)) dm x)) := by
      apply stops_at
      · simp only [PTX.next, setReg, hpc]; exact hev
      · simp [PTX.next, setReg, hft]
    have e := V5.Core.stop_unique (.single hτ) hr s2 hst.1
    subst e
    simp [PTX.next, setReg, Lib.minWord, hmin, Except.toOption]

/-- The event before a site after a reduction shuffle. -/
private theorem pred_min {ent L g ev} {d dn : Control.D}
    (step : Control.next ent L g d ev = some (some dn))
    (site : dn.site = .shfl8 ∨ dn.site = .shfl9 ∨ dn.site = .shfl10 ∨ dn.site = .store10 ∨
      dn.site = .shfl12) :
    d.site.pc + 2 = dn.site.pc ∧ ∃ m a b c ok, ev.kind = .shfl m a b c dn.held.peer ok ∧
      (dn.site = .shfl12 → d.site = .shfl11 ∧ dn.held.word = d.held.word) ∧
      (dn.site ≠ .shfl12 → dn.held.word = a) := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (simp at site; done)
    | exact ⟨rfl,_,_,_,_,_,by assumption,by simp,fun _ => rfl⟩
    | exact ⟨rfl,_,_,_,_,_,by assumption,fun _ => ⟨rfl, rfl⟩,by simp⟩

/-- The event before the first decision shuffle. -/
private theorem pred_ld {ent L g ev} {d dn : Control.D}
    (step : Control.next ent L g d ev = some (some dn)) (site : dn.site = .shfl11) :
    d.site = .ldL ∧ ∃ a bs, ev.kind = .rd a bs ∧ dn.held.word = Lib.loadWord bs := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first
    | (simp at site; done)
    | exact ⟨rfl,_,_,by assumption,rfl⟩

/-- A run from a state with a fault stops there, with undefined behaviour. -/
private theorem fault_run {u t : TState} {f : Fault} (hf : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (hst : RunStop L g t) :
    False := by
  have hout : out kernel Assumptions.all L g u = .ev (.ub f) := by simp [out, hf]
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · exact hst.2 f hout
  · exact V5.Core.not_tau_of_stops ⟨_, hout⟩ hx

/-- **The scratch word** the first decision shuffle sends: the word of the scratch load. -/
theorem held_word_core {ent : Entry} {y : D} {t : TState} (hs : y.c.site = .shfl11)
    (hP : PrevRun (SoftValAt0 ent L g) ent L g y t) (hst : RunStop L g t) :
    t.regs 1542 = some y.c.held.word := by
  obtain ⟨d0, s, ev, u, ins, hat, hc, hf, hn, hr⟩ := hP
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  obtain ⟨hld, a, bs, hk, hw⟩ := pred_ld hnc hs
  obtain ⟨R, -, -, hA, -⟩ := hat
  have hpc0 : Ref.Softmax.Site.pc d0.c.site = 2252 := by rw [hld]; rfl
  have spc : s.pc = 2252 := hA.1.1.trans hpc0
  have sft : s.fault = none := hA.1.2.2.2.1
  obtain ⟨acc, bs', he, hu⟩ := Ref.SoftmaxVals.load_post (r := 1542) hA
    (by rw [hpc0]; decide +kernel) (by rw [hpc0]; decide +kernel) hc hf
  rw [he] at hk
  cases hk
  rcases hu with ⟨f, hfu⟩ | ⟨v, hv, hue⟩
  · exact (fault_run hfu hr hst).elim
  · have s2 : V5.Core.Stops kernel Assumptions.all L g u := by
      rw [hue]
      apply stops_at
      · simp only [spc]; decide +kernel
      · simp [setReg, sft]
    obtain rfl := V5.Core.stop_unique .refl hr s2 hst.1
    simp only at hw ⊢
    rw [hue, hw, hv]
    simp [setReg]

/-- The facts of the value state at the shuffle of pc `p`. -/
private theorem at0_shfl {ent : Entry} {d0 : D} {s : TState}
    (hat : SoftValAt0 ent L g d0 s) : s.pc = Ref.Softmax.Site.pc d0.c.site ∧ s.fault = none := by
  obtain ⟨_, _, _, ⟨hA, _⟩, _⟩ := hat
  exact ⟨hA.1, hA.2.2.2.1⟩

/-- **The minimum at a site after a reduction shuffle** at pc `p`, followed by the minimum of
pc `p + 1` into `dm`. -/
private theorem held_min_at {ent : Entry} {y : D} {t : TState} {p src dst dm : Nat} {n : Int}
    (hsite : y.c.site = .shfl8 ∨ y.c.site = .shfl9 ∨ y.c.site = .shfl10 ∨
      y.c.site = .store10) (hpc : y.c.site.pc = p + 2)
    (hc0 : kernel.code[p]? = some ⟨none,.warp ⟨.shfl .bfly,some (.int .b 32),[some dst],
      [.reg src,.imm n,.imm 31],some (.imm (-1))⟩⟩)
    (hm : kernel.code[p+1]? = some ⟨none,.float (Ref.Softmax.minInstr dm src dst)⟩)
    (hminPc : 2243 ≤ p + 1 ∧ p + 1 ≤ 2257)
    (hev : Ref.SoftmaxVals.evAt (p + 2) = true) (ne : src ≠ dst)
    (hP : PrevRun (SoftValAt0 ent L g) ent L g y t) (hst : RunStop L g t) :
    t.regs dm = some (Lib.minWord y.c.held.word y.c.held.peer) := by
  obtain ⟨d0, s, ev, u, ins, hat, hc, hf, hn, hr⟩ := hP
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  simp only at hsite hpc ⊢
  obtain ⟨gap, m, a, b, c, ok, hk, -, hw⟩ :=
    pred_min hnc (by rcases hsite with h|h|h|h <;> simp [h])
  have hw := hw (by rcases hsite with h|h|h|h <;> simp [h])
  obtain ⟨spc, sft⟩ := at0_shfl hat
  have p0 : Ref.Softmax.Site.pc d0.c.site = p := by rw [site_pc_eq]; omega
  rw [p0] at spc hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  obtain ⟨a', b', c'', recv, ok', rfl, -, hreg⟩ :=
    min_run hm hminPc hev ne spc sft hf hr hst
  cases hk
  rw [hw]
  exact hreg

/-- The registers a site after a reduction shuffle sends from. -/
@[expose] def minReg : Site → Nat
  | .shfl8 => 1536 | .shfl9 => 1538 | .shfl10 => 1540 | .store10 => 1534 | .shfl12 => 1544
  | _ => 0

/-- **The minimum a site after a reduction shuffle holds** in its `minReg`: of the words its
event carried. -/
theorem held_min_core {ent : Entry} {y : D} {t : TState}
    (hs : y.c.site = .shfl8 ∨ y.c.site = .shfl9 ∨ y.c.site = .shfl10 ∨ y.c.site = .store10)
    (hP : PrevRun (SoftValAt0 ent L g) ent L g y t) (hst : RunStop L g t) :
    t.regs (minReg y.c.site) = some (Lib.minWord y.c.held.word y.c.held.peer) := by
  rcases hs with h|h|h|h <;> rw [h]
  · exact held_min_at (p := 2242) (n := 8) (.inl h) (by rw [h]; rfl) (code_at% 2242)
      (code_at% 2243) (by decide) (by decide +kernel) (by decide) hP hst
  · exact held_min_at (p := 2244) (n := 4) (.inr (.inl h)) (by rw [h]; rfl) (code_at% 2244)
      (code_at% 2245) (by decide) (by decide +kernel) (by decide) hP hst
  · exact held_min_at (p := 2246) (n := 2) (.inr (.inr (.inl h))) (by rw [h]; rfl)
      (code_at% 2246) (code_at% 2247) (by decide) (by decide +kernel) (by decide) hP hst
  · exact held_min_at (p := 2248) (n := 1) (.inr (.inr (.inr h))) (by rw [h]; rfl)
      (code_at% 2248) (code_at% 2249) (by decide) (by decide +kernel) (by decide) hP hst

/-- **The minimum the second decision shuffle sends**: of the scratch word and what the first
decision shuffle received. -/
theorem held_min12 {ent : Entry} {y : D} {t : TState} (hs : y.c.site = .shfl12)
    (hP : PrevRun (fun d0 s => SoftValAt0 ent L g d0 s ∧
      (heldSite d0.c.site = true → PrevRun (SoftValAt0 ent L g) ent L g d0 s)) ent L g y t)
    (hst : RunStop L g t) :
    t.regs 1544 = some (Lib.minWord y.c.held.word y.c.held.peer) := by
  obtain ⟨d0, s, ev, u, ins, ⟨hat, hpr⟩, hc, hf, hn, hr⟩ := hP
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  simp only at hs ⊢
  obtain ⟨-, m, a, b, c, ok, hk, h12, -⟩ := pred_min hnc (by simp [hs])
  obtain ⟨h11, hw⟩ := h12 hs
  obtain ⟨spc, sft⟩ := at0_shfl hat
  have p0 : Ref.Softmax.Site.pc d0.c.site = 2253 := by rw [h11]; rfl
  rw [p0] at spc hc hf
  have hst0 : RunStop L g s := Ref.SoftmaxVals.fired_stop (by decide +kernel) spc sft hc hf
  have hword := held_word_core h11 (hpr (by rw [h11]; rfl)) hst0
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2253))
  obtain ⟨a', b', c'', recv, ok', rfl, hsrc, hreg⟩ :=
    min_run (n := 2) (code_at% 2254) (by decide) (by decide +kernel) (by decide)
      spc sft hf hr hst
  cases hk
  rw [hword] at hsrc
  obtain rfl := Option.some.inj hsrc
  rw [hw]
  exact hreg

/-- **The words a reduction site sends**, at a native value state that stops cleanly. -/
public theorem held_min5 {ent : Entry} {y : D} {t : TState} (ht : (softValEx ent L g).AtD y t)
    (hst : RunStop L g t)
    (hs : y.c.site = .shfl8 ∨ y.c.site = .shfl9 ∨ y.c.site = .shfl10 ∨ y.c.site = .store10 ∨
      y.c.site = .shfl12) :
    t.regs (minReg y.c.site) = some (Lib.minWord y.c.held.word y.c.held.peer) := by
  have hH : HeldAt ent L g y t := ht.2.2.2.2.2
  rcases hs with h|h|h|h|h
  · exact held_min_core (.inl h) (hH.1 (by rw [h]; rfl)) hst
  · exact held_min_core (.inr (.inl h)) (hH.1 (by rw [h]; rfl)) hst
  · exact held_min_core (.inr (.inr (.inl h))) (hH.1 (by rw [h]; rfl)) hst
  · exact held_min_core (.inr (.inr (.inr h))) (hH.1 (by rw [h]; rfl)) hst
  · rw [h]
    exact held_min12 h (hH.2 h) hst

/-- **The scratch word the first decision shuffle sends**, at a native value state. -/
public theorem held_word5 {ent : Entry} {y : D} {t : TState} (ht : (softValEx ent L g).AtD y t)
    (hst : RunStop L g t) (hs : y.c.site = .shfl11) : t.regs 1542 = some y.c.held.word :=
  held_word_core hs (ht.2.2.2.2.2.1 (by rw [hs]; rfl)) hst

/-- **A state that performs the event of an unguarded event instruction** stops cleanly. -/
public theorem run_stop_at {t : TState} {pc : Nat} {ins : Instr} {ev : Event} {o : Option TState}
    (hpc : t.pc = pc) (hft : t.fault = none) (hc : kernel.code[pc]? = some ins)
    (hg : ins.guard = none) (hl : ins.op.isLocal = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev o)
    (hu : ∀ f, ev.kind ≠ .ub f) : RunStop L g t := by
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    simp [out, hft, hpc, hc, hg, hl, guardHolds, pure, Except.pure]
  refine ⟨⟨_, hout⟩, fun f h => ?_⟩
  rw [hout] at h
  rw [Out.ev.inj h] at hf
  simp only [Fires] at hf
  exact hu f (by rw [hf.1])

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

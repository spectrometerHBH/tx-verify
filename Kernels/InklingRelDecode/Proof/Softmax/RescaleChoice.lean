-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Havoc
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Words
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5ShFacts
public import Lemmas.V5.Core.Exec
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowValues
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Lemmas.V5.Cert.SymExec
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
public import Lemmas.Register.EventRegFrame
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Softmax.RescaleChoice -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Control
open PTX PTX.Proof PTX.Assumption
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (cmpB minV skipRescale_eq)

private theorem minWord_comm (x y : Value) : Lib.minWord x y = Lib.minWord y x := by
  unfold Lib.minWord
  rw [Lib.minV_swap]

private theorem skip_comm (a b : Value) :
    ((minV a b).bind cmpB).toOption.getD false =
      ((minV b a).bind cmpB).toOption.getD false := by
  have h (v : Exec Value) :
      (v.bind cmpB).toOption = v.toOption.bind (fun x => (cmpB x).toOption) := by
    cases v <;> rfl
  rw [h, h, Lib.minV_swap]

/-- The compare at pc 2257 gives every lane of a four-lane group the same answer: the first
exchange pairs the words `{0,2}` and `{1,3}`, the second combines the two pair minima in either
order, and `min.f32` is symmetric in its sources whatever their values (NaN included). -/
theorem rescale_four {L g g'} (w : Nat → Value) {j : Nat} (hj : j<4) :
    skipRescale L g (Lib.minWord (w j) (w (j ^^^ 2)))
      (Lib.minWord (w (j ^^^ 1)) (w ((j ^^^ 1) ^^^ 2))) =
    skipRescale L g' (Lib.minWord (w 0) (w 2)) (Lib.minWord (w 1) (w 3)) := by
  rw [skipRescale_eq,skipRescale_eq (L := L) (g := g')]
  rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl|rfl <;>
    simp only [Nat.reduceXor]
  all_goals first
    | exact skip_comm _ _
    | (rw [minWord_comm (w 2) (w 0),minWord_comm (w 3) (w 1)]; done)
    | (rw [minWord_comm (w 3) (w 1),minWord_comm (w 2) (w 0)]; exact skip_comm _ _)

set_option maxRecDepth 10000 in
/-- The decision does not depend on the lane. -/
theorem skip_free (L : Launch) (g : Nat) (sent recv : Value) :
    skipRescale L g sent recv=Lib.rescaleSkip L sent recv := by
  rw [skipRescale_eq]
  have : skipRescale L 0 sent recv=Lib.rescaleSkip L sent recv := by
    unfold skipRescale Lib.rescaleSkip
    rfl
  rw [←this,skipRescale_eq]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

end
end

/-! ## Softmax.Data.SoftFired -/

section

/-! # The native value state at a softmax event

`soft_fired5`: the state of the native value thread `lateThread` at an event of the softmax
code, with the native facts (`softValEx`) of the state that performs it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

variable {Q : Params} {L : Launch} {g : Nat}

/-- The two names of a site's pc agree. -/
public theorem site_pc_eq (s : Site) : Ref.Softmax.Site.pc s = s.pc := by
  cases s <;> rfl

/-- The address atoms at the state that performs a softmax event at `pc`. -/
public theorem adr_at {ent : Entry} {y : D} {t : TState} {pc : Nat}
    (ht : (softValEx ent L g).AtD y t) (hpc : y.c.site.pc = pc) :
    ∀ a ∈ Ref.SoftmaxVals.adAt pc, a.holds ent L g t.regs := by
  intro a ha
  exact softVal_adr ht a (by rw [site_pc_eq, hpc]; exact ha)

open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax in
/-- **The native value state at a softmax event**: the value state `y` of the lane, its native
facts at the state `t` that performs the event, and the clean stop of `t`. -/
public theorem soft_fired5 {m : Mem0} {X : Execution} {k : Nat} {ev : Event}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some ev) (clean : ∀ f, ev.kind ≠ .ub f)
    (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (w : Value) (ent : Control.Entry) (y : Data.D) (n : Cls → Nat) (t : TState) (ins : Instr)
      (o : Option TState),
      V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent y.c n)) ∧
      Control.Inv ent (g % L.block) y.c ∧ V5.Frame.stateAt (lateThread Q L) X g k =
        some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)) ∧
      y.c.site.pc = ev.pc ∧ (softValEx ent L g).AtD y t ∧ kernel.code[ev.pc]? = some ins ∧
      Fires ev.pc (eventTmpl Assumptions.all L g t ins.op) ev o ∧ RunStop L g t := by
  obtain ⟨w, ent, d, n, hsc, hinv, atpc⟩ := at_site_inv hp hX get clean lo hi
  obtain ⟨y, rfl, hs⟩ := lateSoft_of_control hsc
  obtain ⟨t, ins, o, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX get hs clean
  change (softValEx ent L g).AtD y t at ht
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) (eventTmpl Assumptions.all L g t ins.op) _ o at fire
  obtain ⟨⟨R, hin, -, ⟨ha, -⟩, -⟩, -⟩ := id ht
  obtain ⟨ins', hc', hl, hg⟩ := (stepAt' hin.1 y.c).site hinv
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins' at hc'
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  have hgh := guardOk_sound ha hg
  have hpc : t.pc = Ref.Softmax.Site.pc y.c.site := atD_pc ha
  have hft : t.fault = none := atD_fault ha
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins'.op) := by
    simp [out, hft, hpc, hc, hgh, hl]
  have h7 : Ref.Softmax.Site.pc y.c.site = ev.pc := (EventFrame.fires_source_pc fire).symm
  refine ⟨w, ent, y, n, t, ins', o, hsc, hinv, hs, atpc.symm, ht, h7 ▸ hc, h7 ▸ fire, ⟨_, hout⟩,
    fun f h => ?_⟩
  rw [hout] at h
  rw [Out.ev.inj h] at fire
  obtain ⟨rfl, -⟩ := fire
  exact clean f rfl

/-- **The native facts at a softmax event** of a followed control state. -/
public theorem softmax_fired5 {m : Mem0} {X : Execution} {k : Nat} {ev : Event} {w : Value}
    {ent : Entry} {d : Control.D} {n : Cls → Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n)))
    (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ (y : D) (t : TState) (ins : Instr) (u : Option TState), y.c = d ∧
      (softValEx ent L g).AtD y t ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u := by
  obtain ⟨y, rfl, hsL⟩ := lateSoft_of_control hs
  obtain ⟨t, ins, u, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX he hsL hu
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) _ ev u at fire
  rw [site_pc_eq] at hc fire
  exact ⟨y, t, ins, u, rfl, ht, hc, fire⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end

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

/-! ## Softmax.Data.AlphaNum -/

section

public section

/-! # The rescale factor is a number

The rescale factor of a round (`Lib.alphaVal`, register 507) is `1` or `2 ^ x` with `x` the scaled
difference of the running maximum and the round's maximum, where the maximum is replaced by `0` when
it is `-inf`. With a positive scale and both maxima a number or `-inf` the difference is a number
or `-inf`, so the factor is a number whichever way the test falls. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (ex2E mulE okVal setpE subE)
open PTX.V5.Step (addEReal_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof

noncomputable section

theorem sub_has {fz : Bool} {d a b : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.s .ni).Has (okVal d (subE fz a b)) := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of (k := .ni) (by decide) ha
  obtain ⟨y, hy, ly⟩ := SK.lane_of (k := .fl) (by decide) hb
  obtain ⟨s, rfl⟩ := ly
  have hz : ∃ z, addEReal x (-(s : EReal)) = some z ∧ SK.ni.Lane z := by
    rcases lx with ⟨r, rfl⟩ | rfl
    · rw [← EReal.coe_neg]
      exact ⟨_, addEReal_coe r (-s), .inl ⟨_, rfl⟩⟩
    · rw [← EReal.coe_neg]
      exact ⟨⊥, V5.Step.addEReal_bot_coe _, .inr rfl⟩
  obtain ⟨z, hz, lz⟩ := hz
  rw [Lib.okVal_ok (Lib.subE_reads hx hy hz)]
  exact SK.has_erealValue lz

theorem mul_has {fz : Bool} {d a b : Value} (ha : (Kd.s .pw).Has a) (hb : (Kd.s .ni).Has b) :
    (Kd.s .ni).Has (okVal d (mulE fz a b)) := by
  obtain ⟨-, r, hr, hx⟩ := ha
  obtain ⟨y, hy, ly⟩ := SK.lane_of (k := .ni) (by decide) hb
  have hz : ∃ z, mulEReal (r : EReal) y = some z ∧ SK.ni.Lane z := by
    rcases ly with ⟨s, rfl⟩ | rfl
    · exact ⟨_, mulEReal_coe r s, .inl ⟨_, rfl⟩⟩
    · exact ⟨⊥, by simp [mulEReal, hr.ne', EReal.coe_mul_bot_of_pos hr], .inr rfl⟩
  obtain ⟨z, hz, lz⟩ := hz
  rw [Lib.okVal_ok (Lib.mulE_reads hx hy hz)]
  exact SK.has_erealValue lz

theorem ex2_has {fz : Bool} {d a : Value} (ha : (Kd.s .ni).Has a) :
    (Kd.s .fl).Has (okVal d (ex2E fz a)) := by
  rcases ha with ⟨-, r, hr⟩ | rfl
  · rw [Lib.okVal_ok (Lib.ex2E_real hr)]
    exact has_float_fl _
  · rw [Lib.okVal_ok (Lib.ex2E_negInf fz)]
    exact has_float_fl _

/-- The maximum the factor uses: `0` when the new maximum is `-inf`, else the maximum. -/
theorem sel_mx_has {mx : Value} (hmx : (Kd.s .ni).Has mx) :
    (Kd.s .fl).Has (if Ref.Vals.predOf (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx
      (.bits 32 4286578688)))) = true then Value.bits 32 0 else mx) := by
  rcases hmx with h | rfl
  · obtain ⟨r, hr⟩ := h.2
    have hy : readEReal .f32 (.bits 32 4286578688) = some (.ok ⊥) := V5.Core.readEReal_negInf
    rw [Lib.setpE_reads (cmp := .eq) (Or.inl rfl) hr hy]
    simp only [Ref.Vals.okPred, erealCompare, Ref.Vals.predOf, EReal.coe_ne_bot, decide_false,
      Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨h.1, r, hr⟩
  · have hy : readEReal .f32 (.bits 32 4286578688) = some (.ok ⊥) := V5.Core.readEReal_negInf
    rw [Lib.setpE_reads (cmp := .eq) (Or.inl rfl) V5.Core.readEReal_negInf hy]
    simp only [Ref.Vals.okPred, erealCompare, Ref.Vals.predOf, decide_true, ↓reduceIte]
    exact zero_has

/-- **The rescale factor is a number**: for a positive scale word and maxima that are a number or
`-inf`. -/
theorem alpha_real {c m mx : Value} (hc : (Kd.s .pw).Has c) (hm : (Kd.s .ni).Has m)
    (hmx : (Kd.s .ni).Has mx) : (Kd.s .fl).Has (Lib.alphaVal c m mx 507) := by
  have hs := sel_mx_has hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  generalize (if Ref.Vals.predOf
      (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx (.bits 32 4286578688)))) = true
    then Value.bits 32 0 else mx) = s at hs ⊢
  split_ifs
  · exact one_has
  · exact ex2_has (mul_has hc (sub_has hm hs))

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NumExp -/

section

public section

/-! # Words that read as numbers: the exponent and the probability pack

Closure lemmas for the operations of the exponent window and of the probability pack, in the style
of `NumLib.lean`: the scaled score minus the maximum (`fma`), the product of two numbers (the
rescale), and the conversion of two numbers to a pair of `bf16` numbers (`cvt.rn.bf16x2.f32`,
`bf16Exact`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (floatE fmaI mulE okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- **A number or `-inf` times a positive number plus a number is a number or `-inf`.** -/
theorem fma_has {fz : Bool} {d a b c : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .pw).Has b)
    (hc : (Kd.s .fl).Has c) : (Kd.s .ni).Has (okVal d (floatE (fmaI .rn fz) [a, b, c])) := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of (k := .ni) (by decide) ha
  obtain ⟨-, r, hr, hy⟩ := hb
  obtain ⟨z, hz, lz⟩ := SK.lane_of (k := .fl) (by decide) hc
  obtain ⟨s, rfl⟩ := lz
  have hw : ∃ w, (mulEReal x (r : EReal)).bind (addEReal · (s : EReal)) = some w ∧
      SK.ni.Lane w := by
    rcases lx with ⟨q, rfl⟩ | rfl
    · exact ⟨_, by rw [mulEReal_coe]; exact addEReal_coe .., .inl ⟨_, rfl⟩⟩
    · exact ⟨⊥, by rw [mul_inf_pos hr]; exact V5.Step.addEReal_bot_coe _, .inr rfl⟩
  obtain ⟨w, hw, lw⟩ := hw
  rw [Lib.okVal_ok (Lib.fmaE_reads hx hy hz hw)]
  exact SK.has_erealValue lw

/-- **The product of two numbers is a number.** -/
theorem mul_fl_has {fz : Bool} {d a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.s .fl).Has (okVal d (mulE fz a b)) := by
  obtain ⟨-, r, hr⟩ := ha
  obtain ⟨-, s, hs⟩ := hb
  rw [Lib.okVal_ok (Lib.mulE_reads hr hs (mulEReal_coe r s))]
  rw [erealValue_coe]
  exact has_float_fl _

/-- A pair of `bf16` numbers (the words of the probability store). -/
@[expose] def BfNum (v : Value) : Prop := ∃ x y : ℝ, v = .pair (.float .bf16 x) (.float .bf16 y)


end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NumVal -/

section

public section

/-! # Words that are the exact value of an extended real

`Ev v x` says the word `v` is `erealValue .f32 x` (`.float .f32 r` for a real, the `-inf`
pattern for `⊥`) and `x` is no `+inf`. Each lemma gives the outcome of an instruction on such
words: the word of the exact result (`idealArith` is exact on reals, `-inf` times a positive real
or plus a real stays `-inf`). The generated values of a window are terms of these outcomes, so a
window's registers are read off by applying the lemmas. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (addI ex2E floatE fmaI mulE okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

export Lib (Ev Rd)

theorem ev_real (r : ℝ) : Ev (.float .f32 r) (r : EReal) :=
  ⟨(erealValue_coe r).symm, EReal.coe_ne_top r⟩

theorem ev_bot : Ev V5.Core.negInf32 ⊥ := ⟨(V5.Step.erealValue_bot).symm, (by simp)⟩

/-- The `f32` product of a number or `-inf` and a positive number. -/
theorem mulEReal_pos {x : EReal} (hx : x ≠ ⊤) {y : ℝ} (hy : 0 < y) :
    mulEReal x (y : EReal) = some (x * y) := by
  induction x using EReal.rec with
  | bot => rw [mul_inf_pos hy, EReal.bot_mul_coe_of_pos hy]
  | coe r => rw [mulEReal_coe, EReal.coe_mul]
  | top => exact absurd rfl hx

theorem addEReal_real {x : EReal} (hx : x ≠ ⊤) (z : ℝ) :
    addEReal x (z : EReal) = some (x + z) := by
  induction x using EReal.rec with
  | bot => rw [V5.Step.addEReal_bot_coe, EReal.bot_add]
  | coe r => rw [addEReal_coe, EReal.coe_add]
  | top => exact absurd rfl hx

theorem ne_top_mul {x : EReal} (hx : x ≠ ⊤) {y : ℝ} (hy : 0 < y) : x * y ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_mul_coe_of_pos hy]; exact (by simp)
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

theorem ne_top_add {x : EReal} (hx : x ≠ ⊤) (z : ℝ) : x + z ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_add]; exact (by simp)
  | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

theorem ev_mul {fz : Bool} {d a b : Value} {x : EReal} {y : ℝ} (ha : Ev a x) (hb : Ev b y)
    (hy : 0 < y) : Ev (okVal d (mulE fz a b)) (x * y) :=
  ⟨by rw [Lib.okVal_ok (Lib.mulE_reads ha.read hb.read (mulEReal_pos ha.2 hy))],
    ne_top_mul ha.2 hy⟩

theorem ev_fma {fz : Bool} {d a b c : Value} {x : EReal} {y z : ℝ} (ha : Ev a x) (hb : Ev b y)
    (hc : Ev c z) (hy : 0 < y) : Ev (okVal d (floatE (fmaI .rn fz) [a, b, c])) (x * y + z) := by
  have h : (mulEReal x (y : EReal)).bind (addEReal · (z : EReal)) = some (x * y + z) := by
    rw [mulEReal_pos ha.2 hy]; exact addEReal_real (ne_top_mul ha.2 hy) z
  exact ⟨by rw [Lib.okVal_ok (Lib.fmaE_reads ha.read hb.read hc.read h)],
    ne_top_add (ne_top_mul ha.2 hy) z⟩

/-- `2 ^ x`, `0` for `-inf`. -/
@[expose] def pw2 (x : EReal) : ℝ := if x = ⊥ then 0 else (2 : ℝ) ^ x.toReal

theorem ev_ex2 {fz : Bool} {d a : Value} {x : EReal} (ha : Ev a x) :
    Ev (okVal d (ex2E fz a)) (pw2 x : ℝ) := by
  have hx := ha.2
  have : Ev (okVal d (ex2E fz a)) ((pw2 x : ℝ) : EReal) := by
    induction x using EReal.rec with
    | bot =>
      rw [ha.1, V5.Step.erealValue_bot, Lib.okVal_ok (Lib.ex2E_negInf fz)]
      simpa [pw2] using ev_real 0
    | coe r =>
      rw [Lib.okVal_ok (Lib.ex2E_real ha.read)]
      simpa [pw2] using ev_real _
    | top => exact absurd rfl hx
  exact this

theorem ev_add {fz : Bool} {d a b : Value} {x y : ℝ} (ha : Ev a x) (hb : Ev b y) :
    Ev (okVal d (floatE (addI fz) [a, b])) ((x + y : ℝ) : EReal) :=
  ⟨by rw [Lib.okVal_ok (Lib.addE_reads ha.read hb.read (addEReal_coe x y))],
    EReal.coe_ne_top _⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.RoundNum -/

section

public section

/-! # The maxima of the rounds are numbers or `-inf`

The scale word is a positive number (`Pre.scalePos`). When the words a lane's shuffles of pc 1838
sent and received are each a number or `-inf`, the running maximum and the round's new maximum
(`mRound`, `mxRound`) are, and so the rescale factor `alphaWord` is a number
(`Data/AlphaNum.lean`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode

noncomputable section

/-- **The scale word of the launch is a positive number.** -/
theorem scaleW_has {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) :
    (Kd.s .pw).Has (scaleW L) := by
  have h := scaleVal_float hp
  have e : scaleW L = .float .f32 (Q.scale * log2eF32) := by
    simp [scaleW, Lib.scaleWord, Lib.mulE_fin h valFloat_log2e, okVal]
  have pos : 0 < Q.scale * log2eF32 := mul_pos hp.scalePos (by unfold log2eF32; norm_num)
  rw [e]
  exact ⟨V5.Core.clean_float _, _, pos, V5.Core.readEReal_float _⟩

theorem mxWord_has {m a b : Value} (hm : (Kd.s .ni).Has m) (ha : (Kd.s .ni).Has a)
    (hb : (Kd.s .ni).Has b) : (Kd.s .ni).Has (Lib.mxWord m a b) := by
  simp only [Lib.mxWord]
  exact max3_has hm ha hb

theorem mNext_has {c m mx : Value} (hm : (Kd.s .ni).Has m) (hmx : (Kd.s .ni).Has mx) :
    (Kd.s .ni).Has (Lib.mNext c m mx) := by
  simp only [Lib.mNext, Ref.Vals.opndVal, alphaVal_m, alphaVal_mx]
  split_ifs <;> assumption

theorem init_has : (Kd.s .ni).Has (b32 4286578688) := Or.inr rfl

/-- The running maximum after any rounds of words that are numbers or `-inf`. -/
theorem mAfter_has (c : Value) (ps : List (Value × Value))
    (h : ∀ p ∈ ps, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) : (Kd.s .ni).Has (mAfter c ps) := by
  induction ps using List.reverseRecOn with
  | nil => exact init_has
  | append_singleton ps p ih =>
    rw [mAfter_append]
    have ih := ih fun q hq => h q (List.mem_append_left _ hq)
    have hp := h p (List.mem_append_right _ (List.mem_singleton_self p))
    exact mNext_has ih (mxWord_has ih hp.1 hp.2)

/-- **The running maximum of a round** is a number or `-inf` when the words of the earlier
rounds are. -/
theorem mRound_has {L : Launch} {X : Execution} {g j : Nat}
    (h : ∀ p ∈ roundWords X g j, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) :
    (Kd.s .ni).Has (mRound L X g j) :=
  mAfter_has _ _ fun p hp => h p (List.mem_of_mem_dropLast hp)

/-- **The new maximum of a round** is a number or `-inf` when the words of the rounds are. -/
theorem mxRound_has {L : Launch} {X : Execution} {g j : Nat}
    (h : ∀ p ∈ roundWords X g j, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) :
    (Kd.s .ni).Has (mxRound L X g j) := by
  unfold mxRound
  cases hl : (roundWords X g j).getLast? with
  | none => exact SK.mono (a := .fl) (b := .ni) (by decide) zero_has
  | some p =>
    have hp := h p (List.mem_of_getLast? hl)
    exact mxWord_has (mRound_has h) hp.1 hp.2

/-- **The rescale factor of a round is a number.** -/
theorem alphaWord_has {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) {X : Execution}
    {g j : Nat}
    (h : ∀ p ∈ roundWords X g j, (Kd.s .ni).Has p.1 ∧ (Kd.s .ni).Has p.2) :
    (Kd.s .fl).Has (alphaWord (scaleW L) (mRound L X g j) (mxRound L X g j)) :=
  alpha_real (scaleW_has hp) (mRound_has h) (mxRound_has h)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpLib -/

section

public section

/-! # Words that read as numbers: the selection, the sums and the pack of the exponents

Closure lemmas for the rest of the exponent window and the probability pack: a register select of
two numbers, the sum of two numbers and of two pairs of numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (addI ex2E floatE fmaI mulE okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- **A number times a number plus a number is a number.** -/
theorem fma_fl_has {fz : Bool} {d a b c : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b)
    (hc : (Kd.s .fl).Has c) : (Kd.s .fl).Has (okVal d (floatE (fmaI .rn fz) [a, b, c])) := by
  obtain ⟨-, r, hr⟩ := ha
  obtain ⟨-, s, hs⟩ := hb
  obtain ⟨-, u, hu⟩ := hc
  have hw : (mulEReal (r : EReal) (s : EReal)).bind (addEReal · (u : EReal)) =
      some (((r * s + u : ℝ)) : EReal) := by
    rw [mulEReal_coe]; exact addEReal_coe ..
  rw [Lib.okVal_ok (Lib.fmaE_reads hr hs hu hw), erealValue_coe]
  exact has_float_fl _

/-- **The sum of two numbers is a number.** -/
theorem add_fl_has {fz : Bool} {d a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.s .fl).Has (okVal d (floatE (addI fz) [a, b])) := by
  obtain ⟨-, r, hr⟩ := ha
  obtain ⟨-, s, hs⟩ := hb
  rw [Lib.okVal_ok (Lib.addE_reads hr hs (addEReal_coe r s)), erealValue_coe]
  exact has_float_fl _

/-- **The sum of two pairs of numbers is a pair of numbers** (`add.f32x2`). -/
theorem add2N_fl_has {d a b : Value} (ha : (Kd.pr .fl).Has a) (hb : (Kd.pr .fl).Has b) :
    (Kd.pr .fl).Has (Ref.Vals.okVal d (Gen.exponentPairAdd a b)) := by
  obtain ⟨-, ha0, ha1⟩ := ha
  obtain ⟨-, hb0, hb1⟩ := hb
  obtain ⟨-, x0, hx0⟩ := ha0
  obtain ⟨-, x1, hx1⟩ := ha1
  obtain ⟨-, y0, hy0⟩ := hb0
  obtain ⟨-, y1, hy1⟩ := hb1
  have e : Gen.exponentPairAdd a b = .ok (.pair (erealValue .f32 ((x0 + y0 : ℝ) : EReal))
      (erealValue .f32 ((x1 + y1 : ℝ) : EReal))) := by
    simp only [Gen.exponentPairAdd, V5.Step.idealPair, Proof.pairRead_of_reads hx0 hx1,
      Proof.pairRead_of_reads hy0 hy1, bindRead, addEReal_coe, V5.Step.idealOr, Option.getD_some]
  rw [Proof.okVal_ok e]
  exact pair_has (SK.has_erealValue (k := .fl) ⟨_, rfl⟩) (SK.has_erealValue (k := .fl)
    ⟨_, rfl⟩)


theorem exponentMul_eq (x y : Value) :
    Gen.exponentMul x y = mulE false x y := by
  have h : V5.Step.idealBin mulEReal x y = Ref.Vals.idealMul x y := rfl
  unfold Gen.exponentMul mulE V5.Step.idealOr
  rw [h]
  cases Ref.Vals.idealMul x y <;> rfl


end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpKinds -/

section

public section

/-! # The exponent window's first run gives numbers or `-inf`

From the running maximum (a number or `-inf`, a number where the rescale test holds), the round's
maximum used (a number), the negated scale (a number), the scale (positive) and the 64 masked
scores (numbers or `-inf`), the run of pcs 1847 to 1912 writes the 64 shifted scores, each a
number or `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- The registers of the 64 masked scores the window reads. -/
@[expose] def scoreRegs : List Nat := runE1.live.filter fun r => decide (1400 ≤ r ∧ r < 1523)

/-- **What the exponent window reads**: the running maximum `m` (1914), the maximum used by the
round (1523), the rescale test (168), the scale (498), the negated scale (499) and the scores. -/
structure ExpIn (V : Nat → Value) : Prop where
  m : (Kd.s .ni).Has (V 1914)
  mu : (Kd.s .fl).Has (V 1523)
  pm : Ref.Vals.predOf (V 168) = true → (Kd.s .fl).Has (V 1914)
  sc : (Kd.s .pw).Has (V 498)
  ng : (Kd.s .fl).Has (V 499)
  s : ∀ r ∈ scoreRegs, (Kd.s .ni).Has (V r)

/-- The registers the first window leaves for the exponent window: the word it sends, the 64
masked scores and the two predicates of its mask. -/
@[expose] def kXin : List Nat := 1520 :: (scoreRegs ++ [179, 180])

theorem selectFloat_has {x y p : Value}
    (hx : Ref.Vals.predOf p = true → (Kd.s .fl).Has x) (hy : (Kd.s .fl).Has y) :
    (Kd.s .fl).Has (Ref.Vals.okVal (.bits 32 0) (Gen.selectFloat x y p)) := by
  cases p
  case pred b =>
    cases b
    · have h4 : y.bytes = 4 := (SK.clean (k := .fl) hy).1
      simpa [Gen.selectFloat, h4, bind, Except.bind, pure, Except.pure, Ref.Vals.okVal] using hy
    · have h := hx rfl
      have h4 : x.bytes = 4 := (SK.clean (k := .fl) h).1
      simpa [Gen.selectFloat, h4, bind, Except.bind, pure, Except.pure, Ref.Vals.okVal] using h
  all_goals exact zero_has

private theorem fma_out {V : Nat → Value} {s : Nat} {c : Value}
    (h : ExpIn V) (hs : s ∈ scoreRegs) (hc : (Kd.s .fl).Has c) :
    (Kd.s .ni).Has (Ref.Vals.okVal (.bits 32 0)
      (Ref.Vals.floatE (Ref.Vals.fmaI .rn false) [V s, V 498, c])) := by
  exact fma_has (h.s s hs) h.sc hc

/-- The maximum used and the shifted scores. -/
theorem e1_has {V : Nat → Value} (h : ExpIn V) :
    ∀ p ∈ Gen.ex1_facts3 V, (Kd.s .ni).Has p.2 := by
  have h47 : (Kd.s .fl).Has (Gen.ex1_v1847 V) :=
    selectFloat_has h.pm h.mu
  have h48 : (Kd.s .fl).Has (Gen.ex1_v1848 V) := by
    rw [Gen.ex1_v1848, exponentMul_eq]
    exact mul_fl_has h47 h.ng
  intro p hp
  simp only [Gen.ex1_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals exact fma_out h (by decide) h48

/-! ### The second run -/

/-- The registers of the shifted scores (the first run's outputs). -/
@[expose] def xRegs : List Nat := runE1.outs

/-- The outputs of the sixteen software instances. -/
@[expose] def swOuts : List Nat := (List.range 16).map (1271 + ·)

/-- The kind of a word of the second run: a pair of numbers in the registers 1994 to 2017, else
a number. -/
@[expose] def ExpTy (r : Nat) (v : Value) : Prop :=
  if 1994 ≤ r ∧ r < 2018 then (Kd.pr .fl).Has v else (Kd.s .fl).Has v

theorem expTy_pr {r : Nat} {v : Value} (h : 1994 ≤ r ∧ r < 2018) (hv : (Kd.pr .fl).Has v) :
    ExpTy r v := by simp only [ExpTy, h, and_self, ite_true]; exact hv

theorem expTy_s {r : Nat} {v : Value} (h : ¬ (1994 ≤ r ∧ r < 2018)) (hv : (Kd.s .fl).Has v) :
    ExpTy r v := by simp only [ExpTy, h, ite_false]; exact hv

theorem exponent_real {x : Value} (h : (Kd.s .ni).Has x) :
    (Kd.s .fl).Has (Ref.Vals.okVal (.bits 32 0) (Ref.Vals.ex2E true x)) := by
  exact ex2_has h

theorem exponent_pair_sum {x y : Value} (hx : (Kd.pr .fl).Has x) (hy : (Kd.pr .fl).Has y) :
    (Kd.pr .fl).Has (Ref.Vals.okVal (.bits 32 0) (Gen.exponentPairAdd x y)) := by
  exact add2N_fl_has hx hy

theorem exponent_scalar_sum {x y : Value} (hx : (Kd.s .fl).Has x) (hy : (Kd.s .fl).Has y) :
    (Kd.s .fl).Has (Ref.Vals.okVal (.bits 32 0)
      (Ref.Vals.floatE (Ref.Vals.addI false) [x, y])) := by
  exact add_fl_has hx hy

/-- **The exponentials, their sums and the row sum are numbers**, when the shifted scores are
numbers or `-inf` and the outputs of the software instances are numbers. -/
theorem e2_has {W : Nat → Value} (hx : ∀ r ∈ xRegs, (Kd.s .ni).Has (W r))
    (hy : ∀ r ∈ swOuts, (Kd.s .fl).Has (W r)) : ∀ p ∈ Gen.ex2_facts5 W, ExpTy p.1 p.2 := by
  intro p hp
  simp only [Gen.ex2_facts5, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals dsimp only
  all_goals first
    | (refine expTy_pr (by decide) ?_
       repeat' first
        | exact hx _ (by decide)
        | apply exponent_real | apply join_fl_has)
    | (refine expTy_s (by decide) ?_
       repeat' first
        | exact hx _ (by decide)
        | apply exponent_real | apply join_fl_has | apply exponent_pair_sum
        | apply exponent_scalar_sum | apply split1_has | apply split2_has
        | refine selectFloat_has
            (fun _ => hy _ (by decide)) ?_)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpWindow -/

section

public section

/-! # The exponent window on a register file

From the registers the window reads (`kE0`, under values `V` that satisfy `ExpIn`) the three
stretches of pcs 1847 to 2233 (the shifted scores, the sixteen software instances, the
exponentials and sums) reach pc 2234 with the registers `kE3` under `vE3 V`: the exponentials
packed in pairs (registers 1994 to 2017), the sixteen selected singles (508 to 523) and the row
sum (1529) are numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookup_some valueEx)
open PTX PTX.Proof PTX.Assumption

noncomputable section
variable {L : Launch} {g : Nat}

/-- A run's value at a register it writes is typed when its facts are. -/
theorem V'_out (r : RunData) (ok : r.Ok) {P : Nat → Value → Prop} {W : Nat → Value}
    (h : ∀ p ∈ r.fs1 W, P p.1 p.2) {x : Nat} (hx : x ∈ r.outs) : P x (r.V' W x) := by
  unfold RunData.V' valueEx
  obtain ⟨v, hv⟩ := lookup_some (F := r.fs1 W) (r := x) (by rw [ok.h1 W]; exact hx)
  rw [hv]
  exact h _ (mem_of_lookupK hv)

theorem swY_fl {v : Value} (h : SK.ni.Has v) : (Kd.s .fl).Has (swY v) := by
  obtain ⟨x, hx, -⟩ := ni_read h
  simp only [swY, hx]
  exact has_float_fl _

/-- The registers the window starts from. -/
@[expose] def kE0 : List Nat := runE1.live ++ [179, 180]
@[expose] def vE1 (V : Nat → Value) : Nat → Value := runE1.V' V
@[expose] def kE1 : List Nat := runE1.K' kE0
@[expose] def vE2 (V : Nat → Value) : Nat → Value := swVs (vE1 V) 16
@[expose] def kE2 : List Nat := swKs kE1 16
@[expose] def vE3 (V : Nat → Value) : Nat → Value := runE2.V' (vE2 V)
@[expose] def kE3 : List Nat := runE2.K' kE2

theorem kE_ok : runE1.live.all (fun r => kE0.contains r) = true ∧
    (List.range 16).all (fun i => kE1.contains (swX (swPc i))) = true ∧
    runE2.live.all (fun r => kE2.contains r) = true ∧
    (List.range 16).all (fun i => runE1.outs.contains (swX (swPc i))) = true ∧
    xRegs.all (fun r => (List.range 16).all fun j => r != swR (swPc j)) = true ∧
    (List.range 16).all (fun i => swR (swPc i) == 1271 + i) = true := by
  decide +kernel

theorem vE1_has {V : Nat → Value} (h : ExpIn V) {x : Nat} (hx : x ∈ xRegs) :
    (Kd.s .ni).Has (vE1 V x) := V'_out runE1 runE1_ok (P := fun _ => (Kd.s .ni).Has) (e1_has h) hx

theorem vE2_x {V : Nat → Value} (h : ExpIn V) {r : Nat} (hx : r ∈ xRegs) :
    (Kd.s .ni).Has (vE2 V r) := by
  obtain ⟨-, -, -, -, k4, -⟩ := kE_ok
  have hn := List.all_eq_true.mp k4 r hx
  rw [vE2, swVs_other fun j hj => by simpa using List.all_eq_true.mp hn j (by simpa using hj)]
  exact vE1_has h hx

theorem vE2_y {V : Nat → Value} (h : ExpIn V) {r : Nat} (hr : r ∈ swOuts) :
    (Kd.s .fl).Has (vE2 V r) := by
  simp only [swOuts, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  obtain ⟨-, -, -, k3, -, k5⟩ := kE_ok
  have e : swR (swPc i) = 1271 + i := by
    simpa using List.all_eq_true.mp k5 i (by simpa using hi)
  rw [← e, vE2, swVs_out hi (le_refl 16)]
  refine swY_fl ?_
  have hx : swX (swPc i) ∈ xRegs := by
    simpa [xRegs] using List.all_eq_true.mp k3 i (by simpa using hi)
  exact vE1_has h hx

/-- The words the window leaves are numbers (pairs of numbers in the registers 1994 to 2017). -/
theorem exp_typed {V : Nat → Value} (h : ExpIn V) {r : Nat} (hr : r ∈ runE2.outs) :
    ExpTy r (vE3 V r) :=
  V'_out runE2 runE2_ok (P := ExpTy) (e2_has (fun _ hr => vE2_x h hr) (fun _ hr => vE2_y h hr)) hr

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.PkKinds -/

section

public section

/-! # The probability pack gives pairs of `bf16` numbers

At the update of the next round (pc 949) the exponentials of the last round are in the registers
1994 to 2017 (pairs of numbers) and 508 to 523 (numbers). The pack of pcs 951 to 1007 turns them
into the 32 words the store of pc 1009 writes (registers 1677 to 1708), each a pair of `bf16`
numbers. The update of the running maximum and sum (pcs 949 and 950) is not part of the run. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (okVal)
open RegisterFacts (factsFrom)
open LocalFacts (SegU)
open PTX PTX.Proof PTX.Assumption

noncomputable section
variable {L : Launch} {g : Nat}

/-- **What the pack reads**: the exponentials, the pairs and the singles. -/
structure PkIn (V : Nat → Value) : Prop where
  pr : ∀ r, 1994 ≤ r → r < 2018 → (Kd.pr .fl).Has (V r)
  sg : ∀ r, 508 ≤ r → r < 524 → (Kd.s .fl).Has (V r)

private theorem pack_has {a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    BfNum (okVal (.bits 32 0) (PTX.V5.Step.bf2E a b)) := by
  obtain ⟨-, x, hx⟩ := ha
  obtain ⟨-, y, hy⟩ := hb
  rw [Gen.packProbability_of hx hy]
  exact ⟨y, x, rfl⟩

/-- **The first pack run's words** are pairs of `bf16` numbers. -/
theorem k1_has {V : Nat → Value} (h : PkIn V) : ∀ p ∈ Gen.pk1_facts2 V, BfNum p.2 := by
  intro p hp
  simp only [Gen.pk1_facts2, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals
    refine pack_has ?_ ?_ <;>
    first
      | exact split1_has (h.pr _ (by decide) (by decide))
      | exact split2_has (h.pr _ (by decide) (by decide))

/-- **The second pack run's words** are pairs of `bf16` numbers. -/
theorem k2_has {V : Nat → Value} (h : PkIn V) : ∀ p ∈ Gen.pk2_facts1 V, BfNum p.2 := by
  intro p hp
  simp only [Gen.pk2_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals exact pack_has (h.sg _ (by decide) (by decide)) (h.sg _ (by decide) (by decide))

/-! ### The runs on a register file -/

@[expose] def vP1 (V : Nat → Value) : Nat → Value := runK1.V' V
@[expose] def vP2 (V : Nat → Value) : Nat → Value := runK2.V' V

/-- **The pack before the barrier** (pcs 951 to 998), from any registers that hold its inputs. -/
theorem pk1_seg {K : List Nat} (hK : runK1.live.all (fun r => K.contains r) = true)
    (V : Nat → Value) :
    SegU kernel Assumptions.all L g 951 (factsFrom K V) 999 (factsFrom (runK1.K' K) (vP1 V)) :=
  runK1.adv (L := L) (g := g) (K := K) runK1_ok V hK

/-- **The pack after the barrier** (pcs 1000 to 1007). -/
theorem pk2_seg {K : List Nat} (hK : runK2.live.all (fun r => K.contains r) = true)
    (V : Nat → Value) :
    SegU kernel Assumptions.all L g 1000 (factsFrom K V) 1008 (factsFrom (runK2.K' K) (vP2 V)) :=
  runK2.adv (L := L) (g := g) (K := K) runK2_ok V hK

theorem pk1_typed {V : Nat → Value} (h : PkIn V) {r : Nat} (hr : r ∈ runK1.outs) :
    BfNum (vP1 V r) := V'_out runK1 runK1_ok (P := fun _ => BfNum) (k1_has h) hr

theorem pk2_typed {V : Nat → Value} (h : PkIn V) {r : Nat} (hr : r ∈ runK2.outs) :
    BfNum (vP2 V r) := V'_out runK2 runK2_ok (P := fun _ => BfNum) (k2_has h) hr

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.CodeS -/

section

public section

/-! # Softmax window inputs and results

The first window reads the launch constants, score pairs and bias words at the score wait.
The exponent window reads the rescale result and the registers the first window produced. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.EventFrame Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The register that holds the words past the first token. -/
abbrev pastReg : Nat := 482

/-- The signed quotient of the words past the first token by 128 (as the prologue computes it). -/
@[expose] def pastDiv (p : BitVec 64) : BitVec 64 :=
  Loader.Word32.shrs (Loader.Word32.add32 p (Loader.Word32.shru (Loader.Word32.shrs p 31) 25)) 7

/-- The blocks that hold no bias (as the prologue computes it, register 483 = `r22`). -/
@[expose] def pastBlocks (p : BitVec 64) : BitVec 64 :=
  let x := Loader.Word32.addi p (-1023)
  Loader.Word32.shru (if Loader.Word32.scmpi .gt .s x 0 then Loader.Word32.r32 x else 0) 7

/-- **The constants of the entry**: registers 482, 484 and 483, and the bias words' default
(register 199, a 16-bit zero, set at pc 386). -/
@[expose] def startF (e : Entry) : List (Nat × Value) :=
  [(482, e.prior), (484, .bits 32 (pastDiv (Lib.word e.prior))),
   (483, .bits 32 (pastBlocks (Lib.word e.prior))), (199, .bits 16 0)]

/-- The destination registers of the score load (pc 1265). -/
@[expose] def sRegs : List Nat := (List.range 64).map (876 + ·)

/-- **The pairs of scores**: register `2447 + m` holds the join of words `2m` and `2m + 1`. -/
@[expose] def spF (s : List Value) : List (Nat × Value) :=
  (List.range 32).map fun m =>
    (2447 + m, joinValue (s.getD (2 * m) (b32 0)) (s.getD (2 * m + 1) (b32 0)))

/-- The facts of the pairs of scores: at the wait of the score load only. -/
@[expose] def pF (d : D) : List (Nat × Value) := if d.c.site = .waitLd then spF d.v.s else []

/-- The control registers in the first window's score-wait input. -/
@[expose] def waitControlRegs : List Nat :=
  [3, 175, 177, 462, 463, 464, 478, 483, 486, 491, 496, 497, 500, 501, 502, 503, 504,
    505, 506, 532, 533, 610, 623, 624, 666, 1533, 1676, 1912, 1913, 1956, 1957, 1958,
    1959, 1993, 2023, 2024, 2446]

@[expose] def waitControlFacts (e : Entry) (L : Launch) (g : Nat) (d : Control.D) :
    List (Nat × Value) :=
  factsFrom waitControlRegs (Control.valueOf e L g d)

/-- The inputs before the first window runs. -/
@[expose] def baseF (e : Entry) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  waitControlFacts e L g d.c ++ dF L d ++ (startF e ++ (derF e L g d.c.site ++ (pF d ++ wF d)))

/-- The wait of the score load that a state of the round stands for: the words and the round's
counter that the first window reads (not the words that the events of the round brought). -/
@[expose] def canon (d : D) : D :=
  ⟨{ site := .waitLd, i := d.c.i }, { m := m0 d, cur := d.v.cur, ld := d.v.ld, s := d.v.s }⟩

/-- The values of the registers the first window reads, from the facts of the wait before it. -/
@[expose] def w1V (e : Entry) (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  lookupD (baseF e L g ⟨{(canon d).c with site := .waitLd}, (canon d).v⟩)

/-- The registers of the exponent window that the later code reads: the exponentials, the
selected singles and the row sum. -/
@[expose] def xKeys : List Nat := runE2.outs

/-- The registers of the pack's words after the first run, and the singles the second reads. -/
@[expose] def kB20 : List Nat := runK1.outs ++ runK2.live

/-- The registers of the 32 words the probability store writes. -/
@[expose] def kTm : List Nat := runK1.outs ++ runK2.outs

/-- **The registers the exponent window reads**, from the round's words: the running maximum, the
scale, the test and the maximum used (the rescale run's), the negated scale, and the scores and
predicates the first window left. -/
@[expose] def xV (e : Entry) (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then Lib.alphaVal (scaleW L) (m0 d) d.v.mx r
  else if r = 499 then derV e L g 499 else vFin (w1V e L g d) r

/-- The exponent window's registers after it. -/
@[expose] def xE (e : Entry) (L : Launch) (g : Nat) (d : D) : Nat → Value := vE3 (xV e L g d)

/-- The facts of the exponent window and the pack at a site: from the shuffle of pc 2234 to the
barrier of pc 999 the exponentials; at the barrier the first pack's words and the singles; at the
store of pc 1009 the 32 words. -/
@[expose] def xF0 (e : Entry) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  if inRound d.c.site then factsFrom xKeys (xE e L g d)
  else if d.c.site = .bar20 then factsFrom kB20 (vP1 (xE e L g d))
  else if d.c.site = .tmemSt then factsFrom kTm (vP2 (vP1 (xE e L g d))) else []

open Classical in
/-- **The facts of the exponent window and the pack**, when the window's inputs are typed (the
window's software `exp2` blocks are then the segments the assumptions take): none otherwise. -/
@[expose] def xF (e : Entry) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  if ExpIn (xV e L g d) then xF0 e L g d else []

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerivedStep -/

section

public section

/-! # The derived constants after the entry and after the last preload

The barrier of pc 575 and the last preload (pc 806) are followed by the generated runs of
`WindowValues.lean`; the first stop after them is a preload (only after the barrier) or a loop
site, whose constants are `derF`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (Stops)
open RegisterFacts (factsFrom holds_factsFrom_mono)
open PhaseFacts (TabGood phi rtg_tableJ)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The table's facts hold at the first stop, or the thread is dead. -/
theorem derived_goal {u : TState} {q : Nat} {F : List (Nat × Value)}
    (hu : TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) u)
    (hstops : (∀ t'', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'' →
      Stops kernel Assumptions.all L g t'' → t''.pc = q) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)
    (hconv : ∀ R, Holds R (factsFrom (tk q) (derV e L g)) → Holds R F) :
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Holds t'.regs F) ∨
      V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  by_cases hD : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hD
  refine .inl fun t' hr hs => ?_
  rcases hstops with hst | hd
  · rcases rtg_tableJ Lib.rulesFrame tk_scan tk_seg
      (fun pc hsp hp t hpc hf hT => by
        simp only [tkSpec, Bool.or_eq_true, decide_eq_true_eq] at hsp
        rcases hsp with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
        exacts [jmp_en hpc hf hT, jmp_dv hpc hf hT, jmp_e8 hpc hf hT, jmp_ng hpc hf hT,
          jmp_ie hpc hf hT, jmp_io hpc hf hT])
      hu hr hs with ⟨-, -, -, hh⟩ | hd
    · rw [hst t' hr hs] at hh
      exact hconv _ (by simpa [phi] using hh)
    · exact absurd hd hD
  · exact absurd hd hD

/-- The facts of a stop's site follow from the table at its position. -/
theorem conv_der {d' : D} (hd : d'.c.site = .pre 0 ∨ d'.c.site = .nxt 0 ∨ d'.c.site = .waitS ∨
    d'.c.site = .epilogue) {R : Nat → Option Value}
    (h : Holds R (factsFrom (tk d'.c.site.pc) (derV e L g))) :
    Holds R (derF e L g d'.c.site) := by
  rcases hd with h1 | h1 | h1 | h1 <;> rw [h1] at h ⊢
  · exact holds_factsFrom_mono h (by decide)
  · exact holds_factsFrom_mono h (by decide)
  · exact holds_factsFrom_mono h (by decide)
  · trivial

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Pairs -/

section

public section

/-! # The pairs of scores at the wait of the score load

The load of pc 1265 returns the 64 score words of the thread's row into registers 876 to 939
(`Vals.s`); the 32 moves of pcs 1266 to 1297 join them in pairs (registers 2447 to 2478), the
facts the first window reads at the wait of pc 1298. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem spF_keys (s : List Value) :
    (spF s).map Prod.fst = (List.range 32).map (2447 + ·) := by
  simp [spF, List.map_map, Function.comp_def]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.PkTyped -/

section

public section

/-! # The 32 words the probability store writes are pairs of `bf16` numbers

From typed inputs of the exponent window (`ExpIn`) its outputs are typed (`exp_typed`), the pack of
the exponentials gives the 32 words of the store of pc 1009 (registers 1677 to 1708): each a pair
of `bf16` numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (valueEx)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- A run leaves the registers it does not write. -/
theorem V'_notin (r : RunData) (ok : r.Ok) (W : Nat → Value) {x : Nat} (hx : x ∉ r.outs) :
    r.V' W x = W x := by
  unfold RunData.V' valueEx
  have : (r.fs1 W).lookup x = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have hk : p.1 ∈ r.outs := by rw [← ok.h1 W]; exact List.mem_map_of_mem hp
    simpa using fun h : x = p.1 => hx (h ▸ hk)
  rw [this]
  rfl

theorem pkIn_of {V : Nat → Value} (h : ExpIn V) : PkIn (vE3 V) :=
  ⟨fun r h1 h2 => by
    have hr : r ∈ runE2.outs := by
      have : ∀ x, 1994 ≤ x → x < 2018 → x ∈ runE2.outs := by decide +kernel
      exact this r h1 h2
    simpa [ExpTy, h1, h2] using exp_typed h hr,
   fun r h1 h2 => by
    have hr : r ∈ runE2.outs := by
      have : ∀ x, 508 ≤ x → x < 524 → x ∈ runE2.outs := by decide +kernel
      exact this r h1 h2
    have := exp_typed h hr
    simpa [ExpTy, show ¬(1994 ≤ r ∧ r < 2018) by omega] using this⟩

theorem pkIn_p1 {W : Nat → Value} (h : PkIn W) : PkIn (vP1 W) := by
  have n1 : ∀ x, 1994 ≤ x → x < 2018 → x ∉ runK1.outs := by decide +kernel
  have n2 : ∀ x, 508 ≤ x → x < 524 → x ∉ runK1.outs := by decide +kernel
  exact ⟨fun r h1 h2 => by rw [vP1, V'_notin runK1 runK1_ok W (n1 r h1 h2)]; exact h.pr r h1 h2,
    fun r h1 h2 => by rw [vP1, V'_notin runK1 runK1_ok W (n2 r h1 h2)]; exact h.sg r h1 h2⟩

/-- **The 32 words of the store are pairs of `bf16` numbers.** -/
theorem tm_typed {V : Nat → Value} (h : ExpIn V) : ∀ r ∈ kTm, BfNum (vP2 (vP1 (vE3 V)) r) := by
  intro r hr
  have hp := pkIn_of h
  rcases List.mem_append.mp hr with h1 | h2
  · have hn : r ∉ runK2.outs := by
      have : ∀ x ∈ runK1.outs, x ∉ runK2.outs := by decide +kernel
      exact this r h1
    rw [vP2, V'_notin runK2 runK2_ok _ hn]
    exact pk1_typed hp h1
  · exact pk2_typed (pkIn_p1 hp) h2

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.StartRegion -/

section

public section

/-! # The region of the entry's constants

No code of the softmax writes the entry's constants (registers 482, 484, 483 and 199): one
region check
(`start_region`) covers the positions between any two events, the segments of the software
exponent through the hook table (`hooks_any`). `siteC` checks a site's position and event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (HooksAny inIvs regionH)
open PTX PTX.Proof PTX.EventFrame Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The positions between the first event and the last of the softmax and the epilogue's poll. -/
@[expose] def startIvs : List (Nat × Nat) := [(574, 1757), (2560, 6)]

theorem start_region : regionH kernel Lib.hooks startIvs [482, 484, 483, 199] = true := by
  decide +kernel

theorem hooks_any : HooksAny Assumptions.all L g Lib.hooks := by
  intro t a u ha hm
  have act : t.sub = 0 ∧ t.acc = [] := by
    have ha' := ha
    simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try cases hm
    change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
      (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
        (Assumptions.execEmu · t) else none) = some (.ok u) at hm
    split at hm
    · rename_i active
      exact ⟨active.2.1, List.isEmpty_iff.mp active.2.2⟩
    · cases hm
  obtain ⟨h, h1, h2, -, -, -, h3⟩ := Lib.hooks_ok t a u act.1 act.2 ha hm
  exact ⟨h, h1, h2, h3⟩

/-- The checks of a site: its position and the next lie in the region, no segment starts there,
and its event writes neither constant. -/
@[expose] def siteC (s : Site) : Bool :=
  inIvs startIvs s.pc && inIvs startIvs (s.pc + 1) && !Assumptions.emuSites.contains s.pc &&
  (match kernel.code[s.pc]? with
    | some ins => [482, 484, 483, 199].all fun r => !(eventWrites ins.op).contains r
    | none => true)

theorem siteC_ok (s : Site) (h : s ≠ .epilogue) : siteC s = true := by
  cases s with
  | pre j => revert j; decide +kernel
  | nxt j => revert j; decide +kernel
  | epilogue => exact absurd rfl h
  | _ => decide +kernel

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Canon -/

section

public section

/-! # The first window's inputs do not depend on the words the round's events bring

`w1V` reads the facts of a canonical wait of the score load (`canon`: the words and counter the
first window reads, no broadcast words). At the wait itself it agrees with the facts of the state
on the registers the window reads: the control facts differ only in the registers of the
broadcast words (`held`), which the window does not read. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom lookupD)
open PTX PTX.Proof Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem lookup_append_eq {X Y : List (Nat × Value)} {r : Nat} :
    (X ++ Y).lookup r = (X.lookup r).or (Y.lookup r) := by
  induction X with
  | nil => simp [List.lookup]
  | cons q X ih =>
    by_cases h : (r == q.1) = true
    · simp [List.lookup, h]
    · simp only [List.cons_append, List.lookup, h]
      exact ih

theorem lookup_factsFrom {K : List Nat} {V : Nat → Value} {r : Nat} :
    (factsFrom K V).lookup r = if r ∈ K then some (V r) else none := by
  induction K with
  | nil => simp [factsFrom]
  | cons k K ih =>
    by_cases h : r = k
    · subst h; simp [factsFrom]
    · have hb : (r == k) = false := by simpa using h
      simp only [factsFrom, List.map_cons, List.lookup, hb] at ih ⊢
      simpa [h] using ih

theorem kW1_held : ∀ r ∈ kW1, r ≠ 506 ∧ r ≠ 944 ∧ r ≠ 945 ∧ r ≠ 1542 ∧ r ≠ 1543 ∧ r ≠ 1544 ∧
    r ≠ 1534 ∧ r ≠ 1536 ∧ r ≠ 1538 ∧ r ≠ 1540 ∧ r ≠ 1611 ∧ r ≠ 1676 := by decide +kernel

theorem valueOf_i {c c' : Control.D} (h : c.i = c'.i) {r : Nat} (hr : r ∈ kW1) :
    valueOf e L g c r = valueOf e L g c' r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := kW1_held r hr
  simp only [valueOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ite_false, h]

/-- **At the wait of the score load** the canonical facts and the state's agree on the registers
the first window reads. -/
theorem w1V_eq {d : D} (hs : d.c.site = .waitLd) {r : Nat} (hr : r ∈ kW1) :
    w1V e L g d r = lookupD (baseF e L g d) r := by
  have hm : m0 d = d.v.m := by simp [m0, hs]
  have hd : (⟨{(canon d).c with site := .waitLd}, (canon d).v⟩ : D) =
      ⟨{ site := .waitLd, i := d.c.i },
        { m := d.v.m, cur := d.v.cur, ld := d.v.ld, s := d.v.s }⟩ := by
    simp [canon, hm]
  unfold w1V baseF lookupD
  rw [hd]
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  rw [valueOf_i (e := e) (L := L) (g := g) (c := ⟨.waitLd, d.c.i, {}⟩) (c' := d.c) rfl hr]
  simp [dF, dFS, pF, wF, wFS, hs, inRound]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DerSnap -/

section

public section

/-! # The native derived constants read as `derV`

The native value machine carries the derived constants as the registers of the first stop of a
fault-free run from the entry barrier or the last preload (`Ref.SoftmaxVals.PreSnap`,
`LoopSnap`). The table of the derived constants (`derived_goal`) reads them as `derV`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (Holds)
open PTX.V5.Core (b32 stop_unique)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise lookupD mem_factsFrom)
open PhaseFacts (TabGood phi)
open PTX PTX.Proof Control

noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The stop of a fault-free run from a state of the table holds the table's facts. -/
theorem snap_run {s0 s1 : TState} {q : Nat}
    (hT : TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) s0)
    (hr : Ref.SoftmaxVals.RunTo L g s0 s1) (hq : s1.pc = q) :
    Holds s1.regs (factsFrom (tk q) (derV e L g)) := by
  obtain ⟨hr, hst, hgood⟩ := hr
  rcases derived_goal (q := q) (F := factsFrom (tk q) (derV e L g)) hT
    (.inl fun t'' h2 hs2 => by rw [stop_unique h2 hr hs2 hst]; exact hq) (fun _ h => h) with
    h | hd
  · exact h s1 hr hst
  · obtain ⟨f, hf⟩ := V5.Core.Machine.Dead.all hd hr hst
    exact (hgood f hf).elim

theorem derV_g0 : derV e L g 462 = b32 (g % L.block) ∧ derV e L g 481 = b32 e.qlen ∧
    derV e L g 482 = e.prior := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [derV, G6, G5, G4, G3, G2, G1, G0, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
    Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]

theorem bar_tab {s : TState} (h : Ref.SoftmaxVals.BarStart e L g s) :
    TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) s := by
  obtain ⟨hpc, hs, ha, -, h462, h481, h482, h525⟩ := h
  obtain ⟨d462, d481, d482⟩ := derV_g0 (e := e) (L := L) (g := g)
  refine ⟨?_, hs, ha, ?_⟩
  · rw [hpc]; decide +kernel
  · show Holds _ (phi tk (fun _ => false) (derV e L g) (derV e L g) s.pc)
    rw [hpc]
    refine holds_of_pointwise fun r hr => ?_
    simp only [tk, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [ite_self]; rw [d462]; exact h462
    · simp only [ite_self]; rw [d481]; exact h481
    · simp only [ite_self]; rw [d482]; exact h482
    · simp only [ite_self]; rw [derV_525]; exact h525

/-- **The preloads' derived constants** read as `derV`. -/
theorem preSnap_holds {R : Nat → Option Value} (h : Ref.SoftmaxVals.PreSnap e L g R) :
    Holds R (factsFrom (tk 807) (derV e L g)) := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  have H := snap_run (bar_tab h0) hr hpc
  have ht : tk 680 = Ref.SoftmaxVals.derPreKeys := by decide
  have ht' : tk 807 = Ref.SoftmaxVals.derPreKeys := by decide
  rw [ht] at H
  rw [ht']
  refine holds_of_pointwise fun r hr' => ?_
  rw [hR r hr']
  exact holds_mem H (mem_factsFrom hr')

theorem loopStart_tab {s : TState} (h : Ref.SoftmaxVals.LoopStart e L g s) :
    TabGood kernel ivsD tk (fun _ => false) (derV e L g) (derV e L g) s := by
  rcases h with h | ⟨hpc, hs, ha, -, hP⟩
  · exact bar_tab h
  · refine ⟨?_, hs, ha, ?_⟩
    · rw [hpc]; decide +kernel
    · show Holds _ (phi tk (fun _ => false) (derV e L g) (derV e L g) s.pc)
      rw [hpc]
      exact preSnap_holds hP

/-- **The loop's derived constants** read as `derV`. -/
theorem loopSnap_holds {R : Nat → Option Value} (h : Ref.SoftmaxVals.LoopSnap e L g R) :
    Holds R (factsFrom keysC (derV e L g)) := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  have H := snap_run (loopStart_tab h0) hr rfl
  have ht : tk s1.pc = keysC := by
    unfold tk
    split_ifs <;> first | rfl | omega
  rw [ht] at H
  refine holds_of_pointwise fun r hr' => ?_
  rw [hR r hr']
  exact holds_mem H (mem_factsFrom hr')

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsMid -/

section

public section

/-! # The bias words kept by the sites that neither load nor pack

Between the loop's loads and the pack after the round the facts of the bias words only shrink
(the packs are dropped after the score load): the event writes none of them and the code up to
the next event is in a region that writes none (`ivsW`). `succs` lists the sites a site can be
followed by. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (inIvs)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The sites a site can be followed by. -/
@[expose] def succs : Site → List Site
  | .setMaxReg => [.bar0]
  | .bar0 => [.pre 0, .waitS, .nxt 0, .epilogue]
  | .pre j => if h : j.val + 1 < 64 then [.pre ⟨j.val + 1, h⟩] else [.waitS, .nxt 0, .epilogue]
  | .nxt j => if h : j.val + 1 < 64 then [.nxt ⟨j.val + 1, h⟩] else [.waitS]
  | .waitS => [.shfl4, .waitS]
  | .shfl4 => [.ldS]
  | .ldS => [.waitLd]
  | .waitLd => [.shfl5]
  | .shfl5 => [.shfl6]
  | .shfl6 => [.bar20, .waitO]
  | .waitO => [.bar22, .waitO]
  | .bar22 => [.shfl7]
  | .shfl7 => [.shfl8]
  | .shfl8 => [.shfl9]
  | .shfl9 => [.shfl10]
  | .shfl10 => [.store10]
  | .store10 => [.bar23]
  | .bar23 => [.ldL]
  | .ldL => [.shfl11]
  | .shfl11 => [.shfl12]
  | .shfl12 => [.bar20, .ldO]
  | .ldO => [.waitLdO]
  | .waitLdO => [.bar24]
  | .bar24 => [.stO]
  | .stO => [.waitStO]
  | .waitStO => [.bar20]
  | .bar20 => [.tmemSt]
  | .tmemSt => [.tmemWait]
  | .tmemWait => [.bar21]
  | .bar21 => [.arrive, .nxt 0, .waitS, .epilogue]
  | .arrive => [.nxt 0, .waitS, .epilogue]
  | .epilogue => []

private theorem loopSite_mem (e : Entry) (t i : Nat) :
    loopSite e t i = .nxt 0 ∨ loopSite e t i = .waitS ∨ loopSite e t i = .epilogue := by
  unfold loopSite
  split_ifs <;> simp

theorem next_mem {d : D} {ev : Event} {c' : Control.D}
    (h : Control.next e L g d.c ev = some (some c')) : c'.site ∈ succs d.c.site := by
  cases hs : d.c.site <;> simp only [Control.next, hs] at h <;> (try split at h) <;>
    (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;>
    simp only [succs] <;> (try split_ifs) <;> simp [advance]
  all_goals first
    | (rcases loopSite_mem e (g % L.block) (d.c.i + 1) with h | h | h <;> simp [h])
    | (rcases loopSite_mem e (g % L.block) d.c.i with h | h | h <;> simp [h])

/-- The region the code after a site of the round runs in. -/
@[expose] def ivsW : List (Nat × Nat) := [(949, 64), (1257, 1074), (2560, 6)]

/-- The checks of a site of the round: its position, the next, and what its event writes. -/
@[expose] def siteW (s : Site) : Bool :=
  inIvs ivsW s.pc && inIvs ivsW (s.pc + 1) && !Assumptions.emuSites.contains s.pc &&
  (match kernel.code[s.pc]? with
    | some ins => (packK ++ nwK).all fun r => !(eventWrites ins.op).contains r
    | none => true)

/-- The facts of the successors are among the site's. -/
@[expose] def subB (s : Site) : Bool :=
  (succs s).all fun z => (!wP z || wP s) && decide (wN z ≤ wN s) && (match z with
    | .pre _ => false | _ => true)

theorem wordF_sub {reg : Nat → Nat} {ws : Nat → Value} {n m : Nat} (h : n ≤ m) :
    ∀ x ∈ wordF reg ws n, x ∈ wordF reg ws m := by
  intro x hx
  simp only [wordF, List.mem_map, List.mem_range] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by omega, rfl⟩

theorem wFS_np {s : Site} (h : ∀ j, s ≠ .pre j) (v : Vals) :
    wFS s v = (if wP s then packF v.cur else []) ++ wordF nxtReg v.ld (wN s) := by
  cases s <;> first | rfl | exact absurd rfl (h _)

theorem wFS_sub {s z : Site} (hm : midB s = true) (h : subB s = true) (hz : z ∈ succs s)
    (v : Vals) : ∀ x ∈ wFS z v, x ∈ wFS s v := by
  simp only [subB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h z hz
  have hs : ∀ j, s ≠ .pre j := by rintro j rfl; simp [midB] at hm
  have hz' : ∀ j, z ≠ .pre j := by rintro j rfl; simp at h3
  intro x hx
  rw [wFS_np hz'] at hx
  rw [wFS_np hs]
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · refine .inl ?_
    by_cases hp : wP z = true
    · have := h1.resolve_left (by simp [hp])
      simpa [hp, this] using hx
    · simp [hp] at hx
  · exact .inr (wordF_sub h2 x hx)

theorem wN_le (s : Site) : wN s ≤ 64 := by
  cases s <;> first | decide | (rename_i j; simp only [wN]; omega)

theorem wFS_keyEq (s : Site) (v : Vals) (hs : ∀ j, s ≠ .pre j) :
    (wFS s v).map Prod.fst = (if wP s then packK else []) ++ (List.range (wN s)).map nxtReg := by
  rw [wFS_np hs]
  simp only [List.map_append, apply_ite (List.map Prod.fst), packF, wordF, packK,
    List.map_map, Function.comp_def, List.map_nil]

theorem wFS_congr (s : Site) {v w : Vals} (h1 : v.ld = w.ld) (h2 : v.cur = w.cur) :
    wFS s v = wFS s w := by
  cases s <;> simp [wFS, h1, h2]

theorem wFS_keys (s : Site) (v : Vals) (hs : ∀ j, s ≠ .pre j) :
    ∀ r ∈ (wFS s v).map Prod.fst, r ∈ packK ++ nwK := by
  intro r hr
  rw [wFS_keyEq s v hs, List.mem_append] at hr
  rw [List.mem_append]
  rcases hr with hr | hr
  · split at hr
    · exact .inl hr
    · simp at hr
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact .inr (List.mem_map.mpr ⟨k, List.mem_range.mpr
      (lt_of_lt_of_le (List.mem_range.mp hk) (wN_le s)), rfl⟩)

theorem record_wd {d : D} (ev : Event) (z : Site) (h : midB d.c.site = true) :
    (record L d ev z).ld = d.v.ld ∧ (record L d ev z).cur = d.v.cur := by
  unfold record
  split <;> simp_all [midB] <;> split <;> simp

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
end
end

/-! ## Softmax.Data.PackWin -/

section

public section

/-! # The first pack's window, checked

The probability pack of pcs 951 to 998 is entered from the code after the row sum (pcs 2235 to
2330) through the update at pc 949: the window `packWin` is left by no local step and entered
only after one of the events of that code, and its instructions write none of the exponentials'
registers `pkDom`. The second packing window keeps the scalar probabilities. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib

set_option maxRecDepth 100000

noncomputable section

/-- The positions of the update, the first pack and the code after the row sum. -/
@[expose] def packWin : List (Nat × Nat) := [(949, 999), (2235, 2330)]

/-- The registers of the exponentials' pairs. -/
@[expose] def pkDom : List Nat := (List.range 24).map (1994 + ·)

theorem packWin_fwd : fwdOk packWin pkDom = true := by decide +kernel
theorem packWin_enter : enterOk packWin 0 = true := by decide +kernel
theorem packWin_zero : inS packWin 0 = false := by decide +kernel
theorem packWin_events : ∀ q ∈ entryEvents packWin, q = 999 ∨ (2234 ≤ q ∧ q ≤ 2329) := by
  decide +kernel
theorem packWin_keep : ∀ q ∈ entryEvents packWin, q = 999 ∨
    (match kernel.code[q]? with
      | some ins => pkDom.all (fun r => !(EventFrame.eventWrites ins.op).contains r)
      | none => true) = true := by decide +kernel
theorem pkDom_xKeys : ∀ r ∈ pkDom, r ∈ xKeys := by decide +kernel
theorem pk1_enter : enterOk [(951, 998)] 951 = true := by decide +kernel

@[expose] def pack2Win : List (Nat × Nat) := [(1000, 1010)]

/-- The registers of the singles the second pack reads. -/
@[expose] def pkS : List Nat := (List.range 16).map (508 + ·)

theorem pack2_fwd : fwdOk pack2Win pkS = true := by decide +kernel
theorem pack2_enter : enterOk pack2Win 0 = true := by decide +kernel
theorem pack2_zero : inS pack2Win 0 = false := by decide +kernel
theorem pack2_events : ∀ q ∈ entryEvents pack2Win, q = 999 ∨ q = 1009 ∨ q = 1010 := by
  decide +kernel
theorem pack2_keep : (match kernel.code[999]? with
      | some ins => pkS.all (fun r => !(EventFrame.eventWrites ins.op).contains r)
      | none => true) = true := by decide +kernel
theorem pkS_kB20 : ∀ r ∈ pkS, r ∈ kB20 := by decide +kernel
theorem pk2_late : fwdOk [(1009, 1010)] [] = true := by decide +kernel

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.E2Kinds -/

section

public section

/-! # Kinds at the exponent sums

The same checked instruction list that computes the second exponent window establishes the
shapes of the operands of its unrounded sums. Every such sum reads either two real scalars or
two pairs of real scalars. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (addEReal_coe)
open PTX PTX.Proof PTX.Assumption
open Gen (ExpSumStep expSumUpdate expSumValue exponentSums exponentPrefix)

noncomputable section

private def outputKinds (K : Nat → Kd) : ExpSumStep → Option (List (Nat × Kd))
  | .exp2 d a => if K a = .s .ni then some [(d, .s .fl)] else none
  | .expSelect d a b _ | .expAdd d a b =>
    if K a = .s .fl ∧ K b = .s .fl then some [(d, .s .fl)] else none
  | .pack d a b =>
    if K a = .s .fl ∧ K b = .s .fl then some [(d, .pr .fl)] else none
  | .expPairAdd d a b =>
    if K a = .pr .fl ∧ K b = .pr .fl then some [(d, .pr .fl)] else none
  | .unpack lo hi a =>
    if K a = .pr .fl then some [(lo, .s .fl), (hi, .s .fl)] else none

private def install (K : Nat → Kd) (out : List (Nat × Kd)) (r : Nat) : Kd :=
  (out.lookup r).getD (K r)

private def kindsRun (K : Nat → Kd) : List ExpSumStep → Option (Nat → Kd)
  | [] => some K
  | m :: ms => (outputKinds K m).bind fun out => kindsRun (install K out) ms

private def eInput (K : Nat → Kd) (dom : List Nat) (a : Nat) (pair : Bool) : Bool :=
  dom.contains a && decide (K a = if pair then .pr .fl else .s .fl)

private def eDecl (K : Nat → Kd) (dom : List Nat) : Op → Bool
  | .float f => !Iface.declineOp (.float f) ||
    match f.srcs with
    | [.reg a, .reg b] =>
      (arith2 .add 2 f (.reg a) (.reg b) && eInput K dom a true && eInput K dom b true) ||
      (arith2 .add 1 f (.reg a) (.reg b) && eInput K dom a false && eInput K dom b false)
    | _ => false
  | _ => true

private def expKeys (dom : List Nat) (m : ExpSumStep) : List Nat :=
  m.destinations ++ dom.filter (fun r => !m.destinations.contains r)

private theorem update_keys (m : ExpSumStep) (F : List (Nat × Value)) :
    (expSumUpdate F m).map Prod.fst = expKeys (F.map Prod.fst) m := by
  simp only [expSumUpdate, expKeys, List.map_append, List.filter_map, Function.comp_def]
  cases m <;> rfl

private theorem keys_run (F : List (Nat × Value)) (items : List ExpSumStep) :
    (items.foldl expSumUpdate F).map Prod.fst = items.foldl expKeys (F.map Prod.fst) := by
  induction items generalizing F with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, ih, update_keys]

private theorem outputKinds_sound {K : Nat → Kd} {m : ExpSumStep} {out : List (Nat × Kd)}
    {V : Nat → Value} (hk : outputKinds K m = some out) (hv : ∀ r, (K r).Has (V r)) :
    List.Forall₂ (fun (p : Nat × Value) q => p.1 = q.1 ∧ q.2.Has p.2) (m.values V) out := by
  cases m <;> simp only [outputKinds] at hk <;> split at hk <;> try (cases hk; done)
  all_goals obtain rfl := (Option.some.inj hk).symm
  case exp2 d a h =>
    exact .cons ⟨rfl, exponent_real (h ▸ hv a)⟩ .nil
  case expSelect d a b p h =>
    exact .cons ⟨rfl, selectFloat_has (fun _ => h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil
  case pack d a b h =>
    exact .cons ⟨rfl, join_fl_has (h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil
  case expPairAdd d a b h =>
    exact .cons ⟨rfl, exponent_pair_sum (h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil
  case unpack lo hi a h =>
    exact .cons ⟨rfl, split1_has (h ▸ hv a)⟩ (.cons ⟨rfl, split2_has (h ▸ hv a)⟩ .nil)
  case expAdd d a b h =>
    exact .cons ⟨rfl, exponent_scalar_sum (h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil

private theorem lookup_paired {F : List (Nat × Value)} {T : List (Nat × Kd)}
    (h : List.Forall₂ (fun (p : Nat × Value) q => p.1 = q.1 ∧ q.2.Has p.2) F T) (r : Nat) :
    match F.lookup r, T.lookup r with
    | some v, some k => k.Has v
    | none, none => True
    | _, _ => False := by
  induction h with
  | nil => trivial
  | @cons p q F T h pq ih =>
    simp only [List.lookup, h.1]
    cases he : (r == q.1)
    · simpa only [he] using ih
    · simpa only [he] using h.2

private theorem lookup_keep {F : List (Nat × Value)} {ds : List Nat} {r : Nat}
    (hr : r ∉ ds) : (F.filter (fun p => !ds.contains p.1)).lookup r = F.lookup r := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    by_cases hd : ds.contains p.1 = true
    · have hn : r ≠ p.1 := fun e => hr (e ▸ List.contains_iff_mem.mp hd)
      simp only [List.filter_cons, hd, Bool.not_true, Bool.false_eq_true, ite_false,
        List.lookup, beq_false_of_ne hn, ih]
    · simp only [List.filter_cons, Bool.eq_false_iff.mpr hd, Bool.not_false, ite_true]
      obtain ⟨a, v⟩ := p
      simp only [List.lookup, ih]

private theorem kinds_update {K : Nat → Kd} {m : ExpSumStep} {out : List (Nat × Kd)}
    {F : List (Nat × Value)} (hk : outputKinds K m = some out)
    (hv : ∀ r, (K r).Has (expSumValue F r)) :
    ∀ r, (install K out r).Has (expSumValue (expSumUpdate F m) r) := by
  intro r
  have h := lookup_paired (outputKinds_sound hk hv) r
  cases hk' : out.lookup r <;> cases hV : (m.values (expSumValue F)).lookup r <;>
    simp only [hk', hV] at h
  · have hd : r ∉ m.destinations := by
      have hkeys : (m.values (expSumValue F)).map Prod.fst = m.destinations := by cases m <;> rfl
      rw [← hkeys]
      rintro hm
      obtain ⟨p, hp, hr⟩ := List.mem_map.mp hm
      have bad := List.lookup_eq_none_iff.mp hV p hp
      simp [hr] at bad
    simpa only [install, expSumValue, expSumUpdate, List.lookup_append, hV, hk',
      Option.none_or, Option.getD_none, lookup_keep hd] using hv r
  · simp only [install, expSumValue, expSumUpdate, List.lookup_append, hV, hk',
      Option.some_or, Option.getD_some]
    exact h

private theorem kinds_run_sound {K K' : Nat → Kd} {F : List (Nat × Value)}
    {items : List ExpSumStep} (hk : kindsRun K items = some K')
    (hv : ∀ r, (K r).Has (expSumValue F r)) :
    ∀ r, (K' r).Has (expSumValue (items.foldl expSumUpdate F) r) := by
  induction items generalizing K F with
  | nil =>
    obtain rfl := Option.some.inj hk
    exact hv
  | cons m ms ih =>
    obtain ⟨out, he, hk'⟩ := Option.bind_eq_some_iff.mp hk
    exact ih hk' (kinds_update he hv)

private theorem kinds_take {K K' : Nat → Kd} {items : List ExpSumStep}
    (hk : kindsRun K items = some K') (j : Nat) :
    ∃ K'', kindsRun K (items.take j) = some K'' := by
  induction items generalizing K j with
  | nil => exact ⟨K, by simp [kindsRun]⟩
  | cons m ms ih =>
    cases j with
    | zero => exact ⟨K, rfl⟩
    | succ j =>
      obtain ⟨out, he, hk'⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨K2, h2⟩ := ih hk' j
      exact ⟨K2, by simp only [List.take_succ_cons, kindsRun, he, Option.bind_some, h2]⟩

@[expose] def kE20 (r : Nat) : Kd :=
  if r ∈ xRegs then .s .ni else if r ∈ swOuts then .s .fl else .no

private theorem kinds_ok : (kindsRun kE20 exponentSums).isSome = true := by decide +kernel

private def sitesCheck : Bool :=
  (List.range 145).all fun j =>
    let items := exponentSums.take j
    match kernel.code[2089 + j]? with
    | some i =>
      eDecl ((kindsRun kE20 items).getD kE20) (items.foldl expKeys runE2.live) i.op
    | none => false

private theorem sites_ok : sitesCheck = true := by decide +kernel

private theorem held {R : Nat → Option Value} {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hF : V5.Cert.Holds R F) (h : (r, v) ∈ F) : R r = some v := by
  induction F with
  | nil => cases h
  | cons p F ih =>
    obtain ⟨k, x⟩ := p
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact hF.1
    · exact ih hF.2 h

private theorem read_source {K : Nat → Kd} {t : TState} {F : List (Nat × Value)}
    {r : Nat} {pair : Bool} (hF : V5.Cert.Holds t.regs F)
    (hk : ∀ r, (K r).Has (expSumValue F r)) (hr : eInput K (F.map Prod.fst) r pair = true) :
    ∃ v, t.regs r = some v ∧ (if pair then Kd.pr .fl else Kd.s .fl).Has v := by
  simp only [eInput, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hr
  refine ⟨expSumValue F r, ?_, hr.2 ▸ hk r⟩
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hr.1
  have hl : (F.lookup r).isSome = true := List.lookup_isSome_iff.mpr ⟨p, hp, by simp [he]⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [expSumValue, hv, Option.getD_some]
  exact held hF (RegisterFacts.mem_of_lookup hv)

/-- Unrounded sums have real operands at every certified prefix. -/
theorem e2_decl_core {L : Launch} {g : Nat} {t : TState} {W : Nat → Value} {j : Nat}
    (hW : ∀ r, (kE20 r).Has (W r)) (hj : j < 145)
    (hat : V5.Cert.At t (2089 + j) (exponentPrefix W j))
    {i : Instr} (hc : kernel.code[t.pc]? = some i) (hd : Iface.declineOp i.op = true) :
    execIdealFloat L g t i.op ≠ none := by
  obtain ⟨K', hK'⟩ := Option.isSome_iff_exists.mp kinds_ok
  obtain ⟨K1, h1⟩ := kinds_take hK' j
  have hinit : ∀ r, (kE20 r).Has (expSumValue (Gen.ex2_facts0 W) r) := by
    intro r
    change (kE20 r).Has (expSumValue (runE2.fs0 W) r)
    rw [runE2_ok.h0]
    by_cases hr : r ∈ runE2.live
    · simpa only [expSumValue, lookup_factsFrom, ite_eq_left hr, Option.getD_some] using hW r
    · rw [expSumValue, lookup_factsFrom, ite_eq_right hr, Option.getD_none]
      simp only [kE20]
      split
      · exact SK.mono (a := .fl) (b := .ni) (by decide) zero_has
      · split <;> first | exact zero_has | trivial
  have hk := kinds_run_sound h1 hinit
  have hs := List.all_eq_true.mp sites_ok j (List.mem_range.mpr hj)
  have hkeys : (exponentPrefix W j).map Prod.fst =
      (exponentSums.take j).foldl expKeys runE2.live := by
    rw [exponentPrefix, keys_run]
    rfl
  rw [← hat.1, hc] at hs
  obtain ⟨guard, op⟩ := i
  obtain ⟨f, rfl⟩ : ∃ f, op = .float f := by
    change Iface.declineOp op = true at hd
    cases op <;> first | exact ⟨_, rfl⟩ | (simp [Iface.declineOp] at hd)
  simp only [h1, Option.getD_some, ← hkeys, eDecl, hd, Bool.not_true, Bool.false_or] at hs
  rcases hsr : f.srcs with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, tl⟩⟩⟩ <;> rw [hsr] at hs <;>
    try (simp at hs)
  cases s1 <;> cases s2 <;> try (simp at hs; done)
  rename_i a b
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨⟨h2, ha⟩, hb⟩ | ⟨⟨h2, ha⟩, hb⟩
  · obtain ⟨aV, ra, hpa⟩ := read_source hat.2.2.2.2 hk ha
    obtain ⟨bV, rb, hpb⟩ := read_source hat.2.2.2.2 hk hb
    have hpa' : (Kd.pr .fl).Has aV := hpa
    have hpb' : (Kd.pr .fl).Has bV := hpb
    obtain ⟨x0, hx0⟩ := SK.reads_fl (k := .fl) rfl hpa'.2.1
    obtain ⟨x1, hx1⟩ := SK.reads_fl (k := .fl) rfl hpa'.2.2
    obtain ⟨y0, hy0⟩ := SK.reads_fl (k := .fl) rfl hpb'.2.1
    obtain ⟨y1, hy1⟩ := SK.reads_fl (k := .fl) rfl hpb'.2.2
    exact ideal_add2 h2
      (by rw [V5.Step.readERealPair_reg ra]; exact Proof.pairRead_of_reads hx0 hx1)
      (by rw [V5.Step.readERealPair_reg rb]; exact Proof.pairRead_of_reads hy0 hy1)
      (by rw [addEReal_coe]; simp) (by rw [addEReal_coe]; simp)
  · obtain ⟨aV, ra, hpa⟩ := read_source hat.2.2.2.2 hk ha
    obtain ⟨bV, rb, hpb⟩ := read_source hat.2.2.2.2 hk hb
    obtain ⟨x, hx, ⟨r, rfl⟩⟩ := rd_sk (k := .fl) rfl ra hpa
    obtain ⟨y, hy, ⟨s, rfl⟩⟩ := rd_sk (k := .fl) rfl rb hpb
    exact ideal_add1 h2 hx hy (by rw [addEReal_coe]; simp)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Step -/

section

public section

/-! # Register coverage at the score wait

The score-wait facts cover the first window's control and launch inputs, score pairs, bias
words and bias packs. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom_keys)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers that have a fact at the wait of the score load. -/
@[expose] def kBase : List Nat :=
  waitControlRegs ++ [498, 1914] ++ ([482, 484, 483, 199] ++ (keysC ++
    ((List.range 32).map (2447 + ·) ++ (packK ++ (List.range 64).map nxtReg))))

theorem kW1_sub : kW1.all (fun r => kBase.contains r) = true := by decide +kernel

theorem w1_keys {d : D} (hs : d.c.site = .waitLd) :
    (baseF e L g d).map Prod.fst = kBase := by
  have hw : (wF d).map Prod.fst = packK ++ (List.range 64).map nxtReg := by
    have : wF d = packF d.v.cur ++ wordF nxtReg d.v.ld 64 := by
      simp only [wF, hs]
      rfl
    rw [this]
    simp [packF, wordF, packK, List.map_map, Function.comp_def]
  simp only [baseF, waitControlFacts, List.map_append, factsFrom_keys, dF, dFS_keys, hs, derF,
    pF, ite_true, spF_keys, hw, kBase, startF]
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

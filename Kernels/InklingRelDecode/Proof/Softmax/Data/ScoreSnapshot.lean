-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.ValueMachine
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Exp
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentPath
import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowSnapshot
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard4

/-! ## Softmax.Data.XSnap -/

section

public section

/-! # The exponent window's and the pack's facts from their native snapshots

The native value machine records, at the sites of the round, the shuffle of pc 1838 the window ran
from (`XRound`), at the barrier of pc 999 the state of the round the pack ran from (`XBar`), and at
the store of pc 1009 the barrier's state. The window's inputs at the shuffle are the canonical
values (`shfl5_at5`: the first window's result `w1_snapK`, the derived constants, the data facts),
the certified exponent window gives the exponentials (`xwin_facts`),
the tables of the update and the pack give the pack's words (`xbar_facts`, `xtm_facts`):
`x_facts` is the legacy `xF` at a native value state that stops cleanly. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_append holds_mem holds_of_pointwise mem_factsFrom)
open PhaseFacts (TabAt evAtB inIvs pcsOf phi tabScan)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem xKeys5_eq : xKeys5 = xKeys := by decide +kernel

theorem xV_key {d d' : D} (h : xKey d = xKey d') : xV e L g d = xV e L g d' := by
  simp only [xKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact xV_congr h1 h2 h3 h4 h5 h6

/-- A state that performs the event of the instruction at an event pc stops cleanly. -/
private theorem stop_at {pc : Nat} {t u : TState} {ev : Event} {ins : Instr}
    (he : Ref.SoftmaxVals.evAt pc = true) (hpc : t.pc = pc) (hft : t.fault = none)
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev (some u)) : RunStop L g t :=
  Ref.SoftmaxVals.fired_stop he hpc hft hc hf

theorem at0_pc {d : D} {t : TState} (h : SoftValAt0 e L g d t) :
    t.pc = Ref.Softmax.Site.pc d.c.site ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none := by
  obtain ⟨-, -, -, ⟨⟨hpc, hs, ha, hft, -⟩, -⟩, -⟩ := h
  exact ⟨hpc, hs, ha, hft⟩

/-- **The window's inputs at the shuffle of pc 1838**, from the native facts and snapshots. -/
theorem shfl5_regs {d : D} {s : TState} (h5 : d.c.site = .shfl5) (hat : SoftValAt0 e L g d s)
    (hw : W1At e L g d s) (hst : RunStop L g s) :
    s.regs 1914 = some d.v.m ∧ s.regs 498 = some (scaleW L) ∧
      Holds s.regs (factsFrom kHx (vHs e L g d)) := by
  have hK := w1_snapK h5 hw hst.1 hst.2
  obtain ⟨-, -, -, ⟨-, hD⟩, -, -, -, hDer, -⟩ := hat
  have h498 : s.regs 498 = some (scaleW L) := hD (498, scaleW L) (by simp [Ref.SoftmaxVals.dF,
    Ref.SoftmaxVals.dFS, h5, inRound])
  have h1914 : s.regs 1914 = some d.v.m := hD (1914, d.v.m) (by simp [Ref.SoftmaxVals.dF,
    Ref.SoftmaxVals.dFS, h5, inRound])
  have hDS : Holds s.regs (factsFrom keysC (derV e L g)) := by
    refine loopSnap_holds ?_
    simpa [Ref.SoftmaxVals.DerAt, h5] using hDer
  refine ⟨h1914, h498, holds_of_pointwise fun r hr' => ?_⟩
  rcases kHx_cls r hr' with rfl | hk
  · have := holds_mem hDS (mem_factsFrom (val := derV e L g) (show 499 ∈ keysC by decide))
    simpa [vHs] using this
  · have hn : r ≠ 499 := by rintro rfl; exact absurd hk (by decide +kernel)
    simpa [vHs, hn] using hK r hk

/-- **The state after the shuffle of pc 1838**: the window's start facts, from the native facts
and snapshots of the shuffle's state. -/
theorem shfl5_at5 {d : D} (h5 : d.c.site = .shfl5) {s u : TState} {ev : Event} {ins : Instr}
    (hat : SoftValAt0 e L g d s) (hw : W1At e L g d s) (hc' : kernel.code[1838]? = some ins)
    (hf : Fires 1838 (eventTmpl Assumptions.all L g s ins.op) ev (some u)) :
    ∃ mode sent bv cv recv ok, ev = ⟨1838, .shfl mode sent bv cv recv ok⟩ ∧
      At u 1839 ([(1520, sent), (1521, recv), (1914, d.v.m), (498, scaleW L)] ++
        factsFrom kHx (vHs e L g d)) := by
  obtain ⟨hpc, hsub, hacc, hft⟩ := at0_pc hat
  have hpc' : s.pc = 1838 := by rw [hpc, h5]; rfl
  have hst := stop_at (by decide +kernel) hpc' hft hc' hf
  obtain ⟨h1914, h498, hH⟩ := shfl5_regs h5 hat hw hst
  rw [(show kernel.code[1838]? = _ from (code_at% 1838))] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨sent, bv, cv, recv, ok, hr, rfl, rfl⟩ := fires_shfl_register hf
  refine ⟨_, sent, bv, cv, recv, ok, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [PTX.next, setReg, hpc']
  · simp [PTX.next, setReg, hsub]
  · simp [PTX.next, setReg, hacc]
  · simp [PTX.next, setReg, hft]
  · refine (holds_append _ _ _).mpr ⟨?_, ?_⟩
    · simp [PTX.next, setReg, Holds, Function.update_of_ne, h1914, h498, hr]
    · refine holds_of_pointwise fun r hr' => ?_
      have hne : r ≠ 1521 := by
        rintro rfl
        exact kHx_not 1521 (by simp) hr'
      have := holds_mem hH (mem_factsFrom (val := vHs e L g d) hr')
      simpa [PTX.next, setReg, Function.update_of_ne hne] using this

/-- **The exponentials at the window's snapshot**. -/
theorem xwin_facts {d1 : D} {t1 : TState} (hW : XWin e L g d1 t1) (hst : RunStop L g t1)
    (hE : ExpIn (xV e L g d1)) : Holds t1.regs (factsFrom xKeys (xE e L g d1)) := by
  obtain ⟨d0, s, ev, u, ins, h5, hat, hw, hc, hf, hn, hr⟩ := hW
  obtain ⟨mode, sent, bv, cv, recv, ok, rfl, hAt⟩ := shfl5_at5 h5 hat hw hc hf
  obtain ⟨-, -, -, hV⟩ := xV_shfl5 h5 hn
  exact exponent_stop d0.v.m sent recv (vHs e L g d0) hE hV hAt hr hst.1 hst.2

/-- **The exponentials at a state of the round**. -/
theorem xround_facts {d : D} {t : TState} (hX : XRound e L g d t) (hst : RunStop L g t)
    (hE : ExpIn (xV e L g d)) : Holds t.regs (factsFrom xKeys (xE e L g d)) := by
  obtain ⟨d1, t1, hW, hk, hfr, hs⟩ := hX
  have hV := xV_key (e := e) (L := L) (g := g) hk
  have hst1 : RunStop L g t1 := by
    rcases hs with ⟨-, rfl⟩ | h
    · exact hst
    · exact h
  have H := xwin_facts hW hst1 (hV ▸ hE)
  have hxe : xE e L g d = xE e L g d1 := by simp only [xE, hV]
  rw [hxe]
  refine holds_of_pointwise fun r hr => ?_
  rw [hfr r (xKeys5_eq ▸ hr)]
  exact holds_mem H (mem_factsFrom hr)

/-- **The pack's words at the barrier** from the exponentials at the state after a round's event:
the table of the update and the pack (`xt_jump`), with the stop unique. -/
theorem x_cross5 {V : Nat → Value} {u t : TState} {ivs : List (Nat × Nat)}
    (hscan : tabScan kernel ivs xtKeys xtPost xtSpec = true)
    (hemu : ((pcsOf ivs).all fun pc => !Assumptions.emuSites.contains pc) = true)
    (hu : (inIvs ivs u.pc || evAtB kernel u.pc) = true) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hk : Holds u.regs (factsFrom xKeys V)) (hp : u.pc ≠ 999)
    (hrun : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (hpc : t.pc = 999)
    (hst : RunStop L g t) : Holds t.regs (factsFrom kB20 (vP1 V)) := by
  have hT : TabAt xtKeys xtPost V (vP1 V) u :=
    ⟨hsub, hacc, by simpa [phi, xtKeys, xtPost, hp] using hk⟩
  rcases goal_tabJ (q := 999) (F := factsFrom kB20 (vP1 V)) hscan (hseg_ivs hemu)
    (xt_jump (L := L) (g := g) (ivs := ivs) V) ⟨hu, hT⟩
    (.inl fun t'' hr hs => by rw [V5.Core.stop_unique hr hrun hs hst.1]; exact hpc)
    (fun R h => by simpa [phi, xtKeys, xtPost] using h) with h | hd
  · exact h t hrun hst.1
  · obtain ⟨f, hf'⟩ := V5.Core.Machine.Dead.all hd hrun hst.1
    exact (hst.2 f hf').elim

theorem keep_x {t u : TState} (hk : ∀ r ∈ xKeys, u.regs r = t.regs r) {V : Nat → Value}
    (h : Holds t.regs (factsFrom xKeys V)) : Holds u.regs (factsFrom xKeys V) :=
  holds_of_pointwise fun r hr => (hk r hr).trans (holds_mem h (mem_factsFrom hr))

/-- **The pack's words at the barrier of pc 999** from the native snapshot. -/
theorem xbar_facts {d : D} {t : TState} (hs : d.c.site = .bar20) (hB : XBar e L g d t)
    (hpc : t.pc = 999) (hst : RunStop L g t) (hE : ExpIn (xV e L g d)) :
    Holds t.regs (factsFrom kB20 (vP1 (xE e L g d))) := by
  obtain ⟨dr, tr, ev, u, ins, hr, hat, hX, hc, hf, hn, hrun⟩ := hB
  obtain ⟨c', hnc, hd⟩ := succ_inv hn
  have hz : c'.site = .bar20 := by rw [← hs, hd]
  have hm := next_mem (e := e) (L := L) (g := g) hnc
  rw [hz] at hm
  have h3 : dr.c.site = .shfl6 ∨ dr.c.site = .shfl12 ∨ dr.c.site = .waitStO := by
    revert hm hr
    cases dr.c.site <;> simp [succs, inRound]
  have hx : xV e L g d = xV e L g dr := by rw [hd]; exact xV_cross h3 hnc (.inl hz)
  have hxe : xE e L g d = xE e L g dr := by simp only [xE, hx]
  rw [hxe]
  obtain ⟨hpcr, hsubr, haccr, hftr⟩ := at0_pc hat
  have hstr : RunStop L g tr := by
    rcases h3 with h | h | h <;> rw [h] at hc hf hpcr <;>
      exact stop_at (by decide +kernel) hpcr hftr hc hf
  have HX := xround_facts hX hstr (hx ▸ hE)
  rcases h3 with h | h | h <;> rw [h] at hc hf hpcr
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2234))
    obtain ⟨hup, hus, hua, hk⟩ := shfl_keep hf fun r h => (xKeys_ne r h).1
    refine x_cross5 (ivs := [(949, 3), (2235, 4)]) xt_scan1 (by decide +kernel)
      (by rw [hup, hpcr]; decide +kernel) (hus.trans hsubr) (hua.trans haccr) (keep_x hk HX)
      (by rw [hup, hpcr]; decide) hrun hpc hst
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2255))
    obtain ⟨hup, hus, hua, hk⟩ := shfl_keep hf fun r h => (xKeys_ne r h).2
    refine x_cross5 (ivs := [(949, 3), (2256, 4)]) xt_scan2 (by decide +kernel)
      (by rw [hup, hpcr]; decide +kernel) (hus.trans hsubr) (hua.trans haccr) (keep_x hk HX)
      (by rw [hup, hpcr]; decide) hrun hpc hst
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2329))
    obtain rfl := (V5.Domain.fires_tcWaitSt hf).1
    refine x_cross5 (u := PTX.next tr) (ivs := [(949, 3), (2330, 3)]) xt_scan3
      (by decide +kernel) (by simp only [PTX.next, hpcr]; decide +kernel) hsubr haccr HX
      (by simp only [PTX.next, hpcr]; decide) hrun hpc hst

/-- **The 32 words at the store of pc 1009** from the native snapshot. -/
theorem xtm_facts {d : D} {t : TState} (hs : d.c.site = .tmemSt) (hT : XAt e L g d t)
    (hpc : t.pc = 1009) (hst : RunStop L g t) (hE : ExpIn (xV e L g d)) :
    Holds t.regs (factsFrom kTm (vP2 (vP1 (xE e L g d)))) := by
  obtain ⟨d2, t2, ev, u, ins, h20, hat, hB, hc, hf, hn, hrun⟩ := hT.2.2.1 hs
  obtain ⟨c', hnc, hd⟩ := succ_inv hn
  have hz : c'.site = .tmemSt := by rw [← hs, hd]
  have hx : xV e L g d = xV e L g d2 := by rw [hd]; exact xV_bar20 h20 hnc hz
  have hxe : xE e L g d = xE e L g d2 := by simp only [xE, hx]
  rw [hxe]
  obtain ⟨hpc2, hsub2, hacc2, hft2⟩ := at0_pc hat
  have hpc2' : t2.pc = 999 := by rw [hpc2, h20]; rfl
  have hst2 := stop_at (by decide +kernel) hpc2' hft2 hc hf
  have HB := xbar_facts h20 hB hpc2' hst2 (hx ▸ hE)
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 999))
  obtain rfl := Option.some.inj hf.2
  have hpcu : (PTX.next t2).pc = 1000 := by simp only [PTX.next, hpc2']
  have e1 : phi ytKeys ytPost (vP1 (xE e L g d2)) (vP2 (vP1 (xE e L g d2))) 1000 =
      factsFrom kB20 (vP1 (xE e L g d2)) := by simp [phi, ytKeys, ytPost]
  rcases goal_tabJ (u := PTX.next t2) (ivs := [(1000, 1), (1008, 2)]) (q := 1009)
    (F := factsFrom kTm (vP2 (vP1 (xE e L g d2)))) yt_scan (hseg_ivs (by decide +kernel))
    (yt_jump (L := L) (g := g) (by decide +kernel) _)
    ⟨by rw [hpcu]; decide +kernel, hsub2, hacc2, by rw [hpcu, e1]; exact HB⟩
    (.inl fun t'' hr hs => by rw [V5.Core.stop_unique hr hrun hs hst.1]; exact hpc)
    (fun R h => by simpa [phi, ytKeys, ytPost] using h) with h | hd
  · exact h t hrun hst.1
  · obtain ⟨f, hf'⟩ := V5.Core.Machine.Dead.all hd hrun hst.1
    exact (hst.2 f hf').elim

/-- **The exponent window's and the pack's facts** (`xF`) at a native value state that stops
cleanly. -/
public theorem x_facts {y : D} {t : TState} (h : (softValEx e L g).AtD y t)
    (hst : RunStop L g t) : Holds t.regs (xF e L g y) := by
  by_cases hE : ExpIn (xV e L g y)
  swap
  · rw [xF_no hE]
    trivial
  have hx := softVal_x h
  obtain ⟨hpc, -, -, -⟩ := at0_pc (softVal_at0 h)
  by_cases hr : inRound y.c.site = true
  · rw [xF_round hr hE]
    exact xround_facts (hx.1 hr) hst hE
  by_cases h20 : y.c.site = .bar20
  · rw [xF_bar20 h20 hE]
    exact xbar_facts h20 (hx.2.1 h20) (by rw [hpc, h20]; rfl) hst hE
  by_cases htm : y.c.site = .tmemSt
  · rw [xF_tmemSt htm hE]
    exact xtm_facts htm hx (by rw [hpc, htm]; rfl) hst hE
  have : xF e L g y = [] := by simp [xF, xF0, hr, h20, htm, hE]
  rw [this]
  trivial

/-- A state whose event leads to a state stops cleanly. -/
public theorem estep_stop {t u : TState} {ev : Event}
    (h : EStep kernel Assumptions.all L g t ev (some u)) : RunStop L g t := by
  obtain ⟨m, hout, hf⟩ := h
  refine ⟨⟨_, hout⟩, fun f hf' => ?_⟩
  rw [hout] at hf'
  obtain rfl := Out.ev.inj hf'
  simp [Fires] at hf

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

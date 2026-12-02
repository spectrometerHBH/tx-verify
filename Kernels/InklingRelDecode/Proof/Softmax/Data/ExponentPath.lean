-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Ev
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAlpha
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowFields
import Kernels.InklingRelDecode.Proof.Cert.Shard4

/-! ## Softmax.Data.ExpFam -/

section

public section

/-! # Exponent window facts across round events

The exponent inputs depend on the recorded round words and index. The facts at a site
describe the results of the exponent window or the probability packs. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

theorem xV_congr {d d' : D} (hm : m0 d = m0 d') (hx : d.v.mx = d'.v.mx) (hi : d.c.i = d'.c.i)
    (hc : d.v.cur = d'.v.cur) (hl : d.v.ld = d'.v.ld) (hs : d.v.s = d'.v.s) :
    xV e L g d = xV e L g d' := by
  funext r
  simp only [xV, w1V, canon, hm, hx, hi, hc, hl, hs]

/-- The sites whose events change none of the words that the exponent window's inputs are made
of: the exponentials' sites, the barrier and the store. -/
@[expose] def plainX : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .ldO | .waitLdO | .bar24 | .stO | .bar20 | .tmemSt => true
  | _ => false

/-- The sites of the round that keep the exponentials. -/
@[expose] def keepX : Site → Bool
  | .waitO | .bar22 | .shfl7 | .shfl8 | .shfl9 | .shfl10 | .store10 | .bar23 | .ldL | .shfl11
  | .ldO | .waitLdO | .bar24 | .stO => true
  | _ => false

theorem record_x {d : D} (ev : Event) (z : Site) (h : plainX d.c.site = true) :
    (record L d ev z).m = d.v.m ∧ (record L d ev z).mx = d.v.mx ∧ (record L d ev z).mp = d.v.mp ∧
    (record L d ev z).cur = d.v.cur ∧ (record L d ev z).ld = d.v.ld ∧
    (record L d ev z).s = d.v.s := by
  unfold record
  split <;> simp_all [plainX]

theorem next_i {d : D} {ev : Event} {c' : Control.D}
    (hn : Control.next e L g d.c ev = some (some c')) (h1 : d.c.site ≠ .bar21)
    (h2 : d.c.site ≠ .arrive) : c'.i = d.c.i := by
  cases hs : d.c.site <;> simp only [Control.next, hs] at hn h1 h2 <;> (try split at hn) <;>
    (try split at hn) <;> simp only [Option.some.injEq, reduceCtorEq] at hn <;>
    (try subst hn) <;> simp_all

theorem keep_inRound {s : Site} (h : keepX s = true) : inRound s = true := by
  cases s <;> simp_all [keepX, inRound]

theorem keep_plain {s : Site} (h : keepX s = true) : plainX s = true := by
  cases s <;> simp_all [keepX, plainX]

theorem keep_succ {s z : Site} (h : keepX s = true) (hz : z ∈ succs s) :
    inRound z = true ∧ plainX s = true ∧ z ≠ .bar20 ∧ z ≠ .tmemSt := by
  refine ⟨?_, keep_plain h, ?_, ?_⟩ <;> cases s <;> simp_all [keepX, succs, inRound] <;>
    rcases hz with rfl | rfl <;> simp_all

/-- **The words the exponent window's inputs are made of do not change** at a site that keeps
the exponentials. -/
theorem xV_keep {d d' : D} {ev : Event} (hk : keepX d.c.site = true)
    (hn : succ e L g d ev = some (some d')) : xV e L g d = xV e L g d' := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨hr, hp, h20, htm⟩ := keep_succ hk (next_mem (e := e) (L := L) (g := g) hnc)
  obtain ⟨r1, r2, -, r4, r5, r6⟩ := record_x (L := L) (d := d) ev c'.site hp
  have hb : d.c.site ≠ .bar21 ∧ d.c.site ≠ .arrive := by cases s : d.c.site <;> simp_all [keepX]
  refine xV_congr ?_ r2.symm (next_i hnc hb.1 hb.2).symm r4.symm r5.symm r6.symm
  have h1 : d.c.site ≠ .bar20 ∧ d.c.site ≠ .tmemSt := by cases s : d.c.site <;> simp_all [keepX]
  simp only [m0, h1.1, h1.2, h20, htm, or_self, ite_false]
  exact r1.symm

theorem xF_keep {d d' : D} {ev : Event} (hk : keepX d.c.site = true)
    (hn : succ e L g d ev = some (some d')) : xF e L g d' = xF e L g d := by
  have hx := xV_keep hk hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨hr, -, -, -⟩ := keep_succ hk (next_mem (e := e) (L := L) (g := g) hnc)
  unfold xF xF0 xE
  rw [← hx]
  simp [hr, keep_inRound hk]

theorem xF_round {d : D} (hr : inRound d.c.site = true) (hE : ExpIn (xV e L g d)) :
    xF e L g d = factsFrom xKeys (xE e L g d) := by
  simp only [xF, xF0, hr, hE, ite_true]

theorem xF_bar20 {d : D} (hs : d.c.site = .bar20) (hE : ExpIn (xV e L g d)) :
    xF e L g d = factsFrom kB20 (vP1 (xE e L g d)) := by
  simp [xF, xF0, hs, hE, inRound]

theorem xF_tmemSt {d : D} (hs : d.c.site = .tmemSt) (hE : ExpIn (xV e L g d)) :
    xF e L g d = factsFrom kTm (vP2 (vP1 (xE e L g d))) := by
  simp [xF, xF0, hs, hE, inRound]

theorem xF_no {d : D} (hE : ¬ExpIn (xV e L g d)) : xF e L g d = [] := by simp [xF, hE]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpEst -/

section

public section

/-! # The exponent window from the shuffle of pc 1838

After the shuffle of pc 1838 the rescale run (pcs 1839 to 1846) and the exponent window (pcs 1847
to 2233) run to the shuffle of pc 2234. The registers the window reads are the rescale run's, the
negated scale and the first window's (`kXin`): their values are `xV` of the state, which the
window turns into the exponentials of `xF`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers that the exponent window reads and the rescale run does not write. -/
@[expose] def kHx : List Nat := scoreRegs ++ [179, 180, 499]

theorem kE0_cls : ∀ r ∈ kE0, r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 ∨ r ∈ kHx := by
  decide +kernel

theorem kHx_not : ∀ r ∈ [168, 498, 1914, 1523, 1520, 1521, 507, 1522], r ∉ kHx := by
  decide +kernel

theorem kHx_cls : ∀ r ∈ kHx, r = 499 ∨ r ∈ kXin := by decide +kernel

/-- The registers the window reads that the first window leaves (and the negated scale). -/
@[expose] def vHs (e : Entry) (L : Launch) (g : Nat) (d : D) : Nat → Value :=
  fun r => if r = 499 then derV e L g 499 else vFin (w1V e L g d) r

/-- **The successor of the shuffle's state** is at the next site with the window's registers
`xV` those of the rescale run on the words of the shuffle. -/
theorem xV_shfl5 {d d' : D} (hs : d.c.site = .shfl5) {mode : ShflMode}
    {sent recv : Value} {bv cv : Nat} {ok : Bool}
    (hn : succ e L g d ⟨1838, .shfl mode sent bv cv recv ok⟩ = some (some d')) :
    d'.c.site = .shfl6 ∧ m0 d' = d.v.m ∧ d'.v.mx = Lib.mxWord d.v.m sent recv ∧
      ∀ r ∈ kE0, xV e L g d' r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
        Lib.alphaVal (scaleW L) d.v.m (Lib.mxWord d.v.m sent recv) r else vHs e L g d r := by
  obtain ⟨c', hnc, hd'⟩ := succ_inv hn
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  have hm0 : m0 d' = d.v.m := by rw [hd']; simp [m0, record, hs]
  have hmx : d'.v.mx = Lib.mxWord d.v.m sent recv := by rw [hd']; simp [record, hs]
  have hw1 : w1V e L g d' = w1V e L g d := by rw [hd']; simp [w1V, canon, m0, record, hs]
  exact ⟨by rw [hd'], hm0, hmx, fun r _ => by simp only [xV, hm0, hmx, hw1, vHs]⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpTab -/

section

public section

/-! # The exponent window's facts across the update

From the shuffles of pcs 2234 and 2255 and the wait of pc 2329 the thread runs to the next event of
the round or, through the update of pc 949, to the barrier of pc 999. The exponentials' facts
hold by position (the table `xtKeys`); the pack of pcs 951 to 998 is a jump of the table whose
facts at the barrier are the pack's words and the singles. After the barrier the second pack
(pcs 1000 to 1007) is a jump to the store. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (holds_factsFrom_mono)
open PhaseFacts (TabAt TabGood evAtB inIvs phi tabScan)
open PTX PTX.Proof PTX.EventFrame Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers of the facts by position: the exponentials, at the barrier the pack's words. -/
@[expose] def xtKeys (pc : Nat) : List Nat := if pc = 999 then kB20 else xKeys
@[expose] def xtPost (pc : Nat) : Bool := decide (pc = 999)
@[expose] def xtSpec (pc : Nat) : Bool := decide (pc = 951)

/-- The tables' facts after the barrier: the singles, at the store the 32 words. -/
@[expose] def ytKeys (pc : Nat) : List Nat := if 1008 ≤ pc then kTm else kB20
@[expose] def ytPost (pc : Nat) : Bool := decide (1008 ≤ pc)
@[expose] def ytSpec (pc : Nat) : Bool := decide (pc = 1000)

theorem ev_999 : evAtB kernel 999 = true := by decide +kernel

theorem xt_jump {ivs : List (Nat × Nat)} (W : Nat → Value) :
    ∀ pc, xtSpec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc → t.fault = none →
      TabAt xtKeys xtPost W (vP1 W) t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs xtKeys xtPost W (vP1 W) w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro pc hsp hin t hpc hf hT
  have h : pc = 951 := by simpa [xtSpec] using hsp
  subst h
  refine jump_segU (pk1_seg (K := xKeys) (by decide +kernel) W) (by decide) (by simp [ev_999])
    (fun R hR => ?_) (fun R hR => ?_) t hpc hf hT
  · simpa [phi, xtKeys, xtPost] using hR
  · exact holds_factsFrom_mono hR (by decide +kernel)

theorem yt_jump {ivs : List (Nat × Nat)} (h8 : inIvs ivs 1008 = true) (W : Nat → Value) :
    ∀ pc, ytSpec pc = true → inIvs ivs pc = true → ∀ t : TState, t.pc = pc → t.fault = none →
      TabAt ytKeys ytPost (vP1 W) (vP2 (vP1 W)) t →
      (∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t w ∧ t ≠ w ∧
        TabGood kernel ivs ytKeys ytPost (vP1 W) (vP2 (vP1 W)) w) ∨
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  intro pc hsp hin t hpc hf hT
  have h : pc = 1000 := by simpa [ytSpec] using hsp
  subst h
  refine jump_segU (pk2_seg (K := kB20) (by decide +kernel) (vP1 W)) (by decide) (by simp [h8])
    (fun R hR => ?_) (fun R hR => ?_) t hpc hf hT
  · simpa [phi, ytKeys, ytPost] using hR
  · exact holds_factsFrom_mono hR (by decide +kernel)

theorem xt_scan1 : tabScan kernel [(949, 3), (2235, 4)] xtKeys xtPost xtSpec = true := by
  decide +kernel
theorem xt_scan2 : tabScan kernel [(949, 3), (2256, 4)] xtKeys xtPost xtSpec = true := by
  decide +kernel
theorem xt_scan3 : tabScan kernel [(949, 3), (2330, 3)] xtKeys xtPost xtSpec = true := by
  decide +kernel
theorem yt_scan : tabScan kernel [(1000, 1), (1008, 2)] ytKeys ytPost ytSpec = true := by
  decide +kernel

theorem xV_cross {d : D} {ev : Event} {c' : Control.D}
    (hs : d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO)
    (hnc : Control.next e L g d.c ev = some (some c'))
    (hz : c'.site = .bar20 ∨ c'.site = .waitO ∨ c'.site = .ldO) :
    xV e L g ⟨c', record L d ev c'.site⟩ = xV e L g d := by
  have hb : d.c.site ≠ .bar21 ∧ d.c.site ≠ .arrive := by rcases hs with h | h | h <;> simp [h]
  refine (xV_congr ?_ ?_ (next_i hnc hb.1 hb.2).symm ?_ ?_ ?_).symm
  all_goals rcases hs with h | h | h <;> rcases hz with hz | hz | hz <;>
    simp [m0, record, h, hz]

theorem xKeys_ne : ∀ r ∈ xKeys, r ≠ 1530 ∧ r ≠ 1545 := by decide +kernel

theorem xV_bar20 {d : D} {ev : Event} {c' : Control.D} (hs : d.c.site = .bar20)
    (hnc : Control.next e L g d.c ev = some (some c')) (hz : c'.site = .tmemSt) :
    xV e L g ⟨c', record L d ev c'.site⟩ = xV e L g d := by
  have hp : plainX d.c.site = true := by rw [hs]; rfl
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := record_x (L := L) (d := d) ev c'.site hp
  refine (xV_congr ?_ r2.symm (next_i hnc (by simp [hs]) (by simp [hs])).symm r4.symm r5.symm
    r6.symm).symm
  simp only [m0, hs, hz, true_or, or_true, ite_true]
  rw [hz] at r3
  exact r3.symm

theorem shfl_keep {t u : TState} {pc rr : Nat} {ty : Option DType} {a b c mask : Opnd}
    {ev : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl .bfly, ty, [some rr], [a, b, c], some mask⟩)) ev (some u))
    (hr : ∀ r ∈ xKeys, r ≠ rr) :
    u.pc = t.pc + 1 ∧ u.sub = t.sub ∧ u.acc = t.acc ∧ ∀ r ∈ xKeys, u.regs r = t.regs r := by
  change Fires pc (warpTmpl L g t ⟨.shfl .bfly, ty, [some rr], [a, b, c], some mask⟩)
    ev (some u) at hf
  obtain ⟨-, -, -, -, -, -, recv, -, -, hu⟩ := Ref.SoftmaxStrict.fires_shflD (d := rr) rfl hf
  subst hu
  exact ⟨rfl, rfl, rfl, fun r h => by
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne (hr r h)]⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpPath -/

section

public section

/-! # The exponent window's local checkpoints

The certified rescale prefix, first exponent run and software exponent assumptions give
the registers at each software exponent entry and at the second exponent run's entry. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (run)
open RegisterFacts (factsFrom holds_append holds_mem holds_of_mem holds_of_pointwise lookup_some)
open RegisterFacts (mem_factsFrom valueEx)
open PTX PTX.Proof

set_option maxRecDepth 100000

noncomputable section
variable {L : Launch} {g : Nat}

private theorem exponent_forward : Lib.fwdWin 1839 2234 = true := by decide +kernel

private theorem keep_to_exit {a n b : Nat} {keep : List Nat} {t u : TState}
    (hC : Ref.SoftmaxVals.ClosedX [(a, n)] [] [b] keep = true)
    (hSpan : a + n = b) (hN : 0 < n) (h1 : 1839 ≤ b) (h2 : b ≤ 2234)
    (ht : t.pc = a) (hp : Ref.SoftmaxVals.PlainS t)
    (hu : u.pc = b) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u) :
    ∀ r ∈ keep, u.regs r = t.regs r := by
  have ini : (Ref.SoftmaxVals.inIvs [(a, n)] t.pc || ([] : List Nat).contains t.pc) =
      true := by simp [Ref.SoftmaxVals.inIvs, ht, hN]
  rcases Ref.SoftmaxVals.closedX_run hC ini hp hr with ⟨hi, _⟩ | ⟨v, hv, hpcv, -, hk⟩
  · simp [Ref.SoftmaxVals.inIvs, hu, hSpan] at hi
  · have hpc : v.pc = b := by simpa using hpcv
    have e := Lib.rtg_fwd_unique exponent_forward hv (by omega) (by omega) (hu.trans hpc.symm)
    simpa [e] using hk

private theorem alpha_keeps : Ref.SoftmaxVals.ClosedX [(1839, 8)] [] [1847] kHx = true := by
  decide +kernel

private theorem exp1_keeps :
    Ref.SoftmaxVals.ClosedX [(1847, 66)] [] [1913] (keep runE1.ins kE0) = true := by
  decide +kernel

private theorem rescale_end {t t' : TState} {m sent recv : Value} {vH V : Nat → Value}
    (ht : V5.Cert.At t 1839
      ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++ factsFrom kHx vH))
    (hV : ∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
      Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t')
    (hlo : 1847 ≤ t'.pc) (hhi : t'.pc ≤ 2234) :
    ∃ u, V5.Cert.At u 1847 (factsFrom kE0 V) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  obtain ⟨hpc, hsub, hacc, hft, hF⟩ := ht
  have input : Ref.SoftmaxVals.AlphaIn L m sent recv t.regs :=
    ⟨RegisterFacts.holds_mem hF (by simp), RegisterFacts.holds_mem hF (by simp),
      RegisterFacts.holds_mem hF (by simp), RegisterFacts.holds_mem hF (by simp)⟩
  have initialRun := (Ref.SoftmaxVals.alpha_prefixes (L := L) (g := g) m sent recv).2.2
  obtain ⟨u, htau, hq | ⟨before, f, stop⟩⟩ := initialRun t hpc hsub hacc hft input
  swap
  · rcases V5.Core.rtg_tau_total hr htau with hv | hv
    · have hf := (Lib.rtg_fwd exponent_forward hv (by omega) hhi).1
      omega
    · rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨w, hw, _⟩
      · omega
      · exact (V5.Core.not_tau_of_stops ⟨_, stop⟩ hw).elim
  obtain ⟨hu, hs, ha, hf, hmu, facts⟩ := hq
  have kept := keep_to_exit alpha_keeps rfl (by decide) (by decide) (by decide) hpc
    ⟨hsub, hacc, hft⟩ hu htau
  have htgt : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
    rcases V5.Core.rtg_tau_total htau hr with h | h
    · exact h
    · have hh := (Lib.rtg_fwd exponent_forward h (by omega) hhi).1
      have e : u = t' := Lib.rtg_fwd_unique exponent_forward h (by omega) hhi (by omega)
      rw [e]
  let alpha := Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv)
  have outFacts : ∀ p ∈ [(498, scaleW L), (1914, m), (1522, Lib.mxWord m sent recv),
      (168, alpha 168), (507, alpha 507)], u.regs p.1 = some p.2 := facts
  refine ⟨u, ⟨hu, hs, ha, hf, RegisterFacts.holds_of_pointwise fun r hk => ?_⟩, htgt⟩
  rw [hV r hk]
  rcases kE0_cls r hk with rfl | rfl | rfl | rfl | hk
  · simp only [true_or, ↓reduceIte]
    change u.regs 168 = some (alpha 168)
    exact outFacts (168, alpha 168) (by simp)
  · simp only [true_or, or_true, ↓reduceIte]
    rw [alphaVal_c]
    exact outFacts (498, scaleW L) (by simp)
  · simp only [true_or, or_true, ↓reduceIte]
    rw [alphaVal_m]
    exact outFacts (1914, m) (by simp)
  · simpa using hmu
  · have hn := kHx_not
    have hd : ¬(r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) := by
      rintro (rfl | rfl | rfl | rfl)
      all_goals exact (hn _ (by simp)) hk
    rw [ite_eq_right hd, kept r hk]
    exact RegisterFacts.holds_mem hF (List.mem_append_right _ (mem_factsFrom hk))

private theorem first_exponent_end {t t' : TState} {V : Nat → Value}
    (ht : V5.Cert.At t 1847 (factsFrom kE0 V))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t')
    (hb : 1913 ≤ t'.pc) :
    ∃ u, V5.Cert.At u 1913 (factsFrom kE1 (vE1 V)) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  obtain ⟨k0, -, -, -, -, -⟩ := kE_ok
  have init : V5.Cert.Holds t.regs (Gen.ex1_facts0 V) := by
    change V5.Cert.Holds t.regs (runE1.fs0 V)
    rw [runE1_ok.h0]
    exact RegisterFacts.holds_of_pointwise fun r hr => RegisterFacts.holds_mem ht.2.2.2.2
      (mem_factsFrom (List.contains_iff_mem.mp (List.all_eq_true.mp k0 r hr)))
  obtain ⟨-, u, hrun, hu, hrest⟩ :=
    Gen.ex1_path L g V t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, init⟩ t' hr hb
  have kept := keep_to_exit exp1_keeps rfl (by decide) (by decide) (by decide) ht.1
    ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩ hu.1 (V5.Core.run_rtg hrun)
  have hs : V5.Cert.Holds u.regs (Gen.ex1_facts3 V ++ factsFrom (keep runE1.ins kE0) V) :=
    (holds_append _ _ _).mpr ⟨hu.2.2.2.2, holds_of_pointwise fun r hr' => by
      rw [kept r hr']
      exact RegisterFacts.holds_mem ht.2.2.2.2 (mem_factsFrom (List.mem_filter.mp hr').1)⟩
  have hf := holds_ex hs
  change V5.Cert.Holds u.regs (factsFrom kE1 (vE1 V)) at hf
  exact ⟨u, ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hf⟩, hrest⟩

private theorem software_end {K : List Nat} {V : Nat → Value} {n : Nat} (hn : n ≤ 16)
    (hx : ∀ i < n, swX (swPc i) ∈ K) (hnum : ∀ i < n, SK.ni.Has (V (swX (swPc i)))) :
    ∀ {t t'}, V5.Cert.At t (swPc 0) (factsFrom K V) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' → swPc n ≤ t'.pc →
      ∃ u, V5.Cert.At u (swPc n) (factsFrom (swKs K n) (swVs V n)) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  induction n with
  | zero => exact fun ht hr _ => ⟨_, ht, hr⟩
  | succ n ih =>
    intro t t' ht hr hb
    have order : swPc n < swPc (n + 1) := by simp only [swPc]; omega
    obtain ⟨u, hu, hre⟩ := ih (by omega) (fun i hi => hx i (by omega))
      (fun i hi => hnum i (by omega)) ht hr (order.le.trans hb)
    have hs := sw_seg (L := L) (g := g) (swPc_site (i := n) (by omega)) (K := swKs K n)
      (V := swVs V n)
      (swKs_mem (fun j hj => swDis_xw (by omega) hj) (hx n (by omega)))
      (by rw [swVs_other fun j hj => swDis_xy (by omega) hj]; exact hnum n (by omega))
    obtain ⟨v, hv, hat⟩ := hs u hu
    have htau : Tau kernel Assumptions.all L g u v := by
      have h : V5.Core.run kernel Assumptions.all L g 1 u = some v := hv
      cases hh : V5.Core.tauStep kernel Assumptions.all L g u with
      | none => simp [V5.Core.run, hh] at h
      | some v' =>
        simp [V5.Core.run, hh] at h
        exact V5.Core.tauStep_iff.mp (h ▸ hh)
    have hpc : swPc n + 11 = swPc (n + 1) := by simp only [swPc]; omega
    rw [hpc] at hat
    rcases Relation.ReflTransGen.cases_head hre with rfl | ⟨w, hw, hrest⟩
    · exact (Nat.not_le_of_gt (hu.1 ▸ order) hb).elim
    · obtain rfl := V5.Core.tau_det htau hw
      exact ⟨v, hat, hrest⟩

/-- A reached state at or beyond an exponent entry comes from that certified checkpoint. -/
theorem exp_path (m sent recv : Value) (vH : Nat → Value) {V : Nat → Value} (hE : ExpIn V)
    (hV : ∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
      Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r) {n : Nat} (hn : n ≤ 16)
    {t t' : TState}
    (ht : V5.Cert.At t 1839
      ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++ factsFrom kHx vH))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t')
    (hb : swPc n ≤ t'.pc) (ht' : t'.pc ≤ 2234) :
    ∃ u, V5.Cert.At u (swPc n) (factsFrom (swKs kE1 n) (swVs (vE1 V) n)) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' := by
  have lo : 1913 ≤ t'.pc := by simp only [swPc] at hb; omega
  obtain ⟨u, hu, hrest⟩ := rescale_end ht hV hr (by omega) ht'
  obtain ⟨v, hv, endPath⟩ := first_exponent_end hu hrest lo
  obtain ⟨-, k1, -, k3, -, -⟩ := kE_ok
  exact software_end hn
    (fun i hi => by simpa using List.all_eq_true.mp k1 i (by simpa using lt_of_lt_of_le hi hn))
    (fun i hi => vE1_has hE (by
      simpa [xRegs] using List.all_eq_true.mp k3 i (by simpa using lt_of_lt_of_le hi hn)))
    hv endPath hb

private theorem exponent_closed :
    Ref.SoftmaxVals.ClosedX [(1839, 395)] [] [2234] [] = true := by
  decide +kernel

/-- A clean stop of the exponent window has the second run's certified outputs. -/
theorem exponent_stop (m sent recv : Value) (vH : Nat → Value) {V : Nat → Value}
    (hE : ExpIn V)
    (hV : ∀ r ∈ kE0, V r = if r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523 then
      Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv) r else vH r)
    {t u : TState}
    (ht : V5.Cert.At t 1839
      ([(1520, sent), (1521, recv), (1914, m), (498, scaleW L)] ++ factsFrom kHx vH))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u)
    (hu : V5.Core.Stops kernel Assumptions.all L g u)
    (hclean : ∀ f, out kernel Assumptions.all L g u ≠ .ev (.ub f)) :
    V5.Cert.Holds u.regs (factsFrom xKeys (vE3 V)) := by
  have atExit : u.pc = 2234 := by
    have start : (Ref.SoftmaxVals.inIvs [(1839, 395)] t.pc || ([] : List Nat).contains t.pc) =
        true := by rw [ht.1]; decide
    rcases Ref.SoftmaxVals.closedX_run exponent_closed start
      ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩ hr with ⟨hi, _⟩ | ⟨w, hw, hpc, hp, _⟩
    · have hIn : Ref.SoftmaxVals.inIvs [(1839, 395)] u.pc = true := by simpa using hi
      obtain ⟨f, hf⟩ := Ref.SoftmaxVals.closedX_stop exponent_closed hIn hu
      exact (hclean f hf).elim
    · have he : w.pc = 2234 := by simpa using hpc
      have hc := (code_at% 2234)
      rw [← he] at hc
      have ho := V5.Core.out_event (A := Assumptions.all) (L := L) (g := g) hp.2.2 hc rfl rfl
      exact (congrArg TState.pc (V5.Core.stop_unique hw .refl hu ⟨_, ho⟩)).trans he
  obtain ⟨w, hw, hwu⟩ := exp_path m sent recv vH hE hV (n := 16) le_rfl ht hr
    (by rw [atExit]; decide) atExit.le
  obtain ⟨-, -, reads, -, -, -⟩ := kE_ok
  have hIn : V5.Cert.Holds w.regs (Gen.ex2_facts0 (vE2 V)) := by
    change V5.Cert.Holds w.regs (runE2.fs0 (vE2 V))
    rw [runE2_ok.h0]
    exact RegisterFacts.holds_of_pointwise fun r hk => RegisterFacts.holds_mem hw.2.2.2.2
      (mem_factsFrom (List.contains_iff_mem.mp (List.all_eq_true.mp reads r hk)))
  have hwpc : w.pc = 2089 := hw.1
  have hRun := Gen.ex2_run L g (vE2 V) w
    ⟨hwpc, hw.2.1, hw.2.2.1, hw.2.2.2.1, hIn⟩
  by_cases hcond : Gen.ex2_cond (vE2 V)
  · obtain ⟨q, hq, ha⟩ := hRun.1 hcond
    have hc := (code_at% 2234)
    rw [← ha.1] at hc
    have ho := V5.Core.out_event (A := Assumptions.all) (L := L) (g := g)
      ha.2.2.2.1 hc rfl rfl
    have same := V5.Core.stop_unique hwu (V5.Core.run_rtg hq) hu ⟨_, ho⟩
    subst u
    have hf : V5.Cert.Holds q.regs (runE2.fs1 (vE2 V)) :=
      ha.2.2.2.2
    refine holds_of_pointwise fun r hk => ?_
    obtain ⟨v, hv⟩ := lookup_some (F := runE2.fs1 (vE2 V)) (r := r)
      (by rw [runE2_ok.h1]; exact hk)
    change q.regs r = some (valueEx (vE2 V) (runE2.fs1 (vE2 V)) r)
    rw [valueEx, hv]
    exact holds_mem hf (mem_of_lookupK hv)
  · obtain ⟨q, f, hq, hf⟩ := hRun.2 hcond
    have same := V5.Core.stop_unique hwu hq hu ⟨_, hf⟩
    exact (hclean f (same ▸ hf)).elim

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

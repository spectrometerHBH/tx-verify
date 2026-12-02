-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

/-! ## Ref.SoftmaxValsV5Sum -/

section

public section

/-! # The running sum over the softmax value machine (`Ref/SoftmaxValsV5Sum.lean`)

The running sum's facts `lF` (`Ref/SoftmaxVals.lean`): register 1915 holds the running sum at
every site of the loop, and register 1531 the round's row sum from its addition (pc 2235) to the
update of the running sum (pc 950). `sumStep` proves that they hold after every step of the value
machine `machine e L g R0`:

* the sites before the loop have none; the entry barrier and the last preload lead to the
  initialisation of pc 944 (`sum_zero_after_start`);
* the sites of the loop keep registers 1915 and 1531 (closed sets of pcs, `sumSite`);
* the three events that leave a round (`.shfl6`, `.shfl12`, `.waitStO`) reach the round's next
  event, or the barrier of pc 999 through the fused update of pc 950 (`crossTail`); the shuffle of
  pc 2234 adds the two halves of the row sum at pc 2235. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The running sum's step** of a state: from a state with its facts, the stop of the
successor holds the successor's facts. -/
@[expose] def SumStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ {t ev u d' t'} (ins : Instr), (machine e L g R0).AtD d t → SumAt d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    (machine e L g R0).AtD d' t' → SumAt d' t'.regs

/-! ## Faults and words -/

private theorem rtg_fault {u t : TState} {f : Fault} (hu : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : t = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · simp [Tau, out, hu] at hx

/-- The sites whose events change the running sum or the round's row sum. -/
@[expose] def sumB : Site → Bool
  | .shfl6 | .shfl12 | .waitStO | .bar0 | .pre _ => false
  | _ => true

/-- The running sum and the row sum do not change at the event of the other sites. -/
theorem record_lps {d : D} (ev : Event) (z : Site) (h : sumB d.c.site = true) :
    (record L d ev z).l = d.v.l ∧ (record L d ev z).ps = d.v.ps := by
  unfold record
  split <;> simp_all [sumB] <;> split <;> simp

/-! ## The sites of the loop -/

/-- **The running sum's step of a site whose successors keep the sums.** -/
theorem sum_frame {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ lF d', p ∈ lF d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf ins.op) :
    SumStep e L g R0 d := by
  intro t ev u d' t' ins' hat hS hc' hf hn hr hat'
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev : EvPost t (writesOf ins'.op) u := callbackFrame_fires (hfr t ⟨hs, ha, hft⟩) hf
  rcases hev with ⟨f, hfu⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  · intro p hp
    obtain ⟨hp1, hk, hw⟩ := hsub ev d' hn p hp
    have hok : okPc ivs u.pc = true := by
      rw [hupc, hpc]; exact h1
    rw [closed_run hc hok hus hua hr p.1 hk, hreg p.1 hw]
    exact hS p hp1

/-- The successors' sums are the site's, at registers the event does not write. -/
theorem sum_sub {d : D} {op : Op} (zs : List Site) (keep : List Nat)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hv : sumB d.c.site = true)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ lFS z v, x ∈ lFS d.c.site v ∧ x.1 ∈ keep)
    (hw : keep.all (fun r => !(writesOf op).contains r) = true) :
    ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ lF d', p ∈ lF d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf op := by
  intro ev d' hn p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  have hzs := hz ev c' hc
  obtain ⟨hl, hps⟩ := record_lps (L := L) (d := d) ev c'.site hv
  have hvs : record L d ev c'.site = { d.v with l := d.v.l, ps := d.v.ps } ∨ True := .inr trivial
  clear hvs
  change p ∈ lFS c'.site (record L d ev c'.site) at hp
  have hp' : p ∈ lFS c'.site d.v := by
    have key : ∀ (s : Site) (v w : Vals), v.l = w.l → v.ps = w.ps → lFS s v = lFS s w := by
      intro s v w h1 h2
      cases s <;> simp [lFS, h1, h2]
    rwa [key c'.site _ d.v hl hps] at hp
  obtain ⟨h1, h2⟩ := hF d.v _ hzs p hp'
  refine ⟨h1, h2, fun hm => ?_⟩
  have := List.all_eq_true.mp hw _ h2
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- **The running sum's step of a frame site** `s` with the successor sites `zs`. -/
theorem sum_site {d : D} {s : Site} (hs : d.c.site = s) (zs : List Site)
    (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : Closed ivs keep = true)
    (h1 : okPc ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : keep.all (fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hv : sumB s = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ lFS z v, x ∈ lFS s v ∧ x.1 ∈ keep) :
    SumStep e L g R0 d := by
  subst hs
  exact sum_frame ivs keep (Ref.Softmax.code_at hcode) (fun t hp => ev_of hev hp) hc h1
    (sum_sub zs keep hz hv hF hw)

set_option hygiene false in
/-- The running sum's step of a frame site: the site, its successors, the closed pcs and the
kept registers. -/
macro "sum_frame" "(" s:term "," zs:term "," S:term "," K:term ")" : tactic => `(tactic| (
  apply sum_site (s := $s) (zs := $zs) (keep := $K) hs $S (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs] at h
    (try split at h) <;> first | (simp at h; done) |
      (simp only [Option.some.injEq] at h; subst h; (try split) <;>
        simp [Proof.Softmax.Control.advance, Proof.Softmax.Control.loopSite] <;>
        split_ifs <;> simp_all)
  · intro v z hz x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp_all [lFS, psB] <;>
      (rcases hx with rfl | rfl <;> simp)))

section Frames
variable {d : D}

theorem sum_waitS (hs : d.c.site = .waitS) : SumStep e L g R0 d := by
  sum_frame (.waitS, [.shfl4, .waitS], [(1258, 3)], [1915])

theorem sum_shfl4 (hs : d.c.site = .shfl4) : SumStep e L g R0 d := by
  sum_frame (.shfl4, [.ldS], [(1262, 3)], [1915])

theorem sum_ldS (hs : d.c.site = .ldS) : SumStep e L g R0 d := by
  sum_frame (.ldS, [.waitLd], [(1266, 32)], [1915])

theorem sum_waitLd (hs : d.c.site = .waitLd) : SumStep e L g R0 d := by
  sum_frame (.waitLd, [.shfl5], [(1299, 539)], [1915])

theorem sum_shfl5 (hs : d.c.site = .shfl5) : SumStep e L g R0 d := by
  sum_frame (.shfl5, [.shfl6], [(1839, 395)], [1915])

theorem sum_waitO (hs : d.c.site = .waitO) : SumStep e L g R0 d := by
  sum_frame (.waitO, [.bar22, .waitO], [(2240, 1)], [1915, 1531])

theorem sum_bar22 (hs : d.c.site = .bar22) : SumStep e L g R0 d := by
  sum_frame (.bar22, [.shfl7], [], [1915, 1531])

theorem sum_shfl7 (hs : d.c.site = .shfl7) : SumStep e L g R0 d := by
  sum_frame (.shfl7, [.shfl8], [(2243, 1)], [1915, 1531])

theorem sum_shfl8 (hs : d.c.site = .shfl8) : SumStep e L g R0 d := by
  sum_frame (.shfl8, [.shfl9], [(2245, 1)], [1915, 1531])

theorem sum_shfl9 (hs : d.c.site = .shfl9) : SumStep e L g R0 d := by
  sum_frame (.shfl9, [.shfl10], [(2247, 1)], [1915, 1531])

theorem sum_shfl10 (hs : d.c.site = .shfl10) : SumStep e L g R0 d := by
  sum_frame (.shfl10, [.store10], [(2249, 1)], [1915, 1531])

theorem sum_store10 (hs : d.c.site = .store10) : SumStep e L g R0 d := by
  sum_frame (.store10, [.bar23], [], [1915, 1531])

theorem sum_bar23 (hs : d.c.site = .bar23) : SumStep e L g R0 d := by
  sum_frame (.bar23, [.ldL], [], [1915, 1531])

theorem sum_ldL (hs : d.c.site = .ldL) : SumStep e L g R0 d := by
  sum_frame (.ldL, [.shfl11], [], [1915, 1531])

theorem sum_shfl11 (hs : d.c.site = .shfl11) : SumStep e L g R0 d := by
  sum_frame (.shfl11, [.shfl12], [(2254, 1)], [1915, 1531])

theorem sum_ldO (hs : d.c.site = .ldO) : SumStep e L g R0 d := by
  sum_frame (.ldO, [.waitLdO], [], [1915, 1531])

theorem sum_waitLdO (hs : d.c.site = .waitLdO) : SumStep e L g R0 d := by
  sum_frame (.waitLdO, [.bar24], [(2262, 64)], [1915, 1531])

theorem sum_bar24 (hs : d.c.site = .bar24) : SumStep e L g R0 d := by
  sum_frame (.bar24, [.stO], [(2327, 2)], [1915, 1531])

theorem sum_stO (hs : d.c.site = .stO) : SumStep e L g R0 d := by
  sum_frame (.stO, [.waitStO], [(2328, 1)], [1915, 1531])

theorem sum_bar20 (hs : d.c.site = .bar20) : SumStep e L g R0 d := by
  sum_frame (.bar20, [.tmemSt], [(1000, 10)], [1915])

theorem sum_tmemSt (hs : d.c.site = .tmemSt) : SumStep e L g R0 d := by
  sum_frame (.tmemSt, [.tmemWait], [(1009, 1)], [1915])

theorem sum_tmemWait (hs : d.c.site = .tmemWait) : SumStep e L g R0 d := by
  sum_frame (.tmemWait, [.bar21], [(1011, 1)], [1915])

theorem sum_bar21 (hs : d.c.site = .bar21) : SumStep e L g R0 d := by
  sum_frame (.bar21, [.arrive, .nxt 0, .waitS, .epilogue], [(1013, 244), (2560, 5)], [1915])

theorem sum_arrive (hs : d.c.site = .arrive) : SumStep e L g R0 d := by
  sum_frame (.arrive, [.nxt 0, .waitS, .epilogue], [(1013, 244), (2560, 5)], [1915])

end Frames

/-! ## The sites with no running sum after them -/

/-- A state whose successors hold no running-sum facts. -/
theorem sum_none {d : D} (h : ∀ ev c', Control.next e L g d.c ev = some (some c') →
    ∀ v, lFS c'.site v = []) : SumStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ hn _ _ p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  change p ∈ lFS c'.site _ at hp
  rw [h ev c' hc] at hp
  cases hp

theorem sum_setMaxReg {d : D} (hs : d.c.site = .setMaxReg) : SumStep e L g R0 d :=
  sum_none fun ev c' h v => by
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
    subst h
    rfl

theorem sum_pre {d : D} {j : Fin 64} (hs : d.c.site = .pre j) (hj : j.val + 1 < 64) :
    SumStep e L g R0 d :=
  sum_none fun ev c' h v => by
    simp only [Proof.Softmax.Control.next, hs, hj, ↓reduceDIte, Option.some.injEq] at h
    subst h
    rfl

theorem sum_epilogue {d : D} (hs : d.c.site = .epilogue) : SumStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Proof.Softmax.Control.next, hs] at hnc

private theorem nxt_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (1124 + 2 * j.val)).isSome = true ∧
    evB (insAt (1124 + 2 * j.val)).op = true ∧ okPc nxtIvs (1124 + 2 * j.val + 1) = true ∧
    ([1915].all fun r => !(writesOf (insAt (1124 + 2 * j.val)).op).contains r) = true := by
  decide +kernel

private theorem nxt_closed : Closed nxtIvs [1915] = true := by decide +kernel
private theorem nxt63_closed : Closed [(1250, 7)] [1915] = true := by decide +kernel

theorem sum_nxt {d : D} {j : Fin 64} (hs : d.c.site = .nxt j) : SumStep e L g R0 d := by
  obtain ⟨h1, h2, h3, h5⟩ := nxt_checks j
  by_cases h : j.val + 1 < 64
  · apply sum_site (s := .nxt j) (zs := [.nxt ⟨j.val + 1, h⟩]) hs nxtIvs [1915] h1 h2
      nxt_closed h3 h5 rfl
    · intro ev c' hc
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
      subst hc
      simp
    · intro v z hz x hx
      simp only [List.mem_singleton] at hz
      subst hz
      simp_all [lFS, psB]
  · obtain rfl : j = 63 := Fin.ext (by omega)
    apply sum_site (s := .nxt 63) (zs := [.waitS]) hs [(1250, 7)] [1915] h1 h2 nxt63_closed
      (by decide +kernel) h5 rfl
    · intro ev c' hc
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hc
      subst hc
      simp
    · intro v z hz x hx
      simp only [List.mem_singleton] at hz
      subst hz
      simp_all [lFS, psB]

/-! ## The start of the loop: the sum is zero from pc 944 -/

/-- The running sum at a site of the loop after the entry barrier or the last preload. -/
private theorem sum_loop_zero {d : D} {ev : Event} {c' : Control.D} {t' : TState}
    (hl : loopB c'.site) (hr : (record L d ev c'.site).l = b32 0)
    (hpc : t'.pc = Ref.Softmax.Site.pc c'.site) (h0 : 944 < t'.pc → t'.regs 1915 = some (b32 0)) :
    SumAt ⟨c', record L d ev c'.site⟩ t'.regs := by
  intro p hp
  change p ∈ lFS c'.site _ at hp
  rcases hl with h | h | h <;> rw [h] at hp hpc hr <;>
    simp only [lFS, psB, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false, List.not_mem_nil] at hp
  · subst hp
    rw [hr]
    exact h0 (by rw [hpc]; decide)
  · subst hp
    rw [hr]
    exact h0 (by rw [hpc]; decide)

theorem sum_bar0 {d : D} (hs : d.c.site = .bar0) : SumStep e L g R0 d := by
  intro t ev u d' t' ins hat _ hc hf hn hr hat'
  have hpc : t.pc = 575 := by rw [hat.1.1, hs]; rfl
  have hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ⟨none, .barSync (.imm 1) false⟩ :=
    hs ▸ (by kernel_rfl : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩)
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu : u = PTX.next t := Option.some.inj hf.2
  subst u
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpc' := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpc'
  by_cases hl : loopB c'.site
  · have hrec : (record L d ev c'.site).l = b32 0 := by
      simp only [record, hs, hl, ↓reduceIte]
    refine sum_loop_zero hl hrec hpc' fun h944 => ?_
    exact sum_zero_after_start (u := PTX.next t) (.inl (by simp [PTX.next, hpc]))
      ⟨hat.1.2.1, hat.1.2.2.1, hat.1.2.2.2.1⟩ hr h944
  · intro p hp
    change p ∈ lFS c'.site _ at hp
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    revert hl hp
    simp only [Proof.Softmax.Control.loopSite, loopB]
    split_ifs <;> simp [lFS]

private theorem pre63_facts : (Ref.Softmax.slook 806).isSome = true ∧ evB (insAt 806).op = true ∧
    ∃ a, (insAt 806).op = .mem a ∧ Ref.Softmax.isLoad1 (.mem a) = true ∧ a.nc = false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hm : (match (insAt 806).op with
      | .mem a => Ref.Softmax.isLoad1 (.mem a) && !a.nc
      | _ => false) = true := by decide +kernel
  revert hm
  cases (insAt 806).op with
  | mem a =>
    intro hm
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hm
    exact ⟨a, rfl, hm.1, hm.2⟩
  | _ => intro hm; exact absurd hm (by simp)

theorem sum_pre63 {d : D} (hs : d.c.site = .pre 63) : SumStep e L g R0 d := by
  obtain ⟨hcode, hev, a, hop, hld, hnc⟩ := pre63_facts
  intro t ev u d' t' ins hat _ hc hf hn hr hat'
  have hpc0 : (machine e L g R0).pc d = 806 := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]; rfl
  rw [hpc0, Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  rw [hpc0] at hf
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := hat
  have hpc' : t.pc = 806 := by rw [hpc, hs]; rfl
  obtain ⟨acc, bs, rfl⟩ := load_rd hld hnc (hop ▸ hf)
  have hev' : EvPost t (writesOf (insAt 806).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  have hloop : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
    simp only [loopB, Proof.Softmax.Control.loopSite]
    split_ifs <;> simp
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, -⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  refine sum_loop_zero hloop ?_ hpcT fun h944 =>
    sum_zero_after_start (.inr (by rw [hupc, hpc'])) ⟨hus, hua, hfu⟩ hr h944
  simp [record, hs, hloop]

/-! ## The fused update of the running sum (pc 950) and the row sum (pc 2235) -/

private theorem sum_float_rule {t : TState} {f : FloatInstr} (hpc : t.pc = 950 ∨ t.pc = 2235) :
    execLocalA Assumptions.all L g t (.float f) =
      ((Assumptions.idealArith.localRule L g t (.float f)).orElse fun _ =>
        Assumptions.approx.localRule L g t (.float f)).getD
        (execLocal L g t (.float f)) := by
  have hc : Assumptions.emuSites.contains t.pc = false ∧ t.pc ∉ Assumptions.lg2Sites ∧
      t.pc ∉ Assumptions.divFullSites ∧ t.pc ∉ Assumptions.negSites := by
    rcases hpc with h | h <;> rw [h] <;> decide
  obtain ⟨hseg, n1, n2, n3⟩ := hc
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hseg)]
  have r1 : (Assumptions.swExp2 kernel).localRule L g t (.float f) = none := rfl
  have r2 : Assumptions.commitOrder.localRule L g t (.float f) = none := rfl
  have r3 : Assumptions.pollAgree.localRule L g t (.float f) = none := rfl
  have r4 : Assumptions.setMaxNRegSync.localRule L g t (.float f) = none := rfl
  have r5 : Assumptions.inputReadOnly.localRule L g t (.float f) = none := rfl
  cases h1 : Assumptions.idealArith.localRule L g t (.float f) <;>
    cases h2 : Assumptions.approx.localRule L g t (.float f) <;>
    simp [execLocalRule, Assumptions.all, List.findSome?, h1, h2, r1, r2, r3, r4, r5,
      Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact,
      Assumptions.bf16Exact, n1, n2, n3]

private abbrev addInstr : FloatInstr :=
  { Ref.Vals.addI false with dsts := [some 1531], srcs := [.reg 1529, .reg 1530] }

private theorem add_code : kernel.code[2235]? = some ⟨none, .float addInstr⟩ := by kernel_rfl

private theorem add_exec {t : TState} {a b : Value} (hpc : t.pc = 2235)
    (ha : t.regs 1529 = some a) (hb : t.regs 1530 = some b) :
    execLocalA Assumptions.all L g t (.float addInstr) =
      (Ref.Vals.floatE (Ref.Vals.addI false) [a, b]).map
        fun v => PTX.next (setReg t 1531 v) := by
  let ideal := Ref.Vals.idealVal (Ref.Vals.addI false) [a, b]
  have hf : Assumption.execIdealFloat L g t (.float addInstr) =
      ideal.map (Except.map fun v => PTX.next (setReg t 1531 v)) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealVal
    simp only [Assumption.readERealOpnd, readReg, ha, hb, Except.pure, pure,
      V5.Step.bindRead_map, Option.map_map]
    rfl
  rw [sum_float_rule (.inr hpc)]
  have hform : Assumption.FloatForm.ofOp (.float addInstr) = some (.add .f32) := rfl
  have happrox : Assumptions.approx.localRule L g t (.float addInstr) = none := rfl
  unfold Ref.Vals.floatE
  cases hr : ideal with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b] = some r at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr]
  | none =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b] = none at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr, happrox]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, addInstr, Ref.Vals.addI, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, ha, hb, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) <;>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ b 0) <;> rfl

private abbrev fmaInstr : FloatInstr :=
  { Ref.Vals.fmaI .rn false with dsts := [some 1915], srcs := [.reg 1915, .reg 507, .reg 1531] }

private theorem fma_code : kernel.code[950]? = some ⟨none, .float fmaInstr⟩ := by kernel_rfl

private theorem fma_exec {t : TState} {a b c : Value} (hpc : t.pc = 950)
    (ha : t.regs 1915 = some a) (hb : t.regs 507 = some b) (hc : t.regs 1531 = some c) :
    execLocalA Assumptions.all L g t (.float fmaInstr) =
      (Ref.Vals.floatE (Ref.Vals.fmaI .rn false) [a, b, c]).map
        fun v => PTX.next (setReg t 1915 v) := by
  let ideal := Ref.Vals.idealVal (Ref.Vals.fmaI .rn false) [a, b, c]
  have hf : Assumption.execIdealFloat L g t (.float fmaInstr) =
      ideal.map (Except.map fun v => PTX.next (setReg t 1915 v)) := by
    unfold ideal Assumption.execIdealFloat Ref.Vals.idealVal
    simp only [Assumption.readERealOpnd, readReg, ha, hb, hc, Except.pure, pure,
      V5.Step.bindRead_map, Option.map_map]
    rfl
  rw [sum_float_rule (.inl hpc)]
  have hform : Assumption.FloatForm.ofOp (.float fmaInstr) = some (.fma .f32) := rfl
  have happrox : Assumptions.approx.localRule L g t (.float fmaInstr) = none := rfl
  unfold Ref.Vals.floatE
  cases hr : ideal with
  | some r =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b, c] = some r at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr]
  | none =>
    rw [hr] at hf
    change Ref.Vals.idealVal _ [a, b, c] = none at hr
    simp [Assumptions.idealArith, Assumption.idealReal, hform, hf, hr, happrox]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, fmaInstr, Ref.Vals.fmaI, Ref.Vals.ty1, Ref.Vals.coreFloat, boolCombine,
      readValue, readReg, ha, hb, hc, FloatFmt.bytes, pure, Except.pure, bind, Except.bind]
    cases classify .f32 (floatLane ⟨.f32, 1⟩ a 0) with
    | error e => rfl
    | ok x =>
      cases classify .f32 (floatLane ⟨.f32, 1⟩ b 0) with
      | error e => rfl
      | ok y =>
        cases classify .f32 (floatLane ⟨.f32, 1⟩ c 0) with
        | error e => rfl
        | ok z =>
          dsimp only
          rw [show fmaInstr.lane [x, y, z] = (Ref.Vals.fmaI .rn false).lane [x, y, z] from rfl]
          cases (Ref.Vals.fmaI .rn false).lane [x, y, z] with
          | none => rfl
          | some o => cases o <;> rfl

/-- A local step of an unguarded local instruction is its outcome. -/
private theorem tau_local {s x : TState} {op : Op}
    (hc : kernel.code[s.pc]? = some ⟨none, op⟩) (hl : op.isLocal = true) (hf : s.fault = none)
    (ht : Tau kernel Assumptions.all L g s x) :
    execLocalA Assumptions.all L g s op = .ok x := by
  unfold Tau out at ht
  simp only [hf, hc, guardHolds, pure, Except.pure, hl, ↓reduceIte] at ht
  cases he : execLocalA Assumptions.all L g s op with
  | error f => rw [he] at ht; cases ht
  | ok y => rw [he] at ht; exact congrArg _ (Out.tau.inj ht)

private theorem ok_of_map {r : Exec Value} {f : Value → TState} {x : TState}
    (h : r.map f = .ok x) : ∃ v, r = .ok v ∧ x = f v := by
  cases r with
  | error e => cases h
  | ok v => exact ⟨v, rfl, (Except.ok.inj h).symm⟩

private theorem upd_tail : ClosedX [(951, 48)] [999] [] [1915] = true := by decide +kernel

/-- **The run from a round's last event**: to the round's next event at `zpc`, keeping the
sums, or to the barrier of pc 999 through the fused update of pc 950. -/
theorem crossTail {ivs : List (Nat × Nat)} {zpc : Nat} {u t' : TState} {l a p : Value}
    (hc : ClosedX ivs [zpc] [950] [1915, 507, 1531] = true)
    (hz : inIvs ivs 999 = false ∧ 999 < zpc)
    (hin : inIvs ivs u.pc = true) (hp : PlainS u)
    (h1 : u.regs 1915 = some l) (h2 : u.regs 507 = some a) (h3 : u.regs 1531 = some p)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    (t'.pc = zpc → t'.regs 1915 = some l ∧ t'.regs 1531 = some p) ∧
      (t'.pc = 999 → t'.regs 1915 = some (Lib.lStep l a p)) := by
  rcases closedX_run hc (by simp [hin]) hp hr with ⟨hin', hk⟩ | ⟨s1, hr1, hx1, hp1, hk1⟩
  · refine ⟨fun _ => ⟨(hk 1915 (by simp)).trans h1, (hk 1531 (by simp)).trans h3⟩,
      fun h999 => ?_⟩
    rw [h999, hz.1] at hin'
    simp at hin'
    omega
  have hs1 : s1.pc = 950 := by simpa using hx1
  rcases Relation.ReflTransGen.cases_head hr1 with rfl | ⟨x, hx, hrx⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩
  have hex := tau_local (hs1 ▸ fma_code) rfl hp1.2.2 hx
  rw [fma_exec hs1 ((hk1 1915 (by simp)).trans h1) ((hk1 507 (by simp)).trans h2)
    ((hk1 1531 (by simp)).trans h3)] at hex
  obtain ⟨v, hv, rfl⟩ := ok_of_map hex
  have hl : Lib.lStep l a p = v := by
    simp only [Lib.lStep, hv, Ref.Vals.okVal]
  have hnx : (PTX.next (setReg s1 1915 v)).pc = 951 := by
    simp [PTX.next, setReg, hs1]
  rcases closedX_run (s := PTX.next (setReg s1 1915 v)) upd_tail (by rw [hnx]; decide)
    ⟨hp1.1, hp1.2.1, hp1.2.2⟩ hrx with ⟨hin', hk⟩ | ⟨_, _, hx2, _⟩
  · refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [h] at hin'
      simp [inIvs] at hin'
      omega
    · rw [hk 1915 (by simp), ← hl]
      simp [PTX.next, setReg]
  · simp at hx2

/-- The successor's sums after an event that leaves the round. -/
private theorem cross_succ {d : D} {ev : Event} {c' : Control.D} {t' : TState} {zs : Site}
    {q : Value} (hzs : Ref.Softmax.Site.pc zs ≠ 999) (hps : psB zs = true)
    (hz : c'.site = .bar20 ∨ c'.site = zs)
    (hrec : (c'.site = .bar20 →
        (record L d ev c'.site).l = Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) q) ∧
      (c'.site ≠ .bar20 → (record L d ev c'.site).l = d.v.l ∧ (record L d ev c'.site).ps = q))
    (hpc : t'.pc = Ref.Softmax.Site.pc c'.site)
    (hT : (t'.pc = Ref.Softmax.Site.pc zs → t'.regs 1915 = some d.v.l ∧ t'.regs 1531 = some q) ∧
      (t'.pc = 999 → t'.regs 1915 =
        some (Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) q))) :
    SumAt ⟨c', record L d ev c'.site⟩ t'.regs := by
  intro x hx
  change x ∈ lFS c'.site _ at hx
  rcases hz with h | h
  · have hr1 := hrec.1 h
    rw [h] at hx hpc hr1
    simp only [lFS, psB, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    subst hx
    rw [hr1]
    exact hT.2 hpc
  · have hne : c'.site ≠ .bar20 := by
      intro hb
      rw [hb] at h
      subst h
      exact hzs rfl
    obtain ⟨hl, hq⟩ := hrec.2 hne
    rw [h] at hx hpc hl hq
    have hx' : x ∈ [(1915, d.v.l), (1531, q)] := by
      rw [← hl, ← hq]
      cases zs <;> simp_all [lFS]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact (hT.1 hpc).1
    · exact (hT.1 hpc).2

/-- The running sum and the factor at a site of the round. -/
private theorem round_regs {d : D} {t : TState} (hat : (machine e L g R0).AtD d t)
    (hS : SumAt d t.regs) (hs : d.c.site = .shfl6 ∨ d.c.site = .shfl12 ∨ d.c.site = .waitStO) :
    t.regs 1915 = some d.v.l ∧
      t.regs 507 = some (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) ∧
      (d.c.site ≠ .shfl6 → t.regs 1531 = some d.v.ps) := by
  have hD := hat.2
  refine ⟨hS (1915, d.v.l) ?_, hD (507, Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) ?_,
    fun h => hS (1531, d.v.ps) ?_⟩
  · change _ ∈ lFS d.c.site d.v
    rcases hs with h | h | h <;> rw [h] <;> simp [lFS]
  · change _ ∈ dFS L d.c.site d.v
    rcases hs with h | h | h <;> rw [h] <;> simp [dFS, inRound, alphaFacts]
  · change _ ∈ lFS d.c.site d.v
    rcases hs with h' | h' | h'
    · exact absurd h' h
    all_goals rw [h']; simp [lFS, psB]

/-- **The running sum's step of the shuffle of pc 2255 and the wait of pc 2329.** -/
theorem sum_cross {d : D} {s zs : Site} (hs : d.c.site = s) (hs' : s = .shfl12 ∨ s = .waitStO)
    (ivs : List (Nat × Nat))
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : ClosedX ivs [Ref.Softmax.Site.pc zs] [950] [1915, 507, 1531] = true)
    (hz9 : inIvs ivs 999 = false ∧ 999 < Ref.Softmax.Site.pc zs)
    (h1 : inIvs ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : ([1915, 507, 1531].all
      fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hps : psB zs = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site = .bar20 ∨ c'.site = zs) :
    SumStep e L g R0 d := by
  intro t ev u d' t' ins hat hS hc' hf hn hr hat'
  have hpc0 : (machine e L g R0).pc d = Ref.Softmax.Site.pc s := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]
  rw [hpc0, Ref.Softmax.code_at hcode] at hc'
  obtain rfl := (Option.some.inj hc').symm
  rw [hpc0] at hf
  obtain ⟨hl, ha, hp⟩ := round_regs hat hS (by rcases hs' with h | h <;> rw [hs, h] <;> simp)
  have hp' := hp (by rcases hs' with h | h <;> rw [hs, h] <;> decide)
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := hat
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc s)).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  have hkeep : ∀ r ∈ [1915, 507, 1531], u.regs r = t.regs r :=
    fun r hr => hreg r (by have := List.all_eq_true.mp hw r hr; simpa using this)
  have hT := crossTail hc hz9 (by rw [hupc, hpc, hs]; exact h1) ⟨hus, hua, hfu⟩
    ((hkeep 1915 (by simp)).trans hl) ((hkeep 507 (by simp)).trans ha)
    ((hkeep 1531 (by simp)).trans hp') hr
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  refine cross_succ (zs := zs) (q := d.v.ps) (by omega) hps (hz ev c' hnc) ?_ hpcT hT
  constructor <;> intro hb <;> rcases hs' with h | h <;> rw [h] at hs <;>
    simp [record, hs, hb]

theorem sum_shfl12 {d : D} (hs : d.c.site = .shfl12) : SumStep e L g R0 d := by
  refine sum_cross (zs := .ldO) hs (.inl rfl) [(2256, 4), (949, 1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl ?_
  intro ev c' h
  simp only [Proof.Softmax.Control.next, hs] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split <;> simp
  · cases h

theorem sum_waitStO {d : D} (hs : d.c.site = .waitStO) : SumStep e L g R0 d := by
  refine sum_cross (zs := .waitO) hs (.inr rfl) [(2330, 1), (949, 1)] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl ?_
  intro ev c' h
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at h
  subst h
  simp

/-! ## The shuffle of the row sums (pc 2234) -/

private abbrev sumShuffle : WarpInstr :=
  ⟨.shfl .bfly, some (.int .b 32), [some 1530], [.reg 1529, .imm 16, .imm 31], some (.imm (-1))⟩

private theorem sumShuffle_code : kernel.code[2234]? = some ⟨none, .warp sumShuffle⟩ := by
  kernel_rfl

private theorem fires_sumShuffle {t u : TState} {ev : Event}
    (hf : Fires 2234 (eventTmpl Assumptions.all L g t (.warp sumShuffle)) ev (some u)) :
    ∃ a b c v ok, t.regs 1529 = some a ∧ ev = ⟨2234, .shfl .bfly a b c v ok⟩ ∧
      u = PTX.next (setReg t 1530 v) := by
  change Fires 2234 (shflTmpl L g t .bfly 1530 none (.reg 1529) (.imm 16)
    (.imm 31) (.imm (-1))) ev (some u) at hf
  unfold shflTmpl at hf
  simp only [readValue] at hf
  split at hf
  · rename_i m a b c _ hr _ _
    split_ifs at hf
    · obtain ⟨v, ok, rfl, hu⟩ := hf
      have ha : t.regs 1529 = some a := by
        cases h : t.regs 1529 with
        | none => simp [readReg, h, throw, throwThe, MonadExceptOf.throw] at hr
        | some a' =>
          have av : a' = a := by simpa [readReg, h, pure, Except.pure] using hr
          exact congrArg some av
      exact ⟨a, b.toNat, c.toNat, v, ok, ha, rfl, Option.some.inj hu⟩
    all_goals simp [Fires] at hf
  all_goals simp [Fires] at hf

private theorem shfl6_tail :
    ClosedX [(2236, 3), (949, 1)] [2239] [950] [1915, 507, 1531] = true := by
  decide +kernel

/-- **The running sum's step of the shuffle of pc 2234**: the row sum is added at pc 2235. -/
theorem sum_shfl6 {d : D} (hs : d.c.site = .shfl6) : SumStep e L g R0 d := by
  intro t ev u d' t' ins hat hS hc hf hn hr hat'
  have hpc0 : (machine e L g R0).pc d = 2234 := by
    change Ref.Softmax.Site.pc d.c.site = _; rw [hs]; rfl
  rw [hpc0] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans sumShuffle_code)
  obtain ⟨sent, b, c, recv, ok, hsend, rfl, rfl⟩ := fires_sumShuffle hf
  obtain ⟨hl, ha, -⟩ := round_regs hat hS (.inl hs)
  have htpc : t.pc = 2234 := by rw [(machine e L g R0).atD_pc hat, hpc0]
  obtain ⟨⟨-, hs0, ha0, hft, -⟩, -⟩ := hat
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  have hz : c'.site = .bar20 ∨ c'.site = .waitO := by
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    split <;> simp
  have hrec : (c'.site = .bar20 → (record L d ⟨2234, .shfl .bfly sent b c recv ok⟩ c'.site).l =
        Lib.lStep d.v.l (Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) (Lib.psWord sent recv)) ∧
      (c'.site ≠ .bar20 → (record L d ⟨2234, .shfl .bfly sent b c recv ok⟩ c'.site).l = d.v.l ∧
        (record L d ⟨2234, .shfl .bfly sent b c recv ok⟩ c'.site).ps = Lib.psWord sent recv) := by
    constructor <;> intro hb <;> simp [record, hs, hb, psOf]
  have hupc : (PTX.next (setReg t 1530 recv)).pc = 2235 := by simp [PTX.next, setReg, htpc]
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, hrx⟩
  · exfalso
    rw [hupc] at hpcT
    rcases hz with h | h <;> rw [h] at hpcT <;> exact absurd hpcT (by decide)
  have hex := tau_local (s := PTX.next (setReg t 1530 recv)) (hupc ▸ add_code) rfl
    (by simp [PTX.next, setReg, hft]) hx
  rw [add_exec (b := recv) hupc (by simpa [PTX.next, setReg] using hsend)
    (by simp [PTX.next, setReg])] at hex
  obtain ⟨v, hv, rfl⟩ := ok_of_map hex
  have hps : Lib.psWord sent recv = v := by
    simp only [Lib.psWord, hv, Ref.Vals.okVal]
  have hT := crossTail (u := PTX.next (setReg (PTX.next (setReg t 1530 recv)) 1531 v))
    (l := d.v.l) (a := Lib.alphaVal (scaleW L) d.v.m d.v.mx 507) (p := Lib.psWord sent recv)
    shfl6_tail (by decide +kernel) (by simp [PTX.next, setReg, htpc, inIvs]) ⟨hs0, ha0, hft⟩
    (by simpa [PTX.next, setReg] using hl) (by simpa [PTX.next, setReg] using ha)
    (by simp [PTX.next, setReg, hps]) hrx
  exact cross_succ (zs := .waitO) (by decide) rfl hz hrec hpcT hT

/-! ## Steps -/

/-- **The running sum's step of every state.** -/
theorem sumStep (d : D) : SumStep e L g R0 d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @sum_setMaxReg e L g R0 _ rfl
  | bar0 => exact @sum_bar0 e L g R0 _ rfl
  | pre j =>
    rcases Nat.lt_or_ge (j.val + 1) 64 with hj | hj
    · exact @sum_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @sum_pre63 e L g R0 _ rfl
  | nxt j => exact @sum_nxt e L g R0 _ _ rfl
  | waitS => exact @sum_waitS e L g R0 _ rfl
  | shfl4 => exact @sum_shfl4 e L g R0 _ rfl
  | ldS => exact @sum_ldS e L g R0 _ rfl
  | waitLd => exact @sum_waitLd e L g R0 _ rfl
  | shfl5 => exact @sum_shfl5 e L g R0 _ rfl
  | shfl6 => exact @sum_shfl6 e L g R0 _ rfl
  | waitO => exact @sum_waitO e L g R0 _ rfl
  | bar22 => exact @sum_bar22 e L g R0 _ rfl
  | shfl7 => exact @sum_shfl7 e L g R0 _ rfl
  | shfl8 => exact @sum_shfl8 e L g R0 _ rfl
  | shfl9 => exact @sum_shfl9 e L g R0 _ rfl
  | shfl10 => exact @sum_shfl10 e L g R0 _ rfl
  | store10 => exact @sum_store10 e L g R0 _ rfl
  | bar23 => exact @sum_bar23 e L g R0 _ rfl
  | ldL => exact @sum_ldL e L g R0 _ rfl
  | shfl11 => exact @sum_shfl11 e L g R0 _ rfl
  | shfl12 => exact @sum_shfl12 e L g R0 _ rfl
  | ldO => exact @sum_ldO e L g R0 _ rfl
  | waitLdO => exact @sum_waitLdO e L g R0 _ rfl
  | bar24 => exact @sum_bar24 e L g R0 _ rfl
  | stO => exact @sum_stO e L g R0 _ rfl
  | waitStO => exact @sum_waitStO e L g R0 _ rfl
  | bar20 => exact @sum_bar20 e L g R0 _ rfl
  | tmemSt => exact @sum_tmemSt e L g R0 _ rfl
  | tmemWait => exact @sum_tmemWait e L g R0 _ rfl
  | bar21 => exact @sum_bar21 e L g R0 _ rfl
  | arrive => exact @sum_arrive e L g R0 _ rfl
  | epilogue => exact @sum_epilogue e L g R0 _ rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

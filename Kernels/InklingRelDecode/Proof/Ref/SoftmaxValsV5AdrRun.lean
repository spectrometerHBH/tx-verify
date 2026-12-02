-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrBias
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrSitesFixed
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrSitesPreloads
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrSitesRound

/-! ## Ref.SoftmaxValsV5AdrRun -/

section

public section

/-! # The address table's runs (`Ref/SoftmaxValsV5AdrRun.lean`)

Every local run of the softmax code keeps the address table (`ad_run`), from the writers of
`Ref/SoftmaxValsV5Adr.lean` and `Ref/SoftmaxValsV5AdrBias.lean`; `adrStep` proves that the facts
`AdrAt` hold after every step of the value machine. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt hooks u32 slook
  spath reduceSPath)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

theorem adW_slook : adW.all (fun p => (slook p).isSome) = true := by decide +kernel

theorem adWr_all {p : Nat} (h : adW.contains p = true) :
    AdWr e L g p ∧ (slook p).isSome = true := by
  refine ⟨?_, List.all_eq_true.mp adW_slook p (List.contains_iff_mem.mp h)⟩
  simp only [adW, List.contains_eq_mem, List.mem_append, decide_eq_true_eq, List.mem_map,
    List.mem_range] at h
  rcases h with ((h | h) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · simp only [adW0, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    exacts [ad577, ad587, ad808, ad809, ad810, ad811, ad946, ad1048, ad1053, ad1251, ad1252,
      ad1253, ad1254, ad1011]
  · simp only [biasW, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ad576, ad578, ad579, ad580, ad581, ad582, ad583, ad588, ad593, ad594, ad595, ad596,
      ad597, ad598, ad602, ad603, ad604, ad605, ad606, ad607, ad608, ad610, ad943, ad1047,
      ad1057]
  · rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact ad615
    · exact adPre hp hj
  · rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact ad1058
    · exact adNxt hp hj

theorem first_fresh' : [610].all (fun r => !Ref.Softmax.softmaxWrites.contains r) = true := by
  decide +kernel

theorem first_fresh : 610 ∉ Ref.Softmax.softmaxWrites := by
  intro hm
  have := List.all_eq_true.mp first_fresh' 610 (by simp)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- **The table at the hand-off** (pc 574). -/
theorem adr_entry {t : TState} (hbase : AA.base.holds e L g t.regs)
    (h610 : t.regs 610 = some e.firstWord) (hfb : (Control.bitsOf e.firstWord).isSome)
    (h527 : t.regs 527 = some (b32 e.stride)) (h2019 : t.regs 2019 = some (b64 e.rel))
    (h485 : t.regs 485 = some (b32 e.biasOffset)) (h490 : t.regs 490 = some (b32 e.head))
    (h532 : t.regs 532 = some (b32 e.splits)) (h1912 : ∃ x, t.regs 1912 = some (u32 x)) :
    AdrAt e L g ({} : D) t.regs := by
  intro a ha
  simp only [show Ref.Softmax.Site.pc ({} : D).c.site = 574 from rfl,
    show adAt 574 = [.base, .inp, .u1912] by decide +kernel, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hbase
  · exact ⟨h610, hfb, h527, h2019, h485, h490, h532⟩
  · exact h1912

/-- **One local step of the softmax code keeps the table.** -/
theorem ad_tau {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : AdT e L g s) (ht : Tau kernel Assumptions.all L g s s') :
    okPc bkIvs s'.pc = true ∧ PlainS s' ∧ AdT e L g s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  have ht0 := ht
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs bkIvs s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := ad_at hin hcode
  by_cases hw : adW.contains s.pc = true
  · simp only [adIns, hw, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hk
    obtain ⟨⟨⟨⟨⟨hg, hl⟩, hhk⟩, hemu⟩, hop⟩, hnx⟩ := hk
    obtain ⟨hW, hsl⟩ := adWr_all hw
    have hins : insAt s.pc = ins :=
      Option.some.inj ((Ref.Softmax.code_at hsl).symm.trans hcode)
    obtain ⟨h1, h2, h3⟩ := adWr_tau hW rfl ⟨hs, ha, hf⟩ hT hsl (hins ▸ hg) (hins ▸ hl)
      (by rw [Option.isNone_iff_eq_none]; exact hhk) hemu (hins ▸ hop) ht0
    exact ⟨h1 ▸ hnx, h2, h3⟩
  simp only [adIns, hw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hgd, hloc⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · obtain ⟨h1, h2⟩ := ad_keep (s := s) (s' := skip s) (by simpa [skip] using h) rfl
        hT (fun _ _ => rfl)
      exact ⟨h1, ⟨rfl, rfl, hf⟩, h2⟩
  | true =>
  simp only [hg] at ht
  by_cases hl : ins.op.isLocal = true
  · simp only [hl, ↓reduceIte] at ht
    rcases hloc with h | hloc
    · rw [hl] at h; cases h
    cases hex : execLocalA Assumptions.all L g s ins.op with
    | error f => simp [hex] at ht
    | ok u =>
    simp only [hex, Out.tau.injEq] at ht
    subst ht
    obtain ⟨hsucc, hhook⟩ := hloc
    unfold execLocalA at hex
    split at hex
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
      simp only [htab] at hhook
      obtain ⟨h1, h2⟩ := ad_keep (s := s) (s' := u) (by rw [hpc]; exact hhook) rfl hT hreg
      exact ⟨h1, ⟨hsub, hacc, hfu.trans hf⟩, h2⟩
    · have fr := Ref.Softmax.localFrameOfRule hex
      have hst : adStepOk s.pc u.pc (Proof.writesRegs ins.op) = true := by
        rcases fr.pc with h | h
        · rw [h]
          revert hsucc
          cases ins.op <;> simp [Proof.nextPc]
        · revert hsucc h
          cases ins.op <;> simp [Proof.BrxTarget]
      obtain ⟨h1, h2⟩ := ad_keep hst rfl hT fr.regs
      exact ⟨h1, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩, h2⟩
  · simp [hl] at ht

/-- **Every local run of the softmax code keeps the table.** -/
theorem ad_run {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : AdT e L g s) (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') :
    AdT e L g s' := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact hT
  | head h1 _ ih =>
    obtain ⟨hp', hP', hT'⟩ := ad_tau hp hP hT h1
    exact ih hp' hP' hT'

/-! ## The steps of the value machine -/

/-- **The address words' step** of a state: from a state with its facts, every stop of the
successor holds the successor's facts, or the run after the event is dead. -/
@[expose] def AdrStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d'⦄ (ins : Instr), (machine e L g R0).AtD d t →
    Control.Inv e (g % L.block) d.c → Ref.Softmax.EntryRegs e L g R0 → AdrAt e L g d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → AdrAt e L g d' t'.regs) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

private theorem adr_oks : blkPcs.all adrOk = true := by
  rw [← List.take_append_drop 29 blkPcs, List.all_append, adrSitesFixed, Bool.true_and,
    ← List.take_append_drop 64 (blkPcs.drop 29), List.all_append, adrSitesPreloads,
    Bool.true_and, List.drop_drop]
  exact adrSitesRound

private theorem site_mem' {s : Site} (h : s ≠ .epilogue) : Ref.Softmax.Site.pc s ∈ blkPcs := by
  cases s with
  | pre j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨j.val, j.isLt, rfl⟩)
  | nxt j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inr ⟨j.val, j.isLt, rfl⟩
  | epilogue => exact absurd rfl h
  | _ => simp [blkPcs, Ref.Softmax.Site.pc]

/-- **The address words' step of every state.** -/
theorem adrStep (d : D) : AdrStep e L g R0 d := by
  intro t ev u d' ins hat hi hE hB hc hf hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hne : d.c.site ≠ .epilogue := by
    intro h
    simp [Control.next, h] at hnc
  have hok := List.all_eq_true.mp adr_oks _ (site_mem' hne)
  simp only [adrOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hcode := Ref.Softmax.code_at h1
  have hc0 := hc
  have hf0 := hf
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := id hat
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op) u :=
    callbackFrame_fires (ev_of h2 ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  have hstop := control_stop_pc hE hat.1 hi hc0 hf0 hnc hr hst hgood
  obtain ⟨h4, hu⟩ := ad_keep (s := t) (s' := u) (pc := Ref.Softmax.Site.pc d.c.site)
    (by rw [hupc, hpc]; exact h3) hpc (fun a ha => hB a (hpc ▸ ha)) hreg
  have hT := ad_run h4 ⟨hus, hua, hfu⟩ hu hr
  intro a ha
  have := hT a
  rw [hstop] at this
  exact this ha


/-- **The address table after a site's event**: from a state of a site with the address table at
its pc, every local run after a continuing firing that does not fault keeps the table (whatever
the run's end, a stop or not). -/
theorem adr_land {c : Ref.Softmax.D} {t u t' : TState} {ins : Instr} {ev : Event}
    (hne : c.site ≠ .epilogue) (hpc : t.pc = Ref.Softmax.Site.pc c.site) (hs0 : t.sub = 0)
    (ha0 : t.acc = []) (hft : t.fault = none) (hB : AdT e L g t)
    (hc : kernel.code[Ref.Softmax.Site.pc c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hfu : u.fault = none) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    AdT e L g t' := by
  have hok := List.all_eq_true.mp adr_oks _ (site_mem' hne)
  simp only [adrOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hcode := Ref.Softmax.code_at h1
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc c.site)).op) u :=
    callbackFrame_fires (ev_of h2 ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu'⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · rw [hfu] at hfu'
    cases hfu'
  obtain ⟨h4, hu⟩ := ad_keep (s := t) (s' := u) (pc := Ref.Softmax.Site.pc c.site)
    (by rw [hupc, hpc]; exact h3) hpc hB hreg
  exact ad_run h4 ⟨hus, hua, hfu⟩ hu hr

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

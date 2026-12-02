-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Words
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5LoadCheck
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5LoadCheckPre
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5LoadCheckRound

/-! ## Ref.SoftmaxValsV5WordsSteps -/

section

public section

/-! # The bias words' steps (`Ref/SoftmaxValsV5WordsSteps.lean`)

`wordsStep`: the bias words' facts `wF` hold after every step of the softmax value machine. The
sites of the round keep them (closed sets of pcs, `words_site`); a load adds its word
(`words_pre`, `words_nxt`); the entry barrier, the last preload and the round's barrier and
arrival lead through a path of the table (`tab_run`) to their next stop. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt hooks)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The bias words' step** of a state: from a state with its facts (and the bias default in
register 199), the stop of the successor holds the successor's facts. -/
@[expose] def WordsStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d' t'⦄ (ins : Instr), (machine e L g R0).AtD d t → WordsAt d t.regs →
    t.regs 199 = some dflt →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    (machine e L g R0).AtD d' t' → WordsAt d' t'.regs

private theorem rtg_fault {u t : TState} {f : Fault} (hu : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : t = u := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x, hx, -⟩
  · rfl
  · simp [Tau, out, hu] at hx

private theorem not_mem_of_all' {keep l : List Nat}
    (h : keep.all (fun r => !l.contains r) = true) {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- The words do not change at the event of a site that neither loads nor packs. -/
theorem record_wd {d : D} (ev : Event) (z : Site) (h : midB d.c.site = true) :
    (record L d ev z).ld = d.v.ld ∧ (record L d ev z).cur = d.v.cur := by
  unfold record
  split <;> simp_all [midB] <;> split <;> simp

/-! ## The sites of the round -/

/-- **The words' step of a site whose successors keep the words.** -/
theorem words_frame {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') →
      ∀ p ∈ wF d', p ∈ wF d ∧ p.1 ∈ keep ∧ p.1 ∉ writesOf ins.op) :
    WordsStep e L g R0 d := by
  intro t ev u d' t' ins' hat hW _ hc' hf hn hr hat'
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
    exact hW p hp1

/-- **The words' step of a frame site** `s` with the successor sites `zs`. -/
theorem words_site {d : D} {s : Site} (hs : d.c.site = s) (zs : List Site)
    (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc s)).isSome = true)
    (hev : evB (insAt (Ref.Softmax.Site.pc s)).op = true)
    (hc : Closed ivs keep = true)
    (h1 : okPc ivs (Ref.Softmax.Site.pc s + 1) = true)
    (hw : keep.all (fun r => !(writesOf (insAt (Ref.Softmax.Site.pc s)).op).contains r) = true)
    (hv : midB s = true)
    (hz : ∀ ev c', Control.next e L g d.c ev = some (some c') → c'.site ∈ zs)
    (hF : ∀ v, ∀ z ∈ zs, ∀ x ∈ wFS z v, x ∈ wFS s v ∧ x.1 ∈ keep) :
    WordsStep e L g R0 d := by
  subst hs
  refine words_frame ivs keep (Ref.Softmax.code_at hcode) (fun t hp => ev_of hev hp) hc h1 ?_
  intro ev d' hn p hp
  obtain ⟨c', hc, rfl⟩ := succ_inv hn
  have hzs := hz ev c' hc
  obtain ⟨hl, hcur⟩ := record_wd (L := L) (d := d) ev c'.site hv
  change p ∈ wFS c'.site (record L d ev c'.site) at hp
  have hp' : p ∈ wFS c'.site d.v := by
    have key : ∀ (s : Site) (v w : Vals), v.ld = w.ld → v.cur = w.cur → wFS s v = wFS s w := by
      intro s v w h1 h2
      cases s <;> simp [wFS, h1, h2]
    rwa [key c'.site _ d.v hl hcur] at hp
  obtain ⟨h1, h2⟩ := hF d.v _ hzs p hp'
  refine ⟨h1, h2, fun hm => ?_⟩
  have hm' : p.1 ∈ writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op := hm
  have := List.all_eq_true.mp hw _ h2
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm'] at this
  cases this

/-- The sites other than the preloads. -/
@[expose] def notPre : Site → Bool
  | .pre _ => false
  | _ => true

theorem wFS_np {s : Site} (h : notPre s = true) (v : Vals) :
    wFS s v = (if wP s then packF v.cur else []) ++ wordF nxtReg v.ld (wN s) := by
  cases s <;> first | rfl | simp [notPre] at h

/-- The facts of a site are among those of a site with more. -/
theorem wFS_mono {s z : Site} (hs : notPre s = true) (hz : notPre z = true)
    (hp : wP z = false ∨ wP s = true) (hn : wN z ≤ wN s) (v : Vals) :
    ∀ x ∈ wFS z v, x ∈ wFS s v := by
  intro x hx
  rw [wFS_np hz] at hx
  rw [wFS_np hs]
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · rcases hp with hp | hp
    · simp [hp] at hx
    · exact .inl (by simpa [hp] using (by split at hx <;> simp_all))
  · refine .inr ?_
    simp only [wordF, List.mem_map, List.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, by omega, rfl⟩

/-- The registers of the words' facts of the round. -/
@[expose] def wKeep : List Nat := packK ++ nwK

theorem wN_le (s : Site) : wN s ≤ 64 := by
  cases s <;> first | decide | (rename_i j; simp only [wN]; omega)

/-- The facts of a site other than a preload are at the registers of `wKeep`. -/
theorem wFS_keep {s : Site} (hs : notPre s = true) (v : Vals) :
    ∀ x ∈ wFS s v, x.1 ∈ wKeep := by
  intro x hx
  rw [wFS_np hs] at hx
  simp only [List.mem_append, wKeep] at hx ⊢
  rcases hx with hx | hx
  · split at hx
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact .inl (List.mem_map.mpr ⟨m, hm, rfl⟩)
    · simp at hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact .inr (List.mem_map.mpr ⟨k, List.mem_range.mpr
      (lt_of_lt_of_le (List.mem_range.mp hk) (wN_le s)), rfl⟩)

set_option hygiene false in
/-- The words' step of a frame site: the site, its successors, the closed pcs and the kept
registers. -/
macro "words_frame" "(" s:term "," zs:term "," S:term "," K:term ")" : tactic => `(tactic| (
  apply words_site (s := $s) (zs := $zs) (keep := $K) hs $S (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  · intro ev c' h
    simp only [Proof.Softmax.Control.next, hs] at h
    (try split at h) <;> first | (simp at h; done) |
      (simp only [Option.some.injEq] at h; subst h; (try split) <;>
        simp [Proof.Softmax.Control.advance, Proof.Softmax.Control.loopSite] <;>
        split_ifs <;> simp_all)
  · intro v z hz x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact ⟨wFS_mono rfl rfl (by decide) (by decide) v x hx,
        wFS_keep rfl v x hx⟩))

section Frames
variable {d : D}

theorem words_waitS (hs : d.c.site = .waitS) : WordsStep e L g R0 d := by
  words_frame (.waitS, [.shfl4, .waitS], [(1258, 3)], wKeep)

theorem words_shfl4 (hs : d.c.site = .shfl4) : WordsStep e L g R0 d := by
  words_frame (.shfl4, [.ldS], [(1262, 3)], wKeep)

theorem words_ldS (hs : d.c.site = .ldS) : WordsStep e L g R0 d := by
  words_frame (.ldS, [.waitLd], [(1266, 32)], wKeep)

theorem words_waitLd (hs : d.c.site = .waitLd) : WordsStep e L g R0 d := by
  words_frame (.waitLd, [.shfl5], [(1299, 539)], wKeep)

theorem words_shfl5 (hs : d.c.site = .shfl5) : WordsStep e L g R0 d := by
  words_frame (.shfl5, [.shfl6], [(1839, 395)], wKeep)

theorem words_shfl6 (hs : d.c.site = .shfl6) : WordsStep e L g R0 d := by
  words_frame (.shfl6, [.bar20, .waitO], [(2235, 4), (949, 50)], wKeep)

theorem words_waitO (hs : d.c.site = .waitO) : WordsStep e L g R0 d := by
  words_frame (.waitO, [.bar22, .waitO], [(2240, 1)], wKeep)

theorem words_bar22 (hs : d.c.site = .bar22) : WordsStep e L g R0 d := by
  words_frame (.bar22, [.shfl7], [], wKeep)

theorem words_shfl7 (hs : d.c.site = .shfl7) : WordsStep e L g R0 d := by
  words_frame (.shfl7, [.shfl8], [(2243, 1)], wKeep)

theorem words_shfl8 (hs : d.c.site = .shfl8) : WordsStep e L g R0 d := by
  words_frame (.shfl8, [.shfl9], [(2245, 1)], wKeep)

theorem words_shfl9 (hs : d.c.site = .shfl9) : WordsStep e L g R0 d := by
  words_frame (.shfl9, [.shfl10], [(2247, 1)], wKeep)

theorem words_shfl10 (hs : d.c.site = .shfl10) : WordsStep e L g R0 d := by
  words_frame (.shfl10, [.store10], [(2249, 1)], wKeep)

theorem words_store10 (hs : d.c.site = .store10) : WordsStep e L g R0 d := by
  words_frame (.store10, [.bar23], [], wKeep)

theorem words_bar23 (hs : d.c.site = .bar23) : WordsStep e L g R0 d := by
  words_frame (.bar23, [.ldL], [], wKeep)

theorem words_ldL (hs : d.c.site = .ldL) : WordsStep e L g R0 d := by
  words_frame (.ldL, [.shfl11], [], wKeep)

theorem words_shfl11 (hs : d.c.site = .shfl11) : WordsStep e L g R0 d := by
  words_frame (.shfl11, [.shfl12], [(2254, 1)], wKeep)

theorem words_shfl12 (hs : d.c.site = .shfl12) : WordsStep e L g R0 d := by
  words_frame (.shfl12, [.bar20, .ldO], [(2256, 4), (949, 50)], wKeep)

theorem words_ldO (hs : d.c.site = .ldO) : WordsStep e L g R0 d := by
  words_frame (.ldO, [.waitLdO], [], wKeep)

theorem words_waitLdO (hs : d.c.site = .waitLdO) : WordsStep e L g R0 d := by
  words_frame (.waitLdO, [.bar24], [(2262, 64)], wKeep)

theorem words_bar24 (hs : d.c.site = .bar24) : WordsStep e L g R0 d := by
  words_frame (.bar24, [.stO], [(2327, 2)], wKeep)

theorem words_stO (hs : d.c.site = .stO) : WordsStep e L g R0 d := by
  words_frame (.stO, [.waitStO], [(2328, 1)], wKeep)

theorem words_waitStO (hs : d.c.site = .waitStO) : WordsStep e L g R0 d := by
  words_frame (.waitStO, [.bar20], [(2330, 1), (949, 50)], wKeep)

theorem words_bar20 (hs : d.c.site = .bar20) : WordsStep e L g R0 d := by
  words_frame (.bar20, [.tmemSt], [(1000, 10)], wKeep)

theorem words_tmemSt (hs : d.c.site = .tmemSt) : WordsStep e L g R0 d := by
  words_frame (.tmemSt, [.tmemWait], [(1009, 1)], wKeep)

theorem words_tmemWait (hs : d.c.site = .tmemWait) : WordsStep e L g R0 d := by
  words_frame (.tmemWait, [.bar21], [(1011, 1)], wKeep)

end Frames

/-! ## The sites with no words after them -/

theorem words_setMaxReg {d : D} (hs : d.c.site = .setMaxReg) : WordsStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ _ hn _ _ p hp
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  simp [wF, wFS, wP, wN, wordF] at hp

theorem words_epilogue {d : D} (hs : d.c.site = .epilogue) : WordsStep e L g R0 d := by
  intro t ev u d' t' ins _ _ _ _ _ hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Proof.Softmax.Control.next, hs] at hnc

/-! ## The loads -/

/-- A continuing weak load: its event reads bytes, and the state after it is the load's. -/
theorem load_after {t u : TState} {pc : Nat} {a : MemAccess} {ev : Event}
    (h : Ref.Softmax.isLoad1 (.mem a) = true) (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) ev (some u)) :
    ∃ acc bs, ev = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t a.regs bs := by
  simp only [Ref.Softmax.isLoad1, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hr, hl⟩, hb⟩, hk⟩, hs⟩, -⟩ := h
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hl
  cases hbase : a.addr.base with
  | reg base w =>
    simp only [eventTmpl, memTmpl_direct_weakLoad hr hsp hbase hk hs, loadTmpl, hnc,
      Bool.false_eq_true, ↓reduceIte] at hf
    split at hf
    · exact absurd hf.2 (by simp)
    · obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
  | _ => simp [hbase] at hb

theorem ldAt_spec {pc r : Nat} (h : ldAt pc r = true) :
    ∃ a, (insAt pc).op = .mem a ∧ Ref.Softmax.isLoad1 (.mem a) = true ∧ a.nc = false ∧
      a.regs = [r] := by
  unfold ldAt at h
  revert h
  cases (insAt pc).op with
  | mem a =>
    intro h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
    exact ⟨a, rfl, h.1.1, h.1.2, h.2⟩
  | _ => intro h; cases h

/-- **A load of one word**: the state after it, or a fault. -/
theorem load_post {d : D} {t u : TState} {ev : Event} {ins : Instr} {r : Nat}
    (hat : (machine e L g R0).AtD d t)
    (hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true)
    (hld : ldAt (Ref.Softmax.Site.pc d.c.site) r = true)
    (hc : kernel.code[(machine e L g R0).pc d]? = some ins)
    (hf : Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u)) :
    ∃ acc bs, ev = ⟨Ref.Softmax.Site.pc d.c.site, .rd acc bs⟩ ∧
      ((∃ f, u.fault = some f) ∨ ∃ v, Lib.loadWord bs = v ∧
        u = { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] }) := by
  obtain ⟨a, hop, hl, hnc, hregs⟩ := ldAt_spec hld
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  change Fires (Ref.Softmax.Site.pc d.c.site)
    (eventTmpl Assumptions.all L g t (insAt (Ref.Softmax.Site.pc d.c.site)).op) ev (some u) at hf
  rw [hop] at hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_after hl hnc hf
  refine ⟨acc, bs, rfl, ?_⟩
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f => exact .inl ⟨f, by simp [afterLoad, hv]⟩
  | ok v =>
    refine .inr ⟨v, by simp [Lib.loadWord, hv, Except.toOption], ?_⟩
    exact afterLoad_ok hat.1.2.1 hat.1.2.2.1 hv

/-- A load's state after it holds the facts of `F`, given the word's and the others'. -/
private theorem load_frame {t u t' : TState} {r : Nat} {v : Value}
    {ivs : List (Nat × Nat)} {keep : List Nat} {F : List (Nat × Value)}
    (hu : u = { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] })
    (hc : Closed ivs keep = true) (h1 : okPc ivs (t.pc + 1) = true)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hF : ∀ p ∈ F, p.1 ∈ keep ∧ (p.1 = r ∧ p.2 = v ∨ p.1 ≠ r ∧ t.regs p.1 = some p.2)) :
    ∀ p ∈ F, t'.regs p.1 = some p.2 := by
  intro p hp
  obtain ⟨hk, hv⟩ := hF p hp
  subst hu
  rw [closed_run hc h1 rfl rfl hr p.1 hk]
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [setReg, h1, h2]
  · simp [setReg, Function.update_of_ne h1, h2]

/-- **A preload but the last** adds its word. -/
theorem words_pre {d : D} {j : Fin 64} (hs : d.c.site = .pre j) (hj : j.val < 63) :
    WordsStep e L g R0 d := by
  obtain ⟨hcode, hld, hcl, hok⟩ := pre_checks ⟨j.val, hj⟩
  have hpc : Ref.Softmax.Site.pc d.c.site = 680 + 2 * j.val := by rw [hs]; rfl
  intro t ev u d' t' ins hat hW _ hc hf hn hr hat'
  obtain ⟨acc, bs, rfl, hpost⟩ := load_post hat (hpc ▸ hcode) (hpc ▸ hld) hc hf
  rcases hpost with ⟨f, hfu⟩ | ⟨v, hv, hu⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hjj : j.val + 1 < 64 := by omega
  simp only [Proof.Softmax.Control.next, hs, hjj, ↓reduceDIte, Option.some.injEq] at hnc
  subst hnc
  have htpc : t.pc = 680 + 2 * j.val := by rw [hat.1.1, hpc]
  refine load_frame hu hcl (by rw [htpc]; exact hok) hr ?_
  intro p hp
  simp only [wF, wFS, record, hs, hv, loopB, reduceCtorEq, or_self, ↓reduceIte, wordF,
    List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  refine ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
  by_cases hij : i = j.val
  · subst hij
    exact .inl ⟨rfl, by simp⟩
  · refine .inr ⟨by simp only [preReg]; omega, ?_⟩
    rw [Function.update_of_ne hij]
    exact hW (preReg i, d.v.ld i) (by
      simp only [wF, hs, wFS, wordF, List.mem_map, List.mem_range]
      exact ⟨i, by omega, rfl⟩)

/-- **A load of the loop** adds its word. -/
theorem words_nxt {d : D} {j : Fin 64} (hs : d.c.site = .nxt j) : WordsStep e L g R0 d := by
  obtain ⟨hcode, hld, hcl, hok⟩ := nxt_checks j
  have hpc : Ref.Softmax.Site.pc d.c.site = 1124 + 2 * j.val := by rw [hs]; rfl
  intro t ev u d' t' ins hat hW _ hc hf hn hr hat'
  obtain ⟨acc, bs, rfl, hpost⟩ := load_post hat (hpc ▸ hcode) (hpc ▸ hld) hc hf
  rcases hpost with ⟨f, hfu⟩ | ⟨v, hv, hu⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have htpc : t.pc = 1124 + 2 * j.val := by rw [hat.1.1, hpc]
  have hw : wF ⟨c', record L d ⟨Ref.Softmax.Site.pc d.c.site, .rd acc bs⟩ c'.site⟩ =
      packF d.v.cur ++ wordF nxtReg (Function.update d.v.ld j.val v) (j.val + 1) := by
    by_cases h : j.val + 1 < 64
    · simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hnc
      subst hnc
      simp [wF, wFS, wP, wN, record, hs, hv]
    · have h63 : j.val + 1 = 64 := by omega
      simp only [Proof.Softmax.Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hnc
      subst hnc
      simp [wF, wFS, wP, wN, record, hs, hv, h63]
  refine load_frame hu hcl (by rw [htpc]; exact hok) hr ?_
  intro p hp
  rw [hw] at hp
  have hW' : ∀ p ∈ packF d.v.cur ++ wordF nxtReg d.v.ld j.val, t.regs p.1 = some p.2 :=
    fun p hp => hW p (by simpa [wF, hs, wFS, wP, wN] using hp)
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    have hm' := List.mem_range.mp hm
    refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩), .inr ⟨?_, ?_⟩⟩
    · simp only [nxtReg]; split_ifs <;> omega
    · exact hW' _ (List.mem_append_left _ hp)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩), ?_⟩
    by_cases hij : i = j.val
    · subst hij
      exact .inl ⟨rfl, by simp⟩
    · refine .inr ⟨fun h => hij ?_, ?_⟩
      · simp only [nxtReg] at h; split_ifs at h <;> omega
      · rw [Function.update_of_ne hij]
        exact hW' _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr
          (by omega), rfl⟩))

/-! ## The paths of the table -/

theorem wk_pack (k : WK) : ∀ m, m < 32 → 1916 + m ∈ wKeys k 1124 ∧ 1916 + m ∈ wKeys k 1257 := by
  cases k <;> decide +kernel

theorem wk_nxt (k : WK) : ∀ i, i < 64 → nxtReg i ∈ wKeys k 1257 := by
  cases k <;> decide +kernel

theorem wk_arr : ∀ i, i < 64 → nxtReg i ∈ wKeys .b 1013 := by decide +kernel

/-- The packs of the table's words hold at a loop's first sites. -/
theorem conv_packs5 {k : WK} {ws : Nat → Value} {t : TState} (hT : TabW k ws t)
    (hq : t.pc = 1124 ∨ t.pc = 1257) : ∀ p ∈ packF ws, t.regs p.1 = some p.2 := by
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  have hm32 := List.mem_range.mp hm
  have hk : 1916 + m ∈ wKeys k t.pc := by
    rcases hq with h | h <;> rw [h]
    exacts [(wk_pack k m hm32).1, (wk_pack k m hm32).2]
  have hpost : wPost t.pc = true := by rcases hq with h | h <;> rw [h] <;> decide
  have := hT _ hk
  simp only [wVal, hpost, ↓reduceIte] at this
  rwa [wV2_of ws (by omega), wV1_pack ws hm32] at this

/-- **The words at a loop site** after a path of the table. -/
theorem conv_loop5 {k : WK} {ws : Nat → Value} {t : TState} {z : Site} {v' : Vals}
    (hz : z = .nxt 0 ∨ z = .waitS ∨ z = .epilogue) (hc : v'.cur = ws)
    (hl : v'.ld = fun _ => dflt) (hT : TabW k ws t) (hpc : t.pc = Ref.Softmax.Site.pc z) :
    ∀ p ∈ wFS z v', t.regs p.1 = some p.2 := by
  rcases hz with rfl | rfl | rfl
  · have e : wFS (.nxt 0) v' = packF v'.cur ++ wordF nxtReg v'.ld 0 := rfl
    rw [e, hc]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact conv_packs5 hT (.inl hpc) p hp
    · simp [wordF] at hp
  · have e : wFS .waitS v' = packF v'.cur ++ wordF nxtReg v'.ld 64 := rfl
    rw [e, hc, hl]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact conv_packs5 hT (.inr hpc) p hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      have := hT _ (by rw [hpc]; exact wk_nxt k i hi')
      rw [hpc] at this
      simpa only [wVal, show wPost (Ref.Softmax.Site.pc .waitS) = true by decide, ↓reduceIte,
        wV2_nxt ws hi'] using this
  · intro p hp
    simp [wFS, wP, wN, wordF] at hp

/-- The loop sites of an entry. -/
theorem loopSite_mem5 (e : Entry) (tid i : Nat) :
    Proof.Softmax.Control.loopSite e tid i = .nxt 0 ∨
      Proof.Softmax.Control.loopSite e tid i = .waitS ∨
      Proof.Softmax.Control.loopSite e tid i = .epilogue := by
  unfold Proof.Softmax.Control.loopSite
  split_ifs <;> simp

/-- **The words' step of an event followed by a path of the table.** -/
theorem words_tab {d : D} {k : WK} {ws : Nat → Value} {ins : Instr}
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hfr : ∀ t, Plain t → CallbackFrame (EvPost t (writesOf ins.op))
      (eventTmpl Assumptions.all L g t ins.op))
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    (hok : okPc (wIvs k) (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hkw : (wKeys k (Ref.Softmax.Site.pc d.c.site + 1)).all
      (fun r => !(writesOf ins.op).contains r) = true)
    (hstart : ∀ t, (machine e L g R0).AtD d t → WordsAt d t.regs → t.regs 199 = some dflt →
      ∀ r ∈ wKeys k (Ref.Softmax.Site.pc d.c.site + 1),
        t.regs r = some (wVal ws (Ref.Softmax.Site.pc d.c.site + 1) r))
    (hconv : ∀ ev d' t', succ e L g d ev = some (some d') → TabW k ws t' →
      t'.pc = Ref.Softmax.Site.pc d'.c.site → WordsAt d' t'.regs) :
    WordsStep e L g R0 d := by
  intro t ev u d' t' ins' hat hW h199 hc' hf hn hr hat'
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  have hst := hstart t hat hW h199
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev : EvPost t (writesOf ins'.op) u := callbackFrame_fires (hfr t ⟨hs, ha, hft⟩) hf
  rcases hev with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  have hu : u.pc = Ref.Softmax.Site.pc d.c.site + 1 := by rw [hupc, hpc]
  have hT : TabW k ws u := by
    intro r hr
    rw [hu] at hr ⊢
    rw [hreg r (not_mem_of_all' hkw hr)]
    exact hst r hr
  have hT' := tab_run hws (by rw [hu]; exact hok) ⟨hus, hua, hfu⟩ hT hr
  exact hconv ev d' t' hn hT' ((machine e L g R0).atD_pc hat')

/-- **The words after the entry barrier**: the table of the path from pc 576. -/
theorem words_bar0 {d : D} (hs : d.c.site = .bar0) : WordsStep e L g R0 d := by
  have hp : Ref.Softmax.Site.pc d.c.site = 575 := by rw [hs]; rfl
  have hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true := by
    rw [hp]; decide +kernel
  have hev : evB (insAt (Ref.Softmax.Site.pc d.c.site)).op = true := by rw [hp]; decide +kernel
  refine words_tab (e := e) (L := L) (g := g) (R0 := R0) (d := d) (k := .a)
    (ws := fun _ => dflt) (Ref.Softmax.code_at hcode)
    (fun t hP => ev_of hev hP) (fun _ _ _ _ _ => rfl) (by rw [hp]; decide +kernel)
    (by rw [hp]; decide +kernel) ?_ ?_
  · intro t _ _ h199 r hr
    rw [hp] at hr ⊢
    have hk : wKeys .a 576 = [199] := by decide +kernel
    rw [hk] at hr
    obtain rfl := List.mem_singleton.mp hr
    simpa [wVal, wPost, wV1_199] using h199
  · intro ev d' t' hn hT hpc
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    change t'.pc = Ref.Softmax.Site.pc (if _ then _ else _) at hpc
    split at hpc
    · rename_i hpre
      intro p hp'
      simp [wF, wFS, hpre, wordF] at hp'
    · rename_i hpre
      have hm := loopSite_mem5 e (g % L.block) d.c.i
      have hb : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
        rcases hm with h | h | h <;> simp [h, loopB]
      intro p hp'
      change p ∈ wFS _ (record L d ev _) at hp'
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hp'
      exact conv_loop5 hm (by simp [record, hs, hb]) (by simp [record, hs, hb]) hT hpc p hp'

/-- The values of the round's words in the table from the round's barrier. -/
private theorem start_b {d : D} {t : TState} {pc : Nat}
    (hd : d.c.site = .bar21 ∨ d.c.site = .arrive)
    (hW : WordsAt d t.regs) (hk : wKeys .b pc = nwK) (hpost : wPost pc = false) :
    ∀ r ∈ wKeys .b pc, t.regs r = some (wVal d.v.ld pc r) := by
  intro r hr
  rw [hk] at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  simp only [wVal, hpost, Bool.false_eq_true, ↓reduceIte, wV1_nxt _ hi']
  exact hW (nxtReg i, d.v.ld i) (by
    rcases hd with h | h <;>
      simp only [wF, h, wFS, wP, wN, Bool.false_eq_true, ↓reduceIte, List.nil_append, wordF,
        List.mem_map, List.mem_range] <;> exact ⟨i, hi', rfl⟩)

/-- The words at the round's next loop site, from its barrier or arrival. -/
private theorem conv_b {d : D} {ev : Event} {t' : TState}
    (hd : d.c.site = .bar21 ∨ d.c.site = .arrive) (hT : TabW .b d.v.ld t')
    {z : Site} (hz : z = .nxt 0 ∨ z = .waitS ∨ z = .epilogue) (hz' : z ≠ .arrive)
    (hpc : t'.pc = Ref.Softmax.Site.pc z) {c' : Control.D} (hc : c'.site = z) :
    WordsAt ⟨c', record L d ev c'.site⟩ t'.regs := by
  intro p hp
  change p ∈ wFS c'.site _ at hp
  rw [hc] at hp
  refine conv_loop5 hz ?_ ?_ hT hpc p hp <;> rcases hd with h | h <;> simp [record, h, hz']

/-- **The words after the round's barrier** (pc 1012). -/
theorem words_bar21 {d : D} (hs : d.c.site = .bar21) : WordsStep e L g R0 d := by
  have hp : Ref.Softmax.Site.pc d.c.site = 1012 := by rw [hs]; rfl
  have hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true := by
    rw [hp]; decide +kernel
  have hev : evB (insAt (Ref.Softmax.Site.pc d.c.site)).op = true := by rw [hp]; decide +kernel
  refine words_tab (e := e) (L := L) (g := g) (R0 := R0) (d := d) (k := .b) (ws := d.v.ld)
    (Ref.Softmax.code_at hcode)
    (fun t hP => ev_of hev hP) (fun pc h1 h2 h3 => absurd h3 (by simp [inIvs, wIvs]; omega))
    (by rw [hp]; decide +kernel) (by rw [hp]; decide +kernel) ?_ ?_
  · intro t _ hW _
    rw [hp]
    exact start_b (.inl hs) hW (by decide +kernel) (by decide)
  · intro ev d' t' hn hT hpc
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    change t'.pc = Ref.Softmax.Site.pc c'.site at hpc
    simp only [Proof.Softmax.Control.next, hs] at hnc
    split at hnc
    · simp only [Option.some.injEq] at hnc
      subst hnc
      intro p hp'
      change p ∈ wFS .arrive (record L d ev .arrive) at hp'
      have hrec : record L d ev .arrive = d.v := by simp [record, hs]
      rw [hrec] at hp'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
      have hi' := List.mem_range.mp hi
      have := hT _ (by rw [hpc]; exact wk_arr i hi')
      rw [hpc] at this
      simpa only [wVal, show wPost (Ref.Softmax.Site.pc .arrive) = false by decide,
        Bool.false_eq_true, ↓reduceIte, wV1_nxt _ hi'] using this
    · simp only [Option.some.injEq] at hnc
      subst hnc
      have hm := loopSite_mem5 e (g % L.block) (d.c.i + 1)
      refine conv_b (.inl hs) hT hm ?_ hpc rfl
      rcases hm with h | h | h <;> rw [h] <;> decide

/-- **The words after the round's arrival** (pc 1013). -/
theorem words_arrive {d : D} (hs : d.c.site = .arrive) : WordsStep e L g R0 d := by
  have hp : Ref.Softmax.Site.pc d.c.site = 1013 := by rw [hs]; rfl
  have hcode : (Ref.Softmax.slook (Ref.Softmax.Site.pc d.c.site)).isSome = true := by
    rw [hp]; decide +kernel
  have hev : evB (insAt (Ref.Softmax.Site.pc d.c.site)).op = true := by rw [hp]; decide +kernel
  refine words_tab (e := e) (L := L) (g := g) (R0 := R0) (d := d) (k := .b) (ws := d.v.ld)
    (Ref.Softmax.code_at hcode)
    (fun t hP => ev_of hev hP) (fun pc h1 h2 h3 => absurd h3 (by simp [inIvs, wIvs]; omega))
    (by rw [hp]; decide +kernel) (by rw [hp]; decide +kernel) ?_ ?_
  · intro t _ hW _
    rw [hp]
    exact start_b (.inr hs) hW (by decide +kernel) (by decide)
  · intro ev d' t' hn hT hpc
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    change t'.pc = Ref.Softmax.Site.pc c'.site at hpc
    simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
    subst hnc
    have hm := loopSite_mem5 e (g % L.block) (d.c.i + 1)
    refine conv_b (.inr hs) hT hm ?_ hpc rfl
    rcases hm with h | h | h <;> rw [h] <;> decide

private theorem pre63_checks : (Ref.Softmax.slook 806).isSome = true ∧ ldAt 806 326 = true ∧
    okPc (wIvs .p) 807 = true ∧ wKeys .p 807 = 199 :: (List.range 64).map preReg := by
  decide +kernel

/-- **The words after the last preload**: the table of the path from pc 807. -/
theorem words_pre63 {d : D} (hs : d.c.site = .pre 63) : WordsStep e L g R0 d := by
  obtain ⟨hcode, hld, hok, hk⟩ := pre63_checks
  have hpc : Ref.Softmax.Site.pc d.c.site = 806 := by rw [hs]; rfl
  intro t ev u d' t' ins hat hW h199 hc hf hn hr hat'
  obtain ⟨acc, bs, rfl, hpost⟩ := load_post hat (hpc ▸ hcode) (hpc ▸ hld) hc hf
  rcases hpost with ⟨f, hfu⟩ | ⟨v, hv, hu⟩
  · obtain rfl := rtg_fault hfu hr
    have := (machine e L g R0).atD_fault hat'
    rw [hfu] at this
    cases this
  have htpc : t.pc = 806 := by rw [hat.1.1, hpc]
  have hT : TabW .p (Function.update d.v.ld 63 v) u := by
    intro r hr
    have hupc : u.pc = 807 := by rw [hu, htpc]
    rw [hupc, hk] at hr
    rw [hupc]
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hu]
      simpa [setReg, wVal, wPost, wV1_199] using h199
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi' := List.mem_range.mp hi
      simp only [wVal, show wPost 807 = false by decide, Bool.false_eq_true, ↓reduceIte,
        preReg, wV1_pre _ hi']
      rw [hu]
      by_cases h63 : i = 63
      · subst h63
        simp [setReg]
      · simp only [setReg, Function.update_of_ne h63]
        rw [Function.update_of_ne (show 263 + i ≠ 326 by omega)]
        exact hW (preReg i, d.v.ld i) (by
          simp only [wF, hs, wFS, wordF, List.mem_map, List.mem_range]
          exact ⟨i, by omega, rfl⟩)
  have hT' := tab_run (fun pc h1 h2 h3 => absurd h3 (by simp [inIvs, wIvs]; omega))
    (by rw [hu, htpc]; exact hok) (by rw [hu]; exact ⟨rfl, rfl,
      by simpa [setReg] using hat.1.2.2.2.1⟩)
    hT hr
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hpcT := (machine e L g R0).atD_pc hat'
  change t'.pc = Ref.Softmax.Site.pc c'.site at hpcT
  simp only [Proof.Softmax.Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  have hm := loopSite_mem5 e (g % L.block) d.c.i
  have hb : loopB (Proof.Softmax.Control.loopSite e (g % L.block) d.c.i) := by
    rcases hm with h | h | h <;> simp [h, loopB]
  intro p hp'
  change p ∈ wFS _ (record L d _ _) at hp'
  exact conv_loop5 hm (by simp [record, hs, hb, hv]) (by simp [record, hs, hb]) hT' hpcT p hp'

/-! ## Steps -/

/-- **The bias words' step of every state.** -/
theorem wordsStep (d : D) : WordsStep e L g R0 d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @words_setMaxReg e L g R0 _ rfl
  | bar0 => exact @words_bar0 e L g R0 _ rfl
  | pre j =>
    rcases Nat.lt_or_ge j.val 63 with hj | hj
    · exact @words_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @words_pre63 e L g R0 _ rfl
  | nxt j => exact @words_nxt e L g R0 _ _ rfl
  | waitS => exact @words_waitS e L g R0 _ rfl
  | shfl4 => exact @words_shfl4 e L g R0 _ rfl
  | ldS => exact @words_ldS e L g R0 _ rfl
  | waitLd => exact @words_waitLd e L g R0 _ rfl
  | shfl5 => exact @words_shfl5 e L g R0 _ rfl
  | shfl6 => exact @words_shfl6 e L g R0 _ rfl
  | waitO => exact @words_waitO e L g R0 _ rfl
  | bar22 => exact @words_bar22 e L g R0 _ rfl
  | shfl7 => exact @words_shfl7 e L g R0 _ rfl
  | shfl8 => exact @words_shfl8 e L g R0 _ rfl
  | shfl9 => exact @words_shfl9 e L g R0 _ rfl
  | shfl10 => exact @words_shfl10 e L g R0 _ rfl
  | store10 => exact @words_store10 e L g R0 _ rfl
  | bar23 => exact @words_bar23 e L g R0 _ rfl
  | ldL => exact @words_ldL e L g R0 _ rfl
  | shfl11 => exact @words_shfl11 e L g R0 _ rfl
  | shfl12 => exact @words_shfl12 e L g R0 _ rfl
  | ldO => exact @words_ldO e L g R0 _ rfl
  | waitLdO => exact @words_waitLdO e L g R0 _ rfl
  | bar24 => exact @words_bar24 e L g R0 _ rfl
  | stO => exact @words_stO e L g R0 _ rfl
  | waitStO => exact @words_waitStO e L g R0 _ rfl
  | bar20 => exact @words_bar20 e L g R0 _ rfl
  | tmemSt => exact @words_tmemSt e L g R0 _ rfl
  | tmemWait => exact @words_tmemWait e L g R0 _ rfl
  | bar21 => exact @words_bar21 e L g R0 _ rfl
  | arrive => exact @words_arrive e L g R0 _ rfl
  | epilogue => exact @words_epilogue e L g R0 _ rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

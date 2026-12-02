-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Even
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5ShFacts
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Shape
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg

/-! ## Ref.SoftmaxStrictV5Typed -/

section

public section

/-! # The typed invariant of the softmax's concrete states (pure V5)

`Inv L t`: the thread is at a position of the softmax (`inDom`) at no sub-step, with no pending
access and no fault, its registers have the tags (`TabOk`), even words (`EvOk`) and shapes
(`ShOk`) of the table at that position, and the scale (and at pc 600 the dividend) of `Val`.

`tau_inv`: a local step from a state of the invariant whose lane facts hold (`LaneR`) keeps the
invariant, given the soundness of the table's transfers (`RulesOk`). `tau_ok`: such a state at a
local instruction takes a local step (so a local step is never undefined behaviour there). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame

noncomputable section

variable {L : Launch} {g : Nat}

/-- The even words of position `pc`. -/
@[expose] def EvOk (pc : Nat) (t : TState) : Prop := ∀ r, evenAt r pc = true → EvenReg t r

/-- **The typed invariant** of the softmax's concrete states. -/
@[expose] def Inv (L : Launch) (t : TState) : Prop :=
  inDom t.pc = true ∧ t.fault = none ∧ t.sub = 0 ∧ t.acc = [] ∧ TabOk t.pc t ∧ EvOk t.pc t ∧
    Val L t ∧ ShOk t.pc t

/-! ## Code facts -/

/-- The facts of one instruction the invariant's steps read: no branch to pc 600, a branch's
guard is a predicate, a span of one but at a software `exp2` block, no write of the scale
register 525, and the only instruction before pc 600 is the local move of pc 599. -/
@[expose] def factIns (pc : Nat) (ins : Instr) : Bool :=
  if ins.op.isLocal then
    match ins.op with
    | .bra tgt _ => tgt != 600 && !Assumptions.emuSites.contains pc &&
        checkGuard (envAt pc (ins.guard.map Prod.fst).toList) ins.guard
    | op => !(wsAt pc (envAt pc (srcRegs op)) op).contains 525 &&
        (spanAt pc op == 1 || (Assumptions.emuSites.contains pc && spanAt pc op == 11))
  else !(eventWrites ins.op).contains 525 && pc != 599 && (pc != 2565 || ins.guard.isNone)

/-- The facts of the code from position `pc` on. -/
@[expose] def factFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!inDom pc || factIns pc ins) && (Nat.blt 2565 pc || factFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem fact_from : factFrom 574 (kernel.code.drop 574) = true := by decide +kernel

private theorem factFrom_at : ∀ {pc : Nat} {l : List Instr}, factFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      factIns (pc + k) ins = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [factFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [Nat.add_zero] at hd ⊢
      rcases h1 with h1 | h1
      · rw [h1] at hd; cases hd
      · exact h1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      rcases h2 with h2 | h2
      · omega
      · have := factFrom_at h2 k ins hk (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd)
          (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

theorem factIns_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : factIns pc ins = true := by
  obtain ⟨h1, h2⟩ := dom_range hd
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := factFrom_at fact_from (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rwa [he] at this

theorem emu_inside {pc : Nat} (h : Assumptions.emuSites.contains pc = true) :
    ∀ q, pc < q → q < pc + 11 → emuIn q = true := by
  intro q h1 h2
  have : ∃ i < 16, pc = 1913 + 11 * i := by
    simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, hi, rfl⟩
  obtain ⟨i, hi, rfl⟩ := this
  simp only [emuIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  omega

theorem code_599 : kernel.code[599]? =
    some ⟨none, .move ⟨.scalar, .int .b 32, [some 804], [.f32imm 1065353216]⟩⟩ := by
  kernel_rfl

/-! ## Local steps -/

theorem subAcc {t u : TState} {op : Op} (hs : t.sub = 0) (ha : t.acc = [])
    (h : execLocalA Assumptions.all L g t op = .ok u) : u.sub = 0 ∧ u.acc = [] := by
  unfold execLocalA at h
  split at h
  · rename_i v hv
    obtain ⟨a, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
    obtain ⟨_, -, -, hsub, hacc, -⟩ := Ref.Softmax.hooks_ok t a u hs ha ham (h ▸ hr)
    exact ⟨hsub, hacc⟩
  · have fr := Ref.Softmax.localFrameOfRule h
    exact ⟨fr.sub.trans hs, fr.acc.trans ha⟩

private theorem out_tau {t u : TState} {ins : Instr} (hf : t.fault = none)
    (hc : kernel.code[t.pc]? = some ins) (hg : ins.guard = none) (hl : ins.op.isLocal = true)
    (he : execLocalA Assumptions.all L g t ins.op = .ok u) :
    out kernel Assumptions.all L g t = .tau u := by
  simp [out, hf, hc, hg, guardHolds, pure, Except.pure, hl, he]

private theorem run_one {t u : TState}
    (h : PTX.V5.Core.run kernel Assumptions.all L g 1 t = some u) :
    out kernel Assumptions.all L g t = .tau u := by
  simp only [PTX.V5.Core.run, Option.bind] at h
  cases ht : tauStep kernel Assumptions.all L g t with
  | none => rw [ht] at h; cases h
  | some v =>
    rw [ht] at h
    cases h
    unfold tauStep at ht
    split at ht
    · rename_i w hw; cases ht; exact hw
    · cases ht

/-- The registers of a state reached from a typed one keep their tags. -/
theorem tab_next {pc pc' : Nat} {t u : TState} {ws : List Nat}
    (hlt : pc < pc') (hin : ∀ q, pc < q → q < pc' → emuIn q = true) (ht : TabOk pc t)
    (hev : EvOk pc t)
    (hw : EnvTyped (envAt pc' ws) u) (hfr : ∀ r, r ∉ ws → u.regs r = t.regs r)
    (hst : (startsAt pc').all (fun r => ws.contains r || keep r pc pc') = true)
    (hwe : ∀ w ∈ ws, evenAt w pc' = true → EvenReg u w) :
    TabOk pc' u ∧ EvOk pc' u := by
  have hst' : ∀ r, r ∉ ws → (startsAt pc').contains r = true → keep r pc pc' = true := by
    intro r hr hs
    have := List.all_eq_true.mp hst r (List.contains_iff_mem.mp hs)
    simpa [hr] using this
  refine ⟨fun r tg h => ?_, fun r h => ?_⟩
  · by_cases hr : r ∈ ws
    · exact hw r tg (lookup_envAt hr h)
    · rw [hfr r hr]
      cases hs : (startsAt pc').contains r with
      | true =>
        have hk := hst' r hr hs
        simp only [keep, h, Bool.and_eq_true] at hk
        have hk1 := hk.1
        cases h0 : tagAt r pc with
        | none => rw [h0] at hk1; cases hk1
        | some tg0 =>
        rw [h0] at hk1
        have hsub : tg0.sub tg = true := hk1
        obtain ⟨v, hv, hsat⟩ := ht r tg0 h0
        exact ⟨v, hv, VTag.sub_sound hsub hsat⟩
      | false => exact ht r tg (tag_back h hs hlt hin)
  · by_cases hr : r ∈ ws
    · exact hwe r hr h
    · obtain ⟨x, hx, he⟩ := (show EvenReg t r from by
        cases hs : (startsAt pc').contains r with
        | true =>
          have hk := hst' r hr hs
          simp only [keep, h, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hk
          exact hev r hk.2
        | false => exact hev r (even_back h hs hlt hin))
      exact ⟨x, (hfr r hr).trans hx, he⟩

/-- The registers at a branch target keep their tags and even words. -/
private theorem tab_keep {pc pc' : Nat} {t u : TState} (ht : TabOk pc t) (hev : EvOk pc t)
    (hr : u.regs = t.regs) (hk : regList.all (fun r => keep r pc pc') = true) :
    TabOk pc' u ∧ EvOk pc' u := by
  have hk' : ∀ r, (tagAt r pc' ≠ none ∨ evenAt r pc' = true) → keep r pc pc' = true :=
    fun r h => List.all_eq_true.mp hk r (mem_regList h)
  refine ⟨fun r tg h => ?_, fun r h => ?_⟩
  · have hkr := hk' r (.inl (by rw [h]; simp))
    simp only [keep, h, Bool.and_eq_true] at hkr
    have hk1 := hkr.1
    cases h0 : tagAt r pc with
    | none => rw [h0] at hk1; cases hk1
    | some tg0 =>
      rw [h0] at hk1
      obtain ⟨v, hv, hsat⟩ := ht r tg0 h0
      exact ⟨v, by rw [hr]; exact hv, VTag.sub_sound hk1 hsat⟩
  · have hkr := hk' r (.inr h)
    simp only [keep, h, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hkr
    obtain ⟨x, hx, he⟩ := hev r hkr.2
    exact ⟨x, by rw [hr]; exact hx, he⟩

private theorem exec_599 {t : TState} (hpc : t.pc = 599) :
    execLocalA Assumptions.all L g t
      (.move ⟨.scalar, .int .b 32, [some 804], [.f32imm 1065353216]⟩) =
      .ok (PTX.next (setReg t 804 (.bits 32 (BitVec.ofNat 64 1065353216)))) := by
  rw [Ref.Prologue.execLocalA_plain (by rw [hpc]; decide) rfl]
  rfl

private theorem span_of {pc : Nat} {op : Op} {ins : Instr} :
    typedPathSpan (rulesAt pc op) [(pc, ins)] = spanAt pc op := by
  unfold typedPathSpan rulesAt spanAt
  split <;> simp [typedPathSpan, List.lookup]

/-- **A local step keeps the typed invariant.** -/
theorem tau_inv (hR : RulesOk L g) {t t' : TState} (hi : Inv L t) (hl : LaneR L g t)
    (ht : Tau kernel Assumptions.all L g t t') : Inv L t' := by
  obtain ⟨hd, hf, hs, ha, htab, hev, hval, hsh⟩ := hi
  unfold Tau out at ht
  rw [hf] at ht
  cases hc : kernel.code[t.pc]? with
  | none => rw [hc] at ht; cases ht
  | some ins =>
  rw [hc] at ht
  simp only at ht
  have hok := okIns_of hc hd
  have hshi := shIns_of hc hd
  have hfa := factIns_of hc hd
  cases hg : guardHolds t ins.guard with
  | error f => rw [hg] at ht; cases ht
  | ok b =>
  rw [hg] at ht
  have hgs : b = false → ins.guard.isNone = false := by
    intro hb; subst hb
    cases hgi : ins.guard with
    | none => rw [hgi] at hg; simp [guardHolds, pure, Except.pure] at hg
    | some _ => rfl
  -- a skipped guard
  have skip_case : b = false → (inDom (t.pc + 1) = true ∧
      (startsAt (t.pc + 1)).all (keep · t.pc (t.pc + 1)) = true) →
      (startsAt (t.pc + 1)).all (shKeep · t.pc (t.pc + 1)) = true → Inv L (skip t) := by
    intro hb ⟨hd1, hk1⟩ hs1
    obtain ⟨h1, h2⟩ := tab_next (pc := t.pc) (pc' := t.pc + 1) (t := t) (u := skip t) (ws := [])
      (by omega) (fun q h1 h2 => by omega) htab hev (fun _ _ h => by simp [envAt] at h)
      (fun _ _ => rfl) (by simpa using hk1) (fun _ h => by cases h)
    have h3 := sh_next (pc := t.pc) (pc' := t.pc + 1) (t := t) (u := skip t) (ws := [])
      (by omega) (fun q h1 h2 => by omega) hsh (fun _ h => by cases h) (fun _ _ => rfl)
      (by simpa using hs1)
    refine ⟨hd1, by simpa [skip] using hf, rfl, rfl, h1, h2, ⟨hval.1, fun h600 => ?_⟩, h3⟩
    have h599 : t.pc = 599 := by simp [skip] at h600; omega
    rw [h599, code_599] at hc
    cases hc
    exact absurd (hgs hb) (by simp)
  by_cases hloc : ins.op.isLocal = true
  · by_cases hb : ∃ tgt uni, ins.op = .bra tgt uni
    · -- a branch
      obtain ⟨tgt, uni, hbra⟩ := hb
      unfold okIns at hok
      simp only [hloc, ↓reduceIte] at hok
      simp only [hbra, Bool.and_eq_true, Bool.or_eq_true] at hok
      unfold shIns at hshi
      simp only [hloc, ↓reduceIte] at hshi
      simp only [hbra, Bool.and_eq_true, Bool.or_eq_true] at hshi
      unfold factIns at hfa
      simp only [hloc, ↓reduceIte] at hfa
      simp only [hbra, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hfa
      cases b with
      | false =>
        cases ht
        rcases hok.2 with h | h
        · exact absurd h (by rw [hgs rfl]; decide)
        · refine skip_case rfl h ?_
          rcases hshi.2 with h' | h'
          · exact absurd h' (by rw [hgs rfl]; decide)
          · exact h'
      | true =>
        simp only [hloc, ↓reduceIte] at ht
        rw [hbra, Ref.Prologue.execLocalA_plain (by simpa using hfa.1.2) rfl] at ht
        have he : execLocal L g t (.bra tgt uni) = .ok { t with pc := tgt } := rfl
        rw [he] at ht
        cases ht
        obtain ⟨h1, h2⟩ := tab_keep (pc' := tgt) (u := { t with pc := tgt }) htab hev rfl
          hok.1.2
        exact ⟨hok.1.1, hf, hs, ha, h1, h2, ⟨hval.1, fun h => absurd h hfa.1.1⟩,
          sh_keep hsh rfl hshi.1⟩
    by_cases hx : ∃ i ts uni, ins.op = .brx i ts uni
    · obtain ⟨i, ts, uni, hbx⟩ := hx
      unfold okIns at hok
      simp only [hloc, ↓reduceIte] at hok
      simp [hbx] at hok
    have hnb : ∀ tgt uni, ins.op ≠ .bra tgt uni := fun tgt uni h => hb ⟨tgt, uni, h⟩
    have hok' : okPlain t.pc ins = true := by
      have : okIns t.pc ins = okPlain t.pc ins := by
        unfold okIns; simp only [hloc, ↓reduceIte]; split
        · exact absurd ‹ins.op = Op.bra _ _› (hnb _ _)
        · exact (hx ⟨_, _, _, ‹ins.op = Op.brx _ _ _›⟩).elim
        · rfl
      rw [← this]; exact hok
    have hshp := shPlain_of hc hd hloc hnb fun i ts uni h => hx ⟨i, ts, uni, h⟩
    have hfa' : (!(wsAt t.pc (envAt t.pc (srcRegs ins.op)) ins.op).contains 525 &&
        (spanAt t.pc ins.op == 1 || (Assumptions.emuSites.contains t.pc &&
          spanAt t.pc ins.op == 11))) = true := by
      unfold factIns at hfa; simp only [hloc, ↓reduceIte] at hfa
      exact hfa
    clear hok hfa hshi
    obtain ⟨gd, op⟩ := ins
    simp only at hnb hloc hfa' hok' hshp hc ht hg hgs skip_case ⊢
    simp only [okPlain, Bool.and_eq_true] at hok'
    obtain ⟨⟨⟨⟨hgn, hdn⟩, hchk⟩, hst⟩, hwe⟩ := hok'
    have hgn' : gd = none := Option.isNone_iff_eq_none.mp hgn
    subst hgn'
    simp only [guardHolds, pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    simp only [hloc, ↓reduceIte] at ht
    cases hex : execLocalA Assumptions.all L g t op with
    | error f => rw [hex] at ht; cases ht
    | ok u =>
    rw [hex] at ht
    simp only [Out.tau.injEq] at ht
    subst ht
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true,
      beq_iff_eq] at hfa'
    have hsite : SiteS L g t := ⟨⟨hl, hval, hs, ha⟩, hsh⟩
    obtain ⟨u', hrun, hpc', hfu', hty', hfr'⟩ :=
      runPath_typedIdealGo_rules_sound (K := kernel) (A := Assumptions.all) (L := L) (g := g)
        (siteInv := SiteS L g) (path := [(t.pc, ⟨none, op⟩)]) (t := t)
        (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) hchk
        (fun p ins' rule hm hlk => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          unfold rulesAt at hlk
          split at hlk
          · rename_i r hr
            simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hlk
            subst hlk
            exact hR.1 hc hd hr
          · simp at hlk)
        (fun p ins' hm hlk s hsp => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hnr : ruleAt t.pc op = none := by
            unfold rulesAt at hlk
            cases hr : ruleAt t.pc op with
            | none => rfl
            | some r => rw [hr] at hlk; simp at hlk
          exact hR.2 hc hd hloc hnr hnb s hsp)
        (fun n v hn hv => by
          obtain rfl : n = 0 := by simpa using hn
          simp only [PTX.V5.Core.run, Option.some.injEq] at hv
          subst hv; exact hsite)
        rfl hf (envTyped_envAt htab)
    have hu : u' = u := by
      have h1 := run_one hrun
      have h2 := out_tau (L := L) (g := g) hf hc rfl hloc hex
      rw [h1] at h2; cases h2; rfl
    subst hu
    rw [span_of] at hpc'
    obtain ⟨hsu, hau⟩ := subAcc hs ha hex
    have hlt : t.pc < t.pc + spanAt t.pc op := by
      rcases hfa'.2 with h | ⟨-, h⟩ <;> omega
    have hin : ∀ q, t.pc < q → q < t.pc + spanAt t.pc op → emuIn q = true := by
      rcases hfa'.2 with h | ⟨he, h⟩
      · intro q h1 h2; omega
      · rw [h]; exact emu_inside he
    obtain ⟨h1, h2⟩ := tab_next hlt hin htab hev hty' hfr' hst (fun w hw he => by
      have := List.all_eq_true.mp hwe w hw
      simp only [he, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      exact evenOut_sound hc rfl hd
        (fun r hr => hev r (by simpa using (List.mem_filter.mp hr).2)) hex this)
    simp only [shPlain, Bool.and_eq_true] at hshp
    have h3 := sh_next hlt hin hsh (fun w hw k hk => by
      have := List.all_eq_true.mp hshp.2 w hw
      simp only [hk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.contains_iff_mem] at this
      rcases this with hm | ⟨rfl, ht⟩
      · exact shOut_sound hsh hex w k hm
      · cases htg : tagAt w (t.pc + spanAt t.pc op) with
        | none => rw [htg] at ht; cases ht
        | some tg =>
          obtain ⟨v, hv, hsat⟩ := h1 w tg htg
          exact ⟨v, hv, tagD32_sat (htg ▸ ht) hsat⟩) hfr' hshp.1
    refine ⟨hpc' ▸ hdn, hfu', hsu, hau, hpc' ▸ h1, hpc' ▸ h2, ⟨?_, fun h600 => ?_⟩, hpc' ▸ h3⟩
    · rw [hfr' 525 (by simpa using hfa'.1)]; exact hval.1
    · have h599 : t.pc = 599 := by
        rcases hfa'.2 with h | ⟨he, h⟩
        · omega
        · rw [h] at hpc'
          have : ∃ i < 16, t.pc = 1913 + 11 * i := by
            simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map,
              List.mem_range] at he
            obtain ⟨i, hi, h⟩ := he
            exact ⟨i, hi, h.symm⟩
          omega
      rw [h599, code_599] at hc
      cases hc
      rw [exec_599 h599] at hex
      cases hex
      simp [PTX.next, setReg]
  · -- an event
    cases b with
    | true => simp only [hloc, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
    | false =>
      cases ht
      simp only [okIns, hloc, Bool.false_eq_true, ↓reduceIte, okEvent, Bool.or_eq_true,
        beq_iff_eq, Bool.and_eq_true] at hok
      unfold shIns at hshi
      simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true] at hshi
      rcases hok with h2565 | ⟨⟨⟨⟨⟨hd1, -⟩, hk⟩, -⟩, -⟩, -⟩
      · unfold factIns at hfa
        simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hfa
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at hfa
        rcases hfa.2 with h | h
        · exact absurd h2565 (by simpa using h)
        · rw [hgs rfl] at h; cases h
      · rcases hk with hk | hk
        · exact absurd hk (by rw [hgs rfl]; decide)
        · refine skip_case rfl ⟨hd1, hk⟩ ?_
          rcases hshi with h' | ⟨⟨h' | h', -⟩, -⟩
          · unfold factIns at hfa
            simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hfa
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at hfa
            rcases hfa.2 with h | h
            · exact absurd h' (by simpa using h)
            · rw [hgs rfl] at h; cases h
          · exact absurd h' (by rw [hgs rfl]; decide)
          · exact h'

/-- A guard whose register has the predicate tag evaluates. -/
theorem guard_ok {t : TState} {pc : Nat} {gd : Option (Nat × Bool)} (ht : TabOk pc t)
    (h : checkGuard (envAt pc (gd.map Prod.fst).toList) gd = true) :
    ∃ b, guardHolds t gd = .ok b := by
  cases gd with
  | none => exact ⟨true, rfl⟩
  | some pn =>
    obtain ⟨p, neg⟩ := pn
    simp only [checkGuard, beq_iff_eq] at h
    obtain ⟨v, hv, b, rfl⟩ := envTyped_envAt ht p .pred h
    exact ⟨b != neg, by simp [guardHolds, readReg, hv, bind, Except.bind, pure, Except.pure]⟩

/-- **A state of the invariant at a local instruction takes a local step**: its next outcome is
no undefined behaviour. -/
theorem tau_ok (hR : RulesOk L g) {t : TState} (hi : Inv L t) (hl : LaneR L g t) {ins : Instr}
    (hc : kernel.code[t.pc]? = some ins) (hloc : ins.op.isLocal = true) :
    ∃ u, out kernel Assumptions.all L g t = .tau u := by
  obtain ⟨hd, hf, hs, ha, htab, hev, hval, hsh⟩ := hi
  have hok := okIns_of hc hd
  have hfa := factIns_of hc hd
  by_cases hb : ∃ tgt uni, ins.op = .bra tgt uni
  · obtain ⟨tgt, uni, hbra⟩ := hb
    unfold factIns at hfa
    simp only [hloc, ↓reduceIte] at hfa
    simp only [hbra, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hfa
    obtain ⟨b, hg⟩ := guard_ok htab hfa.2
    cases b with
    | false => exact ⟨skip t, by simp [out, hf, hc, hg]⟩
    | true =>
      refine ⟨{ t with pc := tgt }, ?_⟩
      have he : execLocalA Assumptions.all L g t ins.op = .ok { t with pc := tgt } := by
        rw [hbra, Ref.Prologue.execLocalA_plain (by simpa using hfa.1.2) rfl]
        rfl
      simp [out, hf, hc, hg, hloc, he]
  by_cases hx : ∃ i ts uni, ins.op = .brx i ts uni
  · obtain ⟨i, ts, uni, hbx⟩ := hx
    unfold okIns at hok
    simp only [hloc, ↓reduceIte] at hok
    simp [hbx] at hok
  have hnb : ∀ tgt uni, ins.op ≠ .bra tgt uni := fun tgt uni h => hb ⟨tgt, uni, h⟩
  have hok' : okPlain t.pc ins = true := by
    have : okIns t.pc ins = okPlain t.pc ins := by
      unfold okIns; simp only [hloc, ↓reduceIte]; split
      · exact absurd ‹ins.op = Op.bra _ _› (hnb _ _)
      · exact (hx ⟨_, _, _, ‹ins.op = Op.brx _ _ _›⟩).elim
      · rfl
    rw [← this]; exact hok
  obtain ⟨gd, op⟩ := ins
  simp only at hnb hloc hok' hc ⊢
  simp only [okPlain, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨hgn, -⟩, hchk⟩, -⟩, -⟩ := hok'
  have hgn' : gd = none := Option.isNone_iff_eq_none.mp hgn
  subst hgn'
  have hsite : SiteS L g t := ⟨⟨hl, hval, hs, ha⟩, hsh⟩
  obtain ⟨u', hrun, -⟩ :=
    runPath_typedIdealGo_rules_sound (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (siteInv := SiteS L g) (path := [(t.pc, ⟨none, op⟩)]) (t := t)
      (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) hchk
      (fun p ins' rule hm hlk => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        unfold rulesAt at hlk
        split at hlk
        · rename_i r hr
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hlk
          subst hlk
          exact hR.1 hc hd hr
        · simp at hlk)
      (fun p ins' hm hlk s hsp => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hnr : ruleAt t.pc op = none := by
          unfold rulesAt at hlk
          cases hr : ruleAt t.pc op with
          | none => rfl
          | some r => rw [hr] at hlk; simp at hlk
        exact hR.2 hc hd hloc hnr hnb s hsp)
      (fun n v hn hv => by
        obtain rfl : n = 0 := by simpa using hn
        simp only [PTX.V5.Core.run, Option.some.injEq] at hv
        subst hv; exact hsite)
      rfl hf (envTyped_envAt htab)
  exact ⟨u', run_one hrun⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

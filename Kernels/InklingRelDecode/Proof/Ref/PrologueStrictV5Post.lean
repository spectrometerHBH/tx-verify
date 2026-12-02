-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Cert.Shard0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueStrictV5Typed

/-! ## Ref.PrologueStrictV5Post -/

section

public section

/-! # The strict post of a prologue site (pure V5)

A site's post-event obligation (`Ref.Prologue.Post`) reaches the successor's concrete states or
the undefined behaviour of a local step. From a post-event state of the typed invariant (`Inv`)
the latter is only a failing signed division (`localUb_div`). The local steps move forward
(`tau_lt`), one position at a time before the first branch (`tau_succ`), and stop at the
unguarded events of pcs 41 and 180 (`stay41`, `stay180`); so a post-event state outside the walks
from 41 to 59 and from 180 to 182 never reaches a division (`noDiv`). `post_strict`: a site's step
then reaches the successor's concrete state, which satisfies the invariant. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Ref.Prologue (LocalUb Reach)
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-- A local step: a skipped guard, or a local instruction that runs. -/
theorem tau_cases {t t' : TState} (ht : Tau kernel Assumptions.all L g t t') :
    ∃ ins, kernel.code[t.pc]? = some ins ∧ t.fault = none ∧
      ((guardHolds t ins.guard = .ok false ∧ t' = skip t) ∨
        (ins.op.isLocal = true ∧ execLocalA Assumptions.all L g t ins.op = .ok t')) := by
  unfold Tau out at ht
  cases hf : t.fault with
  | some f => rw [hf] at ht; cases ht
  | none =>
    rw [hf] at ht
    cases hc : kernel.code[t.pc]? with
    | none => rw [hc] at ht; cases ht
    | some ins =>
      rw [hc] at ht
      simp only at ht
      refine ⟨ins, rfl, rfl, ?_⟩
      cases hg : guardHolds t ins.guard with
      | error f => rw [hg] at ht; cases ht
      | ok b =>
        rw [hg] at ht
        cases b with
        | false => injection ht with ht; exact .inl ⟨rfl, ht.symm⟩
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g t ins.op with
            | error f => rw [he] at ht; cases ht
            | ok t1 => rw [he] at ht; injection ht with ht; exact .inr ⟨hl, ht ▸ rfl⟩
          · simp only [hl, Bool.false_eq_true, ↓reduceIte] at ht; cases ht

/-- No local step from an unguarded event. -/
theorem no_tau_event {t t' : TState} {ins : Instr} (hc : kernel.code[t.pc]? = some ins)
    (hg : ins.guard = none) (hl : ins.op.isLocal = false) :
    ¬ Tau kernel Assumptions.all L g t t' := by
  intro ht
  obtain ⟨ins', hc', -, h⟩ := tau_cases ht
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  rcases h with ⟨hg', -⟩ | ⟨hl', -⟩
  · rw [hg] at hg'; simp [guardHolds, pure, Except.pure] at hg'
  · rw [hl] at hl'; cases hl'

/-- The branches of the prologue jump forward, and none is before pc 189. -/
@[expose] def braOk (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .bra tgt _⟩ => Nat.blt pc tgt && Nat.ble 189 pc
  | _ => true

theorem braOk_all : (List.range' 27 547).all braOk = true := by decide +kernel

/-- The result of a non-branch local instruction is at the next position. -/
theorem tau_local_pc {t t' : TState} {ins : Instr} (hi : Inv t)
    (hc : kernel.code[t.pc]? = some ins) (hl : ins.op.isLocal = true)
    (he : execLocalA Assumptions.all L g t ins.op = .ok t') :
    t'.pc = t.pc + 1 ∨ ∃ tgt u, ins.op = .bra tgt u ∧ t'.pc = tgt ∧ t.pc < tgt ∧ 189 ≤ t.pc := by
  obtain ⟨h27, h573, hf, hty⟩ := hi
  have hok := okAt_of h27 h573
  have hb := List.all_eq_true.mp braOk_all t.pc (List.mem_range'_1.mpr ⟨h27, by omega⟩)
  unfold okAt at hok
  unfold braOk at hb
  rw [hc] at hok hb
  simp only [hl, ↓reduceIte, Bool.and_eq_true] at hok
  obtain ⟨⟨hpl, -⟩, hop⟩ := hok
  have hA : execLocalA Assumptions.all L g t ins.op = execLocal L g t ins.op := by
    simp only [Ref.Prologue.plainAt, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hpl
    exact Ref.Prologue.execLocalA_plain hpl.1 hpl.2
  rw [hA] at he
  obtain ⟨gd, op⟩ := ins
  simp only at hop he hb ⊢
  split at hop
  · rename_i _ tgt uni
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
    have : execLocal L g t (.bra tgt uni) = .ok { t with pc := tgt } := rfl
    rw [this] at he
    obtain rfl := (Except.ok.inj he)
    exact .inr ⟨tgt, uni, rfl, rfl, hb.1, hb.2⟩
  · cases hop
  · simp only [Bool.and_eq_true] at hop
    obtain ⟨-, hm⟩ := hop
    left
    split at hm
    · rename_i env' ws hs
      split at hs
      · exact (exactStep_sound hs he hf hty).1
      · obtain ⟨t2, he2, hpc, -⟩ := stepL_sound (L := L) (g := g) hs hf hty
        rw [he] at he2
        obtain rfl := Except.ok.inj he2
        exact hpc
    · cases hm

/-- **Local steps move forward**, one position at a time before pc 189. -/
theorem tau_lt {t t' : TState} (hi : Inv t) (ht : Tau kernel Assumptions.all L g t t') :
    t.pc < t'.pc ∧ (t.pc < 189 → t'.pc = t.pc + 1) := by
  obtain ⟨ins, hc, -, h⟩ := tau_cases ht
  rcases h with ⟨-, rfl⟩ | ⟨hl, he⟩
  · exact ⟨by simp [skip], fun _ => by simp [skip]⟩
  · rcases tau_local_pc hi hc hl he with h | ⟨tgt, u, -, h1, h2, h3⟩
    · exact ⟨by omega, fun _ => h⟩
    · exact ⟨by omega, fun h => by omega⟩

theorem code41 : ∃ ins, kernel.code[41]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false := ⟨_, Cert.Shard0.code_load_3, rfl, rfl⟩

theorem code180 : ∃ ins, kernel.code[180]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false := ⟨_, Cert.Shard0.code_bar_2, rfl, rfl⟩

/-- Local steps from a position at most `b` stay at most `b`, when `b` is an unguarded event
before the first branch. -/
theorem stay_le {b : Nat} (hb : ∃ ins, kernel.code[b]? = some ins ∧ ins.guard = none ∧
    ins.op.isLocal = false) (h189 : b < 189) {u s : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s) (hi : Inv u)
    (hu : u.pc ≤ b) : s.pc ≤ b := by
  induction h with
  | refl => exact hu
  | tail hr ht ih =>
    rename_i x y
    have hx := ih
    have hix := tauStar_inv hr hi
    rcases Nat.eq_or_lt_of_le hx with heq | hlt
    · obtain ⟨ins, hc, hg, hl⟩ := hb
      exact absurd ht (no_tau_event (heq ▸ hc) hg hl)
    · have := (tau_lt hix ht).2 (by omega)
      omega

/-- Local steps never decrease the position. -/
theorem tauStar_le {u s : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s)
    (hi : Inv u) : u.pc ≤ s.pc := by
  induction h with
  | refl => exact le_rfl
  | tail hr ht ih => exact le_trans ih (tau_lt (tauStar_inv hr hi) ht).1.le

/-- **A post-event state outside the walks to the divisions never reaches one.** -/
theorem noDiv {u s : TState} (hi : Inv u)
    (hu : u.pc ≤ 41 ∨ (60 ≤ u.pc ∧ u.pc ≤ 180) ∨ 183 ≤ u.pc)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s) :
    s.pc ≠ 59 ∧ s.pc ≠ 182 := by
  have hle := tauStar_le h hi
  rcases hu with hu | ⟨h1, h2⟩ | hu
  · have := stay_le code41 (by decide) h hi hu; omega
  · have := stay_le code180 (by decide) h hi h2; omega
  · omega

/-- **The strict post of a site**: from a post-event state of the invariant whose local steps
never fail at a division, the site's step reaches its successor's concrete state, which satisfies
the invariant (or it gives up, or it is dead). -/
theorem post_strict {d : D} {ins : Instr} {t u : TState} {e : Event}
    (hpost : Ref.Prologue.Post Q L g w d ins) (hat : Ref.Prologue.AtD Q L g w d t)
    (hinv : Ref.Prologue.inv L g d)
    (hf : Fires (Site.pc d.site) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hu : Inv u)
    (hdiv : ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s) :
    Ref.Prologue.next Q L g d e = some none ∨
    (∃ d' t', Ref.Prologue.next Q L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      Ref.Prologue.AtD Q L g w d' t' ∧ Ref.Prologue.inv L g d' ∧ Inv t') ∨
    (Ref.Prologue.next Q L g d e = none ∧ UbEnd kernel Assumptions.all L g u) := by
  rcases hpost hat hinv hf with hn | ⟨d', hn, t', hr, hp | hub⟩ | hd
  · exact .inl hn
  · exact .inr (.inl ⟨d', t', hn, hr, hp.1, hp.2, tauStar_inv hr hu⟩)
  · have hi' := tauStar_inv hr hu
    exact absurd hub (hdiv t' hr hi' (localUb_div hi' hub))
  · exact .inr (.inr hd)


/-! ## The invariant after an event -/

theorem lookup_filter {env : List (Nat × VTag)} {q : Nat → Bool} {r : Nat} {tg : VTag}
    (h : (env.filter fun e => q e.1).lookup r = some tg) : env.lookup r = some tg ∧ q r = true := by
  induction env with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    by_cases hq : q a = true
    · simp only [List.filter_cons, hq, ↓reduceIte] at h
      by_cases hra : r = a
      · subst hra
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h
        simp [List.lookup, hq]
      · have hb : (r == a) = false := beq_false_of_ne hra
        simp only [List.lookup, hb] at h ⊢
        exact ih h
    · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      have hra : r ≠ a := fun hra => hq (hra ▸ h2)
      have hb : (r == a) = false := beq_false_of_ne hra
      simp only [List.lookup, hb]
      exact ⟨h1, h2⟩

/-- **The tags after an event** from the kept registers and the tags of its writes. -/
theorem evAfter_typed {env : List (Nat × VTag)} {op : Op} {t u : TState}
    (hk : ∀ r, r ∉ EventFrame.eventWrites op → u.regs r = t.regs r)
    (hw : ∀ r tg, (evTags op).lookup r = some tg → ∃ v, u.regs r = some v ∧ tg.sat v)
    (ht : EnvTyped env t) : EnvTyped (evAfter env op) u := by
  intro r tg hl
  unfold evAfter at hl
  rw [List.lookup_append] at hl
  cases he : (evTags op).lookup r with
  | some tg' =>
    rw [he] at hl
    obtain rfl := Option.some.inj hl
    exact hw r tg' he
  | none =>
    rw [he, Option.none_or] at hl
    obtain ⟨h1, h2⟩ :=
      lookup_filter (q := fun r => !(EventFrame.eventWrites op).contains r) hl
    have hnw : r ∉ EventFrame.eventWrites op := by simpa using h2
    obtain ⟨v, hv, hs⟩ := ht r tg h1
    exact ⟨v, (hk r hnw).trans hv, hs⟩

/-- **The invariant after an event that advances.** -/
theorem inv_post {t u : TState} {ins : Instr} (hi : Inv t) (hc : kernel.code[t.pc]? = some ins)
    (hl : ins.op.isLocal = false) (h573 : t.pc ≠ 573) (hpc : u.pc = t.pc + 1)
    (hf : u.fault = none) (hk : ∀ r, r ∉ EventFrame.eventWrites ins.op → u.regs r = t.regs r)
    (hw : ∀ r tg, (evTags ins.op).lookup r = some tg → ∃ v, u.regs r = some v ∧ tg.sat v) :
    Inv u := by
  obtain ⟨h27, hle, -, hty⟩ := hi
  have hok := okAt_of h27 hle
  unfold okAt at hok
  rw [hc] at hok
  simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hok
  rcases hok.2 with h | he
  · exact absurd h h573
  · exact ⟨by omega, by omega, hf, hpc ▸ envEntails_sound he (evAfter_typed hk hw hty)⟩

/-- **The invariant after an event that stays** (a vector store's element) and writes nothing. -/
theorem inv_stay {t u : TState} (hi : Inv t) (hpc : u.pc = t.pc) (hf : u.fault = none)
    (hr : u.regs = t.regs) : Inv u := by
  obtain ⟨h27, hle, -, hty⟩ := hi
  refine ⟨hpc ▸ h27, hpc ▸ hle, hf, ?_⟩
  rw [hpc]
  intro r tg hl
  rw [hr]
  exact hty r tg hl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end
end

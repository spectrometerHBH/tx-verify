-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Ref.PrologueVals
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsFrame

/-! ## Ref.PrologueValsV5Base -/

section

public section

/-! # The prologue's value machine over its control machine (pure V5)

`Ref.PrologueVals.machine` lies over the native control machine `Ref.Prologue.machine`
(`over`, `erases`): same sites, invariants and guards, and the concrete states of a value state
are the control machine's plus the data predicate `DataAt`. Its step obligations then follow from
the control machine's and a data step at each state (`SiteMachine.Over.stepAt`).

This file holds the tools of the data steps:

* `dataStep_of`: a data step from a state that the event's continuation reaches by local steps,
  at which the successor's data facts hold, and from which no local instruction writes them;
* `region_tags`: every data register is written once by a local instruction of the prologue, at
  `tagPc` (`writers_tag`), so the code from any later position keeps it;
* `dataStep_carry`: the data step of a site whose event and code write none of its data facts and
  whose successors keep only facts it has (`carrySite`, checked on the code by `carry_all`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.EventFrame PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value}

/-! ## The value machine over the control machine -/

theorem succ_split {d d' : Data.D} {e : Event} (h : succ Q L g d e = some (some d')) :
    ∃ c, Ref.Prologue.next Q L g d.c e = some (some c) ∧ d' = ⟨c, record d e⟩ := by
  unfold succ at h
  cases hn : Ref.Prologue.next Q L g d.c e with
  | none => rw [hn] at h; cases h
  | some o => cases o <;> simp_all

/-- **The value machine lies over the control machine.** -/
theorem over (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine.Over (machine Q L g w) (Ref.Prologue.machine Q L g w) Data.D.c
      (DataAt Q L g) where
  pc _ := rfl
  inv _ := Iff.rfl
  atD _ _ := Iff.rfl
  guard _ _ h := h
  next h := by
    obtain ⟨c, hn, rfl⟩ := succ_split h
    exact hn
  stop := by
    intro d e h
    change (Ref.Prologue.next Q L g d.c e).map _ = _ at h
    cases hn : Ref.Prologue.next Q L g d.c e with
    | none => exact hn
    | some o => rw [hn] at h; cases o <;> cases h

/-- **The value machine erases to the control machine.** -/
theorem erases (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine.Erases (machine Q L g w) (Ref.Prologue.machine Q L g w) Data.D.c :=
  (over Q L g w).erases rfl

/-! ## Data steps from a reached state -/

/-- **The data step of a value state, on a concrete state of the control successor**: the
successor's data facts hold there, or the event's continuation reaches the undefined behaviour of
a local step. -/
@[expose] def DataStepS (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : Data.D) : Prop :=
  ∀ {t e u d' t'} ins, (machine Q L g w).AtD d t → inv L g d.c →
    kernel.code[Site.pc d.c.site]? = some ins →
    Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    succ Q L g d e = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    Stops kernel Assumptions.all L g t' → Ref.Prologue.AtD Q L g w d'.c t' → inv L g d'.c →
    DataAt Q L g d' t' ∨
      ∃ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s ∧ LocalUb L g s

/-- **A data step from a reached state**: after a followed event, the continuation reaches by local
steps (or undefined behaviour) a state where the successor's data facts hold, from whose position
`lo` on no local instruction writes them. -/
theorem dataStep_of {d : Data.D}
    (h : ∀ {t e u d'} ins, (machine Q L g w).AtD d t → inv L g d.c →
      kernel.code[Site.pc d.c.site]? = some ins →
      Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      succ Q L g d e = some (some d') →
      ∃ lo, 27 ≤ lo ∧ regionB kernel lo 574 ((tags d'.c.site).map Tag.reg) = true ∧
        Reach L g u (fun t1 => lo ≤ t1.pc ∧ t1.pc ≤ 574 ∧ DataAt Q L g d' t1)) :
    DataStepS Q L g w d := by
  intro t e u d' t' ins ha hi hc hf hn hr hs _ _
  obtain ⟨lo, hlo, hB, t1, h1, hP | hub⟩ := h ins ha hi hc hf hn
  · refine .inl ?_
    rcases rtg_tau_total h1 hr with h2 | h2
    · have hfr := region_frame rulesFrame hB (fun pc a b => segFree_range (by omega) b) h2
        hP.1 hP.2.1
      intro τ hτ
      rw [hfr τ.reg (List.mem_map_of_mem hτ)]
      exact hP.2.2 τ hτ
    · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨x, hx, -⟩
      · exact hP.2.2
      · exact absurd hx (not_tau_of_stops hs)
  · exact .inr ⟨t1, h1, hub⟩

/-! ## The positions of the data registers' writers -/

/-- The position of the local instruction that writes the register of a fact (none for the
launch constants). -/
@[expose] def tagPc : Tag → Nat
  | .oy => 198 | .ox => 200
  | .row b h => [[199, 221], [242, 263], [284, 305]].getD b [] |>.getD h 0
  | .col b h => [[210, 216], [252, 258], [294, 300]].getD b [] |>.getD h 0
  | .zero => 386 | .qh k => 387 + 2 * k.val | .qw i k => 522 + 6 * i.val + k.val
  | _ => 0

/-- Every data fact. -/
@[expose] def allTags : List Tag :=
  [.scale, .stride, .rows, .cols, .oy, .ox] ++ (List.finRange 3).flatMap fun b =>
    (List.finRange 2).flatMap fun h => [.row b h, .col b h]
  ++ [.zero] ++ (List.finRange 64).map .qh ++
    (List.finRange 8).flatMap fun i => (List.finRange 4).map (.qw i)

theorem mem_allTags (τ : Tag) : τ ∈ allTags := by
  cases τ <;> simp [allTags]

/-- **Each data register is written once** in the prologue, by the local instruction at the
position of its fact. -/
theorem writers_tag : scanL (instrOk 574) slice 27 = true ∧
    allTags.all (fun τ => (writersL τ.reg slice 27).all (· == tagPc τ)) = true := by
  decide +kernel

/-- **No local instruction from `lo` on writes a fact defined before `lo`.** -/
theorem region_tags {T : List Tag} {lo : Nat} (h0 : 27 ≤ lo) (h : ∀ τ ∈ T, tagPc τ < lo) :
    regionB kernel lo 574 (T.map Tag.reg) = true := by
  refine regionB_of_scan (lo0 := 27) h0 writers_tag.1 fun r hr' pc hpc => ?_
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hr'
  have h1 := List.all_eq_true.mp writers_tag.2 τ (mem_allTags τ)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 pc hpc)
  have := h τ hτ
  omega

/-- The data facts of a site are written before it. -/
theorem tags_pc : ∀ s, (tags s).all (fun τ => Nat.blt (tagPc τ) (Site.pc s)) = true := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem pc_ge : ∀ s, 27 ≤ Site.pc s := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem tag_before {s : Site} {τ : Tag} (h : τ ∈ tags s) : tagPc τ < Site.pc s :=
  Nat.blt_eq.mp (List.all_eq_true.mp (tags_pc s) τ h)

/-! ## Where a data site goes next -/

/-- A site without data facts but the scale. -/
@[expose] def Bare (s : Site) : Prop := tags s = [.scale]

instance : DecidablePred Bare := fun s => inferInstanceAs (Decidable (tags s = [.scale]))

@[expose] def qSites : List Site := [.ldq 0, .ldq 16, .ldq 32, .ldq 48, .stq 0 0]

/-- The sites after the copy of `(b, j)`. -/
@[expose] def afterC (b : Fin 3) : Fin 4 → List Site
  | 0 => [.pb b 2] | 1 => [.lb b 1] | 2 => [.pb b 4]
  | 3 => (if h : b.val + 1 < 3 then [.pb ⟨b.val + 1, h⟩ 0] else []) ++ qSites

/-- The sites a control step from a data site may reach. -/
@[expose] def succs : Site → List Site
  | .sMax => [.ld 0] | .ld 0 => [.ld 1] | .ld 1 => [.ld 2] | .ld 2 => [.el 0]
  | .el i => [.init i, afterInit i] | .init i => [afterInit i]
  | .fnc0 => [.bar2] | .bar2 => .pb 0 0 :: qSites
  | .pb b 0 => [.arr b, .lb b 0] | .pb b 1 => [.psh b] | .pb b 2 => [.pel b 1]
  | .pb b 3 => [.pel b 2] | .pb b 4 => [.pel b 3] | .arr b => [.lb b 0]
  | .lb b 0 => [.pb b 1] | .lb b 1 => [.pb b 3] | .psh b => [.pel b 0]
  | .pel b j => .ptc b j :: afterC b j | .ptc b j => afterC b j
  | .ldq j => (if h : j.val + 1 < 64 then [.ldq ⟨_, h⟩] else []) ++ qSites
  | .stq i j => [Ref.Prologue.afterStore i j]
  | _ => []

theorem query_mem (d : Control.D) (tid n : Nat) : querySite tid d n ∈ qSites := by
  unfold querySite; split_ifs <;> simp [qSites]

private theorem copy_mem (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    afterCopy d tid n b j ∈ afterC b j := by
  fin_cases j <;> simp only [afterCopy, afterC] <;> try simp
  split_ifs <;> simp [query_mem, *]

private theorem copy_pel (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    afterCopy d tid n b j ∈ succs (.pel b j) := List.mem_cons_of_mem _ (copy_mem d tid n b j)

private theorem copy_ptc (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    afterCopy d tid n b j ∈ succs (.ptc b j) := copy_mem d tid n b j

set_option hygiene false in
local macro "go_site" : tactic => `(tactic| (
  simp only [Ref.Prologue.next, hs] at h
  obtain rfl := Option.some.inj (Option.some.inj h)
  refine ⟨?_, fun _ => rfl⟩
  (try split_ifs) <;> first | exact copy_pel .. | exact copy_ptc .. |
    simp [succs, afterC, qSites, afterInit]))

set_option hygiene false in
local macro "kind_site" : tactic => `(tactic| (
  simp only [Ref.Prologue.next, hs] at h
  split at h
  · obtain rfl := Option.some.inj (Option.some.inj h)
    refine ⟨?_, fun _ => rfl⟩
    (try split_ifs) <;> first | exact copy_pel .. | exact copy_ptc .. |
      simp [succs, afterC, qSites, afterInit]
  · cases h))

/-- **The successor of a data site** is one of `succs`; only the shuffle changes the broadcast. -/
theorem next_succ (Q : Params) (L : Launch) (g : Nat) {d c : Control.D} {e : Event}
    (hb : ¬ Bare d.site) (h : Ref.Prologue.next Q L g d e = some (some c)) :
    c.site ∈ succs d.site ∧ ((∀ b, d.site ≠ .psh b) → c.broadcast = d.broadcast) := by
  rw [Bare] at hb
  cases hs : d.site <;> rw [hs] at hb <;>
    try (exfalso; apply hb; simp [tags, pos, early, oldTags, qTags]; done)
  case sMax => go_site
  case ld k => fin_cases k <;> kind_site
  case el i => kind_site
  case init i => go_site
  case fnc0 => go_site
  case bar2 =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    refine ⟨?_, fun _ => rfl⟩
    split_ifs <;> simp [succs, query_mem]
  case pb b j => fin_cases j <;> go_site
  case arr b => go_site
  case lb b h' => fin_cases h' <;> go_site
  case psh b =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact ⟨by simp [succs], fun hn => absurd rfl (hn b)⟩
  case pel b j => kind_site
  case ptc b j => go_site
  case ldq j =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    refine ⟨?_, fun _ => rfl⟩
    unfold afterQuery
    split_ifs
    · exact List.mem_append_right _ (query_mem ..)
    · simp [succs, *]
    · simp [succs, qSites]
  case stq i j =>
    simp only [Ref.Prologue.next, hs] at h
    obtain rfl := Option.some.inj (Option.some.inj h)
    exact ⟨by simp [succs], fun _ => rfl⟩

theorem query_tags : ∀ i j, Tag.qw i 3 ∈ tags (.stq i j) := by decide +kernel

set_option hygiene false in
local macro "bare_site" : tactic => `(tactic| (
  simp only [Ref.Prologue.next, hs] at h
  obtain rfl := Option.some.inj (Option.some.inj h)
  simp [Bare, tags, pos, early, oldTags, qTags]))

/-- **The sites without data facts stay among themselves.** -/
theorem bare_next (Q : Params) (L : Launch) (g : Nat) {d c : Control.D} {e : Event}
    (hb : Bare d.site) (h : Ref.Prologue.next Q L g d e = some (some c)) : Bare c.site := by
  have hb' := hb
  rw [Bare] at hb'
  cases hs : d.site <;> rw [hs] at hb' <;>
    try (exfalso; revert hb'; simp [tags, pos, early, oldTags, qTags]; done)
  case stq i j => have := query_tags i j; rw [hb'] at this; simp at this
  case st9 j => fin_cases j <;> bare_site
  case exit => simp [Ref.Prologue.next, hs] at h
  all_goals bare_site

/-! ## Carried data facts -/

/-- The sites that compute a data fact of their successor. -/
@[expose] def compute : Site → Bool
  | .lb _ _ => true
  | .pel _ 0 | .pel _ 1 => true
  | _ => false

/-- The sites whose successors may be query sites, and the query sites that compute a fact. -/
@[expose] def qside : Site → Bool
  | .bar2 | .pel _ 3 | .ptc _ 3 | .ldq _ | .stq _ 3 => true
  | _ => false

/-- The sites whose successors' data facts are among their own. -/
@[expose] def carrySite (s : Site) : Bool := !compute s && !qside s && s != .exit

/-- The check of one carry site: its successors' facts are among its own, its facts are written
before it, and its event writes none of them. -/
@[expose] def carryOk (s : Site) : Bool :=
  (succs s).all (fun s' => (tags s').all (· ∈ tags s)) && Nat.blt (Site.pc s) 574 &&
    (match kernel.code[Site.pc s]? with
      | some ins => (tags s).all fun τ => !(eventWrites ins.op).contains τ.reg
      | none => false)

theorem carry_all : ∀ s, carrySite s = true → carryOk s = true := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem old_noq : ∀ s, (∀ k, Tag.qh k ∉ oldTags s) ∧ ∀ i k, Tag.qw i k ∉ oldTags s := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem record_keep {d : Data.D} {e : Event} (h : ∀ b h', d.c.site ≠ .lb b h')
    (h' : ∀ j, d.c.site ≠ .ldq j) : record d e = d.v := by
  unfold record
  split
  · rename_i heq _
    exact absurd heq (h _ _)
  · rename_i heq _
    exact absurd heq (h' _)
  · rfl

theorem col_psh : ∀ b b' h, Tag.col b h ∉ tags (.psh b') := by decide +kernel

/-- **The facts of a carry site's successor are among its own, with the same values.** -/
theorem carry_sub {d d' : Data.D} {e : Event} (hs : carrySite d.c.site = true)
    (h : succ Q L g d e = some (some d')) :
    ∀ τ ∈ tags d'.c.site, τ ∈ tags d.c.site ∧ tval Q L g d' τ = tval Q L g d τ := by
  obtain ⟨c, hn, rfl⟩ := succ_split h
  have hc := carry_all _ hs
  simp only [carrySite, Bool.and_eq_true, Bool.not_eq_true'] at hs
  have hl : ∀ b h', d.c.site ≠ .lb b h' := fun b h' e => by simp_all [compute]
  have hq : ∀ j, d.c.site ≠ .ldq j := fun j e => by simp_all [compute, qside]
  have hsub : ∀ τ ∈ tags c.site, τ ∈ tags d.c.site ∧
      (¬ Bare d.c.site → (∀ b, d.c.site ≠ .psh b) → c.broadcast = d.c.broadcast) := by
    by_cases hb : Bare d.c.site
    · intro τ hτ
      have := bare_next Q L g hb hn
      simp only [Bare] at hb this
      rw [this] at hτ
      rw [hb]
      exact ⟨hτ, fun h' => absurd hb h'⟩
    · obtain ⟨hm, hbc⟩ := next_succ Q L g hb hn
      simp only [carryOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      exact fun τ hτ => ⟨hc.1.1 _ hm τ hτ, fun _ => hbc⟩
  intro τ hτ
  obtain ⟨hτ', hbc⟩ := hsub τ hτ
  refine ⟨hτ', ?_⟩
  rw [record_keep hl hq]
  cases τ with
  | col b' h' =>
    have hnb : ¬ Bare d.c.site := fun hb => by simp only [Bare] at hb; rw [hb] at hτ'; simp at hτ'
    have : ∀ b, d.c.site ≠ .psh b := fun b hp => col_psh b' b h' (hp ▸ hτ')
    simp [tval, hbc hnb this]
  | qh _ | qw _ _ =>
    obtain ⟨i, j, hst⟩ : ∃ i j, d.c.site = .stq i j := by
      have hm : _ ∈ qTags d.c.site := (List.mem_append.mp hτ').resolve_left (by
        have := old_noq d.c.site; intro h; first | exact this.1 _ h | exact this.2 _ _ h)
      revert hm hs; cases d.c.site <;> simp [qside, qTags]
    simp only [Ref.Prologue.next, hst, Option.some.injEq] at hn
    have eq : ∀ t grp, queryOn t grp c = queryOn t grp d.c := fun t grp => by rw [← hn]; rfl
    simp [tval, qv, eq]
  | _ => rfl

/-- The event of a state writes none of `R` and leaves the thread at its position or the next. -/
theorem event_keep {t u : TState} {e : Event} {ins : Instr} {pc : Nat} (hpc : t.pc = pc)
    (h1 : 27 ≤ pc) (h2 : pc ≤ 574)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    (u.pc = pc ∨ u.pc = pc + 1) ∧ ∀ r, r ∉ eventWrites ins.op → u.regs r = t.regs r := by
  have hloc : ∀ op u, execLocalA Assumptions.all L g t op = .ok u → LocalFrame op t u :=
    fun op u h => execLocalA_frame rulesFrame h (segFree_range (hpc ▸ h1) (hpc ▸ h2))
  rw [← hpc] at hf ⊢
  exact ⟨callbackFrame_fires (eventTmpl_return_frame_at hloc) hf,
    callbackFrame_fires (eventTmpl_kept_at hloc) hf⟩

/-- **The data step of a carry site**, whatever the kind of its event. -/
theorem dataStep_carry (d : Data.D) (hs : carrySite d.c.site = true) :
    DataStepS Q L g w d := by
  have hc := carry_all _ hs
  simp only [carryOk, Bool.and_eq_true] at hc
  obtain ⟨⟨-, hlt⟩, hev⟩ := hc
  have hlt' := Nat.blt_eq.mp hlt
  have h27 := pc_ge d.c.site
  apply dataStep_of
  intro t e u d' ins ha _ hcode hf hn
  rw [hcode] at hev
  obtain ⟨hup, hkept⟩ := event_keep (atD_pc ha.1) h27 hlt'.le hf
  have hsub := carry_sub hs hn
  refine ⟨Site.pc d.c.site, h27, region_tags h27 fun τ hτ => tag_before (hsub τ hτ).1,
    reach_here ⟨by omega, by omega, fun τ hτ => ?_⟩⟩
  obtain ⟨hτ', hv⟩ := hsub τ hτ
  rw [hv, hkept τ.reg (by simpa using List.all_eq_true.mp hev τ hτ')]
  exact ha.2 τ hτ'

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end

end

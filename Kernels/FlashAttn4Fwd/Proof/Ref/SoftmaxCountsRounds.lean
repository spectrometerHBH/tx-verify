-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxCounts

public section

/-! # `Counts`: the completed poll rounds

A step of the softmax machine adds one successful poll at poll site `s` exactly when it leaves
`s` with `ok = true`, and `roundOf L d s` moves by one there (`counts_step_rounds`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Poll sites have distinct program counters from every other site. -/
theorem pc_poll (s0 s : Site) (hs : s.isPoll = true) (h : s0.pc = s.pc) : s0 = s := by
  rcases s with _ | _ | sw | slp | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Site.isPoll, Bool.false_eq_true] at hs
  all_goals (try rcases fin4_cases sw with rfl | rfl | rfl | rfl)
  all_goals (try cases slp)
  all_goals
    rcases s0 with _ | _ | sw0 | slp0 | ⟨lp0, c0⟩ | ⟨lp0, c0⟩ | _ | j0 | ⟨lp0, c0⟩ | ⟨lp0, h0⟩ |
      lp0 | lp0 | lp0 | lp0 | _ | _ | _
    all_goals (try rcases fin4_cases sw0 with rfl | rfl | rfl | rfl)
    all_goals (try cases slp0)
    all_goals (try cases lp0)
    all_goals (try rcases fin4_cases c0 with rfl | rfl | rfl | rfl)
    all_goals (try rcases fin3_cases j0 with rfl | rfl | rfl)
    all_goals (try rcases fin2_cases h0 with rfl | rfl)
    all_goals first | rfl | (simp only [Site.pc] at h; exact absurd h (by decide))

/-- At a poll site `s`, `okPollAt s.pc e` matches `e` iff the step is at `s` and succeeds. -/
private theorem okPollAt_site {d : D} {e : Event} {s : Site} (hs : s.isPoll = true)
    (hpc : e.pc = d.site.pc) :
    okPollAt s.pc e = (decide (d.site = s) && okPollAt d.site.pc e) := by
  rcases e with ⟨epc, ek⟩
  simp only at hpc
  subst hpc
  by_cases h : d.site = s
  · subst h; simp
  · have hne : d.site.pc ≠ s.pc := fun h' => h (pc_poll _ _ hs h')
    cases ek <;> simp [okPollAt, h]
    all_goals split <;> simp_all

private theorem counts_step_rounds_s0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 0).pc) = roundOf L d (.statsW 0)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 0).pc) = roundOf L d' (.statsW 0) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 0) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_s1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 1).pc) = roundOf L d (.statsW 1)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 1).pc) = roundOf L d' (.statsW 1) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 1) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_s2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 2).pc) = roundOf L d (.statsW 2)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 2).pc) = roundOf L d' (.statsW 2) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 2) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_s3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.statsW 3).pc) = roundOf L d (.statsW 3)) :
    (es ++ [e]).countP (okPollAt (Site.statsW 3).pc) = roundOf L d' (.statsW 3) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .statsW 3) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢

private theorem counts_step_rounds_w0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.sW false).pc) = roundOf L d (.sW false)) :
    (es ++ [e]).countP (okPollAt (Site.sW false).pc) = roundOf L d' (.sW false) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .sW false) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

private theorem counts_step_rounds_w1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : es.countP (okPollAt (Site.sW true).pc) = roundOf L d (.sW true)) :
    (es ++ [e]).countP (okPollAt (Site.sW true).pc) = roundOf L d' (.sW true) := by
  rw [List.countP_append, h, List.countP_singleton, okPollAt_site (s := .sW true) rfl hpc]
  clear h; rcases e with ⟨epc, ek⟩; obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hpc; subst hpc
  obtain ⟨-, hit, htl, hst, ht0, htr, hla⟩ := hi
  simp only at htr hla ht0 hit hst htl ⊢
  soft_cases
  all_goals simp [okPollAt, roundOf, Site.inItem, Site.tile0, Site.inTrip, Site.afterS1,
    tailPos, Nat.mul_add] at htr hla ht0 hit hst htl ⊢
  all_goals omega

theorem counts_step_rounds {L : Launch} {g : Nat} {d d' : D} {e : Event} {es : List Event}
    (hi : Inv L g d) (hev : Ev L g d e) (hpc : e.pc = d.site.pc)
    (hn : next L g d e = some (some d'))
    (h : ∀ s : Site, s.isPoll = true → es.countP (okPollAt s.pc) = roundOf L d s) :
    ∀ s : Site, s.isPoll = true → (es ++ [e]).countP (okPollAt s.pc) = roundOf L d' s := by
  intro s hs
  rcases s with _ | _ | sw | slp | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Site.isPoll, Bool.false_eq_true] at hs
  · rcases fin4_cases sw with rfl | rfl | rfl | rfl
    · exact counts_step_rounds_s0 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_s1 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_s2 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_s3 hi hev hpc hn (h _ rfl)
  · cases slp
    · exact counts_step_rounds_w0 hi hev hpc hn (h _ rfl)
    · exact counts_step_rounds_w1 hi hev hpc hn (h _ rfl)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

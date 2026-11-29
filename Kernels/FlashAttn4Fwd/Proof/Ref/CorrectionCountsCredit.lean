-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionCounts

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

private theorem step_credit_g0 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .setMaxReg | .bar0 | .free _ | .sync _ _ | .credit _ => True | _
        => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_credit_g1 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .ldA _ | .vote _ | .rld _ _ | .rldW _ _ | .rst _ _ => True | _
        => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_credit_g2 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .rwait _ | .oFree _ _ | .ldL _ | .oWait _ | .fWait _ => True | _
        => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

private theorem step_credit_g3 {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d)
    (hsite : match d.site with
      | .fld _ _ | .fldW _ _ | .fst _ _ _ _ | .fence _ | .staged _ |
        .tailWait | .barEnd | .exit => True | _ => False) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  rw [arrivals, List.countP_append, ← arrivals, h]
  obtain ⟨hpc, hk⟩ := hev
  rcases e with ⟨epc, ek⟩
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htr := hi.trip
  have hs0 := hi.start
  simp only at htr hs0 hsite
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j⟩ |
    st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j⟩ | ⟨st0, j⟩ | ⟨st0, j, hh, el⟩ | st0 | st0 |
    _ | _ | _
  all_goals try exact False.elim hsite
  all_goals (try fin_cases st0)
  all_goals (try fin_cases a0)
  all_goals (try cases gen)
  all_goals (try cases fin)
  all_goals simp only at hk
  all_goals repeat' (first | (obtain rfl := hk) | (obtain ⟨_, hk⟩ := hk))
  all_goals (try simp only [next, nextItem, afterTrip] at hn)
  all_goals (try simp only [Site.inTrip] at htr hs0 ⊢)
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl)
  all_goals (try simp only [Nat.mul_add])
  all_goals simp [creditPos, arrivesOn, sourceArrive] at htr hs0 ⊢
  all_goals (try omega)

theorem step_credit {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {es : List Event} (hT : 1 ≤ trips L) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) (st : Nat) (hst : st < 2)
    (h : arrivals (ownLoc L g (240 + 8 * st)) es = (trips L + 1) * d.i + creditPos L st d) :
    arrivals (ownLoc L g (240 + 8 * st)) (es ++ [e]) = (trips L + 1) * d'.i + creditPos L st d'
    := by
  cases hs : d.site
  all_goals first
    | exact step_credit_g0 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_credit_g1 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_credit_g2 hT hi hev hn st hst h (by rw [hs]; trivial)
    | exact step_credit_g3 hT hi hev hn st hst h (by rw [hs]; trivial)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

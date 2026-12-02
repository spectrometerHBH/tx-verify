-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Cert.ShardLookup
public import Kernels.InklingRelDecode.Proof.Ref.Softmax

/-! ## Ref.SoftmaxV5Inv -/

section

public section

/-! # The invariant of the softmax successors (`Ref/SoftmaxV5Inv.lean`)

The shared invariant `Inv` holds at every successor `next` chooses: the loop sites keep the round
below the limit, the loop exit only happens at the limit, the bias loads are enabled when taken
and only the lead thread of a warp group arrives. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.Kernels.InklingRelDecode.Proof.Softmax.Control

/-- A site of the loop body: no lane or bias guard, no prologue or hand-off. -/
@[expose] def SiteBody (s : Site) : Bool :=
  match s with
  | .epilogue | .setMaxReg | .bar0 | .pre _ | .nxt _ | .arrive => false
  | _ => true

variable {e : Entry} {t : Nat}

theorem iter_lt_of {s : Site} {i : Nat} {v : Carry} (hi : Inv e t ⟨s, i, v⟩)
    (hs : SiteBody s) : i < e.limit := by
  apply hi.loop
  · rintro h; change s = _ at h; subst s; cases hs
  · rintro h; change s = _ at h; subst s; cases hs
  · rintro h; change s = _ at h; subst s; cases hs
  · rintro j h; change s = _ at h; subst s; cases hs

/-- A body site keeps the invariant at another body site. -/
theorem inv_body {s s' : Site} {i : Nat} {v v' : Carry} (hi : Inv e t ⟨s, i, v⟩)
    (hs : SiteBody s) (hs' : SiteBody s') : Inv e t ⟨s', i, v'⟩ := by
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, ?_, ?_, fun _ _ _ _ => iter_lt_of hi hs⟩
  · rintro (h | h) <;> (change s' = _ at h; subst h; cases hs')
  · rintro _ h; change s' = _ at h; subst h; cases hs'
  · rintro _ h; change s' = _ at h; subst h; cases hs'
  · rintro h; change s' = _ at h; subst h; cases hs'

/-- The site after the loop head of round `i`. -/
theorem inv_loopSite {i : Nat} {v : Carry} (ok : e.Ok) (ht : t < 256) (hb : i ≤ e.limit) :
    Inv e t ⟨loopSite e t i, i, v⟩ := by
  refine ⟨ok, ht, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exfalso; revert h; dsimp only; simp only [loopSite]; split_ifs <;> simp
  · intro j h; exfalso; revert h; dsimp only; simp only [loopSite]; split_ifs <;> simp
  · intro j h
    dsimp only at h ⊢
    simp only [loopSite] at h
    split_ifs at h with h1 h2
    simp_all
  · intro h; exfalso; revert h; dsimp only; simp only [loopSite]; split_ifs <;> simp
  · intro h1 _ _ _
    dsimp only at h1 ⊢
    simp only [loopSite] at h1
    split_ifs at h1 with h2
    · exact absurd rfl h1
    · omega
    · omega

/-- The next bias load of the prefetch keeps the invariant. -/
theorem inv_nxt {i : Nat} {v : Carry} {j : Fin 64} (hi : Inv e t ⟨.nxt j, i, v⟩) (k : Fin 64) :
    Inv e t ⟨.nxt k, i, v⟩ := by
  have hn := hi.nxt j rfl
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, fun _ _ => hn, ?_, fun _ _ _ _ => ?_⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro h; cases h
  · exact hi.loop (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h)

/-- The prefetch hands over to the `s_ready` poll. -/
theorem inv_nxt_wait {i : Nat} {v : Carry} {j : Fin 64} (hi : Inv e t ⟨.nxt j, i, v⟩) :
    Inv e t ⟨.waitS, i, v⟩ := by
  have hl : i < e.limit :=
    hi.loop (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (by intro _ h; cases h)
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, ?_, ?_, fun _ _ _ _ => hl⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h

/-- The next bias load of the first block keeps the invariant. -/
theorem inv_pre {i : Nat} {v : Carry} {j : Fin 64} (hi : Inv e t ⟨.pre j, i, v⟩) (k : Fin 64) :
    Inv e t ⟨.pre k, i, v⟩ := by
  have hp := hi.pre j rfl
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, fun _ _ => hp, ?_, ?_, fun _ _ _ h => ?_⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro h; cases h
  · exact absurd rfl (h k)

/-- The lead thread arrives on `p_ready`. -/
theorem inv_arrive {i : Nat} {v : Carry} (hi : Inv e t ⟨.bar21, i, v⟩) (hl : t % 128 = 0) :
    Inv e t ⟨.arrive, i, v⟩ := by
  have hlt : i < e.limit := iter_lt_of hi rfl
  refine ⟨hi.entry, hi.thread, hi.bound, ?_, ?_, ?_, fun _ => hl, fun _ _ _ _ => hlt⟩
  · rintro (h | h) <;> cases h
  · intro _ h; cases h
  · intro _ h; cases h

/-- The next round. -/
theorem inv_advance {s : Site} {i : Nat} {v : Carry} (hi : Inv e t ⟨s, i, v⟩)
    (hlt : i < e.limit) : Inv e t (advance e t ⟨s, i, v⟩) :=
  inv_loopSite (i := i + 1) hi.entry hi.thread (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

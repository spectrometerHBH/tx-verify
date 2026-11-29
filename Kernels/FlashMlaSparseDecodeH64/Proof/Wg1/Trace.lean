-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core

public section
-- Merged from RefNext.lean
/-! # The head's reference invariant is kept by every step

`hrefNext`: from a head state with `HRef` (with `sh` shuffles before it), an event of its shape
leads to a state with `HRef` at the shuffle count bumped by the event. The shuffle's word is a
premise (`hrecv`): lane 0 of the warp sent the launch's warp word (`warpW`), the head's shuffle
being the warp's third, the instance after the startup's two (`Common/Recv.lean`'s argument with
the head's state at the source). With it the dispatch goes to the launch's warp's exit: in
warpgroup 1 (warps 4 to 7) the word `4` to the MMA exit, `5` to the TMA exit, `6` to the idle
exit, `7` to the index exit. The idle code has no invariant. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The head's invariant is kept by every head step.** -/
theorem hrefNext (hp : Pre P L m) {s s' : Site} {e : Event} {sh : Nat} (hR : HRef L g s sh)
    (hev : Ev L g s e) (hs : succ s e = some (some s'))
    (hrecv : ∀ a r ok, e.kind = .shfl .idx a 0 31 r ok → r = w32 (warpW L g)) :
    HRef L g s' (sh + if Execution.isShfl e then 1 else 0) := by
  obtain ⟨pc, kd⟩ := e
  cases s with
  | smr =>
    obtain ⟨inst, hk⟩ := hev
    simp only at hk
    subst hk
    simp only [succ, Option.some.injEq] at hs
    subst hs
    obtain ⟨h2, hw⟩ := hR
    simp [HRef, Execution.isShfl, h2, hw]
  | hsh =>
    obtain ⟨r, ok, hk⟩ := hev
    simp only at hk
    subst hk
    obtain ⟨h2, hw⟩ := hR
    have hr := hrecv _ r ok rfl
    subst hr
    have hlt : warpOf L g < 2 ^ 32 := by have := warpOf_lt (g := g) hp; omega
    have h4 : 4 ≤ warpOf L g ∧ warpOf L g < 8 := by
      simp only [wgOf, warpOf] at hw ⊢
      omega
    have e7 : scmpi .eq .b (warpW L g) 7 = decide (warpOf L g = 7) :=
      scmpi_eq_b_W hlt (by decide) (by decide)
    have e5 : scmpi .eq .b (warpW L g) 5 = decide (warpOf L g = 5) :=
      scmpi_eq_b_W hlt (by decide) (by decide)
    have e4 : scmpi .ne .b (warpW L g) 4 = decide (warpOf L g ≠ 4) :=
      scmpi_ne_b_W hlt (by decide) (by decide)
    simp only [succ, dispatch, e7, e5, e4, decide_eq_true_eq] at hs
    simp only [Execution.isShfl, ↓reduceIte, h2]
    split_ifs at hs with h7 h5 h4' <;> simp only [Option.some.injEq] at hs <;>
      subst hs <;> simp only [HRef] <;> omega
  | _ => simp [succ] at hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Measure.lean
/-! # Warpgroup 1's termination measures

The head's and the idle code's sites in program order: the local times (`Wg1/Time.lean`). Every
transition raises them (`measure_step`, `imeasure_step`), so a lane makes at most two head events
and four idle events. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX

/-- **The head's measure.** -/
@[expose]
def measure (s : Site) : Nat := time s

/-- **The idle code's measure.** -/
@[expose]
def imeasure (s : IdleSite) : Nat := itime s

/-- **Every head transition raises the measure.** -/
theorem measure_step {s s' : Site} {e : Event} (h : succ s e = some (some s')) :
    measure s < measure s' := by
  cases s with
  | smr =>
    simp only [succ, Option.some.injEq] at h
    subst h
    decide
  | hsh =>
    simp only [succ] at h
    split at h
    · simp only [dispatch] at h
      split at h
      · split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
          decide
      · cases h
    · cases h
  | _ => simp [succ] at h

/-- **Every idle transition raises the measure.** -/
theorem imeasure_step {P : Params} {s s' : IdleSite} {e : Event}
    (h : isucc P s e = some (some s')) : imeasure s < imeasure s' := by
  cases s with
  | ldA =>
    simp only [isucc, afterNc] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [imeasure, idleAfterA]
        split <;> decide
      · cases h
    · cases h
  | ldB =>
    simp only [isucc, afterNc] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        decide
      · cases h
    · cases h
  | bar =>
    simp only [isucc, Option.some.injEq] at h
    subst h
    decide
  | ret => simp [isucc] at h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

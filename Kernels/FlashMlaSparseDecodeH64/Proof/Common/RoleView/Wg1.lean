-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.NoUbAt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IdleLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.NoUbView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Sound
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.StrictEvent
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for warpgroup 1's head and idle code

Exposes only warpgroup 1's state, firing, and `AliveIn` lemmas on top of `Common.Follow` and
`Wg1.{Machine,Shape}`, hiding `Common.{Roles,Where,Sound,IdleLive,NoUbView,StrictEvent}` behind
private imports so edits to other roles do not rebuild `Wg1/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of warpgroup 1's head or idle code** is fired from a head or idle
state with its event shape. -/
theorem wg1_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : (1842 ≤ e.pc ∧ e.pc < 1850) ∨ (2587 ≤ e.pc ∧ e.pc < 2606)) :
    (∃ s : Wg1.Site, (s = .smr ∨ s = .hsh) ∧ Wg1.Ev L g s e ∧ e.pc = s.pc P L g) ∨
    (∃ s : IdleSite, s ≠ .ret ∧ Wg1.IEv s e ∧ e.pc = s.pc) := by
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  rcases wg1_state hJ hi hev hpc hr with ⟨s, hs, hev, hpc', -⟩ | ⟨s, hne, hev, hpc', -⟩
  · exact .inl ⟨s, hs, hev, hpc'⟩
  · exact .inr ⟨s, hne, hev, hpc'⟩

/-- **Firing view of warpgroup 1's head or idle code**: adds the fired instruction and the idle
pointer non-null invariant for `.ldA`/`.ldB`. -/
theorem wg1_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : (1842 ≤ e.pc ∧ e.pc < 1850) ∨ (2587 ≤ e.pc ∧ e.pc < 2606)) :
    (∃ s : Wg1.Site, (s = .smr ∨ s = .hsh) ∧ Wg1.Ev L g s e) ∨
    (∃ s : IdleSite, Wg1.IEv s e ∧
      (s = .ldA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
      (s = .ldB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Wg1.idle P L g).AtD s t ∧
        kernel.code[(Wg1.idle P L g).pc s]? = some ins ∧
        Fires ((Wg1.idle P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  have h := state_role hJ hi
  rw [← hpcσ] at h
  cases h with
  | head s n hs _ _ _ _ => exact .inl ⟨s, hs, hev⟩
  | idle s n _ _ _ _ =>
    have hok := idle_ok hσ s n rfl
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
      Frame.fired_siteU (C := thread P L) (fun _ _ => thread_sound hp) hX he hσ hub
    refine .inr ⟨s, hev, ?_, ?_, t, ins, o, hat, hc, hf⟩
    · rintro rfl; exact hok
    · rintro rfl; exact hok
  | _ => exfalso; omega

/-- **Strict firing view for `wg1_noUb`**: unpacks `AliveIn ... .wg1` and `StopsAt` into head or
idle code states without exposing `Common.Roles`. -/
theorem wg1_aliveIn (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .wg1) :
    (∃ s : Wg1.Site, Wg1.exitOf s = none ∧
      (∃ t o, ∃ ins : Instr, (Wg1.code P L g).AtD s t ∧ (Wg1.code P L g).inv s ∧
        kernel.code[(Wg1.code P L g).pc s]? = some ins ∧
        Fires ((Wg1.code P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) ∧
      (StopsAt P L X g k → Wg1.succ s e = none)) ∨
    (∃ s : IdleSite,
      (s = .ldA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
      (s = .ldB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
      (∃ t o, ∃ ins : Instr, (Wg1.idle P L g).AtD s t ∧ (Wg1.idle P L g).inv s ∧
        kernel.code[(Wg1.idle P L g).pc s]? = some ins ∧
        Fires ((Wg1.idle P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) ∧
      (StopsAt P L X g k → Wg1.isucc P s e = none)) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  obtain ⟨t, o, ins, hgood, hc, hf⟩ := strict_event_nontma hp hX he hσ (.inl hr)
  have hnone := fun hs => next_none_of_stops he hσ hs
  cases hr with
  | head s n =>
    obtain ⟨hat, hinv⟩ := hgood
    have hex : Wg1.exitOf s = none := by
      simpa [wg1Enter] using Code.gatedExit_none.mp hinv.2
    refine .inl ⟨s, hex, ⟨t, o, ins, hat, hinv.1, hc, hf⟩, fun hs => ?_⟩
    exact thread_next_none_head (hnone hs)
  | idle s n =>
    obtain ⟨hat, hinv⟩ := hgood
    have hok : idleOk P s := idle_ok hσ s n rfl
    refine .inr ⟨s, ?_, ?_, ⟨t, o, ins, hat, hinv.1, hc, hf⟩, fun hs => ?_⟩
    · rintro rfl; exact hok
    · rintro rfl; exact hok
    · exact thread_next_none_sub (hnone hs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Frame
public import Lemmas.Hw.Step.ExitLast

/-! # The ledger of the last followed state

The role's shape and death obligations identify the only possible stop as the final exit.
A class that ignores the exit has the same count in the ledger and in the whole trace. -/

namespace PTX.Tests.StateInv
open PTX PTX.V5

/-- Followed states carry their role invariant and the ledger counts for their trace prefix. -/
example {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
    {D : (g : Nat) → SiteMachine .inline K A L g} {κ : Type} {cls : Nat → κ → Event → Bool}
    {J : ∀ g, ((D g).counted (cls g)).D → Prop}
    {Ev : ∀ g, ((D g).counted (cls g)).D → Event → Prop} {S : Nat → Prop}
    (hC : ∀ g < L.threads, ((D g).counted (cls g)).Sound) (hX : Consistent L K A mem0 X)
    (hshape : ∀ g, S g → ∀ d t ins e o, J g d → ((D g).counted (cls g)).AtD d t →
      ((D g).counted (cls g)).inv d → K.code[((D g).counted (cls g)).pc d]? = some ins →
      Fires (((D g).counted (cls g)).pc d) (eventTmpl A L g t ins.op) e o → Ev g d e)
    (hdeath : ∀ g, S g → ∀ d e, ((D g).counted (cls g)).inv d → J g d → Ev g d e →
      ((D g).counted (cls g)).next d e = none → e.kind = .exit)
    (hF : ∀ g, S g → ∀ k, Frame.FollowedAt (fun g => (D g).counted (cls g)) J X g k)
    {g : Nat} (hg : S g) (hgt : g < L.threads) (c : κ) (hc : ∀ pc, cls g c ⟨pc, .exit⟩ = false) :
    ∃ k d, Frame.stateAt (fun g => (D g).counted (cls g)) X g k = some (some d) ∧ J g d ∧
      (X.tr g).countP (cls g c) = d.2 c := by
  let C := fun g => (D g).counted (cls g)
  have end_state : ∃ k d, Frame.stateAt C X g k = some (some d) ∧
      (X.tr g).countP (cls g c) = ((X.tr g).take k).countP (cls g c) := by
    cases hs : Frame.stateAt C X g (X.tr g).length with
    | some o =>
      cases o with
      | none => exact ((hF g hg _).1 hs).elim
      | some d => exact ⟨_, d, hs, by rw [List.take_length]⟩
    | none =>
      obtain ⟨k, _, d, e, he, hd, hn, -⟩ := Frame.first_stop_event (.inl hs)
      have hnext := Frame.next_none_of_stop he hd hn (hF g hg (k + 1)).1
      obtain ⟨t, ins, o, ha, hi, hcode, hf⟩ := Frame.fired_site hC hX he hd (.inl rfl)
      have hJ := (hF g hg k).2 d hd
      obtain ⟨pc, kind⟩ := e
      have hex := hdeath g hg d ⟨pc, kind⟩ hi hJ (hshape g hg d t ins _ o hJ ha hi hcode hf) hnext
      change kind = .exit at hex
      subst kind
      have hlast := Execution.exit_last hX hgt he
      refine ⟨k, d, hd, ?_⟩
      conv_lhs => rw [← List.take_length (l := X.tr g), ← hlast, List.take_add_one]
      change (X.tr g)[k]? = some ⟨pc, .exit⟩ at he
      simp [he, List.countP_append, hc]
  obtain ⟨k, d, hd, hcnt⟩ := end_state
  refine ⟨k, d, hd, (hF g hg k).2 d hd, hcnt.trans ?_⟩
  have hledger := SiteMachine.counted_after_map (C := D g) (cls := cls g)
    ((X.tr g).take k) (some (D g).init) (fun _ => 0)
  change ((D g).counted (cls g)).toMachine.after (some ((D g).init, fun _ => 0))
    ((X.tr g).take k) = some (some d) at hd
  change ((D g).counted (cls g)).toMachine.after (some ((D g).init, fun _ => 0))
    ((X.tr g).take k) = _ at hledger
  rw [hledger] at hd
  generalize (D g).toMachine.after (some (D g).init) ((X.tr g).take k) = σ at hd
  cases σ with
  | none => cases hd
  | some o =>
    cases o with
    | none => cases hd
    | some s =>
      have heq := Option.some.inj (Option.some.inj hd)
      rw [← heq]
      exact (Nat.zero_add _).symm

/-- Three ledger classes satisfy `a = b + c` after an event of classes `a` and `b`. -/
example (e : Event) : SiteMachine.bump (fun (i : Fin 3) (_ : Event) => decide (i ≠ 2))
    (fun i => if i = 0 then 5 else if i = 1 then 5 else 0) e 0 =
    ([1, 2].map (SiteMachine.bump (fun (i : Fin 3) (_ : Event) => decide (i ≠ 2))
      (fun i => if i = 0 then 5 else if i = 1 then 5 else 0) e)).sum + 0 := rfl

end PTX.Tests.StateInv

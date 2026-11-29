-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Lemmas.Kernel.UbLast

public section

/-! # Synchronizing event predicate and prefix no-UB lemma

`PollCommit` (a successful poll, a commit, a tensor copy or an mbarrier arrival), `exit_not_sync`,
and `take_noUb_of`: the role-independent pieces of `Common/RoleLane.lean`, split out so
`Common/*Lane.lean` can import `Common/RoleLane.lean` privately without leaking `Common/Roles.lean`
into every role's exports. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {f : Event}

/-- A successful poll, a commit, a tensor copy or an mbarrier arrival. -/
@[expose]
def PollCommitK (K : Kind) : Prop :=
  (∃ l q a sc, K = .wait l q true a sc) ∨ (∃ s, K = .tc (.commit s)) ∨
    (∃ a s, K = .tensorIssue a s) ∨ ∃ l tx c r sc, K = .arrive l tx c r sc

/-- An event of `PollCommitK`. -/
@[expose]
def PollCommit (f : Event) : Prop := PollCommitK f.kind

/-- An exit synchronizes nothing. -/
theorem exit_not_sync (hx : f.kind = .exit) (hk : PollCommit f) : False := by
  unfold PollCommit PollCommitK at hk
  rw [hx] at hk
  simp at hk

/-- An element of a prefix of `X.tr g` occurs at some index in `X.tr g`. -/
theorem get_of_mem_take {k : Nat} (hf : f ∈ (X.tr g).take k) : ∃ j, X.get (g, j) = some f := by
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  exact ⟨j, by show (X.tr g)[j]? = some f; rw [← List.getElem?_take_of_lt hjk,
    List.getElem?_eq_getElem hj, hfj]⟩

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last),
so a class of undefined behaviour counts none. -/
theorem take_noUb_of {c : Event → Bool} (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl)
    {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP c = 0 := by
  refine List.countP_eq_zero.mpr fun f hf hcl => ?_
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hget : X.get (g, j) = some f := by
    show (X.tr g)[j]? = some f
    rw [← List.getElem?_take_of_lt hjk, List.getElem?_eq_getElem hj, hfj]
  obtain ⟨fl, hfl⟩ := hc f hcl
  obtain ⟨pc, kd⟩ := f
  simp only at hfl
  subst hfl
  have := ub_last hX hget he
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

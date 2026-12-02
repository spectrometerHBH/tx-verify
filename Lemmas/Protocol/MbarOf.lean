-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Data.Events

@[expose] public section

namespace PTX.Frame

/-- **The mbarrier objects an event names** (`UsesMbar` read off the event): an arrive's, a
linear copy's completion object, a `cp.async.mbarrier.arrive`'s, a target of a `tcgen05.commit`,
a poll's, an invalidation's, a tensor load's, the object of a target CTA of a cluster launch
control request, an initialization's. -/
def MbarOf : Event → Loc → Prop
  | ⟨_, .arrive m' _ _ _ _⟩, m | ⟨_, .asyncArrive m' _⟩, m | ⟨_, .wait m' _ _ _ _⟩, m
  | ⟨_, .mbInval m'⟩, m | ⟨_, .mbInit m' _⟩, m => m = m'
  | ⟨_, .copy s⟩, m => s.completion = .mbarrier m
  | ⟨_, .tc (.commit s)⟩, m => ∃ rank, TcCommit.target s rank = some m
  | ⟨_, .tensorIssue _ s⟩, m => s.mbar = m
  | ⟨_, .clcIssue s targets⟩, m => ∃ c ∈ targets, m = { s.mbar with cta := c }
  | _, _ => False

/-- **Every use of an mbarrier names it at its event** (`MbarOf`). -/
theorem usesMbar_mbarOf {X : Execution} {i : EvId} {m : Loc} (h : X.UsesMbar i m) :
    ∃ e, X.get i = some e ∧ MbarOf e m := by
  rcases h with ⟨tx, c, r, sc, pc, he⟩ | ⟨s, ⟨pc, he⟩, hc⟩ | ⟨n, pc, he⟩ |
    ⟨s, rank, ⟨pc, he⟩, ht⟩ | ⟨pc, q, ok, acq, sc, he⟩ | ⟨pc, he⟩ | ⟨addr, s, ⟨pc, he⟩, hm⟩ |
    ⟨s, targets, c, ⟨pc, he⟩, hc, hm⟩ | ⟨c, pc, he⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact hc⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact ⟨rank, ht⟩⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact hm⟩
  · exact ⟨_, he, by simp only [MbarOf]; exact ⟨c, hc, hm⟩⟩
  · exact ⟨_, he, by simp only [MbarOf]⟩

end PTX.Frame

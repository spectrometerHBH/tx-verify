-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Kernel.Progress.Blocked
public import Lemmas.V5.Frame

@[expose] public section

/-! # The blocking part of a thread's last event (V5)

`Lemmas/Kernel/Progress/Blocked.lean` is already free of `Lemmas.Flow` and of any site machine:
its wait classes and case splits speak of executions only. This module re-exports them into
`PTX.V5.Progress` (`ClusterWait`, `RegWait`, `TmemWait`, `BarWait`, `TcWait`, `ArriveWait`,
`BulkWait`, `TmemOpen`, `PublishWait`, `thread_cases`, `tmemWait_cases`, ...) and adds the case
split of a V5 pending thread (`pending_cases`): its last event is released, or it is blocked by
one of the wait classes, where a blocked paired Tensor Memory operation is split further
(`pending_cases_tmem`). -/

namespace PTX.V5.Progress

open PTX

export PTX.Sched (LastNotReady ClusterWait RegWait TmemWait BarWait TcWait ArriveWait BulkWait
  warpLane_lt tc_ready_of_done thread_cases TmemOpen PublishWait tmemWait_cases)

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The cases of a V5 pending thread**: its last event is released, or it blocks in one of the
wait classes, for a thread whose last event is not a `cp.async.wait_group` (`hna`). -/
theorem pending_cases (hX : Consistent L K A mem0 X) (hp : Frame.Pending L X g)
    (hna : ∀ pc n, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .asyncWait n⟩) :
    Step.Released L X g ∨ ClusterWait L X g ∨ RegWait L X g ∨ TmemWait L X g ∨ BarWait L X g ∨
      TcWait L X g ∨ ArriveWait L X g ∨ BulkWait L X g := by
  by_cases hr : Step.Released L X g
  · exact .inl hr
  · exact .inr (thread_cases hX hp.1 hna hr)

/-- **The cases of a V5 pending thread**, with a blocked paired Tensor Memory operation split
into one that cannot return yet (`TmemOpen`) and an allocation waiting for its warp's address
store (`PublishWait`). -/
theorem pending_cases_tmem (hX : Consistent L K A mem0 X) (hp : Frame.Pending L X g)
    (hna : ∀ pc n, X.get (g, (X.tr g).length - 1) ≠ some ⟨pc, .asyncWait n⟩) :
    Step.Released L X g ∨ ClusterWait L X g ∨ RegWait L X g ∨ TmemOpen L X g ∨
      PublishWait L X g ∨ BarWait L X g ∨ TcWait L X g ∨ ArriveWait L X g ∨
      BulkWait L X g := by
  rcases pending_cases hX hp hna with h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rcases tmemWait_cases hX h with h' | h'
    · exact .inr (.inr (.inr (.inl h')))
    · exact .inr (.inr (.inr (.inr (.inl h'))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

end

end PTX.V5.Progress

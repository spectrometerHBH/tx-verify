-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexRecvVal
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Rows
public import Lemmas.Exec.Quiet.StoreDrain
import Lemmas.V5.NotEvent
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Lemmas.Exec.Order.Order
import Lemmas.Hw.Tensor.TensorCompleteConsistentRead
import Lemmas.Hw.Tensor.TensorCopy
import Lemmas.Kernel.ElectSource
import Lemmas.V5.Domain.Ops

section

section

-- domain: consistent
public section

/-! # The collectives of warp 4: after a blocking event

`mmaCls`: the `CollCls` of the lanes of warp 4 (`Common/CollMma.lean` has its facts). -/

/-! # The collectives of warp 4 (the MMA warp)

`mmaCls`: the `CollCls` of the lanes of warp 4: four collectives, the startup's shuffles at pcs
6 and 9, the head's shuffle at pc 1843 and the election at pc 1853, the MMA code's first site,
which no later site returns to (`succ_ne_elect`). A lane that loses the election walks into the
idle code. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The lanes of warp 4. -/
@[expose]
def MmaLane (L : Launch) (y : Nat) : Prop := y < L.threads ∧ warpOf L y = 4

theorem collList_four : collList 4 = [6, 9, 1843, 1853] := by decide

theorem ncW_four (pc : Nat) : ncW 4 pc = (if 6 < pc then 1 else 0) + (if 9 < pc then 1 else 0) +
    (if 1843 < pc then 1 else 0) + (if 1853 < pc then 1 else 0) := by
  unfold ncW
  rw [collList_four]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  repeat' split
  all_goals simp_all

/-- The slots of warp 4's collectives. -/
@[expose]
def mmaSlot (n : Nat) : Nat :=
  if n < 2 then (([6, 9] : List Nat)[n]?).getD 0 + 2 else if n = 2 then 101 else 103

/-- No successor of the MMA code is at its election. -/
theorem succ_ne_elect {d d' : Mma.D} {e : Event}
    (h : Mma.succ P L x d e = some (some d')) : d'.site ≠ .elect := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases s <;> simp only [Mma.succ, Mma.afterTopk, Mma.lensD, Mma.leadNext, Mma.loopEntry,
    Mma.loopEnd, Mma.ncWord, Mma.poll] at h <;> (repeat' split at h) <;>
    first | (simp at h; subst h; simp) | simp_all

theorem mma_pc_cases (s : Mma.Site) : (s = .elect ∧ s.pc = 1853) ∨
    (s ≠ .elect ∧ 1853 < s.pc ∧ (s.pc ≤ 2160 ∨ 2596 ≤ s.pc)) := by
  cases s <;> simp [Mma.Site.pc] <;> first
    | omega
    | (rename_i k; have := k.isLt; split_ifs <;> omega)
    | (rename_i i; have := idle_pc_ge i; omega)

theorem mma_succ_ne {d : Mma.D} {e : Event} (hev : Mma.Ev L x d e)
    (hb : ¬ V5.Progress.Unblocking e.kind) : Mma.succ P L x d e ≠ none := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases s <;> simp only [Mma.EvK] at hk <;> first
    | (simp [Mma.succ]; done)
    | (exfalso; apply hb
       try simp only [Mma.PollEv] at hk
       first
        | (rw [hk]; simp [V5.Progress.Unblocking])
        | (rcases hk with ⟨a, hk⟩ | ⟨f, hk⟩ <;> rw [hk] <;> simp [V5.Progress.Unblocking])
        | (rcases hk with ⟨a, b, hk⟩ | ⟨f, hk⟩ <;> rw [hk] <;> simp [V5.Progress.Unblocking])
        | (obtain ⟨f, hk⟩ := hk; rw [hk]; simp [V5.Progress.Unblocking]))

/-- The state of the MMA code. -/
abbrev mmaS (P : Params) (L : Launch) (x : Nat) (d : Mma.D) (n : Cls → Nat) : (thread P L x).D :=
  (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)

theorem pc_mma (d : Mma.D) (n : Cls → Nat) : (thread P L x).pc (mmaS P L x d n) = d.site.pc :=
  rfl

theorem ncT_four (hw : warpOf L x = 4) (σ : (thread P L x).D) : ncT P L x σ =
    (if 6 < (thread P L x).pc σ then 1 else 0) + (if 9 < (thread P L x).pc σ then 1 else 0) +
      (if 1843 < (thread P L x).pc σ then 1 else 0) +
      (if 1853 < (thread P L x).pc σ then 1 else 0) := by
  unfold ncT
  rw [hw, ncW_four]

theorem ncT_mma (hw : warpOf L x = 4) (d : Mma.D) (n : Cls → Nat) :
    ncT P L x (mmaS P L x d n) = if d.site = .elect then 3 else 4 := by
  rw [ncT_four hw, pc_mma]
  rcases mma_pc_cases d.site with ⟨h, hp⟩ | ⟨h, hp, -⟩
  · rw [hp]
    simp only [h, ite_true]
    norm_num
  · simp only [h, ite_false, show 6 < d.site.pc by omega, show 9 < d.site.pc by omega,
      show 1843 < d.site.pc by omega, hp, ite_true]

theorem mma_coll (d : Mma.D) (n : Cls → Nat) :
    (thread P L x).pc (mmaS P L x d n) ∈ collPcs ↔ d.site = .elect := by
  rw [pc_mma]
  rcases mma_pc_cases d.site with ⟨h, hp⟩ | ⟨h, hp, hq⟩
  · exact ⟨fun _ => h, fun _ => by rw [hp]; simp [collPcs]⟩
  · simp only [h, iff_false]
    intro hc
    simp only [collPcs, List.mem_cons, List.not_mem_nil, or_false] at hc
    omega

theorem ncT_four_late (hw : warpOf L x = 4) {σ : (thread P L x).D}
    (h : 2596 ≤ (thread P L x).pc σ) : ncT P L x σ = 4 := by
  rw [ncT_four hw]
  simp only [show 6 < (thread P L x).pc σ by omega, show 9 < (thread P L x).pc σ by omega,
    show 1843 < (thread P L x).pc σ by omega, show 1853 < (thread P L x).pc σ by omega,
    ite_true]

/-- **A state of a lane of warp 4.** -/
theorem mmaw_state (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 4) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
    (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n) ∧ (s = .smr ∨ s = .hsh)) ∨
    (∃ d n, σ = mmaS P L x d n) ∨
      ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d⟩⟩, n) := by
  rcases wg1_cls hFw hx (by omega) hσ with h | h | ⟨i, d, n, rfl, hok⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases i
    · exact .inr (.inr (.inl ⟨d, n, rfl⟩))
    · simp [subOk, hw] at hok
    · simp [subOk, hw] at hok
    · exact .inr (.inr (.inr ⟨d, n, rfl⟩))

/-- **After a step of the MMA code** the lane is in the MMA code past its election, or in the
idle code. -/
theorem mmaw_after (hw : warpOf L x = 4) {d : Mma.D} {n : Cls → Nat} {e : Event}
    {σ' : (thread P L x).D} (hn : (thread P L x).next (mmaS P L x d n) e = some (some σ')) :
    Mma.succ P L x d e ≠ none ∧ 1853 < (thread P L x).pc σ' ∧
      ((thread P L x).pc σ' ≤ 2160 ∨ 2596 ≤ (thread P L x).pc σ') := by
  rw [next_sub] at hn
  have hs : (subFrag P L x .mma).next d e = Mma.succ P L x d e := rfl
  rcases hsu : Mma.succ P L x d e with _ | _ | d'
  · rw [hs, hsu] at hn; cases hn
  · rw [hs, hsu] at hn; cases hn
  · rw [hs, hsu] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    refine ⟨by simp, ?_⟩
    by_cases hl : d'.site = .leave (idleFirst P L x)
    · rw [SiteFacts.backEnter_some (p := Wg1.Site.idle)
        (by show subBack P L x .mma d' = some Wg1.Site.idle; simp [subBack, hl]),
        enterTable_some (gate_idle ⟨by omega, by omega⟩)]
      have := pc_idleLate (P := P) (L := L) (x := x) (idleFirst P L x) (V5.SiteMachine.bump cls n e)
      exact ⟨lt_of_lt_of_le (by norm_num) this, .inr this⟩
    · rw [SiteFacts.backEnter_none (by
        show subBack P L x .mma d' = none
        simp only [subBack]; cases hs : d'.site <;> simp [hs] at hl ⊢; exact hl)]
      have hne := succ_ne_elect hsu
      rcases mma_pc_cases d'.site with ⟨h, -⟩ | ⟨-, h1, h2⟩
      · exact absurd h hne
      · exact ⟨h1, h2⟩

theorem ncT_four_gt (hw : warpOf L x = 4) {σ : (thread P L x).D}
    (h : 1853 < (thread P L x).pc σ) : ncT P L x σ = 4 := by
  rw [ncT_four hw]
  simp only [show 6 < (thread P L x).pc σ by omega, show 9 < (thread P L x).pc σ by omega,
    show 1843 < (thread P L x).pc σ by omega, h, ite_true]

/-- **A step of a lane of warp 4 keeps the pc count.** -/
theorem mmaw_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 4)
    {k : Nat} {σ σ' : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hn : (thread P L x).next σ e = some (some σ')) :
    ncT P L x σ' = ncT P L x σ + if (thread P L x).pc σ ∈ collPcs then 1 else 0 := by
  rcases mmaw_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · exact startup_nc_step hp hX hFw hub hx he hσ hn
  · rcases hs with rfl | rfl
    · rw [smr_next hn, ncT_headS (by omega) (.inl rfl), ncT_headS (by omega) (.inr rfl), pc_smr]
      simp [collPcs]
    · rw [(hsh_next hp hX hFw (noUbBefore_of_noUb hub) hx (by omega) he hσ hn).1 hw,
        ncT_headS (by omega) (.inr rfl), pc_hsh]
      show ncT P L x (mmaS P L x Mma.init _) = _
      rw [ncT_mma hw]
      simp [collPcs, Mma.init]
  · obtain ⟨-, h1, h2⟩ := mmaw_after hw hn
    rw [ncT_four_gt hw h1, ncT_mma hw]
    by_cases hel : d.site = .elect
    · have hc := (mma_coll (P := P) (L := L) (x := x) d n).mpr hel
      simp only [hc, ite_true]
      simp only [hel, ite_true]
    · have hc : d.site.pc ∉ collPcs := fun h =>
        hel ((mma_coll (P := P) (L := L) (x := x) d n).mp h)
      simp [hc, hel]
  · obtain ⟨d', rfl⟩ := idleD_next hn
    have h1 : 2596 ≤ (thread P L x).pc (idleS P L x d n) := pc_idleLate d n
    have h2 : 2596 ≤ (thread P L x).pc (idleS P L x d' (V5.SiteMachine.bump cls n e)) :=
      pc_idleLate d' _
    have h3 : IdleSite.pc d ∉ collPcs := fun h =>
      absurd (lt_of_le_of_lt h1 (collPcs_lt _ h)) (by norm_num)
    rw [ncT_four_late hw h1, ncT_four_late hw h2]
    simp [h3]

/-- **The pc of a collective state of warp 4 is one of the list.** -/
theorem mmaw_reach (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 4) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : (thread P L x).pc σ ∈ collPcs) :
    (thread P L x).pc σ ∈ ([6, 9, 1843, 1853] : List Nat) := by
  rcases mmaw_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · rw [pc_startup] at hc ⊢
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc
    rw [hj]; fin_cases j <;> simp [Startup.Site.pc]
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc; simp [collPcs] at hc
    · rw [pc_hsh]; simp
  · have := (mma_coll d n).mp hc
    rw [pc_mma, this]
    simp [Mma.Site.pc]
  · have := collPcs_lt _ hc
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

theorem mmaw_at (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 4) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    CollAt P L x σ ↔
      ([6, 9, 1843, 1853] : List Nat)[ncT P L x σ]? = some ((thread P L x).pc σ) := by
  rw [collAt_iff]
  unfold ncT
  rw [hw, ← collList_four, getElem_ncW_coll, collList_four]
  refine ⟨mmaw_reach hFw hx hw hσ, fun h => ?_⟩
  generalize (thread P L x).pc σ = p at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem mmaw_time_at (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 4) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : CollAt P L x σ) : time P L x σ = mmaSlot (ncT P L x σ) := by
  have hc' := collAt_iff.mp hc
  rcases mmaw_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    show Startup.time d = _
    rw [Startup.time_of_ne (by rw [hj]; simp), ncT_four hw, pc_startup, hj]
    fin_cases j <;> simp [Startup.Site.pc, mmaSlot]
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc'; simp [collPcs] at hc'
    · rw [ncT_headS (by omega) (.inr rfl)]
      simp [time, fragTime, wg1Time, Wg1.time, roleBase, mmaSlot]
  · have hel := (mma_coll d n).mp hc'
    rw [ncT_mma hw]
    simp only [hel, ite_true]
    have h0 : Mma.time d = 0 := by
      unfold Mma.time Mma.place
      rw [hel]
      simp [Mma.Site.ord, Mma.Site.inLoop]
    show idleBase + Mma.time d = _
    rw [h0]
    simp [idleBase, roleBase, mmaSlot]
  · have := collPcs_lt _ hc'
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

theorem mmaw_time_lt (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 4) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : ¬ CollAt P L x σ) {n : Nat}
    (hn : (([6, 9, 1843, 1853] : List Nat)[n]?).isSome = true) (hle : ncT P L x σ ≤ n) :
    time P L x σ < mmaSlot n := by
  have hn4 : n < 4 := by
    by_contra h
    have : ([6, 9, 1843, 1853] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  rcases mmaw_state hFw hx hw hσ with ⟨d, n0, rfl, hW, hxd⟩ | ⟨s, n0, rfl, hs⟩ | ⟨d, n0, rfl⟩ |
    ⟨d, n0, rfl⟩
  · have hc' : (thread P L x).pc (.inl d, n0) ∉ collPcs := fun h => hc (collAt_iff.mpr h)
    have h6 : (thread P L x).pc (.inl d, n0) ≠ 6 := fun h => hc' (h ▸ by decide)
    have h9 : (thread P L x).pc (.inl d, n0) ≠ 9 := fun h => hc' (h ▸ by decide)
    have ht : Startup.time d ≤ d.site.pc + 2 := Startup.time_le d
    have hlt := Startup.time_lt hxd
    rw [pc_startup] at h6 h9
    rw [ncT_four hw, pc_startup] at hle
    show Startup.time d < _
    interval_cases n <;> simp only [mmaSlot] <;> simp <;> split_ifs at hle <;> omega
  · rcases hs with rfl | rfl
    · rw [ncT_headS (by omega) (.inl rfl)] at hle
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;>
        simp [time, fragTime, wg1Time, Wg1.time, roleBase, mmaSlot]
    · exact absurd (collAt_iff.mpr (by rw [pc_hsh]; simp [collPcs])) hc
  · by_cases hel : d.site = .elect
    · exact absurd (collAt_iff.mpr ((mma_coll d n0).mpr hel)) hc
    · have := ncT_mma (P := P) (L := L) hw d n0
      simp only [hel, ↓reduceIte] at this
      rw [this] at hle
      omega
  · rw [ncT_four_late hw (pc_idleLate d n0)] at hle
    omega

theorem mmaw_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : warpOf L x = 4) {k pc : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) {n : Nat}
    (hn : (([6, 9, 1843, 1853] : List Nat)[n]?).isSome = true) : n < ncT P L x σ := by
  have hn4 : n < 4 := by
    by_contra h
    have : ([6, 9, 1843, 1853] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  have hpc := thread_event_pc hp hX he hσ
    (fun f h => by cases h)
  have h3 := exit_event_pc hX he
  rw [ncT_four hw, ← hpc, h3]
  simp only [show 6 < 3611 by omega, show 9 < 3611 by omega, show 1843 < 3611 by omega,
    show 1853 < 3611 by omega, ite_true]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **A lane of warp 4 at its head's shuffle has made its register request.** -/
theorem mmaw_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 4)
    {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x (X.tr x).length = some (some σ))
    (hc : CollAt P L x σ) (hn : ncT P L x σ = 2) :
    ∃ j pc inc n i, X.get (x, j) = some ⟨pc, .setMaxReg inc n i⟩ := by
  have hc' := collAt_iff.mp hc
  rcases mmaw_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    rw [ncT_four hw, pc_startup, hj] at hn
    fin_cases j <;> simp [Startup.Site.pc] at hn
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc'; simp [collPcs] at hc'
    · exact hsh_req hp hX hFw hub hx hσ
  · have := ncT_mma (P := P) (L := L) hw d n
    split_ifs at this <;> omega
  · have h1 : 2596 ≤ (thread P L x).pc (idleS P L x d n) := pc_idleLate d n
    exact absurd (lt_of_le_of_lt h1 (collPcs_lt _ hc')) (by norm_num)

/-- **After a blocking event of a lane of warp 4** the machine runs on, at no collective, or
(after its `setmaxnreg`) at the head's shuffle, at which every lane of the warp that is at it has
made its request. -/
theorem mmaw_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 4)
    {k : Nat} {σ : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' ∨ ((∃ inc n i, e.kind = .setMaxReg inc n i) ∧
        ∀ y σy, MmaLane L y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          ncT P L y σy = ncT P L x σ' → ∃ j pc inc n i,
            X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  rcases mmaw_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · obtain ⟨h1, h2⟩ := startup_last hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' h => .inl fun hc => h2 σ' h (collAt_iff.mp hc)⟩
  · exact head_last hp hX hFw hub (by omega) (fun y => MmaLane L y) he hs hσ hb
      fun y σy hy hσy hcy hny => mmaw_req hp hX hFw hub hy.1 hy.2 hσy hcy hny
  · obtain ⟨σ0, hσ0, -, hi, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    have hev' : Mma.Ev L x d e := hev
    refine ⟨?_, fun σ' hn => .inl fun hc => ?_⟩
    · rw [next_sub]
      have hs : (subFrag P L x .mma).next d e = Mma.succ P L x d e := rfl
      rw [hs]
      rcases hsu : Mma.succ P L x d e with _ | _ | d'
      · exact absurd hsu (mma_succ_ne hev' hb)
      · simp
      · simp
    · obtain ⟨-, h1, h2⟩ := mmaw_after hw hn
      have h3 := collAt_iff.mp hc
      generalize (thread P L x).pc σ' = p at h1 h2 h3
      simp only [collPcs, List.mem_cons, List.not_mem_nil, or_false] at h3
      omega
  · obtain ⟨σ0, hσ0, -, hi, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    obtain ⟨h1, h2⟩ := idleD_blocking hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' hn => .inl fun hc =>
      absurd (lt_of_le_of_lt (h2 σ' hn) (collPcs_lt _ (collAt_iff.mp hc))) (by norm_num)⟩

/-- **The collectives of the lanes of warp 4.** -/
@[expose]
def mmaCls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hub : ¬ HasUb X) : CollCls P L X (MmaLane L) (collS P L) where
  cn n := ([6, 9, 1843, 1853] : List Nat)[n]?
  slot := mmaSlot
  nc := ncT P L
  count := fun {y k σ} hA hσ =>
    ncT_count hp hX hub (x := y) (fun {_ _ _ _} he hσ' hn =>
      mmaw_step hp hX hFw hub hA.1 hA.2 he hσ' hn) k σ hσ
  at_ := fun {y k σ} hA hσ => mmaw_at hFw hA.1 hA.2 hσ
  isP := fun hA hσ he hc => coll_isP hp hX hσ he hc
  slot_mono := fun {a b} hab hb => by
    have : b < 4 := by
      by_contra h
      have : ([6, 9, 1843, 1853] : List Nat)[b]? = none := List.getElem?_eq_none (by simp; omega)
      simp [this] at hb
    interval_cases b <;> interval_cases a <;> simp [mmaSlot]
  time_at := fun hA hσ hc => mmaw_time_at hFw hA.1 hA.2 hσ hc
  time_lt := fun hA hσ hc n hn hle => mmaw_time_lt hFw hA.1 hA.2 hσ hc hn hle
  static := fun {y z k k' σ σ'} hA hB hσ hσ' hc hc' hn => by
    have h1 := (mmaw_at hFw hA.1 hA.2 hσ).mp hc
    have h2 := (mmaw_at hFw hB.1 hB.2 hσ').mp hc'
    have hn' : ncT P L y σ = ncT P L z σ' := hn
    rw [hn', h2] at h1
    have := Option.some.inj h1
    show pcShape _ = pcShape _
    rw [this]
  exit := fun {y k pc σ} hA hσ he n hn => mmaw_exit hp hX hA.2 hσ he hn
  last := fun {y k σ e} hA he hσ hb =>
    ⟨(mmaw_last hp hX hFw hub hA.1 hA.2 he hσ hb).1,
      fun σ' h => ((mmaw_last hp hX hFw hub hA.1 hA.2 he hσ hb).2 σ' h).imp_right .inl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of warp 5: after a blocking event

`tmaCls`: the `CollCls` of the lanes of warp 5 (`Common/CollTma.lean` has its facts). -/

/-! # The collectives of warp 5 (the TMA warp)

`tmaCls`: the `CollCls` of the lanes of warp 5: four collectives, the startup's shuffles at pcs
6 and 9, the head's shuffle at pc 1843 and the election at pc 2165, the TMA code's first site,
which no later site returns to (`succ_ne_elect`). A lane that loses the election walks into the
idle code. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The lanes of warp 5. -/
@[expose]
def TmaLane (L : Launch) (y : Nat) : Prop := y < L.threads ∧ warpOf L y = 5

theorem collList_five : collList 5 = [6, 9, 1843, 2165] := by decide

theorem ncW_five (pc : Nat) : ncW 5 pc = (if 6 < pc then 1 else 0) + (if 9 < pc then 1 else 0) +
    (if 1843 < pc then 1 else 0) + (if 2165 < pc then 1 else 0) := by
  unfold ncW
  rw [collList_five]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  repeat' split
  all_goals simp_all

/-- The slots of warp 5's collectives. -/
@[expose]
def tmaSlot (n : Nat) : Nat :=
  if n < 2 then (([6, 9] : List Nat)[n]?).getD 0 + 2 else if n = 2 then 101 else 132

/-- No successor of the TMA code is at its election. -/
theorem tma_succ_ne_elect {d d' : Tma.D} {e : Event}
    (h : Tma.succ P L x d e = some (some d')) : d'.site ≠ .elect := by
  obtain ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  cases s <;> simp only [Tma.succ, Tma.afterTopk, Tma.lensD, Tma.leadNext, Tma.loopEntry,
    Tma.loopEnd, Tma.ncWord, Tma.word32, Tma.rdAny, Tma.afterQuad, Tma.poll, Tma.electNext,
    Tma.afterCoord,
    Tma.afterGather] at h <;>
    (repeat' split at h) <;> first | (simp at h; subst h; simp) | simp_all

theorem tma_pc_cases (s : Tma.Site) : (s = .elect ∧ s.pc = 2165) ∨
    (s ≠ .elect ∧ 2165 < s.pc ∧ (s.pc ≤ 2330 ∨ 2596 ≤ s.pc)) := by
  cases s <;> simp [Tma.Site.pc] <;> first
    | omega
    | (rename_i k; have := k.isLt; split_ifs <;> omega)
    | (rename_i k; have := k.isLt; simp only [Tma.coordPc]; split_ifs <;> omega)
    | (rename_i i; have := idle_pc_ge i; omega)

theorem tma_succ_ne {d : Tma.D} {e : Event} (hev : Tma.Ev L x d e)
    (hb : ¬ V5.Progress.Unblocking e.kind) : Tma.succ P L x d e ≠ none := by
  obtain ⟨-, hk⟩ := hev
  obtain ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  cases s <;> simp only [Tma.EvK] at hk <;> first
    | (simp [Tma.succ]; done)
    | (exfalso; apply hb
       try simp only [Tma.Poll, RdAt] at hk
       first
        | (rw [hk]; simp [V5.Progress.Unblocking])
        | (rcases hk with ⟨a, hk⟩ | ⟨f, hk⟩ <;> rw [hk] <;> simp [V5.Progress.Unblocking])
        | (rcases hk with ⟨a, b, hk⟩ | ⟨f, hk⟩ <;> rw [hk] <;> simp [V5.Progress.Unblocking])
        | (rcases hk with ⟨a, b, hk, -⟩ | ⟨f, hk⟩ <;> rw [hk] <;> simp [V5.Progress.Unblocking]))

/-- The state of the TMA code. -/
abbrev tmaS (P : Params) (L : Launch) (x : Nat) (d : Tma.D) (n : Cls → Nat) : (thread P L x).D :=
  (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)

theorem pc_tma (d : Tma.D) (n : Cls → Nat) : (thread P L x).pc (tmaS P L x d n) = d.site.pc :=
  rfl

theorem ncT_five (hw : warpOf L x = 5) (σ : (thread P L x).D) : ncT P L x σ =
    (if 6 < (thread P L x).pc σ then 1 else 0) + (if 9 < (thread P L x).pc σ then 1 else 0) +
      (if 1843 < (thread P L x).pc σ then 1 else 0) +
      (if 2165 < (thread P L x).pc σ then 1 else 0) := by
  unfold ncT
  rw [hw, ncW_five]

theorem ncT_tma (hw : warpOf L x = 5) (d : Tma.D) (n : Cls → Nat) :
    ncT P L x (tmaS P L x d n) = if d.site = .elect then 3 else 4 := by
  rw [ncT_five hw, pc_tma]
  rcases tma_pc_cases d.site with ⟨h, hp⟩ | ⟨h, hp, -⟩
  · rw [hp]
    simp only [h, ite_true]
    norm_num
  · simp only [h, ite_false, show 6 < d.site.pc by omega, show 9 < d.site.pc by omega,
      show 1843 < d.site.pc by omega, hp, ite_true]

theorem tma_coll (d : Tma.D) (n : Cls → Nat) :
    (thread P L x).pc (tmaS P L x d n) ∈ collPcs ↔ d.site = .elect := by
  rw [pc_tma]
  rcases tma_pc_cases d.site with ⟨h, hp⟩ | ⟨h, hp, hq⟩
  · exact ⟨fun _ => h, fun _ => by rw [hp]; simp [collPcs]⟩
  · simp only [h, iff_false]
    intro hc
    simp only [collPcs, List.mem_cons, List.not_mem_nil, or_false] at hc
    omega

theorem ncT_five_late (hw : warpOf L x = 5) {σ : (thread P L x).D}
    (h : 2596 ≤ (thread P L x).pc σ) : ncT P L x σ = 4 := by
  rw [ncT_five hw]
  simp only [show 6 < (thread P L x).pc σ by omega, show 9 < (thread P L x).pc σ by omega,
    show 1843 < (thread P L x).pc σ by omega, show 2165 < (thread P L x).pc σ by omega,
    ite_true]

/-- **A state of a lane of warp 5.** -/
theorem tmaw_state (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 5) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
    (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n) ∧ (s = .smr ∨ s = .hsh)) ∨
    (∃ d n, σ = tmaS P L x d n) ∨
      ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d⟩⟩, n) := by
  rcases wg1_cls hFw hx (by omega) hσ with h | h | ⟨i, d, n, rfl, hok⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases i
    · simp [subOk, hw] at hok
    · exact .inr (.inr (.inl ⟨d, n, rfl⟩))
    · simp [subOk, hw] at hok
    · exact .inr (.inr (.inr ⟨d, n, rfl⟩))

/-- **After a step of the TMA code** the lane is in the TMA code past its election, or in the
idle code. -/
theorem tmaw_after (hw : warpOf L x = 5) {d : Tma.D} {n : Cls → Nat} {e : Event}
    {σ' : (thread P L x).D} (hn : (thread P L x).next (tmaS P L x d n) e = some (some σ')) :
    Tma.succ P L x d e ≠ none ∧ 2165 < (thread P L x).pc σ' ∧
      ((thread P L x).pc σ' ≤ 2330 ∨ 2596 ≤ (thread P L x).pc σ') := by
  rw [next_sub] at hn
  have hs : (subFrag P L x .tma).next d e = Tma.succ P L x d e := rfl
  rcases hsu : Tma.succ P L x d e with _ | _ | d'
  · rw [hs, hsu] at hn; cases hn
  · rw [hs, hsu] at hn; cases hn
  · rw [hs, hsu] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    refine ⟨by simp, ?_⟩
    by_cases hl : d'.site = .leave (idleFirst P L x)
    · rw [SiteFacts.backEnter_some (p := Wg1.Site.idle)
        (by show subBack P L x .tma d' = some Wg1.Site.idle; simp [subBack, hl]),
        enterTable_some (gate_idle ⟨by omega, by omega⟩)]
      have := pc_idleLate (P := P) (L := L) (x := x) (idleFirst P L x) (V5.SiteMachine.bump cls n e)
      exact ⟨lt_of_lt_of_le (by norm_num) this, .inr this⟩
    · rw [SiteFacts.backEnter_none (by
        show subBack P L x .tma d' = none
        simp only [subBack]; cases hs : d'.site <;> simp [hs] at hl ⊢; exact hl)]
      have hne := tma_succ_ne_elect hsu
      rcases tma_pc_cases d'.site with ⟨h, -⟩ | ⟨-, h1, h2⟩
      · exact absurd h hne
      · exact ⟨h1, h2⟩

theorem ncT_five_gt (hw : warpOf L x = 5) {σ : (thread P L x).D}
    (h : 2165 < (thread P L x).pc σ) : ncT P L x σ = 4 := by
  rw [ncT_five hw]
  simp only [show 6 < (thread P L x).pc σ by omega, show 9 < (thread P L x).pc σ by omega,
    show 1843 < (thread P L x).pc σ by omega, h, ite_true]

/-- **A step of a lane of warp 5 keeps the pc count.** -/
theorem tmaw_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 5)
    {k : Nat} {σ σ' : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hn : (thread P L x).next σ e = some (some σ')) :
    ncT P L x σ' = ncT P L x σ + if (thread P L x).pc σ ∈ collPcs then 1 else 0 := by
  rcases tmaw_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · exact startup_nc_step hp hX hFw hub hx he hσ hn
  · rcases hs with rfl | rfl
    · rw [smr_next hn, ncT_headS (by omega) (.inl rfl), ncT_headS (by omega) (.inr rfl), pc_smr]
      simp [collPcs]
    · rw [(hsh_next hp hX hFw (noUbBefore_of_noUb hub) hx (by omega) he hσ hn).2.1 hw,
        ncT_headS (by omega) (.inr rfl), pc_hsh]
      show ncT P L x (tmaS P L x Tma.init _) = _
      rw [ncT_tma hw]
      simp [collPcs, Tma.init]
  · obtain ⟨-, h1, h2⟩ := tmaw_after hw hn
    rw [ncT_five_gt hw h1, ncT_tma hw]
    by_cases hel : d.site = .elect
    · have hc := (tma_coll (P := P) (L := L) (x := x) d n).mpr hel
      simp only [hc, ite_true]
      simp only [hel, ite_true]
    · have hc : d.site.pc ∉ collPcs := fun h =>
        hel ((tma_coll (P := P) (L := L) (x := x) d n).mp h)
      simp [hc, hel]
  · obtain ⟨d', rfl⟩ := idleD_next hn
    have h1 : 2596 ≤ (thread P L x).pc (idleS P L x d n) := pc_idleLate d n
    have h2 : 2596 ≤ (thread P L x).pc (idleS P L x d' (V5.SiteMachine.bump cls n e)) :=
      pc_idleLate d' _
    have h3 : IdleSite.pc d ∉ collPcs := fun h =>
      absurd (lt_of_le_of_lt h1 (collPcs_lt _ h)) (by norm_num)
    rw [ncT_five_late hw h1, ncT_five_late hw h2]
    simp [h3]

/-- **The pc of a collective state of warp 5 is one of the list.** -/
theorem tmaw_reach (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 5) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : (thread P L x).pc σ ∈ collPcs) :
    (thread P L x).pc σ ∈ ([6, 9, 1843, 2165] : List Nat) := by
  rcases tmaw_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · rw [pc_startup] at hc ⊢
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc
    rw [hj]; fin_cases j <;> simp [Startup.Site.pc]
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc; simp [collPcs] at hc
    · rw [pc_hsh]; simp
  · have := (tma_coll d n).mp hc
    rw [pc_tma, this]
    simp [Tma.Site.pc]
  · have := collPcs_lt _ hc
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

theorem tmaw_at (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 5) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    CollAt P L x σ ↔
      ([6, 9, 1843, 2165] : List Nat)[ncT P L x σ]? = some ((thread P L x).pc σ) := by
  rw [collAt_iff]
  unfold ncT
  rw [hw, ← collList_five, getElem_ncW_coll, collList_five]
  refine ⟨tmaw_reach hFw hx hw hσ, fun h => ?_⟩
  generalize (thread P L x).pc σ = p at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem tmaw_time_at (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 5) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : CollAt P L x σ) : time P L x σ = tmaSlot (ncT P L x σ) := by
  have hc' := collAt_iff.mp hc
  rcases tmaw_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    show Startup.time d = _
    rw [Startup.time_of_ne (by rw [hj]; simp), ncT_five hw, pc_startup, hj]
    fin_cases j <;> simp [Startup.Site.pc, tmaSlot]
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc'; simp [collPcs] at hc'
    · rw [ncT_headS (by omega) (.inr rfl)]
      simp [time, fragTime, wg1Time, Wg1.time, roleBase, tmaSlot]
  · have hel := (tma_coll d n).mp hc'
    rw [ncT_tma hw]
    simp only [hel, ite_true]
    have h0 : Tma.time d = 0 := by
      unfold Tma.time Tma.place
      rw [hel]
      simp [Tma.Site.ord, Tma.Site.inLoop]
    show idleBase + 29 + Tma.time d = _
    rw [h0]
    simp [idleBase, roleBase, tmaSlot]
  · have := collPcs_lt _ hc'
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

theorem tmaw_time_lt (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 5) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : ¬ CollAt P L x σ) {n : Nat}
    (hn : (([6, 9, 1843, 2165] : List Nat)[n]?).isSome = true) (hle : ncT P L x σ ≤ n) :
    time P L x σ < tmaSlot n := by
  have hn4 : n < 4 := by
    by_contra h
    have : ([6, 9, 1843, 2165] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  rcases tmaw_state hFw hx hw hσ with ⟨d, n0, rfl, hW, hxd⟩ | ⟨s, n0, rfl, hs⟩ | ⟨d, n0, rfl⟩ |
    ⟨d, n0, rfl⟩
  · have hc' : (thread P L x).pc (.inl d, n0) ∉ collPcs := fun h => hc (collAt_iff.mpr h)
    have h6 : (thread P L x).pc (.inl d, n0) ≠ 6 := fun h => hc' (h ▸ by decide)
    have h9 : (thread P L x).pc (.inl d, n0) ≠ 9 := fun h => hc' (h ▸ by decide)
    have ht : Startup.time d ≤ d.site.pc + 2 := Startup.time_le d
    have hlt := Startup.time_lt hxd
    rw [pc_startup] at h6 h9
    rw [ncT_five hw, pc_startup] at hle
    show Startup.time d < _
    interval_cases n <;> simp only [tmaSlot] <;> simp <;> split_ifs at hle <;> omega
  · rcases hs with rfl | rfl
    · rw [ncT_headS (by omega) (.inl rfl)] at hle
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;>
        simp [time, fragTime, wg1Time, Wg1.time, roleBase, tmaSlot]
    · exact absurd (collAt_iff.mpr (by rw [pc_hsh]; simp [collPcs])) hc
  · by_cases hel : d.site = .elect
    · exact absurd (collAt_iff.mpr ((tma_coll d n0).mpr hel)) hc
    · have := ncT_tma (P := P) (L := L) hw d n0
      simp only [hel, ↓reduceIte] at this
      rw [this] at hle
      omega
  · rw [ncT_five_late hw (pc_idleLate d n0)] at hle
    omega

theorem tmaw_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : warpOf L x = 5) {k pc : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) {n : Nat}
    (hn : (([6, 9, 1843, 2165] : List Nat)[n]?).isSome = true) : n < ncT P L x σ := by
  have hn4 : n < 4 := by
    by_contra h
    have : ([6, 9, 1843, 2165] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  have hpc := thread_event_pc hp hX he hσ
    (fun f h => by cases h)
  have h3 := exit_event_pc hX he
  rw [ncT_five hw, ← hpc, h3]
  simp only [show 6 < 3611 by omega, show 9 < 3611 by omega, show 1843 < 3611 by omega,
    show 2165 < 3611 by omega, ite_true]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **A lane of warp 5 at its head's shuffle has made its register request.** -/
theorem tmaw_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 5)
    {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x (X.tr x).length = some (some σ))
    (hc : CollAt P L x σ) (hn : ncT P L x σ = 2) :
    ∃ j pc inc n i, X.get (x, j) = some ⟨pc, .setMaxReg inc n i⟩ := by
  have hc' := collAt_iff.mp hc
  rcases tmaw_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    rw [ncT_five hw, pc_startup, hj] at hn
    fin_cases j <;> simp [Startup.Site.pc] at hn
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc'; simp [collPcs] at hc'
    · exact hsh_req hp hX hFw hub hx hσ
  · have := ncT_tma (P := P) (L := L) hw d n
    split_ifs at this <;> omega
  · have h1 : 2596 ≤ (thread P L x).pc (idleS P L x d n) := pc_idleLate d n
    exact absurd (lt_of_le_of_lt h1 (collPcs_lt _ hc')) (by norm_num)

/-- **After a blocking event of a lane of warp 5** the machine runs on, at no collective, or
(after its `setmaxnreg`) at the head's shuffle, at which every lane of the warp that is at it has
made its request. -/
theorem tmaw_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 5)
    {k : Nat} {σ : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' ∨ ((∃ inc n i, e.kind = .setMaxReg inc n i) ∧
        ∀ y σy, TmaLane L y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          ncT P L y σy = ncT P L x σ' → ∃ j pc inc n i,
            X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  rcases tmaw_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩ |
    ⟨d, n, rfl⟩
  · obtain ⟨h1, h2⟩ := startup_last hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' h => .inl fun hc => h2 σ' h (collAt_iff.mp hc)⟩
  · exact head_last hp hX hFw hub (by omega) (fun y => TmaLane L y) he hs hσ hb
      fun y σy hy hσy hcy hny => tmaw_req hp hX hFw hub hy.1 hy.2 hσy hcy hny
  · obtain ⟨σ0, hσ0, -, hi, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    have hev' : Tma.Ev L x d e := hev
    refine ⟨?_, fun σ' hn => .inl fun hc => ?_⟩
    · rw [next_sub]
      have hs : (subFrag P L x .tma).next d e = Tma.succ P L x d e := rfl
      rw [hs]
      rcases hsu : Tma.succ P L x d e with _ | _ | d'
      · exact absurd hsu (tma_succ_ne hev' hb)
      · simp
      · simp
    · obtain ⟨-, h1, h2⟩ := tmaw_after hw hn
      have h3 := collAt_iff.mp hc
      generalize (thread P L x).pc σ' = p at h1 h2 h3
      simp only [collPcs, List.mem_cons, List.not_mem_nil, or_false] at h3
      omega
  · obtain ⟨σ0, hσ0, -, hi, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    obtain ⟨h1, h2⟩ := idleD_blocking hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' hn => .inl fun hc =>
      absurd (lt_of_le_of_lt (h2 σ' hn) (collPcs_lt _ (collAt_iff.mp hc))) (by norm_num)⟩

/-- **The collectives of the lanes of warp 5.** -/
@[expose]
def tmaCls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hub : ¬ HasUb X) : CollCls P L X (TmaLane L) (collS P L) where
  cn n := ([6, 9, 1843, 2165] : List Nat)[n]?
  slot := tmaSlot
  nc := ncT P L
  count := fun {y k σ} hA hσ =>
    ncT_count hp hX hub (x := y) (fun {_ _ _ _} he hσ' hn =>
      tmaw_step hp hX hFw hub hA.1 hA.2 he hσ' hn) k σ hσ
  at_ := fun {y k σ} hA hσ => tmaw_at hFw hA.1 hA.2 hσ
  isP := fun hA hσ he hc => coll_isP hp hX hσ he hc
  slot_mono := fun {a b} hab hb => by
    have : b < 4 := by
      by_contra h
      have : ([6, 9, 1843, 2165] : List Nat)[b]? = none := List.getElem?_eq_none (by simp; omega)
      simp [this] at hb
    interval_cases b <;> interval_cases a <;> simp [tmaSlot]
  time_at := fun hA hσ hc => tmaw_time_at hFw hA.1 hA.2 hσ hc
  time_lt := fun hA hσ hc n hn hle => tmaw_time_lt hFw hA.1 hA.2 hσ hc hn hle
  static := fun {y z k k' σ σ'} hA hB hσ hσ' hc hc' hn => by
    have h1 := (tmaw_at hFw hA.1 hA.2 hσ).mp hc
    have h2 := (tmaw_at hFw hB.1 hB.2 hσ').mp hc'
    have hn' : ncT P L y σ = ncT P L z σ' := hn
    rw [hn', h2] at h1
    have := Option.some.inj h1
    show pcShape _ = pcShape _
    rw [this]
  exit := fun {y k pc σ} hA hσ he n hn => tmaw_exit hp hX hA.2 hσ he hn
  last := fun {y k σ e} hA he hσ hb =>
    ⟨(tmaw_last hp hX hFw hub hA.1 hA.2 he hσ hb).1,
      fun σ' h => ((tmaw_last hp hX hFw hub hA.1 hA.2 he hσ hb).2 σ' h).imp_right .inl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of warps 0 to 3

`w0Cls`: the `CollCls` of the lanes of warp `w < 4` of one CTA: the startup's collectives, and for
the warps 0 and 1 the four elections of the output chunks. The barrier of a chunk (named barrier
9 of the warpgroup) is followed by its election, so after it the lanes of the warp are at the
election having made their barrier of the same ordinal (`w0_last`, the barrier arm of `CollCls`;
`w0_obarCnt`: the barrier-9 events before the barrier of chunk `c` are `2 R + 2 + c`). -/

/-! # The times of the collectives of warps 0 to 3

The slots of warp `w`'s collectives in a CTA of `R` blocks: the startup's (`pc + 2`: shuffles at 6
and 9, the elections of warp 0 at 16 and 31), then the four output chunks' elections of the warps
0 and 1 at warpgroup 0's epilogue (`roleBase + wg0EpiBlk0 + stride * R + 7 + 38 c + 36`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **The slot of the `n`-th collective** of warp `w` in a CTA of `R` blocks. -/
@[expose]
def w0Slot (w R n : Nat) : Nat :=
  if n < 2 then (if n = 0 then 8 else 11)
  else if w = 0 ∧ n < 4 then (if n = 2 then 18 else 33)
  else roleBase + wg0EpiBlk0 + stride * R + (7 + 38 * (n - w0Base w)) + 36

theorem w0Slot_mono {w R a b : Nat} (hw : w < 4) (hab : a < b)
    (hb : ((collList w)[b]?).isSome = true) : w0Slot w R a < w0Slot w R b := by
  have hb' : b < (collList w).length := by
    by_contra h
    have := List.getElem?_eq_none (l := collList w) (i := b) (by omega)
    rw [this] at hb
    simp at hb
  interval_cases w <;>
    simp only [collList] at hb' <;> simp at hb' <;>
    interval_cases b <;> interval_cases a <;>
    simp [w0Slot, roleBase, wg0EpiBlk0, loopBase, w0Epi, wg0Org, stride, w0Base]

/-- **The time of a lane of warps 0 to 3 at a collective is its slot.** -/
theorem w0_time_at (hp : Pre P L m) (hFw : Follow P L X) (hub : ¬ HasUb X)
    (hx : x < L.threads) (hw : warpOf L x < 4) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) (hc : CollAt P L x σ) :
    time P L x σ = w0Slot (warpOf L x) (blocksOf P L (x / L.block)) (ncT P L x σ) := by
  have hc' := collAt_iff.mp hc
  rcases w0_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    show Startup.time d = _
    by_cases h0 : warpOf L x = 0
    · rcases startup_coll_site hW hc' with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        (obtain ⟨site, x1, x2⟩ := d; simp only at hj; subst hj;
         rw [Startup.time_of_ne (by simp)]; unfold ncT; rw [pc_startup, h0]
         fin_cases j <;> simp [ncW, collList, w0Slot, Startup.Site.pc])
    · obtain ⟨j, hj⟩ := sh_site h0 hW hc'
      obtain ⟨site, x1, x2⟩ := d
      simp only at hj
      subst hj
      rw [Startup.time_of_ne (by simp)]
      unfold ncT
      rw [pc_startup]
      have : ncW (warpOf L x) 6 = 0 ∧ ncW (warpOf L x) 9 = 1 := ⟨ncW_six _, ncW_nine _⟩
      fin_cases j <;> simp [Startup.Site.pc, w0Slot, this]
  · obtain ⟨c, hs⟩ : ∃ c, d.site = .oel c := by
      rw [pc_w0, w0_pc_coll] at hc'
      generalize d.site = s at hc'
      cases s <;> simp [Wg0.Site.isOel] at hc' ⊢
    have hlt := w0_lt2 hp hFw hx hw hσ (by rw [hs]; rfl)
    rcases w0_bst hFw hub hw hx hσ with ⟨d', n', h', -⟩ |
      ⟨d', n', h', hC, hL, -, hB⟩
    · cases h'
    · simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h'
      obtain ⟨rfl, -⟩ := h'
      have hR := Wg0.rounds_blocks hL (by rw [hs]; simp [Wg0.Site.lens])
      have hn : ncT P L x (w0S P L x d n) = w0Base (warpOf L x) + c.val := by
        rw [ncT_w0 hw]
        simp only [hlt, ite_true, Wg0.segOf_site, hs]
        rfl
      rw [hn]
      show roleBase + Wg0.time d = _
      unfold Wg0.time
      rw [Wg0.place_reg (by rw [hs]; simp)]
      simp only [Wg0.regPlace, hs, Wg0.Site.reg, hR, Wg0.Site.ord, Wg0.elOff, Wg0.chunkBase]
      rcases (by omega : warpOf L x = 0 ∨ warpOf L x = 1) with h | h <;>
        simp [w0Slot, w0Base, h, roleBase, wg0EpiBlk0, stride, loopBase, w0Epi, wg0Org] <;>
        split_ifs <;> omega

/-- The most an element adds to a site's place. -/
@[expose]
def elMax : Wg0.Site → Nat
  | .ost _ | .ost2 _ _ => 3
  | .pld _ => 1
  | _ => 0

theorem elOff_le_elMax (d : Wg0.Control.D) : Wg0.elOff d ≤ elMax d.site := by
  unfold Wg0.elOff
  cases d.site <;> simp [elMax]

theorem ord_epi_lt {s : Wg0.Site} {c : Nat} (hr : s.reg = .epi) (ho : s.isOel = false)
    (hs : s.seg ≤ c) (hc : c < 4) : s.ord + elMax s < 43 + 38 * c := by
  cases s <;> simp only [Wg0.Site.reg, reduceCtorEq] at hr <;>
    simp only [Wg0.Site.ord, Wg0.Site.seg, Wg0.Site.isOel, Wg0.chunkBase, w0Wsv, elMax,
      Bool.true_eq_false] at ho hs ⊢ <;>
    (try have := ‹Fin 4›.isLt) <;> (try have := ‹Fin 8›.isLt) <;> omega

/-- **A state of warpgroup 0 that is no election and is before the election `c`** is placed
before it. -/
theorem w0_place_lt {d : Wg0.Control.D} {n : Wg0.Cnt → Nat} (hC : Wg0.RefCore L x d n)
    (hL : Wg0.LaunchOk P L x d) {c : Nat} (hs : d.site.seg ≤ c) (hc : c < 4)
    (ho : d.site.isOel = false) :
    Wg0.place d < wg0EpiBlk0 + stride * blocksOf P L (x / L.block) + (7 + 38 * c) + 36 := by
  have h26 := Wg0.rounds_lt d.l0 d.l1
  have he := elOff_le_elMax d
  have hseg4 : ¬ (d.site = .ebar ∨ d.site = .dealloc ∨ d.site = .exit) := by
    rintro (h | h | h) <;> simp [Wg0.Site.seg, h] at hs <;> omega
  rw [Wg0.place_reg (by tauto)]
  unfold Wg0.RefCore at hC
  have hrg : d.site.reg = .setup ∨ d.site.reg = .loop ∨ d.site.reg = .epi := by
    generalize d.site = s at hseg4 ⊢
    cases s <;> simp_all [Wg0.Site.reg]
  rcases hrg with hk | hk | hk
  · have ho5 : d.site.ord ≤ 5 := by
      generalize d.site = s at hk
      cases s <;> simp_all [Wg0.Site.reg, Wg0.Site.ord, w0ArrL]
    simp only [Wg0.regPlace, hk]
    simp only [wg0EpiBlk0, loopBase, w0Epi, wg0Org, stride]
    omega
  · have hR := Wg0.rounds_blocks hL (by
      generalize d.site = s at hk
      cases s <;> simp_all [Wg0.Site.reg, Wg0.Site.lens])
    rw [hk] at hC
    obtain ⟨r, ⟨-, hR', hr, hbi, -⟩, -⟩ := hC
    simp only [Wg0.Control.D.words] at hbi hr
    have hlp := Wg0.ord_loop_le d.site hk
    have := Wg0.elOff_le d
    simp only [Wg0.regPlace, hk, hbi, toNat_W (show r + 1 < 2 ^ 64 by omega)]
    rw [← hR] at *
    simp only [wg0Blk0, wg0Off, wg0EpiBlk0, loopBase, w0Epi, wg0Org, stride]
    omega
  · have hR := Wg0.rounds_blocks hL (by
      generalize d.site = s at hk hseg4
      cases s <;> simp_all [Wg0.Site.reg, Wg0.Site.lens])
    have := ord_epi_lt hk ho hs hc
    simp only [Wg0.regPlace, hk, hR]
    omega

theorem startup_lt {w R n t p : Nat} (hw : w < 4) (hn : n < (collList w).length)
    (hle : ncW w p ≤ n) (ht : t ≤ p + 2) (hlt : t < 100) (hp : p ≤ 97) (h6 : p ≠ 6)
    (h9 : p ≠ 9) (h16 : w = 0 → p ≠ 16) (h31 : w = 0 → p ≠ 31) : t < w0Slot w R n := by
  have a1 : ¬ 1350 < p := by omega
  have a2 : ¬ 1507 < p := by omega
  have a3 : ¬ 1664 < p := by omega
  have a4 : ¬ 1822 < p := by omega
  interval_cases w <;>
    simp [ncW, collList, List.filter_cons, a1, a2, a3, a4] at hn hle <;>
    simp only [w0Slot, roleBase, wg0EpiBlk0, stride, loopBase, w0Epi, wg0Org] <;>
    split_ifs at hle ⊢ <;> (try simp only [List.length_cons, List.length_nil] at hle) <;>
      first | omega | simp_all

theorem w0_time_lt (hFw : Follow P L X) (hub : ¬ HasUb X)
    (hx : x < L.threads) (hw : warpOf L x < 4) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) (hc : ¬ CollAt P L x σ) {n : Nat}
    (hn : ((collList (warpOf L x))[n]?).isSome = true) (hle : ncT P L x σ ≤ n) :
    time P L x σ < w0Slot (warpOf L x) (blocksOf P L (x / L.block)) n := by
  have hn' : n < (collList (warpOf L x)).length := by
    by_contra h
    have := List.getElem?_eq_none (l := collList (warpOf L x)) (i := n) (by omega)
    rw [this] at hn
    simp at hn
  rcases w0_cls hFw hx hw hσ with ⟨d, n0, rfl, hW, hxd⟩ | ⟨d, n0, rfl⟩
  · have hc' : (thread P L x).pc (.inl d, n0) ∉ collPcs := fun h => hc (collAt_iff.mpr h)
    rw [pc_startup] at hc'
    have ht : Startup.time d ≤ d.site.pc + 2 := Startup.time_le d
    have hlt := Startup.time_lt hxd
    have h6 : d.site.pc ≠ 6 := fun h => hc' (h ▸ by decide)
    have h9 : d.site.pc ≠ 9 := fun h => hc' (h ▸ by decide)
    have h16 : d.site.pc ≠ 16 := fun h => hc' (h ▸ by decide)
    have h31 : d.site.pc ≠ 31 := fun h => hc' (h ▸ by decide)
    unfold ncT at hle
    rw [pc_startup] at hle
    have hp97 := Startup.Site.pc_le d.site fun r hr => by simp [Startup.exitOf, hr] at hxd
    exact startup_lt hw hn' hle ht hlt hp97 h6 h9 (fun _ => h16) (fun _ => h31)
  · have hno : d.site.isOel = false := by
      cases h : d.site.isOel
      · rfl
      · exact absurd (collAt_iff.mpr (by rw [pc_w0, w0_pc_coll]; exact h)) hc
    have hlen : (collList (warpOf L x)).length = w0Base (warpOf L x) + 4 ∨ 2 ≤ warpOf L x := by
      rcases (by omega : warpOf L x = 0 ∨ warpOf L x = 1 ∨ 2 ≤ warpOf L x) with h | h | h <;>
        simp [h, collList, w0Base]
    have hlt : warpOf L x < 2 := by
      by_contra h2
      have h2' : 2 ≤ warpOf L x := by omega
      rw [ncT_w0 hw] at hle
      simp only [show ¬ warpOf L x < 2 by omega, ite_false, w0Base] at hle
      have : (collList (warpOf L x)).length = 2 := by
        rcases (by omega : warpOf L x = 2 ∨ warpOf L x = 3) with h | h <;> simp [h, collList]
      split_ifs at hle <;> omega
    rcases w0_bst hFw hub hw hx hσ with ⟨d', n', h', -⟩ | ⟨d', n', h', hC, hL, -, hB⟩
    · cases h'
    · simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h'
      obtain ⟨rfl, -⟩ := h'
      rw [ncT_w0 hw] at hle
      simp only [hlt, ite_true, Wg0.segOf_site] at hle
      have hc4 : n - w0Base (warpOf L x) < 4 := by
        rcases hlen with h | h <;> omega
      have hp := w0_place_lt (P := P) (L := L) (x := x) hC hL
        (c := n - w0Base (warpOf L x)) (by omega) hc4 hno
      show roleBase + Wg0.time d < _
      unfold Wg0.time
      have hb : w0Base (warpOf L x) ≤ n := by omega
      rcases (by omega : warpOf L x = 0 ∨ warpOf L x = 1) with h | h <;>
        simp [w0Slot, w0Base, h, roleBase] at hb hp ⊢ <;>
        split_ifs <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **The barrier-9 events before the barrier of chunk `c`** of a lane of warps 0 to 3. -/
theorem w0_obarCnt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {t : Nat} (hw : warpOf L x < 4) (hy : x < L.threads)
    {d : Wg0.Control.D} {n : Cls → Nat} {c : Fin 4}
    (hσ : threadStateAt P L X x t = some (some (w0S P L x d n)))
    (hs : d.site = .obar c) :
    ((X.tr x).take t).countP (Execution.isBarId 9) = 2 * blocksOf P L (x / L.block) + 2 + c := by
  rcases w0_bst hFw hnu hw hy hσ with ⟨_, _, h, -⟩ | ⟨d', n', h, hC, hL, -, hB⟩
  · cases h
  simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, -⟩ := h
  have hsb : d.site.isBar = true := by rw [hs]; rfl
  have hO : Wg0.barOrd d = 3 * blocksOf P L (x / L.block) + 2 + c := by
    rcases Wg0.bar_ord hsb hC hL with ⟨hr, -⟩ | ⟨-, ho⟩
    · rw [hs] at hr; cases hr
    · rw [ho, hs]; simp only [Wg0.Site.bidx]; omega
  rw [w0_idCnt hp hX hFw hw (le_refl 9) (by omega) t hnu, w0BarCnt, Wg0.barTot]
  simp only [Wg0.barTot] at hB
  rw [hB, hO, Nat.add_assoc, w0Cnt9_epi _ _ _ (by omega)]
  omega

theorem obar_of {s : Wg0.Site} (h : s.isObar = true) : ∃ c, s = .obar c := by
  cases s <;> simp [Wg0.Site.isObar] at h ⊢

/-- **The startup's collectives are before the elections.** -/
theorem startup_ncT_lt {d : Startup.D} {n : Cls → Nat} (hc : CollAt P L x (.inl d, n))
    (hxd : Startup.exitOf d = none) (hW : Startup.RefW L x d (n .shfl)) :
    ncT P L x (.inl d, n) < w0Base (warpOf L x) := by
  have hc' := collAt_iff.mp hc
  rw [pc_startup] at hc'
  have hle := Startup.Site.pc_le d.site fun r hr => by simp [Startup.exitOf, hr] at hxd
  unfold ncT
  rw [pc_startup]
  by_cases h0 : warpOf L x = 0
  · rcases startup_coll_site hW hc' with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [hj] <;> fin_cases j <;>
      simp [Startup.Site.pc, h0, ncW, collList, w0Base]
  · obtain ⟨j, hj⟩ := sh_site h0 hW hc'
    rw [hj]
    have h6 := ncW_six (warpOf L x)
    have h9 := ncW_nine (warpOf L x)
    fin_cases j <;> simp [Startup.Site.pc, h6, h9, w0Base, h0]

theorem w0_succ_ne {w : BitVec 64} {d : Wg0.Control.D} {e : Event}
    (hev : Wg0.Ev P L x w d e) (hne : ∀ f, e.kind ≠ .ub f)
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    Wg0.Control.succ P L x w d e ≠ none := by
  obtain ⟨-, hK⟩ := hev
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  unfold Wg0.EvK at hK
  simp only at hK
  cases site <;> first
    | (simp [Wg0.Control.succ]; done)
    | (exfalso; apply hb
       aesop (config := { terminal := true }) (add norm simp [V5.Progress.Unblocking, Wg0.PollEv,
         Wg0.ArrEv, Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, RdAt, WrAt, GenWrAt, GWrAt]))
    | (rcases hK with ⟨vals, hk⟩ | ⟨f, hk⟩
       · rename_i k
         fin_cases k <;> simp [Wg0.Control.succ, Wg0.Control.tcLoad, hk]
       · exact absurd hk (hne f))

/-- **After a blocking event of a lane of warps 0 to 3** the machine runs on, at no election, or
(after the barrier of a chunk) at its election, at which every lane of the warp has made its
barrier-9 event of the same ordinal. -/
theorem w0_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) {w c : Nat} (hA : W0Lane L w c x) (hw4 : w < 4)
    {k : Nat} {σ : (thread P L x).D} {e : Event} (he : X.get (x, k) = some e)
    (hσ : threadStateAt P L X x k = some (some σ)) (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' ∨ (∃ id cnt, e.kind = .bar id cnt .sync ∧
        ∀ y σy, W0Lane L w c y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          ncT P L y σy = ncT P L x σ' → ∃ pc cnt', X.get (y, (X.tr y).length - 1) =
            some ⟨pc, .bar id cnt' .sync⟩ ∧
            ((X.tr y).take ((X.tr y).length - 1)).countP (Execution.isBarId id) =
              ((X.tr x).take k).countP (Execution.isBarId id)) := by
  obtain ⟨hx, rfl, rfl⟩ := hA
  have hw : warpOf L x < 4 := hw4
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  rcases w0_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
  · obtain ⟨h1, h2⟩ := startup_last hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' hn => .inl fun hc => h2 σ' hn (collAt_iff.mp hc)⟩
  obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
  rw [hσ] at hσ0
  obtain rfl := Option.some.inj (Option.some.inj hσ0)
  have hev' : Wg0.Ev P L x (warpW L x) d e := hev
  refine ⟨?_, fun σ' hn => ?_⟩
  · intro h
    rw [next_frag] at h
    simp only [Option.map_eq_none_iff] at h
    exact w0_succ_ne hev' hne hb h
  · obtain ⟨d', hsu, rfl⟩ := w0_next hn
    by_cases hoel : d'.site.isOel = true
    · right
      have hg : scmpi .gt .s (warpW L x) 1 = false := by
        obtain ⟨-, hgt⟩ := Wg0.succ_oel (batch_in hp x) hsu hoel
        exact hgt
      obtain ⟨hobar, -⟩ := Wg0.succ_oel (batch_in hp x) hsu hoel
      obtain ⟨c, hsd⟩ := obar_of hobar
      have hd' := Wg0.succ_obar hg hsd hsu
      obtain ⟨-, hK⟩ := hev'
      have hk : e.kind = .bar 9 (some 128) .sync := by
        unfold Wg0.EvK at hK
        rw [hsd] at hK
        exact hK
      refine ⟨9, some 128, hk, fun y σy hy hs hσy hcy hnc => ?_⟩
      have hyy : y < L.threads := hy.1
      have hwy : warpOf L y = warpOf L x := hy.2.1
      have hwy4 : warpOf L y < 4 := by omega
      have hcta : y / L.block = x / L.block := hs.1.2.2
      rcases w0_cls hFw hyy hwy4 hσy with ⟨dy, ny, rfl, hWy, hxdy⟩ | ⟨dy, ny, rfl⟩
      · have h1 := startup_ncT_lt hcy hxdy hWy
        rw [ncT_w0 hw] at hnc
        simp only [hwy] at h1
        have : w0Base (warpOf L x) ≤ ncT P L x (w0S P L x d' (V5.SiteMachine.bump cls n e)) := by
          rw [ncT_w0 hw]; omega
        omega
      · have hlen : 0 < (X.tr y).length := by
          by_contra h0
          rw [Nat.eq_zero_of_not_pos h0, threadState_zero] at hσy
          cases hσy
        obtain ⟨ey, hey⟩ : ∃ ey, (X.tr y)[(X.tr y).length - 1]? = some ey :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hst : threadStateAt P L X y ((X.tr y).length - 1 + 1) =
            some (some (w0S P L y dy ny)) := by
          rw [Nat.sub_add_cancel hlen]; exact hσy
        obtain ⟨σm, hσm, hnm⟩ := prev_state hey hst
        have heyget : X.get (y, (X.tr y).length - 1) = some ey := hey
        have hney : ∀ f, ey.kind ≠ .ub f := fun f hf => hub ⟨(y, (X.tr y).length - 1), ey.pc, f, by
          rw [heyget]; obtain ⟨pc, kd⟩ := ey; simp only at hf; rw [hf]⟩
        have hdyoel : dy.site.isOel = true := by
          simpa [pc_w0, w0_pc_coll] using collAt_iff.mp hcy
        rcases w0_cls hFw hyy hwy4 hσm with ⟨dm, nm, rfl, hWm, -⟩ | ⟨dm, nm, rfl⟩
        · have := startup_to_w0 hp hwy4 hWm hnm rfl
          rw [this] at hdyoel
          cases hdyoel
        · obtain ⟨dy', hsuy, hσyeq⟩ := w0_next hnm
          simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
            true_and] at hσyeq
          obtain ⟨rfl, -⟩ := hσyeq
          obtain ⟨hobm, hgm⟩ := Wg0.succ_oel (batch_in hp y) hsuy hdyoel
          obtain ⟨cm, hsm⟩ := obar_of hobm
          have hgm' : scmpi .gt .s (warpW L y) 1 = false := hgm
          have hdy := Wg0.succ_obar hgm' hsm hsuy
          have hcc : cm.val = c.val := by
            have hlt2 : warpOf L x < 2 := by
              have := gt_warpW (L := L) (x := x) (by omega)
              rw [hg] at this
              simpa using this
            rw [ncT_w0 hwy4, ncT_w0 hw, hdy, hd', hwy] at hnc
            simp only [Wg0.segOf_site, Wg0.Site.seg, hlt2, ite_true] at hnc
            omega
          obtain ⟨σ0m, hσ0m, -, -, hevm⟩ := ev_state hp hX hFw heyget hney
          rw [hσm] at hσ0m
          obtain rfl := Option.some.inj (Option.some.inj hσ0m)
          obtain ⟨-, hKm⟩ : Wg0.Ev P L y (warpW L y) dm ey := hevm
          have hkm : ey.kind = .bar 9 (some 128) .sync := by
            unfold Wg0.EvK at hKm
            rw [hsm] at hKm
            exact hKm
          refine ⟨ey.pc, some 128, ?_, ?_⟩
          · obtain ⟨pcy, kdy⟩ := ey
            simp only at hkm
            subst hkm
            exact heyget
          · rw [w0_obarCnt hp hX hFw hub hwy4 hyy hσm hsm,
              w0_obarCnt hp hX hFw hub hw hx hσ hsd, hcta, hcc]
    · exact .inl fun hc => hoel (by simpa [pc_w0, w0_pc_coll] using collAt_iff.mp hc)

theorem W0Lane.lt4 {w c y : Nat} (hA : W0Lane L w c y) (h : w < 4) : warpOf L y < 4 := by
  rw [hA.2.1]; exact h

theorem w0_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {k pc : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) {n : Nat}
    (hn : ((collList (warpOf L x))[n]?).isSome = true) : n < ncT P L x σ := by
  have hn' : n < (collList (warpOf L x)).length := by
    by_contra h
    have := List.getElem?_eq_none (l := collList (warpOf L x)) (i := n) (by omega)
    rw [this] at hn
    simp at hn
  have hpc : pc = (thread P L x).pc σ :=
    thread_event_pc hp hX he hσ (fun f h => by cases h)
  have h3 : pc = 3611 := exit_event_pc hX he
  unfold ncT
  rw [← hpc, h3, ncW_big (by omega)]
  exact hn'

/-- **The collectives of the lanes of warp `w < 4` of CTA `c`.** -/
@[expose]
def w0Cls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hub : ¬ HasUb X) (w c : Nat) (hw4 : w < 4) :
    CollCls P L X (W0Lane L w c) (collS P L) where
  cn n := (collList w)[n]?
  slot := w0Slot w (blocksOf P L c)
  nc := ncT P L
  count := fun {y k σ} hA hσ =>
    ncT_count hp hX hub (fun {k σ e σ'} he hσ' hn =>
      w0_step hp hX hFw hub hA.1 (hA.lt4 hw4) he hσ' hn) k σ hσ
  at_ := fun {y k σ} hA hσ => by
    have h := w0_at hp hFw hA.1 (hA.lt4 hw4) hσ
    rwa [hA.2.1] at h
  isP := fun hA hσ he hc => coll_isP hp hX hσ he hc
  slot_mono := fun {a b} hab hb => w0Slot_mono hw4 hab hb
  time_at := fun {y k σ} hA hσ hc => by
    have h := w0_time_at hp hFw hub hA.1 (hA.lt4 hw4) hσ hc
    rwa [hA.2.1, hA.2.2] at h
  time_lt := fun {y k σ} hA hσ hc n hn hle => by
    have h := w0_time_lt hFw hub hA.1 (hA.lt4 hw4) hσ hc (by rwa [hA.2.1]) hle
    rwa [hA.2.1, hA.2.2] at h
  static := fun {y z k k' σ σ'} hA hB hσ hσ' hc hc' hn => by
    have h1 := (w0_at hp hFw hA.1 (hA.lt4 hw4) hσ).mp hc
    have h2 := (w0_at hp hFw hB.1 (hB.lt4 hw4) hσ').mp hc'
    rw [hA.2.1] at h1
    rw [hB.2.1] at h2
    have hn' : ncT P L y σ = ncT P L z σ' := hn
    rw [hn', h2] at h1
    have := Option.some.inj h1
    show pcShape _ = pcShape _
    rw [this]
  exit := fun {y k pc σ} hA hσ he n hn => by
    have h := w0_exit hp hX hσ he (n := n) (by rwa [hA.2.1])
    exact h
  last := fun {y k σ e} hA he hσ hb => by
    obtain ⟨h1, h2⟩ := w0_last hp hX hFw hub hA hw4 he hσ hb
    exact ⟨h1, fun σ' h => (h2 σ' h).imp_right .inr⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Every lane's warp has a collective classification

`cls_of`: for a lane `g`, one of the six classes (`dqCls`, `idleCls`, `mmaCls`, `tmaCls`,
`ixCls`, `w0Cls`) classifies the lanes of its warp, all lanes of the warp are in it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The lanes of a warp have its index. -/
theorem warpOf_sameWarp (hp : Pre P L m) {h : Nat} (hs : SameWarp L g h) :
    warpOf L g = warpOf L h := by
  simp only [warpOf, tidOf, tidOf_x_eq hp]
  have := hs.2
  rw [hp.block] at this
  exact this

/-- **A warp's lanes have a classification of their collectives.** -/
theorem cls_of (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hg : g < L.threads) :
    ∃ A : Nat → Prop, Nonempty (CollCls P L X A (collS P L)) ∧ A g ∧
      ∀ h, SameWarp L g h → A h := by
  have hw := warpOf_lt hp (g := g)
  have hsw : ∀ {h}, SameWarp L g h → warpOf L g = warpOf L h := fun hs => warpOf_sameWarp hp hs
  by_cases h4 : warpOf L g < 4
  · refine ⟨W0Lane L (warpOf L g) (g / L.block), ⟨w0Cls hp hX hFw hub _ _ h4⟩, ⟨hg, rfl, rfl⟩,
      fun h hs => ⟨hs.1.2.1, (hsw hs).symm, hs.1.2.2.symm⟩⟩
  by_cases h8 : 8 ≤ warpOf L g
  · exact ⟨DqLane L, ⟨dqCls hp hX hFw hub⟩, ⟨hg, h8, hw⟩, fun h hs =>
      ⟨hs.1.2.1, by rw [← hsw hs]; exact h8, by rw [← hsw hs]; exact hw⟩⟩
  have : warpOf L g = 4 ∨ warpOf L g = 5 ∨ warpOf L g = 6 ∨ warpOf L g = 7 := by omega
  rcases this with h | h | h | h
  · exact ⟨MmaLane L, ⟨mmaCls hp hX hFw hub⟩, ⟨hg, h⟩, fun h' hs =>
      ⟨hs.1.2.1, by rw [← hsw hs]; exact h⟩⟩
  · exact ⟨TmaLane L, ⟨tmaCls hp hX hFw hub⟩, ⟨hg, h⟩, fun h' hs =>
      ⟨hs.1.2.1, by rw [← hsw hs]; exact h⟩⟩
  · exact ⟨IdleLane L, ⟨idleCls hp hX hFw hub⟩, ⟨hg, h⟩, fun h' hs =>
      ⟨hs.1.2.1, by rw [← hsw hs]; exact h⟩⟩
  · exact ⟨IxLane L (g / L.block), ⟨ixCls hp hX hFw hub _⟩, ⟨hg, h, rfl⟩, fun h' hs =>
      ⟨hs.1.2.1, by rw [← hsw hs]; exact h, hs.1.2.2.symm⟩⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The box origin of the query loads and the output stores

A tensor load through the query map is a query load of the MMA warp (a gather of the TMA warp has
a cache map, of rank one): its box starts at column `64 c` of the query row and batch of its CTA
(`tensor_load_origin`). A tensor store is an output store of warp 0 or 1 of warpgroup 0: its box
starts at column `128 w + col` of the query row and batch of its CTA (`tensor_store_origin`,
without undefined behaviour; the store's pc is its chunk's). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The origin of a query load**: a tensor load through the query map is a tile load of the
origin `(64 c, 0, %ctaid.x, %ctaid.y)` for a `c < 8`, of the lane's CTA. -/
theorem tensor_load_origin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k a : Nat} {s : TensorCopy.Spec} (h : X.TensorIssue (g, k) a s)
    (hq : (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
      ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩) :
    s.rows = none ∧ ∃ c < 8, BoxOrigin s.origin [64 * c, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨pc, he⟩ := h
  have hpc : 1850 ≤ pc ∧ pc < 2332 := load_pc hX he rfl
  rcases tensor_place hp hX hFw he (.inl ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  · simp only [StartupAt] at h; omega
  · simp only [Wg0At] at h; omega
  · simp only [Wg1At] at h; omega
  · exact mma_loadOrigin hp hX hFw he h rfl
  · obtain ⟨d0, -, hK⟩ := tma_gather_map hp hX hFw he h rfl
    have h3 : s.outer = 3 := congrArg Sigma.fst hq
    rcases hK with hK | ⟨-, hK⟩ <;> have h1 : s.outer = 1 := congrArg Sigma.fst hK <;> omega
  · simp only [IndexAt] at h; omega
  · simp only [DequantAt] at h; omega

/-- **The origin of an output store**: a tensor store is a tile store of the origin
`(128 w + col, 0, %ctaid.x, %ctaid.y)` of a lane of warp `w < 2` of warpgroup 0, with `col` of its
chunk (`0, 64, 256, 320`). -/
theorem tensor_store_origin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {g k a : Nat} {s : TensorStore.Spec}
    (h : X.TensorStoreIssue (g, k) a s) :
    MbarRow.warp L g < 2 ∧ s.rows = none ∧ ∃ c < 4,
      X.get (g, k) = some ⟨[1358, 1516, 1673, 1831].getD c 0, .tensorStore a s⟩ ∧ BoxOrigin s.origin
        [128 * MbarRow.warp L g + [0, 64, 256, 320].getD c 0, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨pc, he⟩ := h
  have hpc : 103 ≤ pc ∧ pc < 1842 := store_pc hX he rfl
  have hw2 := (wg0_outIssue hp hX hFw hnu ⟨pc, he⟩).1
  rcases tensor_place hp hX hFw he (.inr ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  · simp only [StartupAt] at h; omega
  · obtain ⟨hr, c, hc, hpcc, ho⟩ := wg0_storeOrigin hp hX hFw he h rfl hw2
    have hpcc' : pc = [1358, 1516, 1673, 1831].getD c 0 := hpcc
    subst hpcc'
    exact ⟨hw2, hr, c, hc, he, ho⟩
  all_goals
    simp only [Wg1At, MmaAt, TmaAt, IndexAt, DequantAt] at h
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
-- domain: consistent
public section

/-! # The asynchronous accesses of shared memory, placed

`async_below`: a shared byte an asynchronous stage accesses is a byte of the issuing lane's CTA
between the shared base and the first mbarrier. The stage is an MMA operand read, a tensor
store's source read or a tensor load's destination write (`async_shared_ref`); an MMA or copy is
the MMA warp's (the Tensor Memory rows), a tensor store warpgroup 0's and a tensor load the MMA
or TMA warp's (`tensor_place`, `store_pc`, `load_pc`); their footprints are the rows
`memRow_mmaFoot` (a dequantized tile or the P tile), `wg0_store_below`, `memRow_mmaLoad` (the
query tile) and `tma_gather_raw` (a raw tile). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A byte in a region below the mbarriers. -/
private theorem locIn_below {c : Nat} {r : Region} {l : Loc} (h : MemRow.LocIn L c r l)
    (hr : r.lo + r.size ≤ Region.mbars.lo) :
    l.cta = c ∧ L.sharedBase ≤ l.addr ∧ l.addr < L.sharedBase + Region.mbars.lo := by
  obtain ⟨-, hc, hlo, hhi⟩ := h
  exact ⟨hc, by omega, by omega⟩

/-- The region of an asynchronous byte, from its accessor (`async_region`). -/
private theorem region_of_ref (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {p : AsyncCopy.Part} {a : Acc}
    (href : AsyncShRef X (g, k) p a) {b : Loc} (hc : a.Covers b) :
    (∃ r, MemRow.LocIn L (g / L.block) (.dequant r) b) ∨
      (MemRow.LocIn L (g / L.block) .pExchange b ∧ ∃ pc bb s acc mask idx,
        X.get (g, k) = some ⟨pc, .tc (.mma bb s acc mask)⟩ ∧ bb < 256 ∧ MmaAt L g pc ∧
          p = .mmaRead false idx ∧ X.MmaFootprint (g, k) false idx b) ∨
      ∃ r, MemRow.LocIn L (g / L.block) (.raw r) b ∧
        ∃ x y j e addr, X.get (g, k) = some e ∧
          ((∃ s, p = .write (.load x y j) ∧ e.kind = .tensorIssue addr s ∧ TmaAt L g e.pc ∧
            TensorCopy.writeLoc s x y j = some b) ∨
          ∃ s, e.kind = .tensorStore addr s ∧ Wg0At L g e.pc ∧
            TensorStore.readLoc s x y j = some b) := by
  have hb : a.size = 1 → b = a.loc := cover_one hc
  rcases href with ⟨isB, idx, hpp, hsz, hf⟩ |
    ⟨x, y, j, s, addr, -, ⟨pc, he⟩, hl, hsz⟩ | ⟨x, y, j, s, addr, hpe, ⟨pc, he⟩, hl, hsz⟩ <;>
    rw [hb hsz]
  · have hR := tmem_rows hp hX hFw
    have hat : ∃ e, X.get (g, k) = some e ∧ MmaAt L g e.pc := by
      rcases hf with ⟨d, s, acc, mk, ⟨pc, he⟩, -⟩ | ⟨c, -, -, ⟨pc, he⟩, -⟩
      · exact ⟨_, he, mma_place hR (V5.Frame.lt_of_get hX he) he rfl (.inl ⟨d, s, acc, mk, rfl⟩)⟩
      · exact ⟨_, he, mma_place hR (V5.Frame.lt_of_get hX he) he rfl (.inr ⟨c, rfl⟩)⟩
    obtain ⟨e, he, hat⟩ := hat
    rcases mmaFoot_pv hp hX hFw (V5.Frame.lt_of_get hX he) he hat hf with
        hr | ⟨hr, -, pc, bb, s, acc, mask, hev, hb, hisB⟩
    · exact .inl hr
    · subst hisB hpp hev
      exact .inr (.inl ⟨hr, pc, bb, s, acc, mask, idx, he, hb, hat, rfl, hf⟩)
  · have hpc : 103 ≤ pc ∧ pc < 1842 := store_pc hX he rfl
    rcases tensor_place hp hX hFw he (.inr ⟨addr, s, rfl⟩) with h | h | h | h | h | h | h
    rotate_left
    · have hw := h.1
      obtain ⟨c, hc4, -, h1, h2, h3, h4⟩ := wg0_store_read hp hX hFw he h rfl hl
      have hoff : MemRow.wg0OutOff c + 8192 ≤ 49152 := by
        have h4 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [MemRow.wg0OutOff]
      have hw4 : MbarRow.warp L g < 4 := hw
      by_cases hlt : a.loc.addr < L.sharedBase + 65536 + 65536
      · have e1 : (Region.dequant 1).lo = 65536 := rfl
        have e2 : (Region.dequant 1).size = 65536 := rfl
        refine .inl ⟨1, h1, h2, ?_, ?_⟩
        · rw [e1]; omega
        · rw [e1, e2]; exact hlt
      · refine .inr (.inr ⟨0, ⟨h1, h2, ?_, ?_⟩, x, y, j, _, addr, he, .inr ⟨s, rfl, h, hl⟩⟩) <;>
          simp only [Region.lo, Region.size, Fin.val_zero] <;> omega
    all_goals simp only [StartupAt, Wg1At, MmaAt, TmaAt, IndexAt, DequantAt] at h; omega
  · have hpc : 1850 ≤ pc ∧ pc < 2332 := load_pc hX he rfl
    rcases tensor_place hp hX hFw he (.inl ⟨addr, s, rfl⟩) with h | h | h | h | h | h | h
    · simp only [StartupAt] at h; omega
    · simp only [Wg0At] at h; omega
    · simp only [Wg1At] at h; omega
    · exact .inl ⟨0, (memRow_mmaLoad hp hX hFw (V5.Frame.lt_of_get hX he) he h rfl).2 hl⟩
    · obtain ⟨r, hr⟩ := tma_gather_raw hp hX hFw he h rfl hl
      exact .inr (.inr ⟨r, hr, x, y, j, _, addr, he, .inl ⟨s, hpe, rfl, h, hl⟩⟩)
    · simp only [IndexAt] at h; omega
    · simp only [DequantAt] at h; omega

/-- **The region of an asynchronous shared access**: a shared byte an asynchronous stage of event
`(g, k)` accesses is a byte of CTA `g / L.block` in a dequantized tile (an MMA operand, the query
tile or a tensor store's staging source), in the P tile of `pExchange` (an MMA operand), or in a
raw tile (a gather's destination; for the staging source, the row `wg0_store_read` places the
tile by the issuing warp, which this statement does not bound below 2). A raw byte's access is
a TMA gather's write or a staging source read of warpgroup 0. -/
theorem async_region (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {p : AsyncCopy.Part} {a : Acc} {w : Bool}
    (h : X.Intent (.async (g, k) p) a w) {b : Loc} (hc : a.Covers b) (hs : b.space = .shared) :
    (∃ r, MemRow.LocIn L (g / L.block) (.dequant r) b) ∨
      (MemRow.LocIn L (g / L.block) .pExchange b ∧ ∃ pc bb s acc mask idx,
        X.get (g, k) = some ⟨pc, .tc (.mma bb s acc mask)⟩ ∧ bb < 256 ∧ MmaAt L g pc ∧
          p = .mmaRead false idx ∧ X.MmaFootprint (g, k) false idx b) ∨
      ∃ r, MemRow.LocIn L (g / L.block) (.raw r) b ∧
        ∃ x y j e addr, X.get (g, k) = some e ∧
          ((∃ s, p = .write (.load x y j) ∧ e.kind = .tensorIssue addr s ∧ TmaAt L g e.pc ∧
            TensorCopy.writeLoc s x y j = some b) ∨
          ∃ s, e.kind = .tensorStore addr s ∧ Wg0At L g e.pc ∧
            TensorStore.readLoc s x y j = some b) :=
  region_of_ref hp hX hFw (async_shared_ref hX h hc hs) hc

/-- **A shared-memory stage's byte is shared**: a byte an asynchronous stage of the kinds that
`async_region` covers (`AsyncShRef`) accesses is shared. -/
theorem async_shRef_shared (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {p : AsyncCopy.Part} {a : Acc}
    (href : AsyncShRef X (g, k) p a) {b : Loc} (hc : a.Covers b) : b.space = .shared := by
  rcases region_of_ref hp hX hFw href hc with ⟨r, hr⟩ | hr | ⟨r, hr, -⟩
  · exact hr.1
  · exact hr.1.1
  · exact hr.1

/-- **An asynchronous shared access lies below the mbarriers**: a shared byte an asynchronous
stage of event `(g, k)` accesses is a byte of CTA `g / L.block` between the shared base and the
first mbarrier (`async_region`). -/
theorem async_below (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {p : AsyncCopy.Part} {a : Acc} {w : Bool}
    (h : X.Intent (.async (g, k) p) a w) {b : Loc} (hc : a.Covers b) (hs : b.space = .shared) :
    b.cta = g / L.block ∧ L.sharedBase ≤ b.addr ∧ b.addr < L.sharedBase + Region.mbars.lo := by
  rcases async_region hp hX hFw h hc hs with ⟨r, hr⟩ | ⟨hr, -⟩ | ⟨r, hr, -⟩
  · exact locIn_below hr ((by decide : ∀ r : Fin 2,
      (Region.dequant r).lo + (Region.dequant r).size ≤ Region.mbars.lo) r)
  · exact locIn_below hr (by decide)
  · exact locIn_below hr ((by decide : ∀ r : Fin 2,
      (Region.raw r).lo + (Region.raw r).size ≤ Region.mbars.lo) r)

/-- **The map of a tensor load**: the query map (an MMA-warp load, `memRow_mmaLoad`) or the
four-row form of a cache map (a TMA gather, `tma_gather_map`). -/
theorem tensor_load_map (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : EvId} {a : Nat} {s : TensorCopy.Spec}
    (h : X.TensorIssue i a s) :
    (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩ ∨
      ∃ d0, s.descriptor = TensorMode.fourRows.transfer d0 ∧ KvMap P ⟨s.outer, d0⟩ := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := h
  have hpc : 1850 ≤ pc ∧ pc < 2332 := load_pc hX he rfl
  rcases tensor_place hp hX hFw he (.inl ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  · simp only [StartupAt] at h; omega
  · simp only [Wg0At] at h; omega
  · simp only [Wg1At] at h; omega
  · exact .inl (memRow_mmaLoad hp hX hFw (V5.Frame.lt_of_get hX he) he h rfl).1
  · exact .inr (tma_gather_map hp hX hFw he h rfl)
  · simp only [IndexAt] at h; omega
  · simp only [DequantAt] at h; omega

/-- **The map of a tensor store**: the output map (a store of warpgroup 0,
`wg0_tensorStore_src`). -/
theorem tensor_store_map (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : EvId} {a : Nat} {s : TensorStore.Spec}
    (h : X.TensorStoreIssue i a s) :
    (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
      ⟨3, mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass⟩ := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := h
  have hpc : 103 ≤ pc ∧ pc < 1842 := store_pc hX he rfl
  rcases tensor_place hp hX hFw he (.inr ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  rotate_left
  · obtain ⟨-, -, -, -, h⟩ := wg0_tensorStore_src hp hX hFw he h rfl
    exact h
  all_goals simp only [StartupAt, Wg1At, MmaAt, TmaAt, IndexAt, DequantAt] at h; omega

/-- The geometry of a four-row copy is its map's. -/
theorem fourRows_geometry {o : Nat} (d : TensorDescriptor.Descriptor o) :
    TensorDescriptor.geometry (TensorMode.fourRows.transfer d) = TensorDescriptor.geometry d :=
  rfl

/-- **A global byte of an asynchronous stage is allocated**: a tensor load reads, and a tensor
store writes, only in-bounds bytes of its map (`readLoc_lookup`, `writeLoc_lookup`), which are
`Pre`'s input bytes (`tiled_in`, `kv_in`) and allocated output bytes; every other stage's byte
is shared (`async_region`). -/
theorem async_global (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {p : AsyncCopy.Part} {a : Acc} {w : Bool}
    (h : X.Intent (.async (g, k) p) a w) {b : Loc} (hc : a.Covers b)
    (hs : b.space ≠ .shared) : m b ≠ none := by
  rcases async_ref hX h with hr | ⟨x, y, j, s, addr, -, hi, hl, hsz⟩ |
    ⟨x, y, j, s, addr, -, hi, hl, hsz⟩
  · exact absurd (async_shRef_shared hp hX hFw hr hc) hs
  · obtain ⟨coord, byte, ad, hlk, hloc⟩ := writeLoc_lookup hl
    obtain ⟨e, he, q, hq, hh, hhh, t, ht, y', hy', rfl⟩ :=
      tiled_in (d := s.descriptor) (tensor_store_map hp hX hFw hi) hlk
    rw [cover_one hc hsz, hloc]
    rw [Nat.add_assoc]
    exact hp.oAllocated _ (by unfold tensorBytes; exact view_lt he hq hhh ht hy')
  · obtain ⟨coord, byte, ad, hlk, hloc⟩ := readLoc_lookup hl
    rw [cover_one hc hsz, hloc]
    rcases tensor_load_map hp hX hFw hi with hq | ⟨d0, hd, hK⟩
    · obtain ⟨e, he, q, hq, hh, hhh, t, ht, y', hy', rfl⟩ := tiled_in (d := s.descriptor) hq hlk
      intro hn
      have := hp.qInput e he q hq hh hhh t ht y' hy'
      simp only [Loc.at] at this
      rw [hn] at this
      cases this
    · rw [hd, fourRows_geometry] at hlk
      rcases hK with hK | ⟨-, hK⟩
      · obtain ⟨r, hr, y', hy', rfl⟩ := kv_in (d := d0) hK hlk
        intro hn
        have := hp.kvInput r hr y' hy'
        rw [hn] at this
        cases this
      · obtain ⟨r, hr, y', hy', rfl⟩ := kv_in (d := d0) hK hlk
        intro hn
        have := hp.extraKvInput r hr y' hy'
        rw [hn] at this
        cases this

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The asynchronous accesses of a dequantized tile, by kind

`async_dequant` refines `async_region` for a byte of the dequantized tile `r` of the accessing
CTA: the asynchronous access is one of

* an MMA operand read (`mmaRead`; any tile),
* a copy's source read (`mmaRead` of a `tcgen05.cp`; tile 0, the query tile),
* a tensor load's destination write (the query load of the MMA warp; tile 0),
* a tensor store's source read (warpgroup 0's output staging; tile 1).

The only thread accesses of a dequantized byte are writes (a dequant lane's chunk store, any
tile; warpgroup 0's staging store, tile 1), which `Dequant/Export/Mem.lean` and
`Wg0/Export/Mem.lean` state. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The asynchronous accesses of a dequantized tile, by kind.** -/
theorem async_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {p : AsyncCopy.Part} {a : Acc} {w : Bool}
    (h : X.Intent (.async (g, k) p) a w) {b : Loc} (hc : a.Covers b) {r : Fin 2}
    (hl : MemRow.LocIn L (g / L.block) (.dequant r) b) :
    (w = false ∧ ∃ pc bb s acc mask isB idx,
      X.get (g, k) = some ⟨pc, .tc (.mma bb s acc mask)⟩ ∧ MmaAt L g pc ∧
        p = .mmaRead isB idx ∧ X.MmaFootprint (g, k) isB idx b) ∨
    (w = false ∧ r = 0 ∧ ∃ pc s isB idx, X.get (g, k) = some ⟨pc, .tc (.cp s)⟩ ∧ MmaAt L g pc ∧
        p = .mmaRead isB idx ∧ X.MmaFootprint (g, k) isB idx b) ∨
    (w = true ∧ r = 0 ∧ ∃ x y j pc s addr, X.get (g, k) = some ⟨pc, .tensorIssue addr s⟩ ∧
        MmaAt L g pc ∧ p = .write (.load x y j) ∧ TensorCopy.writeLoc s x y j = some b) ∨
    (w = false ∧ r = 1 ∧ ∃ x y j pc s addr, X.get (g, k) = some ⟨pc, .tensorStore addr s⟩ ∧
        Wg0At L g pc ∧ p = .read (.store x y j) ∧ TensorStore.readLoc s x y j = some b) := by
  have hww : w = p.writes := h.1
  rcases async_shared_ref hX h hc hl.1 with ⟨isB, idx, hpp, hsz, hf⟩ |
    ⟨x, y, j, s, addr, hpp, ⟨pc, he⟩, hrl, hsz⟩ | ⟨x, y, j, s, addr, hpp, ⟨pc, he⟩, hrl, hsz⟩
  · obtain rfl := cover_one hc hsz
    have hwf : w = false := by rw [hww, hpp]; rfl
    have hR := tmem_rows hp hX hFw
    rcases id hf with ⟨d, s, acc, mk, ⟨pc, he⟩, -⟩ | ⟨c, k', cta, ⟨pc, he⟩, -⟩
    · exact .inl ⟨hwf, pc, d, s, acc, mk, isB, idx, he,
        mma_place hR (V5.Frame.lt_of_get hX he) he rfl (.inl ⟨d, s, acc, mk, rfl⟩), hpp, hf⟩
    · have hat := mma_place hR (V5.Frame.lt_of_get hX he) he rfl (.inr ⟨c, rfl⟩)
      have h0 := mmaFoot_cp hp hX hFw (V5.Frame.lt_of_get hX he) he hat hf
      obtain rfl : r = 0 := by
        have h1 := (locIn_eq h0 hl).2
        injection h1 with h2
        exact h2.symm
      exact .inr (.inl ⟨hwf, rfl, pc, c, isB, idx, he, hat, hpp, hf⟩)
  · obtain rfl := cover_one hc hsz
    have hwf : w = false := by rw [hww, hpp]; rfl
    have hpc : 103 ≤ pc ∧ pc < 1842 := store_pc hX he rfl
    rcases tensor_place hp hX hFw he (.inr ⟨addr, s, rfl⟩) with h | h | h | h | h | h | h
    rotate_left
    · obtain ⟨c, hc4, -, h1, h2, h3, h4⟩ := wg0_store_read hp hX hFw he h rfl hrl
      have hr1 : r = 1 := by
        obtain ⟨-, -, hlo, hhi⟩ := hl
        rcases r with ⟨_ | _ | n, hr⟩
        · simp only [Region.lo, Region.size] at hlo hhi
          omega
        · rfl
        · omega
      subst hr1
      exact .inr (.inr (.inr ⟨hwf, rfl, x, y, j, pc, s, addr, he, h, hpp, hrl⟩))
    all_goals simp only [StartupAt, Wg1At, MmaAt, TmaAt, IndexAt, DequantAt] at h; omega
  · obtain rfl := cover_one hc hsz
    have hwf : w = true := by rw [hww, hpp]; rfl
    have hpc : 1850 ≤ pc ∧ pc < 2332 := load_pc hX he rfl
    rcases tensor_place hp hX hFw he (.inl ⟨addr, s, rfl⟩) with h | h | h | h | h | h | h
    · simp only [StartupAt] at h; omega
    · simp only [Wg0At] at h; omega
    · simp only [Wg1At] at h; omega
    · obtain rfl : r = 0 := by
        have h0 := (memRow_mmaLoad hp hX hFw (V5.Frame.lt_of_get hX he) he h rfl).2 hrl
        have h1 := (locIn_eq h0 hl).2
        injection h1 with h2
        exact h2.symm
      exact .inr (.inr (.inl ⟨hwf, rfl, x, y, j, pc, s, addr, he, h, hpp, hrl⟩))
    · obtain ⟨r', hr⟩ := tma_gather_raw hp hX hFw he h rfl hrl
      exact absurd (locIn_eq hr hl).2 (by simp)
    · simp only [IndexAt] at h; omega
    · simp only [DequantAt] at h; omega

/-- **The thread accesses of a dequantized tile are writes**: a store of a dequant lane (any tile)
or a staging store of warpgroup 0 (tile 1, at its place). -/
theorem access_dequant (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool} (hI : X.Access (g, k) a w) {b : Loc}
    (hc : a.Covers b) {r : Fin 2} (hl : MemRow.LocIn L (g / L.block) (.dequant r) b) :
    w = true ∧ ∃ pc bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ ∧
      ((Wg0At L g pc ∧ r = 1 ∧ MemRow.Wg0Stage L g pc a) ∨ DequantAt L g pc) := by
  obtain ⟨e, he, hcase⟩ := access_region hp hX hFw hI hc hl.1
  obtain ⟨ev, hget, -, hm⟩ := access_event hI
  rw [he] at hget
  cases hget
  have hg := V5.Frame.lt_of_get hX he
  have hno : ∀ {r' : Region}, MemRow.LocIn L (g / L.block) r' b → r' ≠ .dequant r → False :=
    fun h hne => hne (locIn_eq h hl).2
  rcases hcase with ⟨-, h⟩ | ⟨hat, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hat, r', h⟩
  · exact (hno h (by simp)).elim
  · rcases hI with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he
    · rcases memRow_wg0 hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, hr⟩ | ⟨_, _, hk, -⟩ |
        ⟨_, _, hk, -⟩ <;> cases hk
      rcases MemRow.wg0Rd_in hat.1 hr with h1 | h1 | h1 <;>
        exact (hno (h1.locIn hc) (by simp)).elim
    · rcases memRow_wg0 hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, -⟩ | ⟨_, _, hk, hr⟩ |
        ⟨_, _, hk, hr⟩ <;> cases hk
      · rcases MemRow.wg0Wr_in hat.1 hr with h1 | h1 <;> exact (hno (h1.locIn hc) (by simp)).elim
      · rcases hr with hr | hr
        · have h1 := hc.1
          obtain ⟨-, hs, -⟩ := hr
          rw [hs] at h1
          have := hl.1
          rw [h1] at this
          cases this
        · have h1 := (locIn_eq ((MemRow.wg0Stage_in hat.1 hr).locIn hc) hl).2
          injection h1 with h2
          exact ⟨rfl, _, _, h', .inl ⟨hat, h2.symm, hr⟩⟩
    · rcases memRow_wg0 hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, -⟩ | ⟨_, _, hk, -⟩ |
        ⟨_, _, hk, -⟩ <;> cases hk
  · exact (hno h (by simp)).elim
  · rcases h with h | h
    · exact (hno h (by simp)).elim
    · exact (hno h (by simp)).elim
  · rcases hI with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
      rw [h'] at he <;> cases he
    · rcases memRow_dequant hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, _, hk, hS⟩ |
        ⟨_, _, _, _, _, hk, -⟩ <;> cases hk
      exact (hno (hS.locIn hc) (by simp)).elim
    · exact ⟨rfl, _, _, h', .inr hat⟩
    · rcases memRow_dequant hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, _, hk, -⟩ |
        ⟨_, _, _, _, _, hk, -⟩ <;> cases hk

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

section
-- domain: consistent
public section

/-! # The global bytes of the threads' accesses

The only global access of a thread is warpgroup 0's LSE store (`global_write`); its lane has a
thread index below 64 (`wg0_lseLane`), so its word lies in the LSE output, which `Pre` allocates
(`thread_global`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A global write is the LSE store**: of a lane of warpgroup 0, at its word. -/
theorem global_write (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} {a : Acc} {bs : List Byte}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs)
    (hs : a.loc.space = .global) : Wg0At L g e.pc ∧ MemRow.Wg0Lse P L g e.pc a := by
  have hm : MemRow.MemEvent e := .inr (.inr (.inl ⟨a, bs, hk⟩))
  have hR := mem_rows hp hX hFw
  have key : ∀ a' : Acc, ((∃ bs', e.kind = .rd a' bs') ∨ ∃ bs', e.kind = .wr a' bs') →
      a'.loc.space = .shared → False := by
    rintro a' (⟨_, h⟩ | ⟨_, h⟩) hs' <;> rw [hk] at h <;> cases h
    rw [hs] at hs'
    cases hs'
  have nc : ∀ (a' : Acc) (bs' : List (Option Byte)), e.kind = .nc a' bs' → False := by
    intro a' bs' h; rw [hk] at h; cases h
  rcases hR.place hg he hm with h | h | h | h | h | h | h
  · obtain ⟨a', hk', hs', -⟩ := startup_mem_noMbar hp hX hFw hg he h hm
    exact (key a' hk' hs').elim
  · rcases wg0_mem_region hp hX hFw hg he h hm with ⟨a', bs', hk'⟩ | ⟨a', bs', hk', hl⟩ |
      ⟨a', r, hk', -, hsh⟩
    · exact (nc a' bs' hk').elim
    · rw [hk] at hk'
      cases hk'
      exact ⟨h, hl⟩
    · exact (key a' hk' hsh.1).elim
  · obtain ⟨a', bs', hk'⟩ := hR.wg1 hg he h hm
    exact (nc a' bs' hk').elim
  · obtain ⟨a', bs', hk'⟩ := hR.mma hg he h hm
    exact (nc a' bs' hk').elim
  · rcases tma_mem_noMbar hp hX hFw hg he h hm with ⟨a', bs', hk'⟩ | ⟨a', hk', hs', -⟩
    · exact (nc a' bs' hk').elim
    · exact (key a' (.inl hk') hs').elim
  · rcases ix_mem_noMbar hp hX hFw hg he h hm with ⟨a', bs', hk'⟩ | ⟨a', hk', hs', -⟩
    · exact (nc a' bs' hk').elim
    · exact (key a' (.inr hk') hs').elim
  · rcases dq_mem_noMbar hp hX hFw hg he h hm with ⟨a', bs', hk'⟩ | ⟨a', hk', hs', -⟩
    · exact (nc a' bs' hk').elim
    · exact (key a' hk' hs').elim

/-- **A thread's global access is the LSE store**: a global access of a thread is a write, the
event of a lane of warpgroup 0 at its LSE word. -/
theorem global_access (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool} (hI : X.Access (g, k) a w)
    (hgl : a.loc.space = .global) : w = true ∧ ∃ pc bs, X.get (g, k) = some ⟨pc, .wr a bs⟩ ∧
      Wg0At L g pc ∧ MemRow.Wg0Lse P L g pc a := by
  obtain ⟨ev, hget, hk, hm⟩ := access_event hI
  have hg := V5.Frame.lt_of_get hX hget
  rcases hk with ⟨bs, hk⟩ | ⟨bs, hk⟩ | ⟨o, n, hk⟩
  · exfalso
    rcases mem_noMbar hp hX hFw hg hget (.inl ⟨a, bs, hk⟩) with ⟨a', bs', h⟩ | ⟨a', bs', h, -⟩ |
      ⟨a', h, hs', -⟩
    · rw [hk] at h; cases h
    · rw [hk] at h; cases h
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hk] at h <;> cases h
      rw [hs'] at hgl
      cases hgl
  · obtain ⟨hat, hl⟩ := global_write hp hX hFw hg hget hk hgl
    obtain ⟨pc, kd⟩ := ev
    simp only at hk
    subst hk
    rcases hI with ⟨bs', ⟨pc', h'⟩, hw⟩ | ⟨bs', ⟨pc', h'⟩, hw⟩ | ⟨o', n', pc', h'⟩
    · rw [hget] at h'
      cases h'
    · exact ⟨hw, pc, bs, hget, hat, hl⟩
    · rw [hget] at h'
      cases h'
  · exact absurd hk (mem_use (mem_rows hp hX hFw) hg hget)

/-- **A thread's global byte is allocated**: a byte a thread access covers outside shared memory
is a byte of the LSE output (`Pre.lseAllocated`). -/
theorem thread_global (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool}
    (hI : X.Access (g, k) a w) {l : Loc} (hc : a.Covers l) (hs : l.space ≠ .shared) :
    m l ≠ none := by
  have hgl : a.loc.space = .global := by
    rcases access_place hp hX hFw hI with h | ⟨h, -⟩
    · exact h
    · exact absurd (hc.1.trans h) hs
  obtain ⟨-, pc, bs, hget, hat, hl⟩ := global_access hp hX hFw hI hgl
  have hg := V5.Frame.lt_of_get hX hget
  have hk : (⟨pc, .wr a bs⟩ : Event).kind = .wr a bs := rfl
  obtain ⟨hx, hy⟩ := ctaid_lt hp g
  have ht := wg0_lseLane hp hX hFw hget hat hk hl.1
  obtain ⟨-, -, hr⟩ := hp.tensorRange
  obtain ⟨-, hlo, hhi⟩ := MemRow.wg0Lse_in hr hy hx ht hl
  have hct : a.loc.cta = 0 := by rw [hl.2.1]
  obtain ⟨hcs, hcc, hlo', hhi'⟩ := hc
  obtain ⟨sp, c, ad⟩ := l
  simp only at hcs hcc hlo' hhi'
  rw [hgl] at hcs
  rw [hct] at hcc
  subst hcs hcc
  have := hp.lseAllocated (ad - P.lseBase) (by omega)
  rwa [show P.lseBase + (ad - P.lseBase) = ad by omega] at this

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The accesses outside shared memory, by kind

An access that covers a byte outside shared memory is one of three kinds (`GlobalAt`): the LSE
store of a lane of warpgroup 0 (one word per CTA and thread, `64 (s_q ctaid.y + ctaid.x) + t`), a
slot of an output tensor store (an element of the output tensor of the store's CTA tile, the
slot's column a column of its warp and chunk), or a tensor load's read of a byte that is neither
in the output nor in the LSE output (the query and the caches are apart from them, `Pre`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A byte of the output tensor. -/
@[expose]
def OutByte (P : Params) (l : Loc) : Prop :=
  l.space = .global ∧ l.cta = 0 ∧ P.outBase ≤ l.addr ∧ l.addr < P.outBase + tensorBytes P

/-- A byte of the LSE output. -/
@[expose]
def LseByte (P : Params) (l : Loc) : Prop :=
  l.space = .global ∧ l.cta = 0 ∧ P.lseBase ≤ l.addr ∧ l.addr < P.lseBase + lseBytes P

/-- **The kinds of an access of a global byte `l`** (by its stage and direction). -/
inductive GlobalAt (P : Params) (L : Launch) (X : Execution) (l : Loc) :
    Accessor → Bool → Prop where
  /-- The LSE store of lane `g`: its word is `64 ctaOf + tid` of the LSE output. -/
  | lse {g k pc : Nat} {a : Acc} {bs : List Byte} : X.get (g, k) = some ⟨pc, .wr a bs⟩ →
      tidOf L g < 64 → LseByte P l →
      P.lseBase + 4 * (ctaOf L g * 64 + tidOf L g) ≤ l.addr →
      l.addr < P.lseBase + 4 * (ctaOf L g * 64 + tidOf L g) + 4 →
      GlobalAt P L X l (.thread (g, k)) true
  /-- Slot `(x, y, z)` of the output tensor store of warp `w` and chunk `c` of CTA `ctaOf`. -/
  | store {i : EvId} {x y z addr c : Nat} {s : TensorStore.Spec} : X.TensorStoreIssue i addr s →
      MbarRow.warp L i.1 < 2 → c < 4 →
      s.origin 0 = ((128 * MbarRow.warp L i.1 + [0, 64, 256, 320].getD c 0 : Nat) : Int) →
      x < 64 → y < 64 → z < 2 →
      l = ⟨.global, 0, P.outBase + 2 * ((ctaOf L i.1 * 64 + y) * 512 +
        (128 * MbarRow.warp L i.1 + [0, 64, 256, 320].getD c 0 + x)) + z⟩ → OutByte P l →
      GlobalAt P L X l (.async i (.write (.store x y z))) true
  /-- A tensor load's read of a byte of an input. -/
  | load {i : EvId} {x y z : Nat} : ¬ OutByte P l → ¬ LseByte P l →
      GlobalAt P L X l (.async i (.read (.load x y z))) false

/-- The LSE word of a lane of warpgroup 0 is inside the LSE output. -/
private theorem lse_cls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte} {l : Loc}
    (hget : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.Wg0At L g pc)
    (hl : MemRow.Wg0Lse P L g pc a) (hc : a.Covers l) : GlobalAt P L X l (.thread (g, k)) true := by
  have hg := V5.Frame.lt_of_get hX hget
  have ht := wg0_lseLane hp hX hFw hget hat rfl hl.1
  have h128 := MemRow.wg0_tid hat.1
  have hrow := ctaOf_row hp hg
  have hcta : ctaOf L g < P.s_q * P.b := by
    rw [← hp.grid]
    exact (Nat.div_lt_iff_lt_mul (by rw [hp.block]; decide)).mpr hg
  obtain ⟨-, hloc, hsz⟩ := hl
  have hN : lseBytes P = 256 * (P.s_q * P.b) := by unfold lseBytes; ring
  obtain ⟨-, -, hr⟩ := hp.tensorRange
  have ht' : (L.tidOf g).x % 128 = (L.tidOf g).x := Nat.mod_eq_of_lt h128
  have htid : tidOf L g < 64 := by
    show (L.tidOf g).x < 64
    omega
  have hA : a.loc.addr = P.lseBase + 4 * (ctaOf L g * 64 + tidOf L g) := by
    rw [hloc]
    change (P.lseBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * 64 + (L.tidOf g).x % 128)) %
      2 ^ 64 = _
    rw [← hrow, ht']
    unfold lseBytes at hr hN
    exact Nat.mod_eq_of_lt (by omega)
  have hcl : a.loc.cta = 0 := by rw [hloc]
  have hsp : a.loc.space = .global := by rw [hloc]
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hb : P.lseBase + 4 * (ctaOf L g * 64 + tidOf L g) + 4 ≤ P.lseBase + lseBytes P := by
    unfold lseBytes at hN ⊢
    omega
  refine .lse hget htid ⟨c1.trans hsp, c2.trans hcl, ?_, ?_⟩ ?_ ?_
  · omega
  · omega
  · omega
  · omega

/-- A tensor store's slot is an output byte of its CTA tile. -/
private theorem store_cls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {g k x y z addr : Nat} {s : TensorStore.Spec}
    {a : Acc} {l : Loc} (hi : X.TensorStoreIssue (g, k) addr s)
    (hl : TensorStore.writeLoc s x y z = some a.loc) (hsz : a.size = 1) (hc : a.Covers l) :
    GlobalAt P L X l (.async (g, k) (.write (.store x y z))) true := by
  obtain ⟨hw2, hrows, c, hc4, -, ho⟩ := tensor_store_origin hp hX hFw hnu hi
  obtain ⟨hx, hy, hz, hxo, hq, he, hloc⟩ := out_dest (tensor_store_map hp hX hFw hi) ho hrows hl
  have hg := V5.Frame.lt_of_get hX (Exists.choose_spec hi)
  have hrow := ctaOf_row hp hg
  have hlc : l = a.loc := cover_one hc hsz
  have hv := view_lt he hq hy hxo hz
  refine .store hi hw2 hc4 (boxOrigin_zero ho) hx hy hz ?_ ?_
  · rw [hlc, hloc, hrow]
  · rw [hlc, hloc]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [tensorBytes] <;> omega

/-- A byte of a range apart from the output and the LSE output is neither. -/
private theorem load_apart {base n ad : Nat} (hlo : base ≤ ad) (hhi : ad < base + n)
    (hO : base + n ≤ P.outBase ∨ P.outBase + tensorBytes P ≤ base)
    (hL : base + n ≤ P.lseBase ∨ P.lseBase + lseBytes P ≤ base) :
    ¬ OutByte P ⟨.global, 0, ad⟩ ∧ ¬ LseByte P ⟨.global, 0, ad⟩ := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    simp only at h1 h2
    omega
  · rintro ⟨-, -, h1, h2⟩
    simp only at h1 h2
    omega

/-- A tensor load reads a byte of an input, apart from the output and the LSE output. -/
private theorem load_cls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k x y z addr : Nat} {s : TensorCopy.Spec} {a : Acc} {l : Loc}
    (hi : X.TensorIssue (g, k) addr s) (hl : TensorCopy.readLoc s x y z = some a.loc)
    (hsz : a.size = 1) (hc : a.Covers l) :
    GlobalAt P L X l (.async (g, k) (.read (.load x y z))) false := by
  obtain ⟨coord, byte, ad, hlk, hloc⟩ := readLoc_lookup hl
  rw [cover_one hc hsz, hloc]
  suffices h : ¬ OutByte P ⟨.global, 0, ad⟩ ∧ ¬ LseByte P ⟨.global, 0, ad⟩ from
    .load h.1 h.2
  rcases tensor_load_map hp hX hFw hi with hq | ⟨d0, hd, hK⟩
  · obtain ⟨e, he, q, hq', hh, hhh, t, ht, y', hy', rfl⟩ := tiled_in (d := s.descriptor) hq hlk
    have hv := view_lt he hq' hhh ht hy'
    exact load_apart (n := tensorBytes P) (by omega) (by unfold tensorBytes; omega)
      hp.qApartO hp.inputApartLse
  · rw [hd, fourRows_geometry] at hlk
    rcases hK with hK | ⟨hne, hK⟩
    · obtain ⟨r, hr, y', hy', rfl⟩ := kv_in (d := d0) hK hlk
      have hv := kv_lt hr hy'
      exact load_apart (n := cacheBytes P.numBlocks P.blockStride) (by omega)
        (by unfold cacheBytes; omega) hp.kvApartO hp.kvApartLse
    · obtain ⟨r, hr, y', hy', rfl⟩ := kv_in (d := d0) hK hlk
      have hv := kv_lt hr hy'
      exact load_apart (n := cacheBytes P.extraNumBlocks P.extraBlockStride) (by omega)
        (by unfold cacheBytes; omega) (hp.extraKvApartO.resolve_left hne)
        (hp.extraKvApartLse.resolve_left hne)

/-- **The kinds of a global access**: an access of a byte outside shared memory is the LSE store
of a lane, a slot of an output tensor store, or a tensor load's read of an input byte. -/
theorem global_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {e : Accessor} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Intent e a w) (hc : a.Covers l) (hs : l.space ≠ .shared) :
    GlobalAt P L X l e w := by
  rcases e with ⟨g, k⟩ | ⟨⟨g, k⟩, p⟩
  · have hgl : a.loc.space = .global := by
      rcases access_place hp hX hFw hi with h | ⟨h, -⟩
      · exact h
      · exact absurd (hc.1.trans h) hs
    obtain ⟨rfl, pc, bs, hget, hat, hl⟩ := global_access hp hX hFw hi hgl
    exact lse_cls hp hX hFw hget hat hl hc
  · rcases async_ref hX hi with href | ⟨x, y, z, s, addr, hp', hi', hl, hsz⟩ |
      ⟨x, y, z, s, addr, rfl, hi', hl, hsz⟩
    · exact absurd (async_shRef_shared hp hX hFw href hc) hs
    · rcases hp' with rfl | rfl
      · obtain ⟨rfl, -⟩ := hi
        exact store_cls hp hX hFw hnu hi' hl hsz hc
      · obtain ⟨-, s', addr', ⟨pc', he'⟩, hred, -⟩ := hi
        obtain ⟨pc, he⟩ := hi'
        rw [he] at he'
        simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at he'
        obtain ⟨-, -, rfl⟩ := he'
        rw [(tensorStoreForm hX ⟨pc, he⟩).2.2] at hred
        cases hred
    · obtain ⟨rfl, -⟩ := hi
      exact load_cls hp hX hFw hi' hl hsz hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # An output tensor store is issued once per CTA, warp and chunk

Two tensor stores of one CTA, of one warp and of one chunk (the same first box column) are one
event: each follows its lane's election, which names the lane itself (`wg0_outKey`), so the
elected lanes of the warp are one (`ElectOk`); and the store is the second event after its
barrier-9 event of a fixed ordinal, which a lane has once. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The first box column `128 w + col` determines the chunk of the warp. -/
private theorem chunk_eq {w c c' : Nat} (hc : c < 4) (hc' : c' < 4)
    (h : 128 * w + [0, 64, 256, 320].getD c 0 = 128 * w + [0, 64, 256, 320].getD c' 0) :
    c = c' := by
  interval_cases c <;> interval_cases c' <;> simp_all

private theorem pc_inj {c c' : Nat} (hc : c < 4) (hc' : c' < 4)
    (h : [1358, 1516, 1673, 1831].getD c 0 = [1358, 1516, 1673, 1831].getD c' 0) : c = c' := by
  interval_cases c <;> interval_cases c' <;> simp_all

/-- A barrier-9 event of a lane counts once more than the events before it. -/
private theorem count_bar {g j j' pc : Nat} (hj : X.get (g, j) = some ⟨pc, .bar 9 (some 128) .sync⟩)
    (hlt : j < j') :
    ((X.tr g).take j).countP (Execution.isBarId 9) <
      ((X.tr g).take j').countP (Execution.isBarId 9) := by
  have hl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  have hg : (X.tr g)[j] = ⟨pc, .bar 9 (some 128) .sync⟩ := by
    have := hj
    simp only [Execution.get] at this
    exact Option.some.inj (by rw [← this]; exact (List.getElem?_eq_getElem hl).symm)
  have h1 : ((X.tr g).take (j + 1)).countP (Execution.isBarId 9) =
      ((X.tr g).take j).countP (Execution.isBarId 9) + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem hl, List.countP_append]
    simp [hg, Execution.isBarId]
  have h2 : ((X.tr g).take (j + 1)).countP (Execution.isBarId 9) ≤
      ((X.tr g).take j').countP (Execution.isBarId 9) :=
    (List.take_sublist_take_left (by omega)).countP_le
  omega

/-- **An output tensor store is one event per CTA, warp and chunk**: two tensor stores of lanes of
one CTA and warp with the same first box column are the same event. -/
theorem store_unique (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k g' k' a a' : Nat} {s s' : TensorStore.Spec}
    (hi : X.TensorStoreIssue (g, k) a s) (hi' : X.TensorStoreIssue (g', k') a' s')
    (hc : g / L.block = g' / L.block) (hw : MbarRow.warp L g = MbarRow.warp L g')
    (hx : s.origin 0 = s'.origin 0) : g = g' ∧ k = k' := by
  obtain ⟨-, -, c, hc4, hg0, ho⟩ := tensor_store_origin hp hX hFw hnu hi
  obtain ⟨-, -, c', hc4', hg0', ho'⟩ := tensor_store_origin hp hX hFw hnu hi'
  have h0 := (boxOrigin_zero ho).symm.trans (hx.trans (boxOrigin_zero ho'))
  have hcc : c = c' := by
    rw [hw] at h0
    exact chunk_eq hc4 hc4' (by exact_mod_cast h0)
  subst hcc
  obtain ⟨-, c1, hc1, -, j, pc, hk, hj, hcnt, hget, pce, inst, hel⟩ :=
    wg0_outKey hp hX hFw hnu hi
  obtain ⟨-, c1', hc1', -, j', pc', hk', hj', hcnt', hget', pce', inst', hel'⟩ :=
    wg0_outKey hp hX hFw hnu hi'
  have e1 : c1 = c := by
    have := (hg0.symm.trans hget)
    simp only [Option.some.injEq, Event.mk.injEq] at this
    exact (pc_inj hc1 hc4 this.1.symm)
  have e1' : c1' = c := by
    have := (hg0'.symm.trans hget')
    simp only [Option.some.injEq, Event.mk.injEq] at this
    exact (pc_inj hc1' hc4 this.1.symm)
  rw [e1] at hcnt
  rw [e1'] at hcnt'
  obtain ⟨_, hge⟩ := hi
  obtain ⟨_, hge'⟩ := hi'
  have hwarp : SameWarp L g g' := by
    refine ⟨⟨V5.Frame.lt_of_get hX hge, V5.Frame.lt_of_get hX hge', hc⟩, ?_⟩
    simp only [MbarRow.warp, tidOf_x_eq hp] at hw
    simpa only [hp.block] using hw
  have hlead := hX.elect.2.2 (g, j + 1) (g', j' + 1) pce pce' (2 ^ 32 - 1) inst inst'
    (PTX.laneOf L g) (PTX.laneOf L g') hel hel' hwarp
  have hgg : g = g' := by
    simp only [PTX.laneOf, hp.block] at hlead hwarp hc
    obtain ⟨-, hw'⟩ := hwarp
    simp only [hp.block] at hw'
    omega
  subst hgg
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact absurd hcnt' (by have := count_bar hj h; omega)
  · omega
  · exact absurd hcnt (by have := count_bar hj' h; omega)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

section
public section

/-! # The named barriers' participant warps

`barIn id w`: warp `w` of a CTA takes part in named barrier `id`: warpgroup 0's warps 0–3 in
`wg0_sync` (barrier 9), the warp pairs `{0, 2}` and `{1, 3}` in barriers 10 and 11, every warp
of the CTA (warps 0–11) in the startup's barrier 0 and in `everyone_sync` (barrier 12).
`barWarps id` is the set of them. The groups are proved from the barrier rows in
`Protocol/Bar/Group.lean`; the progress at a `bar.sync` takes them as a hypothesis. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- **Warp `w` takes part in named barrier `id`.** -/
@[expose]
def barIn (id w : Nat) : Bool :=
  if id = 9 then decide (w < 4)
  else if id = 10 ∨ id = 11 then decide (w < 4 ∧ w % 2 = id - 10)
  else decide (w < 12)

/-- The participant warps of named barrier `id`. -/
@[expose]
def barWarps (id : Nat) : Finset Nat := (Finset.range 12).filter fun w => barIn id w = true

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # Progress at a named barrier

A pending lane blocked at a `bar.sync` steps (`VProgress.barGroup_sync_stepsUQ`) once
every barrier has its participant group (`hgroup`, the statement of `Protocol/Bar/Group.lean`'s
`bar_group`, the warps `barIn id`). The time table's two facts are taken privately here:

* after a barrier event the lane's state is later (`bar_after`): the startup's barrier 0 (time
  `99`) enters a warpgroup (time at least `100`), warpgroup 0's barriers raise its place
  (`Wg0.place_next`), barrier 12 of warps 4–11 is followed by the exit (`bar12_after`);
* the lag (`bar_lag`): a participant with no more events on the barrier than the lane before its
  event has not exited and is no later. Barrier 0: `bar0_at`, `bar0_lag`; barriers 9–11 and 12
  among warps 0–3: `w0_lagId`; barrier 12 otherwise: the lane is at `endSlot` with no earlier
  barrier-12 event (`w0_end`, `bar12_at`) and a lane without one is no later than `endSlot`
  (`w0_noBar12`, `bar12_lag`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g y : Nat}

private theorem w0IdCnt_end {R p B : Nat} (hp : p < 2) (h : B ≤ 3 * R + 6) :
    w0IdCnt R p 12 B = 0 := by
  unfold w0IdCnt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro o ho
  simp only [List.mem_range] at ho
  unfold Wg0.idAt
  split_ifs <;> simp <;> omega

private theorem barPlace_end (R : Nat) : wg0Org + Wg0.barPlace R (3 * R + 6) = endSlot := by
  have h1 : ¬ 3 * R + 6 < 3 * R := by omega
  have h2 : 3 * R + 6 ≠ 3 * R := by omega
  have h3 : 3 * R + 6 ≠ 3 * R + 1 := by omega
  have h4 : ¬ 3 * R + 6 < 3 * R + 6 := by omega
  unfold Wg0.barPlace
  simp only [h1, h2, h3, h4, ↓reduceIte]
  have : wg0Org ≤ endSlot := by decide
  unfold Wg0.endPlace
  omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X)
include hp hX hFw hnu

/-- A barrier-12 event of warps 0–3 is at `endSlot`, with none before it. -/
private theorem w0_end (hw : warp L g < 4) {j pc : Nat} {c : Option Nat} {md : BarMode}
    {σ : (thread P L g).D} (he : X.get (g, j) = some ⟨pc, .bar 12 c md⟩) (h103 : 103 ≤ pc)
    (hσ : threadStateAt P L X g j = some (some σ)) :
    time P L g σ = endSlot ∧ ((X.tr g).take j).countP (Execution.isBarId 12) = 0 := by
  obtain ⟨ht, hB, hI⟩ := w0_atBar hp hX hFw hw he h103 hσ
  have hB' : w0BarCnt X g j = 3 * blocksOf P L (g / L.block) + 6 := by
    unfold Wg0.idAt at hI
    split_ifs at hI <;> omega
  refine ⟨by rw [ht, hB', barPlace_end], ?_⟩
  rw [w0_idCnt hp hX hFw hw (by omega) (Nat.le_refl _) j hnu, hB']
  exact w0IdCnt_end (Nat.mod_lt _ (by omega)) (Nat.le_refl _)

/-- A lane of warps 0–3 without a barrier-12 event is no later than `endSlot`. -/
private theorem w0_noBar12 (hw : warp L y < 4) (hy : y < L.threads)
    (h0 : (X.tr y).countP (Execution.isBarId 12) = 0) :
    (∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X y ≤ endSlot := by
  have hc := w0_idCnt hp hX hFw hw (by omega) (Nat.le_refl 12) (X.tr y).length hnu
  rw [List.take_length, h0] at hc
  have hle : w0BarCnt X y (X.tr y).length ≤ 3 * blocksOf P L (y / L.block) + 6 := by
    by_contra hlt
    have h1 := w0IdCnt_mono (R := blocksOf P L (y / L.block)) (p := warp L y % 2) (id := 12)
      (show 3 * blocksOf P L (y / L.block) + 6 + 1 ≤ w0BarCnt X y (X.tr y).length by omega)
    rw [w0IdCnt_succ, w0IdCnt_end (Nat.mod_lt _ (by omega)) (Nat.le_refl _)] at h1
    simp [Wg0.idAt] at h1
    omega
  obtain ⟨hx, ht⟩ := w0_lagB hp hX hFw hw hy (Nat.le_refl _) hle (noUbBefore_of_noUb hnu)
  exact ⟨hx, by rw [barPlace_end] at ht; exact ht⟩

end

/-- A state after a barrier-0 event is at time at least `100`. -/
private theorem after_bar0 (hFw : Follow P L X) (hg : g < L.threads) {i : Nat}
    {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g i = some (some σ))
    (hc : 0 < ((X.tr g).take i).countP isBar0) : 100 ≤ time P L g σ := by
  have hJ := (follow_iff.mp hFw g hg i).2 σ hσ
  have hn := state_count hσ .bar0
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
    obtain ⟨hR, -, -⟩ := hJ
    have h0 : n .bar0 = 0 := by
      obtain ⟨site, x1, x2⟩ := d
      cases site <;> simp only [Startup.Ref] at hR <;> first | exact hR.2 |
        simp [Startup.exitOf] at hx
    simp only [cls] at hn
    omega
  · cases i with
    | wg0 => simp only [time, fragTime, wg0Time, roleBase]; omega
    | dequant => simp only [time, fragTime, dequantTime, idleBase, roleBase]; omega
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · simp only [time, fragTime, wg1Time, roleBase]; omega
      · cases j
        case idle =>
          cases d <;> simp only [time, fragTime, wg1Time, idleTime, Wg1.itime, idleBase,
            roleBase, endSlot, loopBase, stride, blockCap] <;> omega
        all_goals simp only [time, fragTime, wg1Time, mmaTime, tmaTime, indexTime, idleBase,
          roleBase]; omega
      · simp [time, fragTime, wg1Time, idleBase, roleBase]
  · simp [time, roleBase]

/-- A barrier event of warpgroup 0 raises the lane's place. -/
private theorem w0_after (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) (hw : warp L g < 4) {j pc id : Nat}
    {c : Option Nat} {md : BarMode} {σ σ' : (thread P L g).D}
    (he : X.get (g, j) = some ⟨pc, .bar id c md⟩) (h103 : 103 ≤ pc)
    (hσ : threadStateAt P L X g j = some (some σ))
    (hσ' : threadStateAt P L X g (j + 1) = some (some σ')) :
    time P L g σ < time P L g σ' := by
  obtain ⟨σm, hσm, hn⟩ := prev_state he hσ'
  rw [hσ] at hσm
  cases hσm
  rcases w0_bst hFw hnu hw hg hσ with ⟨d, n, rfl, -⟩ | ⟨d, n, rfl, hC, -, -⟩
  · obtain ⟨σ0, hσ0, -, hi, -, hpc⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
    rw [hσ] at hσ0
    cases hσ0
    have h2 : (⟨pc, .bar id c md⟩ : Event).pc ≤ 97 := by rw [hpc]; exact startup_pc hi
    simp only at h2
    omega
  · rw [next_frag] at hn
    obtain ⟨d', hs, rfl⟩ := map_some hn
    have hs' : Proof.Wg0.Control.succ P L g (warpW L g) d ⟨pc, .bar id c md⟩ = some (some d') := hs
    rcases Wg0.place_next hC hs' with ⟨-, hk⟩ | hlt
    · simp [Event.counts] at hk
    · simp only [time, fragTime, wg0Time, Wg0.time]
      omega


section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X) (hR : BarRows P L X)
include hp hX hFw hnu hR

/-- **After a barrier event the lane's state is later**, or the lane has no state after it. -/
private theorem bar_after (hg : g < L.threads) {j pc id : Nat} {c : Option Nat} {md : BarMode}
    {σ : (thread P L g).D} (he : X.get (g, j) = some ⟨pc, .bar id c md⟩)
    (hσ : threadStateAt P L X g j = some (some σ)) :
    (∃ σ', threadStateAt P L X g (j + 1) = some (some σ') ∧
      time P L g σ < time P L g σ') ∨ threadStateAt P L X g (j + 1) = none := by
  rcases h1 : threadStateAt P L X g (j + 1) with _ | _ | σ'
  · exact .inr rfl
  · exact absurd h1 ((follow_iff.mp hFw g hg (j + 1)).1)
  refine .inl ⟨σ', rfl, ?_⟩
  rcases bar_use hR hg he rfl with ⟨-, -, h⟩ | ⟨⟨hw, h103, -⟩, -⟩ | ⟨⟨hw, -⟩, -, h⟩ |
    ⟨⟨hw, -⟩, -, h⟩ | ⟨⟨hw, -⟩, -, h⟩ | ⟨⟨hw, -⟩, -, h⟩ | ⟨⟨hw, -⟩, -, h⟩
  · simp only [BarRow.Cta, Kind.bar.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have ht := (bar0_at hp hX hFw hR he hσ).1
    have hc : 0 < ((X.tr g).take (j + 1)).countP isBar0 := by
      have he' : (X.tr g)[j]? = some ⟨pc, .bar 0 none .sync⟩ := he
      rw [List.take_add_one, he', Option.toList_some, List.countP_append]
      simp [isBar0_barId, Execution.isBarId]
    have := after_bar0 hFw hg h1 hc
    omega
  · exact w0_after hp hX hFw hnu hg hw he h103 hσ h1
  all_goals
    simp only [Kind.bar.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact bar12_after hp hX hFw hnu (by omega) hg he hσ h1

/-- **The lag at a barrier**: a participant with no more events on the barrier than the lane
before its event has not exited and is no later. -/
private theorem bar_lag (hg : g < L.threads) (hy : y < L.threads)
    (hc : y / L.block = g / L.block) {j pc id : Nat} {cnt : Option Nat} {σ : (thread P L g).D}
    (hG : barIn id (warp L y) = true) (he : X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩)
    (hσ : threadStateAt P L X g j = some (some σ))
    (hle : (X.tr y).countP (Execution.isBarId id) ≤
      ((X.tr g).take j).countP (Execution.isBarId id)) :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X y ≤ time P L g σ := by
  have h12 : ∀ t, t = endSlot →
      (X.tr y).countP (Execution.isBarId 12) = 0 →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ V5.Progress.threadTime (timed P L) X y ≤ t := by
    rintro t rfl h0
    by_cases hwy : warp L y < 4
    · exact w0_noBar12 hp hX hFw hnu hwy hy h0
    · exact bar12_lag hp hX hFw hnu (by omega) hy h0
  rcases bar_use hR hg he rfl with ⟨-, -, h⟩ | ⟨⟨hw, h103, -⟩, -⟩ | ⟨⟨hw, -⟩, -, h⟩ |
    ⟨⟨hw, -⟩, -, h⟩ | ⟨⟨hw, -⟩, -, h⟩ | ⟨⟨hw, -⟩, -, h⟩ | ⟨⟨hw, -⟩, -, h⟩
  · simp only [BarRow.Cta, Kind.bar.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    obtain ⟨ht, h0⟩ := bar0_at hp hX hFw hR he hσ
    rw [h0] at hle
    obtain ⟨hx, hle'⟩ := bar0_lag hp hX hFw hnu hy (by omega)
    exact ⟨hx, by rw [ht]; exact hle'⟩
  · obtain ⟨-, -, hI⟩ := w0_atBar hp hX hFw hw he h103 hσ
    have hp2 : warp L g % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases hwy : warp L y < 4
    · refine w0_lagId hp hX hFw (noUbBefore_of_noUb hnu) hy hc hw hwy ?_ he h103 hσ hle
      unfold Wg0.idAt at hI
      unfold barIn at hG
      split_ifs at hI hG <;> simp at hG <;> omega
    · have hid : id = 12 := by
        unfold Wg0.idAt at hI
        unfold barIn at hG
        split_ifs at hI hG <;> simp at hG <;> omega
      subst hid
      obtain ⟨ht, h0⟩ := w0_end hp hX hFw hnu hw he h103 hσ
      rw [h0] at hle
      exact h12 _ ht (by omega)
  all_goals
    simp only [Kind.bar.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    obtain ⟨ht, h0⟩ := bar12_at hp hX hFw hnu (by omega) he hσ
    rw [h0] at hle
    exact h12 _ ht (by omega)

end

/-- The warp of a lane is its CTA-local warp index. -/
private theorem warp_eq (hp : Pre P L m) (y : Nat) : warp L y = y % L.block / 32 := by
  simp only [warp, tidOf_x_eq hp, hp.block]

/-- **A lane blocked at a `bar.sync` steps**, given every barrier's participant group
(`Protocol/Bar/Group.lean`, `bar_group`). -/
theorem bar_steps (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow P L X) (hR : BarRows P L X)
    (hgroup : ∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id ∧
        ∀ w ∈ q, barIn id w = true)
    {g : Nat} (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hw : V5.Progress.BarWait L X g) : V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  rw [timed_eq]
  exact VProgress.barGroup_sync_stepsUQ (M := ⟨threadSite P L, time P L⟩) wfQuiet_all
    (fun _ _ => threadSite_sound hp) hs hgroup
    (fun hg he hσ => by
      exact bar_after hp hX hFw hnu hR hg he hσ)
    (fun hg hy hc hG he hσ hle => by
      have h := bar_lag hp hX hFw hnu hR hg hy hc (by rw [warp_eq hp]; exact hG) he
        hσ hle
      rw [timed_eq] at h
      exact h)
    (fun h k hh => (follow_site_iff.mp hFw h hh k).1) hmax hpd hrel hw

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A released lane at a warp collective steps

`coll_quiet_steps`: a pending released lane whose next event is at a warp instruction with a
static part (`CollIns`: a shuffle with immediate lane operands, an election, a warp barrier)
steps, given the kernel's warp-collective facts `CollRel` (one `VProgress.WarpCollRel` of the glued
thread machine, keyed by the warp) and that every lane has drained its selected stores. The code
has no ballot (`kernel_noBallot`; its mode vote at pc 578 is no warp collective of the count), so
the classifier rules out ballot events in the trace. Cancellation and undefined behaviour are
handled here: no lane is canceled, and a fault of a released lane is a step. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- The code has no ballot instruction. -/
private theorem kernel_noBallot : kernel.code.all (fun ins => V5.opEventClass ins.op != .vote) =
    true := by
  decide +kernel

private theorem trace_noBallot {L : Launch} {m : Mem0} {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X)
    {i : EvId} {pc mask : Nat} {agrees : Bool} {bits : BitVec 32} :
    X.get i ≠ some ⟨pc, .vote mask agrees bits⟩ := by
  intro he
  rcases V5.Core.get_source hX he with ⟨f, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  · have hclass := V5.fires_eventClass hf
    have hop : V5.opEventClass ins.op = .vote := by
      generalize V5.opEventClass ins.op = cls at hclass ⊢
      cases cls <;> first | rfl | cases hclass
    have hall := List.all_eq_true.mp kernel_noBallot ins (List.mem_of_getElem? hc)
    simp [hop] at hall

/-- **The kernel's warp-collective facts** for one execution. -/
def CollRel (P : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop :=
  VProgress.WarpCollRel m ⟨threadSite P L, time P L⟩ X (warpKey L) (CollAt P L)

/-- **A released pending lane at a warp collective steps**, given the kernel's collective facts
and that every lane has drained its selected stores. -/
theorem coll_steps_pend (hc : VProgress.NextEnvQ L kernel Assumptions.all m X) (hp : Pre P L m)
    (hs : SafeGoal kernel Assumptions.all L m) (hFw : Follow P L X)
    (hd : ∀ h, TensorStore.Drained drainSel X h) (hW : CollRel P L m X)
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g) (hat : PendAtColl P L X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hc.max.1
  obtain ⟨σ, hσ, hAt⟩ := pendAtColl_iff.1 hat
  have hlaunch := launched_all hX
  have hcl := noCanceled hX
  have ht : V5.Frame.Tracked (threadSite P L) X :=
    fun h k hh => (follow_site_iff.mp hFw h hh k).1
  rw [timed_eq]
  exact VProgress.warpColl_steps_relNB (fun {_ _ _ _ _} => trace_noBallot hX)
    (fun hsw => warpKey_eq hsw)
    (fun _ _ => threadSite_sound hp) hs ht hW (by rw [hp.block]) hlaunch hcl
    (wf_appendLanes hX hd) (VProgress.fault_extension hX hlaunch hc)
    hc.max hpd hσ hAt hrel

/-- **A released pending lane whose next event is a warp collective steps.** -/
theorem coll_quiet_steps (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hs : SafeGoal kernel Assumptions.all L m) (hFw : Follow P L X)
    (hd : ∀ h, TensorStore.Drained drainSel X h) (hW : CollRel P L m X)
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → CollIns ins) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, -, -, -, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[e.pc]? = some ins := by
    obtain ⟨ins, h, -⟩ := next_site hp hFw hn hub
    exact ⟨ins, h⟩
  exact coll_steps_pend hc hp hs hFw hd hW hpd hrel
    (pendAtColl_iff.2 ⟨σ, hσ, ins, hpc ▸ hins, hk ins hins⟩)


/-! ## The relation itself

`coll_rel`: `CollRel` for every consistent execution that follows the role tables, by
`VProgress.warpCollRel_of_pairsV`. The facts of two lanes of a warp come from the warp's
classification (`cls_of`, `warpPair_of_cls`); the static part of a collective is the
instruction's: its immediate operands for a shuffle, the full-mask election for the eight
elections (`elect_tmpl_at`). Every barrier has its participant group (`hgrp`, `bar_group`). -/

/-- The code's elections are at the eight election pcs. -/
private theorem elect_ck : kernel.code.zipIdx.all (fun x =>
    !electOp x.1.op || decide (x.2 ∈ ([16, 31, 1350, 1507, 1664, 1822, 1853, 2165] : List Nat))) =
      true := by
  decide +kernel

/-- The code's immediate static parts are full. -/
private theorem full_ck : kernel.code.all (fun ins => (VProgress.opShape ins.op).all fun s =>
    match s with
    | .shfl .. => true
    | .elect mk | .warpBar mk | .vote mk => mk == 4294967295) = true := by
  decide +kernel

private theorem elect_pc {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins)
    (he : electOp ins.op = true) : ElectPc pc := by
  have hz : (ins, pc) ∈ kernel.code.zipIdx := by
    rw [List.mem_iff_getElem?]
    exact ⟨pc, by simp [List.getElem?_zipIdx, h]⟩
  have := List.all_eq_true.mp elect_ck _ hz
  simp only [he, Bool.not_true, Bool.false_or, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false] at this
  exact this

private theorem pcShape_full {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins) :
    (pcShape pc).Full := by
  have hs : pcShape pc = (VProgress.opShape ins.op).getD (.elect 4294967295) := by simp [pcShape, h]
  rw [hs]
  have hi : ins ∈ kernel.code := List.mem_of_getElem? h
  have := List.all_eq_true.mp full_ck _ hi
  cases ho : VProgress.opShape ins.op with
  | none => exact rfl
  | some s =>
    simp only [ho, Option.all_some] at this
    cases s <;> simp_all [V5.Progress.CollShape.Full]

private theorem collIns_warp {ins : Instr} (h : CollIns ins) : ∃ w, ins.op = .warp w := by
  rcases h with h | h
  · cases hop : ins.op <;> simp_all [VProgress.opShape]
  · cases hop : ins.op <;> simp_all [electOp]

/-- **The template of a state at a collective** is undefined behaviour or has the static part of
the state's pc. -/
private theorem tmpl_collS {σ : (thread P L g).D} (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) {t : TState} {ins : Instr} (hat : (thread P L g).AtD σ t)
    (hc : kernel.code[(thread P L g).pc σ]? = some ins) (hci : CollIns ins) :
    (∃ f, eventTmpl Assumptions.all L g t ins.op = .ub f) ∨
      V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) = some (collS P L g σ) := by
  cases ho : VProgress.opShape ins.op with
  | some s =>
    have hS : collS P L g σ = s := by simp [collS, pcShape, hc, ho]
    rw [hS]
    exact VProgress.warpOp_tmpl ho
  | none =>
    right
    have he : electOp ins.op = true := by
      rcases hci with h | h
      · simp [ho] at h
      · exact h
    have hS : collS P L g σ = .elect 4294967295 := by simp [collS, pcShape, hc, ho]
    rw [hS]
    exact elect_tmpl_at hJ hi hat hc (elect_pc hc he)

/-- **The warp collectives of the kernel**, given every barrier's participant group. -/
theorem coll_rel (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X)
    (hgrp : ∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id) :
    CollRel P L m X := by
  have hF := follow_iff.mp hFw
  -- a collective event is fired from a state at a collective
  have hP : ∀ {g k : Nat} {σ : (thread P L g).D} {e : Event}, g < L.threads →
      threadStateAt P L X g k = some (some σ) → X.get (g, k) = some e →
      V5.Progress.isWarpColl e = true → CollAt P L g σ := by
    intro g k σ e hg hσ he hc
    obtain ⟨A, ⟨C⟩, hAg, -⟩ := cls_of hp hX hFw hub hg
    exact C.isP hAg hσ he hc
  unfold CollRel
  refine VProgress.warpCollRel_of_pairsV (M := ⟨threadSite P L, time P L⟩) (S := collS P L)
    (fun {g h} hg hh hk => ?_) (fun {g k d} hg hpos => ?_) (fun {g k e d} hg hσ he hc => ?_)
    (fun {g d} hg hσ hat t ins hAt hinv hins => ?_)
    (fun {g h} hs => ?_)
  · exact ⟨⟨hg, hh, congrArg Prod.fst hk⟩, congrArg Prod.snd hk⟩
  · have hAt : CollAt P L g d := by
      rcases hpos.2 with ⟨e, he, hc⟩ | ⟨-, hat⟩
      · exact hP hg hpos.1 he hc
      · exact hat
    obtain ⟨ins, hins, -⟩ := hAt
    exact pcShape_full hins
  · have hAt := hP hg hσ he hc
    obtain ⟨ins, hins, hci⟩ := hAt
    have hub' : ∀ f, e.kind ≠ .ub f := fun f hf => by
      obtain ⟨pc, kd⟩ := e
      simp only at hf
      subst hf
      simp [V5.Progress.isWarpColl] at hc
    obtain ⟨t, ins', o, hat, hi, hc', hf⟩ :=
      thread_fired_site hp hX he hσ hub'
    obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hins)
    obtain ⟨s, hs1, hs2⟩ := VProgress.fires_shape hf hc
    rcases tmpl_collS ((hF g hg k).2 d hσ) hi hat hins hci with ⟨f, hf'⟩ | hsh
    · rw [hf'] at hf
      simp only [Fires] at hf
      exact absurd (by rw [hf.1]) (hub' f)
    · rw [hs1] at hsh
      rw [hs2, Option.some.inj hsh]
  · rw [threadSite_pc d] at hins
    obtain ⟨ins', hins', hci⟩ := hat
    obtain rfl : ins' = ins := Option.some.inj (hins'.symm.trans hins)
    obtain ⟨w, hw⟩ := collIns_warp hci
    refine ⟨by rw [hw]; rfl, ?_⟩
    have hFg := (hF g hg (X.tr g).length).2 d hσ
    exact tmpl_collS hFg ((threadSite_inv d).mp hinv)
      ((threadSite_atD d t).mp hAt) hins hci
  · obtain ⟨A, ⟨C⟩, hAg, hall⟩ := cls_of hp hX hFw hub hs.1.1
    exact warpPair_of_cls hp hX hFw hub hgrp C hs hAg (hall _ hs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # A lane of warp 4 or 5 before its election

The producer facts of the MMA and TMA lanes (`Mma/Export/{Time,Ring}.lean`,
`Tma/Export/Time.lean`) start from the elected lane's election event. When no lane of the warp
has elected, the lane the channels fall back to (`tmaThread`: thread `c * L.block + 160`; the
MMA analogue `c * L.block + 128`) is covered here: a lane of warp 4 (5) without an event at the
election's pc 1853 (2165) has no `exit` event and its glued time is at most `electSlot`
(`Lib/Slots.lean`: before the `q_utccp` slot and every block's frame), so it is short of every
channel event of the lag rows (`mma_preElect`, `tma_preElect`; per CTA for the warp's first lane
when no lane of the warp has elected: `mma_firstPre`, `tma_firstPre`).

How the lag rows use it (`VProgress.LagN.early`: `threadTime < τ (count + δ)`; `exit`): with no
counted event the producer must be before `τ δ`; `electSlot < qUtccpSlot` covers `q_utccp`
(`τ _ = qUtccpSlot`) and `electSlot < frame r + o` (`elect_lt`) every ring slot (`raw_ready`
`rrArr`, `qk_done` `qkCommit`, `sv_done` `svCommit`); the `exit` obligation is vacuous.

Proof: `Common/PreElect.lean` (`pre_cls`, `pre_hist`) with the three cases of the glued time
(`time_last`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem el_time (r : SubEntry) (hw : ElWarp L g r) : elTime r ≤ electSlot := by
  cases r <;> simp only [ElWarp] at hw <;> simp [elTime, electSlot, idleBase, roleBase, tmaOrg]

/-- The principle: no exit, time at most `electSlot`. -/
private theorem pre_core (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) {r : SubEntry}
    (hw : ElWarp L g r) (hno : ∀ k e, X.get (g, k) = some e → e.pc ≠ elPc r) :
    (∀ k pc, X.get (g, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X g ≤ electSlot := by
  have hT := el_time r hw
  have hpost : ∀ i σ, threadStateAt P L X g i = some (some σ) → ¬ PostE r σ :=
    fun i σ hσ hP => by
      obtain ⟨j, -, e, he, hpc⟩ := pre_hist hp hX hFw hnu hg hw i σ hσ hP
      exact hno j e he hpc
  have hS := elect_le
  simp only [wg0Org] at hS
  refine ⟨fun k pc he => ?_, time_last (Q := fun t => t ≤ electSlot) (Nat.zero_le _)
    (fun σ hσ => ?_) fun σ f hσ hf _ => ?_⟩
  · have h103 := startup_exit hp hX hFw he
    obtain ⟨σ, hσ, -, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun _ h => by cases h)
    rcases pre_cls hp hX hFw hg hw hσ with ⟨d, n, rfl, hx⟩ | ⟨s, n, rfl⟩ | h | ⟨-, h⟩
    · have := startup_pc_le (P := P) hx
      change pc = d.site.pc at hpc
      omega
    · have hx := hi.2
      cases s <;> simp [selectRole, wg1Enter, Wg1.exitOf] at hx <;>
        simp [table, fragEv, wg1Ev, Wg1.Ev] at hev
    · exact hpost k σ hσ h
    · exact hno k _ he (h _ he fun _ h => by cases h)
  · rcases pre_cls hp hX hFw hg hw hσ with ⟨d, n, rfl, hx⟩ | ⟨s, n, rfl⟩ | h | ⟨h, -⟩
    · have := Startup.time_lt (d := d) (by simpa [startupEnter] using hx)
      simp only [time]
      omega
    · have := Wg1.time_le s
      simp only [time, fragTime, wg1Time, roleBase]
      omega
    · exact (hpost _ σ hσ h).elim
    · omega
  · have he : X.get (g, (X.tr g).length - 1) = some f := hf
    have hu : ∀ fl, f.kind ≠ .ub fl := fun fl h => hnu ⟨_, f.pc, fl, by rw [he, ← h]⟩
    rcases pre_cls hp hX hFw hg hw hσ with ⟨d, n, rfl, hx⟩ | ⟨s, n, rfl⟩ | h | ⟨-, h⟩
    · have := Startup.time_lt (d := d) (by simpa [startupEnter] using hx)
      simp only [time]
      omega
    · have := Wg1.time_le s
      simp only [time, fragTime, wg1Time, roleBase]
      omega
    · exact (hpost _ σ hσ h).elim
    · exact (hno _ f he (h f hf hu)).elim

/-- **A lane of warp 4 before its election**: without an event at pc 1853 it has no `exit` event
and its glued time is at most `electSlot`. -/
theorem mma_preElect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) (hw : MbarRow.warp L g = 4)
    (hno : ∀ k e, X.get (g, k) = some e → e.pc ≠ 1853) :
    (∀ k pc, X.get (g, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X g ≤ electSlot := by
  have hw' : ElWarp L g .mma := by
    simp only [MbarRow.warp, tidOf_x_eq hp] at hw
    simp only [ElWarp, warpOf, tidOf_eq hp]
    exact hw
  exact pre_core hp hX hFw hnu hg hw' hno

/-- **A lane of warp 5 before its election**: without an event at pc 2165 it has no `exit` event
and its glued time is at most `electSlot`. -/
theorem tma_preElect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) (hw : MbarRow.warp L g = 5)
    (hno : ∀ k e, X.get (g, k) = some e → e.pc ≠ 2165) :
    (∀ k pc, X.get (g, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X g ≤ electSlot := by
  have hw' : ElWarp L g .tma := by
    simp only [MbarRow.warp, tidOf_x_eq hp] at hw
    simp only [ElWarp, warpOf, tidOf_eq hp]
    exact hw
  exact pre_core hp hX hFw hnu hg hw' hno

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A released lane at the vote steps

`vote_quiet_steps`: a pending released lane whose next event is at the vote of warpgroup 0 (pc
578, the only mode vote of the code) steps, given the kernel's vote facts `VoteRel` (one
`VProgress.WarpVoteRel` of the glued thread machine, keyed by the warp) and that every lane has
drained its selected stores. `vote_rel` proves them for every consistent execution that follows
the role tables: the template names the full mask (`w0_vote_tmpl`), a lane at the vote is released
(`w0_vote_rel`), the block count bounds the votes (`vote_cnt_lt`, `vote_cnt_exit`), and the lag
is the order of places (`vote_lag`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- **The kernel's vote facts** for one execution. -/
def VoteRel (P : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop :=
  VProgress.WarpVoteRel m ⟨threadSite P L, time P L⟩ X (warpKey L) (VoteAt P L)
    578 (2 ^ 32 - 1) .any

/-- A lane's warp is below 4 as its key says. -/
private theorem warp_key (hp : Pre P L m) (y : Nat) :
    warpOf L y < 4 ↔ (warpKey L y).2 < 4 := by
  simp only [warpOf, tidOf, tidOf_x_eq hp, warpKey, hp.block]

/-- **The vote facts**, given every barrier's participant group. -/
theorem vote_rel (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X)
    (hgrp : ∀ {g i pc id : Nat} {cnt : Option Nat} {md : BarMode}, g < L.threads →
      X.get (g, i) = some ⟨pc, .bar id cnt md⟩ →
      ∃ q : Finset Nat, NamedBar.Shape L cnt q id ∧ NamedBar.Sources L X cnt q id) :
    VoteRel P L m X := by
  unfold VoteRel
  refine ⟨?_, ?_, ⟨fun k => if k.2 < 4 then blocksOf P L k.1 else 0, ?_, ?_⟩, ?_, ?_⟩
  · rintro g d t ins hg hσ ⟨hw, d', n, rfl, hs⟩ hat hi hc
    rw [threadSite_pc (w0S P L g d' n)] at hc
    exact Wg0.w0_vote_tmpl d' hs t ins ((threadSite_atD _ t).mp hat)
      ((threadSite_inv _).mp hi) hc
  · rintro g d hg hσ ⟨hw, d', n, rfl, hs⟩
    exact w0_vote_rel hp hX hFw hub hg hw hσ hs
  · rintro g d hg hσ ⟨hw, d', n, rfl, hs⟩
    have := vote_cnt_lt hp hX hFw hub hw hg hσ hs
    have hk := (warp_key hp g).mp hw
    show _ < (if (warpKey L g).2 < 4 then _ else 0)
    simp only [hk, ↓reduceIte]
    exact this
  · intro g k pc d hg hσ hex
    by_cases hw : warpOf L g < 4
    · have := vote_cnt_exit hp hX hFw hub hw hg hσ hex
      show (if (warpKey L g).2 < 4 then _ else 0) ≤ _
      simp only [(warp_key hp g).mp hw, ↓reduceIte]
      exact this
    · simp [(warp_key hp g).not.mp hw]
  · intro h hpd hn
    have hs : SameWarp L h h := ⟨⟨hpd.1, hpd.1, rfl⟩, rfl⟩
    obtain ⟨A, ⟨C⟩, hAg, hall⟩ := cls_of hp hX hFw hub hpd.1
    exact (warpPair_of_cls hp hX hFw hub hgrp C hs hAg (hall _ hs)).dead hpd hn
  · rintro g h d hg hh hsw hσ ⟨hw, d', n, rfl, hs⟩ hle hnot hne
    have hlag := vote_lag hp hX hFw hub hw hsw hσ hs hle hnot hne
    rw [timed_eq] at hlag
    exact hlag

/-- **A released pending lane at the vote steps** (pc 578): its state is the vote of
warpgroup 0 (`Followed`, the invariant, the role by pc). -/
theorem vote_steps_pend (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hs : SafeGoal kernel Assumptions.all L m) (hFw : Follow P L X)
    (hd : ∀ h, TensorStore.Drained drainSel X h) (hW : VoteRel P L m X)
    (hpd : V5.Frame.Pending L X g) (hat : PendAtPc P L X g 578) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hc.max.1
  obtain ⟨σ, hσ, hi, hpc⟩ := pendAtPc_iff.1 hat
  have hF := follow_iff.mp hFw
  have hJ := (hF g hpd.1 (X.tr g).length).2 σ hσ
  have hV : VoteAt P L g σ := by
    have h := state_role hJ hi
    rw [hpc] at h
    cases h with
    | wg0 d n hR hw hs' _ =>
      exact ⟨hw, d, n, rfl, Wg0.site_vote_of_pc (by simpa using hs'.symm)⟩
    | _ => exfalso; omega
  have hlaunch := launched_all hX
  have hcl := noCanceled hX
  have ht : V5.Frame.Tracked (threadSite P L) X :=
    fun h k hh => (follow_site_iff.mp hFw h hh k).1
  rw [timed_eq]
  exact VProgress.warpVote_steps (fun hsw => warpKey_eq hsw)
    (fun _ _ => threadSite_sound hp) hs ht hW
    (fun l hl => by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hl)
    (by rw [hp.block]) hlaunch hcl (wf_appendLanes hX hd) (VProgress.fault_extension hX hlaunch hc)
    hc.max hpd hσ hV

/-- **A released pending lane whose next event is at the vote steps.** -/
theorem vote_quiet_steps (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hs : SafeGoal kernel Assumptions.all L m) (hFw : Follow P L X)
    (hd : ∀ h, TensorStore.Drained drainSel X h) (hW : VoteRel P L m X)
    (hpd : V5.Frame.Pending L X g) (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hk : e.pc = 578) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, -, hi, -, hpc⟩ := next_state hp hFw hn hub
  exact vote_steps_pend hp hc hs hFw hd hW hpd (pendAtPc_iff.2 ⟨σ, hσ, hi, hpc.symm.trans hk⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

end

section

section

-- domain: consistent
public section

/-! # The global sources of the tensor loads

A global byte a tensor load reads is a byte of the query or of a cache, which `Pre` initializes
(`load_init`), and no write covers it: the only global writes are the LSE stores and the output
stores' slots (`global_at`), and the load's read of the byte is a global access of the third kind,
so the byte is neither (`load_source`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorCopy

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A byte a tensor load reads is initialized**: the byte of a source slot is a byte of the
query or of a cache. -/
theorem load_init (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : EvId} {a : Nat} {s : TensorCopy.Spec} {x y k ad : Nat}
    (hi : X.TensorIssue i a s) (hl : TensorCopy.readLoc s x y k = some ⟨.global, 0, ad⟩) :
    ∃ v, m ⟨.global, 0, ad⟩ = some (some v) := by
  obtain ⟨coord, byte, ad', hlk, hloc⟩ := readLoc_lookup hl
  have had : ad' = ad := by
    have := congrArg Loc.addr hloc
    exact this.symm
  subst had
  rcases tensor_load_map hp hX hFw hi with hq | ⟨d0, hd, hK⟩
  · obtain ⟨e, he, q, hq, hh, hhh, t, ht, y', hy', rfl⟩ := tiled_in (d := s.descriptor) hq hlk
    have := hp.qInput e he q hq hh hhh t ht y' hy'
    simp only [Loc.at] at this
    exact ⟨_, this⟩
  · rw [hd, fourRows_geometry] at hlk
    rcases hK with hK | ⟨-, hK⟩
    · obtain ⟨r, hr, y', hy', rfl⟩ := kv_in (d := d0) hK hlk
      exact ⟨_, hp.kvInput r hr y' hy'⟩
    · obtain ⟨r, hr, y', hy', rfl⟩ := kv_in (d := d0) hK hlk
      exact ⟨_, hp.extraKvInput r hr y' hy'⟩

/-- **A source byte of a tensor load is initialized and never written.** -/
theorem load_source (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {i : EvId} {a : Nat} {s : TensorCopy.Spec}
    (hi : X.TensorIssue i a s) {slot : TensorTransfer.Slot s.descriptor} {ad : Nat}
    (hs : TensorCopy.source s slot = .global ad) :
    (∃ v, m ⟨.global, 0, ad⟩ = some (some v)) ∧
      ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers ⟨.global, 0, ad⟩ := by
  have hl : TensorCopy.readLoc s slot.1.val slot.2.1.val slot.2.2.val =
      some ⟨.global, 0, ad⟩ := by
    rw [TensorCopy.readLoc_source, slotAt_self]
    simp only [Option.bind_some, hs]
  refine ⟨load_init hp hX hFw hi hl, fun w dst bytes hw hc => ?_⟩
  have hrd : X.Intent (.async i (.read (.load slot.1.val slot.2.1.val slot.2.2.val)))
      ({ loc := ⟨.global, 0, ad⟩, size := 1 } : Acc) false :=
    ⟨rfl, s, a, hi, hl, rfl⟩
  have hcv : (({ loc := ⟨.global, 0, ad⟩, size := 1 } : Acc) : Acc).Covers ⟨.global, 0, ad⟩ :=
    ⟨rfl, rfl, Nat.le_refl _, by simp⟩
  have hns : (⟨.global, 0, ad⟩ : Loc).space ≠ .shared := by simp
  have hld := global_at hp hX hFw hnu hrd hcv hns
  have hwr := global_at hp hX hFw hnu hw.intent hc hns
  cases hld with
  | load hO hLs =>
    cases hwr with
    | lse _ _ hLse _ _ => exact hLs hLse
    | store _ _ _ _ _ _ _ _ hOut => exact hO hOut

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The producer lane of warp 4 and of warp 5

The MMA and TMA channels have one producer lane per CTA, chosen by the election at pc 1853
(warp 4) and 2165 (warp 5). An event of a lane at that pc is the election with the full mask
(`mma_atElect`, `tma_atElect`). From it, per CTA `c`, one lane `y` of the warp
(`mma_producer`, `tma_producer`; the lane's facts `MmaProd`, `TmaProd`):

* every lane of the CTA with an event of the role's code after the election (`MmaOn`, `TmaOn`)
  is `y`, so `y` makes all the role's channel events of the CTA;
* EITHER `y` has no `exit` event and its time is at most `electSlot` (no lane of the warp has
  elected and `y` is the warp's first lane, or `y` is the leader that has not reached its
  election yet: `mma_preElect`, `tma_preElect`; for warp 4 also the winner whose election is its
  last event: `mma_wonOn`), so it is short of every channel event of the lag rows;
* OR `y` has the hypothesis of the role's producer facts: for warp 5 its won election
  (`tma_*Early/Exit`), for warp 4 an event of the MMA code after the election
  (`mma_*Early/Exit`, `mma_qUtEarly`).

Proof: the leader of any election of the warp (`elect_leader`, one mask) is the lane `y`; a lane
with a role event won its election (`tma_won_on`, `mma_won`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An event of warp 5's election pc is the election** with the full mask. -/
theorem tma_atElect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 2165) :
    MbarRow.warp L g = 5 ∧ ∃ inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld := by
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  have hub : ∀ f, kd ≠ .ub f := fun f h => hnu ⟨(g, k), 2165, f, by rw [he, h]⟩
  obtain ⟨d, -, -, ⟨h, hk⟩, hl, hw⟩ :=
    tma_at hp hX hFw he hub ⟨show 2162 ≤ 2165 by decide, show 2165 < 2332 by decide⟩
  simp only at h
  have hs : d.site = .elect := by
    cases hs : d.site with
    | elect => rfl
    | leave i => exact absurd hs (hl i)
    | coord0 i | coord1 i | coord2 i | coord3 i | gather i =>
      have := i.isLt
      simp only [hs, Tma.Site.pc, Tma.coordPc] at h
      split_ifs at h <;> omega
    | _ => simp [hs, Tma.Site.pc] at h
  simp only [Tma.EvK, hs] at hk
  rcases hk with hk | ⟨f, hf⟩
  · exact ⟨hw, hk⟩
  · exact absurd hf (hub f)

/-- **An event of warp 4's election pc is the election** with the full mask. -/
theorem mma_atElect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 1853) :
    MbarRow.warp L g = 4 ∧ ∃ inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld := by
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  have hub : ∀ f, kd ≠ .ub f := fun f h => hnu ⟨(g, k), 1853, f, by rw [he, h]⟩
  obtain ⟨d, -, ⟨h, hk⟩, hl, hw⟩ :=
    mma_at hp hX hFw he hub ⟨show 1850 ≤ 1853 by decide, show 1853 < 2162 by decide⟩
  simp only at h
  have hs : d.site = .elect := by
    cases hs : d.site with
    | elect => rfl
    | leave i => exact absurd hs (hl i)
    | qLoad i =>
      simp only [hs, Mma.Site.pc] at h
      omega
    | qCopy i | qk i | pv i =>
      simp only [hs, Mma.Site.pc] at h
      split_ifs at h <;> omega
    | _ => simp [hs, Mma.Site.pc] at h
  simp only [Mma.EvK, hs] at hk
  rcases hk with hk | ⟨f, hf⟩
  · exact ⟨hw, hk⟩
  · exact absurd hf (hub f)

/-- The leader of warp `w`'s elections at `pe` in CTA `c`: the lane every lane with a role event
(`On`) is, which has no event at `pe` or has its won election there. -/
private theorem leader_core (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {w pe : Nat} (hw : w < 12) {On : Nat → Nat → Prop}
    (hat : ∀ g k e, X.get (g, k) = some e → e.pc = pe →
      MbarRow.warp L g = w ∧ ∃ inst ld, e.kind = .elect (2 ^ 32 - 1) inst ld)
    (hwon : ∀ g k e, X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) → On g e.pc →
      MbarRow.warp L g = w ∧
        ∃ k0 inst, X.get (g, k0) = some ⟨pe, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩)
    {c : Nat} (hc : c * L.block < L.threads) :
    ∃ y, y / L.block = c ∧ y < L.threads ∧ MbarRow.warp L y = w ∧
      (∀ g k e, g / L.block = c → X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
        On g e.pc → g = y) ∧
      ((∀ k e, X.get (y, k) = some e → e.pc ≠ pe) ∨
        ∃ k inst, X.get (y, k) = some ⟨pe, .elect (2 ^ 32 - 1) inst (PTX.laneOf L y)⟩) := by
  have hb : L.block = 384 := hp.block
  have hcg : c + 1 ≤ L.grid := by
    simp only [Launch.threads] at hc
    exact Nat.lt_of_mul_lt_mul_right hc
  have hT : (c + 1) * L.block ≤ L.threads := Nat.mul_le_mul_right _ hcg
  rw [hb] at hT hc
  have hcb : c * L.block = c * 384 := by rw [hb]
  have hwp : ∀ g, MbarRow.warp L g = g % 384 / 32 := fun g => by
    simp only [MbarRow.warp, tidOf_x_eq hp]
  have sw : ∀ g h, g < L.threads → h < L.threads → g / L.block = c → h / L.block = c →
      MbarRow.warp L g = w → MbarRow.warp L h = w → SameWarp L g h :=
    fun g h hg hh hgc hhc hgw hhw =>
    ⟨⟨hg, hh, hgc.trans hhc.symm⟩, by rw [hwp] at hgw hhw; rw [hb]; omega⟩
  by_cases hE : ∃ g k e, g / L.block = c ∧ X.get (g, k) = some e ∧ e.pc = pe
  · obtain ⟨g0, k0, e0, hg0c, he0, hpc0⟩ := hE
    obtain ⟨hw0, inst0, ld, hk0⟩ := hat g0 k0 e0 he0 hpc0
    have he0' : X.get (g0, k0) = some ⟨pe, .elect (2 ^ 32 - 1) inst0 ld⟩ := by
      rw [he0, ← hpc0, ← hk0]
    have hld : ld < 32 := (hX.elect.1 _ _ _ _ _ he0').2.2.1
    have hg0 := V5.Frame.lt_of_get hX he0
    have hyc : (c * L.block + 32 * w + ld) / L.block = c := by rw [hb]; omega
    have hyt : c * L.block + 32 * w + ld < L.threads := by omega
    have hyw : MbarRow.warp L (c * L.block + 32 * w + ld) = w := by rw [hwp, hb]; omega
    have hyl : PTX.laneOf L (c * L.block + 32 * w + ld) = ld := by
      simp only [PTX.laneOf, hb]
      omega
    refine ⟨_, hyc, hyt, hyw, fun g k e hgc he hub hon => ?_, ?_⟩
    · obtain ⟨hgw, k1, inst1, hk1⟩ := hwon g k e he hub hon
      have hg := V5.Frame.lt_of_get hX he
      have hl : PTX.laneOf L g = ld :=
        elect_leader hX (e := (g, k1)) (f := (g0, k0)) hk1 he0' (sw g g0 hg hg0 hgc hg0c hgw hw0)
      exact sameWarp_eq_of_lane_eq (sw _ _ hg hyt hgc hyc hgw hyw) (hl.trans hyl.symm)
    · by_cases hy : ∃ k e, X.get (c * L.block + 32 * w + ld, k) = some e ∧ e.pc = pe
      · obtain ⟨k, e, he, hpc⟩ := hy
        obtain ⟨-, inst, ld', hk⟩ := hat _ k e he hpc
        have he' : X.get (c * L.block + 32 * w + ld, k) =
            some ⟨pe, .elect (2 ^ 32 - 1) inst ld'⟩ := by
          rw [he, ← hpc, ← hk]
        have hl : ld' = ld := elect_leader hX (e := (_, k)) (f := (g0, k0)) he' he0'
          (sw _ g0 hyt hg0 hyc hg0c hyw hw0)
        exact .inr ⟨k, inst, by rw [he', hl, hyl]⟩
      · exact .inl fun k e he hpc => hy ⟨k, e, he, hpc⟩
  · have hyc : (c * L.block + 32 * w) / L.block = c := by rw [hb]; omega
    refine ⟨c * L.block + 32 * w, hyc, by omega, by rw [hwp, hb]; omega,
      fun g k e hgc he hub hon => ?_, .inl fun k e he hpc => hE ⟨_, k, e, hyc, he, hpc⟩⟩
    obtain ⟨-, k0, inst, hk0⟩ := hwon g k e he hub hon
    exact (hE ⟨g, k0, _, hgc, hk0, rfl⟩).elim

/-- A producer lane short of every channel event: no `exit` event, time at most `electSlot`. -/
@[expose]
def PreProd (P : Params) (L : Launch) (X : Execution) (y : Nat) : Prop :=
  (∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧ V5.Progress.threadTime (timed P L) X y ≤ electSlot

/-- **The TMA producer of CTA `c`**: a lane of warp 5 of the CTA, short of every channel event
(`PreProd`) or with its won election at pc 2165 (the hypothesis of `tma_*Early`, `tma_*Exit`). -/
@[expose]
def TmaProd (P : Params) (L : Launch) (X : Execution) (c y : Nat) : Prop :=
  y / L.block = c ∧ MbarRow.warp L y = 5 ∧ (PreProd P L X y ∨
    ∃ k inst, X.get (y, k) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L y)⟩)

/-- **The MMA producer of CTA `c`**: a lane of warp 4 of the CTA, short of every channel event
(`PreProd`) or with an event of the MMA code after the election (the hypothesis of
`mma_*Early`, `mma_*Exit`). -/
@[expose]
def MmaProd (P : Params) (L : Launch) (X : Execution) (c y : Nat) : Prop :=
  y / L.block = c ∧ MbarRow.warp L y = 4 ∧ (PreProd P L X y ∨
    ∃ k e, X.get (y, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ MmaOn L y e.pc)

/-- **The TMA producer of CTA `c`**: a lane `y` with `TmaProd` that every lane of the CTA with a
`TmaOn` event is. -/
theorem tma_producer (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {c : Nat} (hc : c * L.block < L.threads) :
    ∃ y, y < L.threads ∧ TmaProd P L X c y ∧
      ∀ g k e, g / L.block = c → X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
        TmaOn L g e.pc → g = y := by
  obtain ⟨y, hyc, hyt, hyw, hone, hst⟩ := leader_core hp hX (w := 5) (pe := 2165) (On := TmaOn L)
    (by decide) (fun g k e he hpc => tma_atElect hp hX hFw hnu he hpc)
    (fun g k e he hub hon =>
      let ⟨k0, _, inst, h⟩ := tma_won_on hp hX hFw he hub hon
      ⟨hon.1.1, k0, inst, h⟩) hc
  refine ⟨y, hyt, ⟨hyc, hyw, ?_⟩, hone⟩
  rcases hst with hno | hwin
  · exact .inl (tma_preElect hp hX hFw hnu hyt hyw hno)
  · exact .inr hwin

/-- **The MMA producer of CTA `c`**: a lane `y` with `MmaProd` that every lane of the CTA with an
`MmaOn` event is. -/
theorem mma_producer (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {c : Nat} (hc : c * L.block < L.threads) :
    ∃ y, y < L.threads ∧ MmaProd P L X c y ∧
      ∀ g k e, g / L.block = c → X.get (g, k) = some e → (∀ f, e.kind ≠ .ub f) →
        MmaOn L g e.pc → g = y := by
  obtain ⟨y, hyc, hyt, hyw, hone, hst⟩ := leader_core hp hX (w := 4) (pe := 1853) (On := MmaOn L)
    (by decide) (fun g k e he hpc => mma_atElect hp hX hFw hnu he hpc)
    (fun g k e he hub hon =>
      let ⟨k0, _, inst, h⟩ := mma_won hp hX hFw he hub ⟨hon.2, hon.1.2.2⟩
      ⟨hon.1.1, k0, inst, h⟩) hc
  refine ⟨y, hyt, ⟨hyc, hyw, ?_⟩, hone⟩
  rcases hst with hno | ⟨k, inst, hk⟩
  · exact .inl (mma_preElect hp hX hFw hnu hyt hyw hno)
  · rcases mma_wonOn hp hX hFw hnu hk with hon | hpre
    · exact .inr hon
    · exact .inl hpre

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A released lane steps, or has a next event

`next_all`: a pending released lane of a maximal execution of a safe launch steps, or its trace
extends consistently by an event that is no undefined behaviour (`VProgress.NextEv`). The lane's
machine state is taken privately from `Follow` (`Frame.Tracked`); by the class of its instruction:

* outside `Descent.NextKind.Rest`, a register request, the allocation, a non-coherent load or a
  Tensor Memory store: the library's step (`ordinary_at`, `reg_at`, `alloc_at`, `other_at`);
* a warp collective or the vote of warpgroup 0 (pc 578): the step of the kernel's warp facts
  (`coll_steps_pend`, `vote_steps_pend`), a collective needing its warp's other lanes;
* an mbarrier poll (the code's sixteen waits): it polls an object of the lane's CTA
  (`<role>_loc`) with a final state, which the caller gives once the lane has passed barrier 0;
  a ready poll is a step (`Step.poll_counted_extension`) and a failed poll is the next event;
* undefined behaviour of the instruction's template: a step, the fault is performed. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MBarrier AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- `trap`, whose template is undefined behaviour. -/
private def isTrap : Op → Bool
  | .trap => true
  | _ => false

/-- A check of the whole code, as a statement about each pc. -/
private theorem at_all {F : Nat → Instr → Bool}
    (hall : kernel.code.zipIdx.all (fun x => F x.2 x.1) = true) {pc : Nat} {ins : Instr}
    (h : kernel.code[pc]? = some ins) : F pc ins = true := by
  have hm : (ins, pc) ∈ kernel.code.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using h
  exact List.all_eq_true.mp hall _ hm

/-- A warp instruction is a collective with a static part or the vote. -/
private def warpOk (pc : Nat) (ins : Instr) : Bool :=
  VProgress.opKind ins.op != .warp || collInsB ins || pc == 578

/-- An instruction of the kind `other` is local, `trap`, or has a library step. -/
private def otherOk (_pc : Nat) (ins : Instr) : Bool :=
  VProgress.opKind ins.op != .other || ins.op.isLocal || isTrap ins.op ||
    VProgress.otherOp ins.op ||
    VProgress.tcStoreOp ins.op

/-- A register request, an allocation, a wait: of the library's shape. -/
private def restOk (pc : Nat) (ins : Instr) : Bool :=
  (VProgress.opKind ins.op != .reg || VProgress.regOp ins.op) &&
  (VProgress.opKind ins.op != .alloc || VProgress.allocOp ins.op) &&
  (VProgress.opKind ins.op != .wait || (VProgress.waitOp ins.op &&
    [264, 272, 1184, 1931, 1983, 2012, 2107, 2205, 2209, 2234, 2245, 2446, 2534, 2644, 2677,
      2684].contains pc))

private theorem warpOk_all : kernel.code.zipIdx.all (fun x => warpOk x.2 x.1) = true := by
  decide +kernel

private theorem otherOk_all : kernel.code.zipIdx.all (fun x => otherOk x.2 x.1) = true := by
  decide +kernel

private theorem restOk_all : kernel.code.zipIdx.all (fun x => restOk x.2 x.1) = true := by
  decide +kernel

private theorem kinds_warp {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins)
    (hk : VProgress.opKind ins.op = .warp) : CollIns ins ∨ pc = 578 := by
  have := at_all warpOk_all h
  simp only [warpOk, hk, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact .inl (by simpa [collInsB, CollIns] using h1)
  · exact .inr h1

private theorem kinds_other {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins)
    (hk : VProgress.opKind ins.op = .other) (hl : ins.op.isLocal = false) :
    isTrap ins.op = true ∨ (VProgress.otherOp ins.op || VProgress.tcStoreOp ins.op) = true := by
  have := at_all otherOk_all h
  simp only [otherOk, hk, hl, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at this
  rcases this with (h1 | h1) | h1
  · exact .inl h1
  · exact .inr (by simp [h1])
  · exact .inr (by simp [h1])

private theorem kinds_reg {pc : Nat} {ins : Instr} (h : kernel.code[pc]? = some ins)
    (hk : VProgress.opKind ins.op = .reg) : VProgress.regOp ins.op = true := by
  have := (at_all restOk_all h)
  simp only [restOk, hk, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at this
  simpa [hk] using this

/-- The waits of the code are at the pcs of the roles' polls. -/
private theorem site_roles {pc : Nat}
    (h : pc ∈ [264, 272, 1184, 1931, 1983, 2012, 2107, 2205, 2209, 2234, 2245, 2446, 2534, 2644,
      2677, 2684]) :
    (103 ≤ pc ∧ pc < 1842) ∨ (1853 ≤ pc ∧ pc ≤ 2160) ∨ (2162 ≤ pc ∧ pc < 2332) ∨
      (2332 ≤ pc ∧ pc < 2587) ∨ (2606 ≤ pc ∧ pc ≤ 3610) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- A lane past pc 97 has passed barrier 0. -/
private theorem pend_bar0
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hpc : 97 < (thread P L g).pc σ) : 0 < (X.tr g).countP isBar0 := by
  obtain ⟨s, n⟩ := σ
  have hb : n .bar0 = ((X.tr g).take (X.tr g).length).countP isBar0 := state_count hσ .bar0
  have h := state_role hJ hi
  rw [List.take_length] at hb
  rcases s with d | ⟨i | r, d'⟩
  · cases h
    omega
  · have hJ' : 1 ≤ n .bar0 := by cases i <;> exact hJ.1
    omega
  · exact hJ.elim

/-- **A released pending lane at a poll steps, or its next event is the failed poll.** -/
private theorem poll_at
    (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hfin : ∀ f : MbarFam, 0 < (X.tr g).countP isBar0 →
      ∃ st, MBarrier.stateBefore (X.objects (MbarRow.loc L g f))
        (X.objects (MbarRow.loc L g f)).length = some st)
    (hJ : (table P L).J g σ) {t t1 : TState} {ins : Instr}
    (hrun : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hl : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t1)
    (hat : (thread P L g).AtD σ t1) (hi : (thread P L g).inv σ)
    (hins : kernel.code[(thread P L g).pc σ]? = some ins)
    (hout : out kernel Assumptions.all L g t1 = .ev (eventTmpl Assumptions.all L g t1 ins.op))
    (hw : VProgress.waitOp ins.op = true)
    (hsite : (thread P L g).pc σ ∈ [264, 272, 1184, 1931, 1983, 2012, 2107, 2205, 2209, 2234,
      2245, 2446, 2534, 2644, 2677, 2684]) :
    V5.Progress.Steps (timed P L) m X (.thread g) ∨
      ∃ e, VProgress.NextEv L kernel Assumptions.all m X g e ∧ ∀ f, e.kind ≠ .ub f := by
  have hX := hc.max.1
  have hne : X.tr g ≠ [] := ne_nil hσ (Q := fun i => VProgress.waitOp i.op = true)
    (fun i hi' hq => by
      have : kernel.code[6]?.map (fun i => VProgress.waitOp i.op) = some false := by decide +kernel
      rw [hi'] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [this] at hq
      cases hq)
    (fun i hi' => by rw [hins] at hi'; cases hi'; exact hw)
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [VProgress.waitOp, Bool.false_eq_true] at hw
  rename_i pr b off par acq sc0
  subst hw
  have hpc : t1.pc = (thread P L g).pc σ := (thread P L g).atD_pc hat
  rcases VProgress.eventTmpl_mbarWait_cases (A := Assumptions.all) (L := L) (g := g) (t := t1)
    (p := pr) (b := b) (off := off) (par := par) (acq := true) (sc := sc0) with
    ⟨f, hf⟩ | ⟨l, q, k, sc, hq2, htm⟩
  · rw [hf] at hout
    exact .inl (.inl (VProgress.fault_extension hX (launched_all hX) hc hpd.1 hrel hrun hl hout))
  have hfire : ∀ ok, Fires ((thread P L g).pc σ)
      (eventTmpl Assumptions.all L g t1 (.mbarWait pr b off par true sc0))
      ⟨(thread P L g).pc σ, .wait l q ok true sc⟩ (some (k ok)) := fun ok => by
    rw [htm]; exact ⟨ok, rfl, rfl⟩
  have hev : (table P L).Ev g σ ⟨(thread P L g).pc σ, .wait l q true true sc⟩ :=
    (shapeOk hp (fun _ => True)).shape g trivial σ t1 _ _ _ hJ hat hi hins (hfire true)
  have hnu := hc.noUb
  obtain ⟨f, rfl⟩ : ∃ f, l = MbarRow.loc L g f := by
    rcases site_roles hsite with h | h | h | h | h
    · exact wg0_loc hp hX hFw hnu hσ hJ hi hev rfl h rfl
    · exact mma_loc hp hnu hσ hJ hi hev rfl h rfl
    · exact tma_loc hp hnu hσ hJ hi hev rfl h rfl
    · exact index_loc hp hJ hi hev rfl h rfl
    · exact dequant_loc hp hJ hi hev rfl h rfl
  have h97 : 97 < (thread P L g).pc σ := by
    rcases site_roles hsite with h | h | h | h | h <;> omega
  obtain ⟨before, hstate⟩ := hfin f (pend_bar0 hσ hJ hi h97)
  have hasm : ∀ (ok : Bool) {sc' : MbarScope}, ∀ a ∈ Assumptions.all, ∀ {rec : Record Ref},
      rec.id = .thread (g, (X.tr g).length) →
      a.wf L m (X.snocObject g ⟨(thread P L g).pc σ, .wait (MbarRow.loc L g f) q ok true sc'⟩
        (fun _ => none) (MbarRow.loc L g f) rec) :=
    fun _ _ a ha _ _ => hc.wf.quiet hX (Execution.le_trans le_snoc
      (Execution.le_appendObject ..)) rfl ((Execution.quietExt_snoc (r := fun _ => none) rfl).trans
        (Execution.quietExt_of_tr rfl)) a ha
  have he : ∀ ok, EStep kernel Assumptions.all L g t1
      ⟨(thread P L g).pc σ, .wait (MbarRow.loc L g f) q ok true sc⟩ (some (k ok)) :=
    fun ok => ⟨_, hout, by rw [hpc]; exact hfire ok⟩
  by_cases hready : before.phase % 2 ≠ q % 2
  · exact .inl (.inl (Step.poll_counted_extension hX hpd.1 hne hrel (hasm true) hrun hl (he true)
      hstate hready))
  · push Not at hready
    have hYmax := Step.failed_poll_maximal hc.max hpd.1 hne hrel (hasm false) hrun hl (he false)
      hstate
    refine .inr ⟨⟨(thread P L g).pc σ, .wait (MbarRow.loc L g f) q false true sc⟩,
      ⟨_, hYmax.1, ?_, ?_⟩, fun _ h => by cases h⟩
    · simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc]
    · simp [Step.failedPoll, Execution.snocObject, Execution.appendObject, Execution.snoc,
        Execution.get]

/-- **A released pending lane at a state of the thread machine steps, or has a next event.** -/
private theorem next_at
    (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hs : SafeGoal kernel Assumptions.all L m)
    (hd : ∀ h, TensorStore.Drained drainSel X h) (hW : CollRel P L m X) (hV : VoteRel P L m X)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0)
    (hfin : ∀ f : MbarFam, 0 < (X.tr g).countP isBar0 →
      ∃ st, MBarrier.stateBefore (X.objects (MbarRow.loc L g f))
        (X.objects (MbarRow.loc L g f)).length = some st)
    (hJ : (table P L).J g σ) :
    V5.Progress.Steps (timed P L) m X (.thread g) ∨
      ∃ e, VProgress.NextEv L kernel Assumptions.all m X g e ∧ ∀ f, e.kind ≠ .ub f := by
  have hX := hc.max.1
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hc.noUb hpd
  rcases thread_end_at hp hpd.1 hrun hσ with
    ⟨t1, ins, hl, hat, hi, hins, hout⟩ | ⟨u, f, hl, hout⟩
  swap
  · exact .inl (.inl (VProgress.fault_extension hX (launched_all hX) hc hpd.1 hrel hrun hl hout))
  have hloc : ins.op.isLocal = false := by
    obtain ⟨i2, h2, hl2, -⟩ := ((threadSite_sound hp).steps σ).site ((threadSite_inv σ).mpr hi)
    rw [threadSite_pc] at h2
    rw [hins] at h2
    cases h2
    exact hl2
  have hone : ∀ i, kernel.code[(thread P L g).pc σ]? = some i → i = ins := fun i h =>
    Option.some.inj (h.symm.trans hins)
  have hrest : ∀ k, VProgress.opKind ins.op = k → ∀ i, kernel.code[(thread P L g).pc σ]? = some i →
      VProgress.opKind i.op = k := fun k hk i h => by rw [hone i h]; exact hk
  have hord : (VProgress.opKind ins.op).Rest = false →
      V5.Progress.Steps (timed P L) m X (.thread g) :=
    fun hr => ordinary_at hp hc hFw hpd hrel hσ (fun i h => by rw [hone i h]; exact hr)
      fun _ _ _ => hd g
  have hrs := at_all restOk_all hins
  cases hkd : VProgress.opKind ins.op
  case wait =>
    simp only [restOk, hkd, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at hrs
    exact poll_at hp hc hFw hpd hrel hσ hfin hJ hrun hl hat hi hins hout hrs.2.1
      (by simpa using hrs.2.2)
  case warp =>
    rcases kinds_warp hins hkd with h | h
    · exact .inl (coll_steps_pend hc hp hs hFw hd hW hpd hrel
      (pendAtColl_iff.2 ⟨σ, hσ, ins, hins, h⟩))
    · exact .inl (vote_steps_pend hp hc hs hFw hd hV hpd (pendAtPc_iff.2 ⟨σ, hσ, hi, h⟩))
  case reg =>
    exact .inl (reg_at hp hc hFw hpd hrel hσ (J := hJ) (hi := hi)
      (fun i h => by rw [hone i h]; exact kinds_reg hins hkd) ⟨ins, hins⟩)
  case alloc =>
    simp only [restOk, hkd, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at hrs
    exact .inl (alloc_at hp hc hpd hrel hσ (fun i h => by rw [hone i h]; exact hrs.1.2) hzero)
  case other =>
    rcases kinds_other hins hkd hloc with h | h
    · obtain ⟨gd, op⟩ := ins
      cases op <;> simp only [isTrap, Bool.false_eq_true] at h
      have hf : eventTmpl Assumptions.all L g t1 .trap = .ub .trap := rfl
      rw [hf] at hout
      exact .inl (.inl (VProgress.fault_extension hX (launched_all hX) hc hpd.1 hrel hrun hl hout))
    · exact .inl (other_at hp hc hpd hrel hσ (fun i hh => by rw [hone i hh]; exact h))
  all_goals exact .inl (hord (by rw [hkd]; rfl))

/-- **A pending released lane of a maximal execution steps, or its trace extends consistently by
an event that is no undefined behaviour.** The lane's polls are of objects of its CTA, whose
state is final once it has passed barrier 0 (`hfin`); its warp's other lanes are the
collective's (`CollRel`, `VoteRel`). -/
theorem next_all {g : Nat} (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hs : SafeGoal kernel Assumptions.all L m) (hFw : Follow P L X)
    (hd : ∀ h, TensorStore.Drained drainSel X h) (hW : CollRel P L m X) (hV : VoteRel P L m X)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0)
    (hfin : ∀ f : MbarFam, 0 < (X.tr g).countP isBar0 →
      ∃ st, MBarrier.stateBefore (X.objects (MbarRow.loc L g f))
        (X.objects (MbarRow.loc L g f)).length = some st)
    (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) ∨
      ∃ e, VProgress.NextEv L kernel Assumptions.all m X g e ∧ ∀ f, e.kind ≠ .ub f := by
  have hG := (follow_iff.mp hFw) g hpd.1 (X.tr g).length
  cases h : threadStateAt P L X g (X.tr g).length with
  | none =>
    have hX := hc.max.1
    obtain ⟨t, hrun⟩ := V5.Frame.run_some hX hc.noUb hpd
    obtain ⟨u, f, hl, hout⟩ := V5.Frame.end_dead (C := threadSite P L)
      (fun _ _ => threadSite_sound hp) hpd.1 hrun h
    exact .inl (.inl (VProgress.fault_extension hX (launched_all hX) hc hpd.1 hrel hrun hl hout))
  | some o =>
    cases o with
    | none => exact absurd h hG.1
    | some σ => exact next_at hp hc hFw hpd hrel h hs hd hW hV hzero hfin (hG.2 σ h)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

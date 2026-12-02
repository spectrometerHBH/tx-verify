-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Nc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index

section

section

-- domain: consistent
public section

/-! # The collectives of warp 6

`idleCls`: the `CollCls` of the lanes of warp 6: three collectives, the startup's shuffles at
pcs 6 and 9, then warpgroup 1's head shuffle at pc 1843, whose word sends the lane to the idle
code, which has none. The head's `setmaxnreg` before the shuffle is the register request every
lane of the warp makes (`last`, with `released_of_setMax`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The lanes of warp 6. -/
@[expose]
def IdleLane (L : Launch) (y : Nat) : Prop := y < L.threads ∧ warpOf L y = 6

theorem collList_six : collList 6 = [6, 9, 1843] := by decide

theorem ncW_idle (pc : Nat) : ncW 6 pc =
    (if 6 < pc then 1 else 0) + (if 9 < pc then 1 else 0) + (if 1843 < pc then 1 else 0) := by
  unfold ncW
  rw [collList_six]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  repeat' split
  all_goals simp_all

/-- The slots of warp 6's collectives: the startup's, then the head's shuffle. -/
@[expose]
def idleSlot (n : Nat) : Nat := if n < 2 then (([6, 9] : List Nat)[n]?).getD 0 + 2 else 101

/-- **A state of a lane of warp 6** is a startup state before its hand-over, a state of the
head, or a state of the idle code. -/
theorem idle_state (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 6) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
    (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n) ∧ (s = .smr ∨ s = .hsh ∨ s = .idle)) ∨
      ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d⟩⟩, n) := by
  rcases wg1_cls hFw hx (by omega) hσ with h | ⟨s, n, rfl, hs⟩ | ⟨i, d, n, rfl, hok⟩
  · exact .inl h
  · exact .inr (.inl ⟨s, n, rfl, by tauto⟩)
  · cases i
    · simp [subOk, hw] at hok
    · simp [subOk, hw] at hok
    · simp [subOk, hw] at hok
    · exact .inr (.inr ⟨d, n, rfl⟩)

theorem pc_head (s : Wg1.Site) (n : Cls → Nat) :
    (thread P L x).pc (.inr ⟨.inl .wg1, .inl s⟩, n) = Wg1.Site.pc P L x s := rfl

theorem ncT_idle (hw : warpOf L x = 6) (σ : (thread P L x).D) : ncT P L x σ =
    (if 6 < (thread P L x).pc σ then 1 else 0) + (if 9 < (thread P L x).pc σ then 1 else 0) +
      (if 1843 < (thread P L x).pc σ then 1 else 0) := by
  unfold ncT
  rw [hw, ncW_idle]

theorem ncT_smr (hw : warpOf L x = 6) (n : Cls → Nat) :
    ncT P L x (.inr ⟨.inl .wg1, .inl .smr⟩, n) = 2 := by
  rw [ncT_idle hw, pc_head]
  simp [Wg1.Site.pc]

theorem ncT_hsh (hw : warpOf L x = 6) (n : Cls → Nat) :
    ncT P L x (.inr ⟨.inl .wg1, .inl .hsh⟩, n) = 2 := by
  rw [ncT_idle hw, pc_head]
  simp [Wg1.Site.pc]

theorem ncT_late (hw : warpOf L x = 6) {σ : (thread P L x).D}
    (h : 2596 ≤ (thread P L x).pc σ) : ncT P L x σ = 3 := by
  rw [ncT_idle hw]
  simp only [show 6 < (thread P L x).pc σ by omega, show 9 < (thread P L x).pc σ by omega,
    show 1843 < (thread P L x).pc σ by omega, ite_true]

theorem pc_headIdle (n : Cls → Nat) :
    2596 ≤ (thread P L x).pc (.inr ⟨.inl .wg1, .inl .idle⟩, n) := by
  change 2596 ≤ (idleFirst P L x).pc
  exact idle_pc_ge _

theorem pc_idleLate (d : IdleSite) (n : Cls → Nat) :
    2596 ≤ (thread P L x).pc (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d⟩⟩, n) := idle_pc_ge d

/-- The dispatch's successors are exits of the head. -/
theorem succ_hsh_exit {e : Event} {s' : Wg1.Site} (h : Wg1.succ .hsh e = some (some s')) :
    Wg1.exitOf s' ≠ none := by
  simp only [Wg1.succ] at h
  split at h
  · simp only [Wg1.dispatch] at h
    split at h
    · split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [Wg1.exitOf]
    · cases h
  · cases h

theorem idle_gate_hsh : selectRole (wg1Enter P L x) (subSel P L x) Wg1.Site.hsh = none :=
  selectRole_none.mpr (by simp [wg1Enter, Wg1.exitOf])

/-- **A step of a lane of warp 6 keeps the pc count.** -/
theorem idw_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 6)
    {k : Nat} {σ σ' : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hn : (thread P L x).next σ e = some (some σ')) :
    ncT P L x σ' = ncT P L x σ + if (thread P L x).pc σ ∈ collPcs then 1 else 0 := by
  have hσ' : threadStateAt P L X x (k + 1) = some (some σ') := by
    rw [threadState_succ (P := P) (L := L) (show (X.tr x)[k]? = some e from he), hσ]
    exact hn
  rcases idle_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · exact startup_nc_step hp hX hFw hub hx he hσ hn
  · rw [next_head] at hn
    rcases hs with rfl | rfl | rfl
    · simp only [Wg1.succ, Option.map_some, Option.some.injEq] at hn
      subst hn
      simp only [V5.SiteMachine.enter, idle_gate_hsh]
      rw [ncT_smr hw, ncT_hsh hw]
      simp [Wg1.Site.pc, collPcs]
    · rcases hsu : Wg1.succ .hsh e with _ | _ | s'
      · rw [hsu] at hn; cases hn
      · rw [hsu] at hn; cases hn
      · rw [hsu] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        subst hn
        have hne : selectRole (wg1Enter P L x) (subSel P L x) s' ≠ none := fun h => by
          have := selectRole_none.mp h
          simp only [wg1Enter, Option.map_eq_none_iff] at this
          exact succ_hsh_exit hsu this
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
        rw [enterTable_some hi] at hσ' ⊢
        rcases idle_state hFw hx hw hσ' with ⟨d, n', h, -⟩ | ⟨s2, n', h, -⟩ | ⟨d, n', h⟩
        · cases h
        · cases h
        · rw [h, ncT_late hw (pc_idleLate d n'), ncT_hsh hw, pc_head]
          simp [Wg1.Site.pc, collPcs]
    · simp [Wg1.succ] at hn
  · rw [next_sub] at hn
    rcases hs : Wg1.isucc P d e with _ | _ | d'
    · have : (subFrag P L x .idle).next d e = none := hs
      rw [this] at hn; cases hn
    · have : (subFrag P L x .idle).next d e = some none := hs
      rw [this] at hn; cases hn
    · have : (subFrag P L x .idle).next d e = some (some d') := hs
      rw [this] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      change ncT P L x (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, d'⟩⟩, V5.SiteMachine.bump cls n e) = _
      rw [ncT_late hw (pc_idleLate d' _), ncT_late hw (pc_idleLate d _)]
      have hnot : IdleSite.pc d ∉ collPcs := by
        intro h
        have hlt := collPcs_lt _ h
        have hle := idle_pc_ge d
        omega
      simp [hnot]

/-- **The pc of a collective state of warp 6 is one of the list.** -/
theorem idw_reach (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 6) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : (thread P L x).pc σ ∈ collPcs) : (thread P L x).pc σ ∈ ([6, 9, 1843] : List Nat) := by
  rcases idle_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc ⊢
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc
    rw [hj]; fin_cases j <;> simp [Startup.Site.pc]
  · rcases hs with rfl | rfl | rfl
    · simp [Wg1.Site.pc, collPcs] at hc
    · simp [Wg1.Site.pc]
    · have := collPcs_lt _ hc
      have := pc_headIdle (P := P) (L := L) (x := x) n
      omega
  · have := collPcs_lt _ hc
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

/-- **A state of warp 6 is at a collective exactly when its pc is the list's entry at its
count.** -/
theorem idw_at (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 6) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    CollAt P L x σ ↔ ([6, 9, 1843] : List Nat)[ncT P L x σ]? = some ((thread P L x).pc σ) := by
  rw [collAt_iff]
  unfold ncT
  rw [hw, ← collList_six, getElem_ncW_coll, collList_six]
  refine ⟨idw_reach hFw hx hw hσ, fun h => ?_⟩
  generalize (thread P L x).pc σ = p at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem idw_time_at (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 6) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : CollAt P L x σ) : time P L x σ = idleSlot (ncT P L x σ) := by
  have hc' := collAt_iff.mp hc
  rcases idle_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    show Startup.time d = _
    rw [Startup.time_of_ne (by rw [hj]; simp), ncT_idle hw, pc_startup, hj]
    fin_cases j <;> simp [Startup.Site.pc, idleSlot]
  · rcases hs with rfl | rfl | rfl
    · simp [Wg1.Site.pc, collPcs] at hc'
    · rw [ncT_hsh hw]
      simp [time, fragTime, wg1Time, Wg1.time, roleBase, idleSlot]
    · have := collPcs_lt _ hc'
      have := pc_headIdle (P := P) (L := L) (x := x) n
      omega
  · have := collPcs_lt _ hc'
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

theorem idw_time_lt (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 6) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : ¬ CollAt P L x σ) {n : Nat} (hn : (([6, 9, 1843] : List Nat)[n]?).isSome = true)
    (hle : ncT P L x σ ≤ n) : time P L x σ < idleSlot n := by
  have hn3 : n < 3 := by
    by_contra h
    have : ([6, 9, 1843] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  rcases idle_state hFw hx hw hσ with ⟨d, n0, rfl, hW, hxd⟩ | ⟨s, n0, rfl, hs⟩ | ⟨d, n0, rfl⟩
  · have hc' : (thread P L x).pc (.inl d, n0) ∉ collPcs := fun h => hc (collAt_iff.mpr h)
    have h6 : (thread P L x).pc (.inl d, n0) ≠ 6 := fun h => hc' (h ▸ by decide)
    have h9 : (thread P L x).pc (.inl d, n0) ≠ 9 := fun h => hc' (h ▸ by decide)
    have ht : Startup.time d ≤ d.site.pc + 2 := Startup.time_le d
    have hlt := Startup.time_lt hxd
    rw [pc_startup] at h6 h9
    rw [ncT_idle hw, pc_startup] at hle
    show Startup.time d < _
    interval_cases n <;> simp only [idleSlot] <;> simp <;> split_ifs at hle <;> omega
  · rcases hs with rfl | rfl | rfl
    · rw [ncT_smr hw] at hle
      have : n = 2 := by omega
      subst this
      simp [time, fragTime, wg1Time, Wg1.time, roleBase, idleSlot]
    · rw [ncT_hsh hw] at hle
      exact absurd (collAt_iff.mpr (by simp [Wg1.Site.pc, collPcs])) hc
    · rw [ncT_late hw (pc_headIdle n0)] at hle
      omega
  · rw [ncT_late hw (pc_idleLate d n0)] at hle
    omega

theorem idw_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : warpOf L x = 6) {k pc : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) {n : Nat}
    (hn : (([6, 9, 1843] : List Nat)[n]?).isSome = true) : n < ncT P L x σ := by
  have hn3 : n < 3 := by
    by_contra h
    have : ([6, 9, 1843] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  have hpc := thread_event_pc hp hX he hσ
    (fun f h => by cases h)
  have h3 := exit_event_pc hX he
  rw [ncT_idle hw, ← hpc, h3]
  simp only [show 6 < 3611 by omega, show 9 < 3611 by omega, show 1843 < 3611 by omega, ite_true]
  omega

/-- **A lane of warp 6 at its head's shuffle has made its register request.** -/
theorem idw_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 6)
    {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x (X.tr x).length = some (some σ))
    (hc : CollAt P L x σ) (hn : ncT P L x σ = 2) :
    ∃ j pc inc n i, X.get (x, j) = some ⟨pc, .setMaxReg inc n i⟩ := by
  have hc' := collAt_iff.mp hc
  rcases idle_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    rw [ncT_idle hw, pc_startup, hj] at hn
    fin_cases j <;> simp [Startup.Site.pc] at hn
  · rcases hs with rfl | rfl | rfl
    · simp [Wg1.Site.pc, collPcs] at hc'
    · have hlr := low_or_req hp hX hFw hub hx (X.tr x).length le_rfl _ hσ
      have hm : measure P L x (.inr ⟨.inl .wg1, .inl .hsh⟩, n) = fragBase + 1 := rfl
      rw [hm] at hlr
      rw [List.take_length] at hlr
      have hpos : 0 < (X.tr x).countP SetMaxNReg.isRequest := by
        rcases hlr with h | h
        · omega
        · exact h
      obtain ⟨a, ha, hra⟩ := List.countP_pos_iff.mp hpos
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
      obtain ⟨pc, kd⟩ := a
      cases kd <;> simp [SetMaxNReg.isRequest] at hra
      rename_i inc n' i
      exact ⟨j, pc, inc, n', i, hj⟩
    · have := collPcs_lt _ hc'
      have := pc_headIdle (P := P) (L := L) (x := x) n
      omega
  · have := collPcs_lt _ hc'
    have := pc_idleLate (P := P) (L := L) (x := x) d n
    omega

/-- **After a blocking event of a lane of warp 6** the machine runs on, at no collective, or
(after its `setmaxnreg`) at the head's shuffle, at which every lane of the warp that is at it has
made its request. -/
theorem idw_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 6)
    {k : Nat} {σ : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' ∨ ((∃ inc n i, e.kind = .setMaxReg inc n i) ∧
        ∀ y σy, IdleLane L y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          ncT P L y σy = ncT P L x σ' → ∃ j pc inc n i,
            X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) := by
  rcases idle_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · obtain ⟨h1, h2⟩ := startup_last hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' h => .inl fun hc => h2 σ' h (collAt_iff.mp hc)⟩
  · have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
      rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
    obtain ⟨σ0, hσ0, -, hi, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    rcases hs with rfl | rfl | rfl
    · have hev' : Wg1.Ev L x .smr e := hev
      obtain ⟨inst, hk⟩ := hev'
      refine ⟨by rw [next_head]; simp [Wg1.succ], fun σ' hn => .inr ⟨⟨_, _, _, hk⟩, ?_⟩⟩
      rw [next_head] at hn
      simp only [Wg1.succ, Option.map_some, Option.some.injEq] at hn
      subst hn
      intro y σy hy _ hσy hcy hny
      simp only [V5.SiteMachine.enter, idle_gate_hsh] at hny
      rw [ncT_hsh hw] at hny
      exact idw_req hp hX hFw hub hy.1 hy.2 hσy hcy hny
    · have hev' : Wg1.Ev L x .hsh e := hev
      obtain ⟨r, ok, hk⟩ := hev'
      rw [hk] at hb
      simp [V5.Progress.Unblocking] at hb
    · exfalso
      have hx2 := hi.2
      have := selectRole_none.mp hx2
      simp [wg1Enter, Wg1.exitOf] at this
  · have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
      rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
    obtain ⟨σ0, hσ0, -, hi, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    obtain ⟨h1, h2⟩ := idleD_last (P := P) (L := L) (x := x) (n := n) (show Wg1.IEv d e from hev) hb
    refine ⟨h1, fun σ' hn => .inl fun hc => ?_⟩
    obtain ⟨d', rfl⟩ := h2 σ' hn
    have h3 : 2596 ≤ (thread P L x).pc (idleS P L x d' (V5.SiteMachine.bump cls n e)) :=
      pc_idleLate d' _
    exact absurd (lt_of_le_of_lt h3 (collPcs_lt _ (collAt_iff.mp hc))) (by norm_num)

/-- **The collectives of the lanes of warp 6.** -/
@[expose]
def idleCls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hub : ¬ HasUb X) : CollCls P L X (IdleLane L) (collS P L) where
  cn n := ([6, 9, 1843] : List Nat)[n]?
  slot := idleSlot
  nc := ncT P L
  count := fun {y k σ} hA hσ =>
    ncT_count hp hX hub (x := y) (fun {_ _ _ _} he hσ' hn =>
      idw_step hp hX hFw hub hA.1 hA.2 he hσ' hn) k σ hσ
  at_ := fun {y k σ} hA hσ => idw_at hFw hA.1 hA.2 hσ
  isP := fun hA hσ he hc => coll_isP hp hX hσ he hc
  slot_mono := fun {a b} hab hb => by
    have : b < 3 := by
      by_contra h
      have : ([6, 9, 1843] : List Nat)[b]? = none := List.getElem?_eq_none (by simp; omega)
      simp [this] at hb
    interval_cases b <;> interval_cases a <;> simp [idleSlot]
  time_at := fun hA hσ hc => idw_time_at hFw hA.1 hA.2 hσ hc
  time_lt := fun hA hσ hc n hn hle => idw_time_lt hFw hA.1 hA.2 hσ hc hn hle
  static := fun {y z k k' σ σ'} hA hB hσ hσ' hc hc' hn => by
    have h1 := (idw_at hFw hA.1 hA.2 hσ).mp hc
    have h2 := (idw_at hFw hB.1 hB.2 hσ').mp hc'
    have hn' : ncT P L y σ = ncT P L z σ' := hn
    rw [hn', h2] at h1
    have := Option.some.inj h1
    show pcShape _ = pcShape _
    rw [this]
  exit := fun {y k pc σ} hA hσ he n hn => idw_exit hp hX hA.2 hσ he hn
  last := fun {y k σ e} hA he hσ hb =>
    ⟨(idw_last hp hX hFw hub hA.1 hA.2 he hσ hb).1,
      fun σ' h => ((idw_last hp hX hFw hub hA.1 hA.2 he hσ hb).2 σ' h).imp_right .inl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The shuffles of warp 7 (the index warp), from the ghost count

The collectives of warp 7 are shuffles only. The number of them a lane has made is the thread
machine's ghost count `σ.2 .shfl` (`ix_count`: the prefix count of warp collectives), and an
index state's count is the role's (`ixN`, `ix_inv`). The states of a lane of warp 7 are the
startup's, the head's and the index code's (`ix_cls`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The lanes of warp 7 of CTA `c`. -/
@[expose]
def IxLane (L : Launch) (c y : Nat) : Prop := y < L.threads ∧ warpOf L y = 7 ∧ y / L.block = c

/-- An index state of the thread machine. -/
abbrev ixS (P : Params) (L : Launch) (x : Nat) (d : Index.D) (n : Cls → Nat) : (thread P L x).D :=
  (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)

/-- **A state of a lane of warp 7** is a startup state before its hand-over, a state of the
head, or an index state. -/
theorem ix_cls (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 7) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
    (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n) ∧ (s = .smr ∨ s = .hsh)) ∨
      ∃ d n, σ = ixS P L x d n := by
  rcases wg1_cls hFw hx (by omega) hσ with h | h | ⟨i, d, n, rfl, hok⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases i
    · simp [subOk, hw] at hok
    · simp [subOk, hw] at hok
    · exact .inr (.inr ⟨d, n, rfl⟩)
    · simp [subOk, hw] at hok

theorem isShfl_of_kind {e : Event} {md : ShflMode} {a : Value} {b c : Nat} {r : Value} {ok : Bool}
    (h : e.kind = .shfl md a b c r ok) : Execution.isShfl e = true := by
  obtain ⟨pc, kd⟩ := e
  simp only at h
  subst h
  rfl

theorem isShfl_coll {e : Event} (h : Execution.isShfl e = true) :
    V5.Progress.isWarpColl e = true := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp_all [Execution.isShfl, V5.Progress.isWarpColl]

/-- **A warp collective of warp 7 is a shuffle.** -/
theorem ix_coll_shfl (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 7) {k : Nat}
    {e : Event} (he : X.get (x, k) = some e) (hne : ∀ f, e.kind ≠ .ub f)
    (hc : V5.Progress.isWarpColl e = true) : Execution.isShfl e = true := by
  have hpcs := (coll_iff_pc hX he hne).mp hc
  obtain ⟨σ, hσ, -, -, hev⟩ := ev_state hp hX hFw he hne
  have hpc := thread_event_pc hp hX he hσ hne
  rw [hpc] at hpcs
  rcases ix_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hpcs
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hpcs
    have hev' : Startup.Ev L x d e := hev
    obtain ⟨site, x1, x2⟩ := d
    simp only at hj
    subst hj
    fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev' <;> exact isShfl_of_kind hk
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hpcs; simp [collPcs] at hpcs
    · have hev' : Wg1.Ev L x .hsh e := hev
      obtain ⟨r, ok, hk⟩ := hev'
      exact isShfl_of_kind hk
  · have hev' : Index.Ev P L x d e := hev
    obtain ⟨-, hK⟩ := hev'
    obtain ⟨site, el, ac, c⟩ := d
    have hpcd : (thread P L x).pc (ixS P L x ⟨site, el, ac, c⟩ n) = site.pc := rfl
    rw [hpcd] at hpcs
    cases site <;> simp [IxSite.pc, collPcs] at hpcs <;>
      (unfold Index.EvK at hK; simp only [Index.ShflEv] at hK
       rcases hK with ⟨a, b, c', r, ok, hk⟩ | ⟨f, hk⟩
       · exact isShfl_of_kind hk
       · exact absurd hk (hne f))

/-- **The prefix count of the collectives of warp 7 is its ghost count of shuffles.** -/
theorem ix_count (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7) :
    ∀ k σ, threadStateAt P L X x k = some (some σ) →
      ((X.tr x).take k).countP V5.Progress.isWarpColl = σ.2 .shfl := by
  refine thread_count V5.Progress.isWarpColl (fun σ => σ.2 .shfl) rfl ?_
  intro k e σ σ' he hσ _ hn
  obtain ⟨d0, n0⟩ := σ
  obtain ⟨-, h2⟩ := V5.SiteMachine.counted_next_some (C := threadDispatch P L x) hn
  have hge : X.get (x, k) = some e := he
  have hc : V5.Progress.isWarpColl e = Execution.isShfl e := by
    by_cases h : Execution.isShfl e = true
    · rw [h, isShfl_coll h]
    · have hne := (noUbBefore_of_noUb (x := x) (K := k + 1) hub).ne (Nat.lt_succ_self k) hge
      have : V5.Progress.isWarpColl e ≠ true := fun hc =>
        h (ix_coll_shfl hp hX hFw hx hw hge hne hc)
      simp [h, this]
  rw [h2, hc]
  rfl

/-- **No state with no undefined behaviour before it has counted any.** -/
theorem state_noUb {k : Nat} (hub : NoUbBefore X x k) {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) : σ.2 .ub = 0 := by
  rw [state_count hσ .ub]
  refine List.countP_eq_zero.mpr fun f hf hcl => ?_
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hget : X.get (x, j) = some f := by
    show (X.tr x)[j]? = some f
    rw [← List.getElem?_take_of_lt hjk, List.getElem?_eq_getElem hj, hfj]
  obtain ⟨pc, kd⟩ := f
  cases kd <;> simp [cls] at hcl
  rename_i fl
  exact hub j hjk pc fl hget

/-- **No state with no undefined behaviour before it has counted an index one.** -/
theorem state_noUbIx {k : Nat} (hub : NoUbBefore X x k) {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) : σ.2 (.index .ub) = 0 := by
  rw [state_count hσ (.index .ub)]
  refine List.countP_eq_zero.mpr fun f hf hcl => ?_
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hget : X.get (x, j) = some f := by
    show (X.tr x)[j]? = some f
    rw [← List.getElem?_take_of_lt hjk, List.getElem?_eq_getElem hj, hfj]
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact hub j hjk pc fl hget
  | wait l q ok a sc => cases ok <;> simp [cls, Index.cls, Index.kindOf] at hcl
  | _ => simp [cls, Index.cls, Index.kindOf] at hcl

/-- **A step of the index code stays in it.** -/
theorem ixD_next {d : Index.D} {n : Cls → Nat} {e : Event} {σ' : (thread P L x).D}
    (hn : (thread P L x).next (ixS P L x d n) e = some (some σ')) :
    ∃ d', Index.succ P L x d e = some (some d') ∧
      σ' = ixS P L x d' (V5.SiteMachine.bump cls n e) := by
  rw [next_sub] at hn
  have hs : (subFrag P L x .index).next d e = Index.succ P L x d e := rfl
  rcases hq : Index.succ P L x d e with _ | _ | d'
  · rw [hs, hq] at hn; cases hn
  · rw [hs, hq] at hn; cases hn
  · rw [hs, hq] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    refine ⟨d', rfl, ?_⟩
    rw [SiteFacts.backEnter_none (by show subBack P L x .index d' = none; rfl)]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

-- domain: consistent
public section

/-! # The collectives of an index lane, by its CTA's blocks

A CTA's index warp makes three shuffles before its blocks (the startup's two and the head's) and
two per block: the main cache's blocks (`nMin` of its length words, at the sites `sA1`, `sA2`,
pcs 2464 and 2467), then the extra cache's (`sB1`, `sB2`, pcs 2553 and 2556), to the CTA's block
count (`blocksOf`). `ixCn` is this list, `ixFacts` what an index state's position in it is. -/

/-! # The ghost count of shuffles at the states of warp 7

An index state's ghost count of shuffles is the role's (`ix_inv`): the head's shuffle makes it
three, with no index event before, and each step of the index code keeps it equal to `ixN`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **A step from a startup state keeps the ghost count of shuffles at most two.** -/
theorem startup_shfl_le (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : warpOf L x = 7) {k : Nat}
    {d : Startup.D} {n : Cls → Nat} {e : Event} (he : X.get (x, k) = some e)
    (hne : ∀ f, e.kind ≠ .ub f)
    (hσ : threadStateAt P L X x k = some (some (.inl d, n)))
    (hW : Startup.RefW L x d (n .shfl)) :
    n .shfl + (if Execution.isShfl e then 1 else 0) ≤ 2 := by
  have hpc := thread_event_pc hp hX he hσ hne
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    obtain ⟨h1, -⟩ := hW
    have := j.isLt
    split_ifs <;> omega
  | _ =>
    all_goals
      have h2 : n .shfl = 2 := hW.1
      have hn : ¬ Execution.isShfl e = true := fun h => by
        have hc := (coll_iff_pc hX he hne).mp (isShfl_coll h)
        rw [hpc, pc_startup] at hc
        obtain ⟨j, hj⟩ := sh_site (by omega) hW hc
        simp at hj
      simp [hn, h2]

/-- A step of the thread machine bumps the ghost counts. -/
theorem next_snd {σ σ' : (thread P L x).D} {e : Event}
    (hn : (thread P L x).next σ e = some (some σ')) : σ'.2 = V5.SiteMachine.bump cls σ.2 e := by
  obtain ⟨d0, n0⟩ := σ
  exact (V5.SiteMachine.counted_next_some (C := threadDispatch P L x) hn).2

/-- **The invariant**: an index state's ghost count of shuffles is `ixN`, and the states before
have counted no index event. -/
theorem ix_inv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {K : Nat} (hub : NoUbBefore X x K) (hx : x < L.threads)
    (hw : warpOf L x = 7) :
    ∀ k σ, k ≤ K → k ≤ (X.tr x).length → threadStateAt P L X x k = some (some σ) →
      (∀ d n, σ = ixS P L x d n → n .shfl = Index.ixN L x d (fun c => n (.index c))) ∧
      ((¬ ∃ d n, σ = ixS P L x d n) → ∀ c, σ.2 (.index c) = 0) := by
  intro k0 σ0 hkK hk0 hst0
  refine thread_inv (X := X) (g := x) (fun k σ => k ≤ K →
    (∀ d n, σ = ixS P L x d n → n .shfl = Index.ixN L x d (fun c => n (.index c))) ∧
      ((¬ ∃ d n, σ = ixS P L x d n) → ∀ c, σ.2 (.index c) = 0)) ?_ ?_ k0 σ0 hk0 hst0 hkK
  · intro _
    refine ⟨fun d n h => ?_, fun _ c => rfl⟩
    cases h
  · intro k e s s' he hσ hI' hn hK1
    have hI := hI' (by omega)
    have hge : X.get (x, k) = some e := he
    have hne : ∀ f, e.kind ≠ .ub f := hub.ne (by omega) hge
    obtain ⟨σ0, hσ0, hJ, hi, hev⟩ := ev_state hp hX hFw hge hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    have hst : threadStateAt P L X x (k + 1) = some (some s') := by
      rw [threadState_succ (P := P) (L := L) he, hσ]
      exact hn
    have hJ' := (follow_iff.mp hFw x hx (k + 1)).2 s' hst
    have hpc := thread_event_pc hp hX hge hσ hne
    have h2 := next_snd hn
    rcases ix_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨sh, n, rfl, hs⟩ | ⟨d, n, rfl⟩
    · have hsh := startup_shfl_le hp hX hw hge hne hσ hW
      have hlt := startup_pc hi
      refine ⟨fun d' m' hs' => ?_, fun _ c => ?_⟩
      · exfalso
        rw [hs'] at hJ'
        obtain ⟨-, ⟨h3, -, -⟩, -, -⟩ := hJ'
        have hm : m' = V5.SiteMachine.bump cls n e := by rw [hs'] at h2; exact h2
        rw [hm] at h3
        have : V5.SiteMachine.bump cls n e .shfl = n .shfl +
          if Execution.isShfl e then 1 else 0 := rfl
        omega
      · rw [h2]
        have hz : n (.index c) = 0 := hI.2 (by rintro ⟨d', n', h⟩; cases h) c
        have hq : Index.cls c e = false := Index.cls_outside (by
          unfold Index.inRole
          simp only [decide_eq_false_iff_not]
          rw [hpc]
          omega) c
        show n (.index c) + (if cls (.index c) e then 1 else 0) = 0
        simp [hz, cls, hq]
    · rcases hs with rfl | rfl
      · have hs' := smr_next hn
        refine ⟨fun d' m' h => ?_, fun _ c => ?_⟩
        · rw [hs'] at h; cases h
        · rw [h2]
          have hz : n (.index c) = 0 := hI.2 (by rintro ⟨d', n', h⟩; cases h) c
          have hq : Index.cls c e = false := Index.cls_outside (by
            unfold Index.inRole
            simp only [decide_eq_false_iff_not]
            rw [hpc, pc_smr]
            omega) c
          show n (.index c) + (if cls (.index c) e then 1 else 0) = 0
          simp [hz, cls, hq]
      · obtain ⟨-, -, -, h7⟩ := hsh_next hp hX hFw (hub.mono hK1) hx (by omega) hge hσ hn
        have hh := h7 hw
        refine ⟨fun d' m' hs' => ?_, fun hne => absurd ⟨_, _, hh⟩ hne⟩
        rw [hh] at hs'
        simp only [ixS, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        obtain ⟨-, hR, -, -⟩ := hJ
        have hn2 : n .shfl = 2 := (show Wg1.HRef L x .hsh (n .shfl) from hR).1
        have hev' : Wg1.Ev L x .hsh e := hev
        obtain ⟨r, ok, hk⟩ := hev'
        have hsf := isShfl_of_kind hk
        have hz : (fun c => (V5.SiteMachine.bump cls n e) (.index c)) = fun _ => 0 := by
          funext c
          have hz : n (.index c) = 0 := hI.2 (by rintro ⟨d', n', h⟩; cases h) c
          have hq : Index.cls c e = false := Index.cls_outside (by
            unfold Index.inRole
            simp only [decide_eq_false_iff_not]
            rw [hpc, pc_hsh]
            omega) c
          show n (.index c) + (if cls (.index c) e then 1 else 0) = 0
          simp [hz, cls, hq]
        obtain ⟨-, -, hz0⟩ := Index.zero_first P L x
        have hso : Index.soff (subFrag P L x .index).init.site = 0 := Index.soff_of_incW hz0
        show V5.SiteMachine.bump cls n e .shfl = Index.ixN L x _ _
        rw [Index.ixN, hz, hso]
        have : V5.SiteMachine.bump cls n e .shfl = n .shfl +
          if Execution.isShfl e then 1 else 0 := rfl
        simp [Index.blockOf, this, hsf, hn2]
    · obtain ⟨d', hsu, hs'⟩ := ixD_next hn
      refine ⟨fun d'' m'' h => ?_, fun hne => absurd ⟨_, _, hs'⟩ hne⟩
      rw [hs'] at h
      simp only [ixS, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, hR, -, -⟩ := hJ
      obtain ⟨-, -, hR'⟩ : 3 ≤ n .shfl ∧ subOk L x .index = true ∧
          (n .ub = 0 → Index.Ref P L x d (fun c => n (.index c))) := hR
      have hub0 : n (.index .ub) = 0 :=
        (state_count hσ (.index .ub)).trans (ix_take_noUb hX hge)
      have hb := hR' (state_noUb (hub.mono (by omega)) hσ) hub0
      have hev' : Index.Ev P L x d e := hev
      have hstep := Index.ixN_step hp hb hev' hne hsu
      have hs1 : V5.SiteMachine.bump cls n e .shfl = n .shfl +
          if Execution.isShfl e then 1 else 0 := rfl
      rw [hs1, hI.1 d n rfl]
      exact hstep.symm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The main loop's block count of CTA `c`. -/
@[expose]
def ixM (P : Params) (L : Launch) (c : Nat) : Nat :=
  Index.nMin (lenWA P L c) (lenWB P L c)

/-- **The pc of the index warp's `n`-th collective** in CTA `c`. -/
@[expose]
def ixCn (P : Params) (L : Launch) (c n : Nat) : Option Nat :=
  if n < 3 then ([6, 9, 1843] : List Nat)[n]?
  else if (n - 3) / 2 < blocksOf P L c then
    some ((if (n - 3) / 2 < ixM P L c then 2464 else 2553) + 3 * ((n - 3) % 2))
  else none

theorem ixCn_blk (c b r : Nat) (hr : r < 2) :
    ixCn P L c (3 + 2 * b + r) = if b < blocksOf P L c then
      some ((if b < ixM P L c then 2464 else 2553) + 3 * r) else none := by
  have h1 : (3 + 2 * b + r - 3) / 2 = b := by omega
  have h2 : (3 + 2 * b + r - 3) % 2 = r := by omega
  have h3 : ¬ (3 + 2 * b + r < 3) := by omega
  simp only [ixCn, h1, h2, h3, ite_false]

theorem ixCn_val {c n p : Nat} (h : ixCn P L c n = some p) :
    (n < 3 ∧ p ∈ ([6, 9, 1843] : List Nat)) ∨ p = 2464 ∨ p = 2467 ∨ p = 2553 ∨ p = 2556 := by
  unfold ixCn at h
  split_ifs at h with h1 h2 h3
  · exact .inl ⟨h1, List.mem_of_getElem? h⟩
  · simp only [Option.some.injEq] at h
    have : (n - 3) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    right
    rcases (by omega : (n - 3) % 2 = 0 ∨ (n - 3) % 2 = 1) with h4 | h4 <;> simp [h4] at h <;> omega
  · simp only [Option.some.injEq] at h
    have : (n - 3) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    right
    rcases (by omega : (n - 3) % 2 = 0 ∨ (n - 3) % 2 = 1) with h4 | h4 <;> simp [h4] at h <;> omega

theorem ixCn_none {c n : Nat} (h : (ixCn P L c n).isSome = true) (hn : 3 ≤ n) :
    (n - 3) / 2 < blocksOf P L c := by
  by_contra hc
  have h1 : ¬ n < 3 := by omega
  simp [ixCn, h1, hc] at h

/-- **What an index state's ghost count is**: three, two per block of the counts and its own
block's shuffles before its site, the block against the CTA's main and total counts. -/
theorem ix_facts (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} (hub : NoUbBefore X x k) {d : Index.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X x k = some (some (ixS P L x d n)))
    (hx : x < L.threads) (hw : warpOf L x = 7) :
    ∃ b, n .shfl = 3 + 2 * b + Index.soff d.site ∧
      Index.blockOf L x (fun c => n (.index c)) = b ∧ d.el < d.site.elems ∧
      ((d.site = .sA1 ∨ d.site = .sA2) → b < ixM P L (x / L.block) ∧
        b < blocksOf P L (x / L.block)) ∧
      ((d.site = .sB1 ∨ d.site = .sB2) → ixM P L (x / L.block) ≤ b ∧
        b < blocksOf P L (x / L.block)) ∧
      ((d.site = .bar ∨ d.site = .exit) → b = blocksOf P L (x / L.block)) := by
  have hinv : n .shfl = Index.ixN L x d (fun c => n (.index c)) := by
    by_cases hk : k ≤ (X.tr x).length
    · exact (ix_inv hp hX hFw hub hx hw k _ le_rfl hk hσ).1 d n rfl
    · have hσ2 := hσ
      rw [threadState_of_le (by omega)] at hσ2
      exact (ix_inv hp hX hFw (hub.mono (show (X.tr x).length ≤ k by omega)) hx hw _ _
        (by omega) le_rfl hσ2).1 d n rfl
  obtain ⟨hok, hel, -⟩ := ix_ok hp hX hσ d n rfl
  have hJ := (follow_iff.mp hFw x hx k).2 _ hσ
  obtain ⟨-, hR, -, -⟩ := hJ
  obtain ⟨-, -, hR'⟩ : 3 ≤ n .shfl ∧ subOk L x .index = true ∧
      (n .ub = 0 → Index.Ref P L x d (fun c => n (.index c))) := hR
  obtain ⟨i, -, -, -, hc, hct, -⟩ := hR' (state_noUb hub hσ) (state_noUbIx hub hσ)
  have hbl : Index.blockOf L x (fun c => n (.index c)) = i := Index.blockOf_eq' hc
  refine ⟨i, by rw [hinv, Index.ixN, hbl], hbl, hel, ?_, ?_, ?_⟩
  all_goals intro hs
  · have hA : d.site ≠ .lenA := by rcases hs with h | h <;> rw [h] <;> simp
    have hB : d.site ≠ .lenB := by rcases hs with h | h <;> rw [h] <;> simp
    obtain ⟨h0, h1⟩ := ix_words_of hA hB hok
    have hm : Index.MainW P L x d.c i := by rcases hs with h | h <;> rw [h] at hct <;> exact hct
    have hlt := hm.1
    rw [h0, h1] at hlt
    exact ⟨hlt, lt_of_lt_of_le hlt (min_le_right _ _)⟩
  · have hA : d.site ≠ .lenA := by rcases hs with h | h <;> rw [h] <;> simp
    have hB : d.site ≠ .lenB := by rcases hs with h | h <;> rw [h] <;> simp
    obtain ⟨h0, h1⟩ := ix_words_of hA hB hok
    have hr := ix_rounds hp hX hσ hA hB
    have hm : Index.XW L x d.c i := by rcases hs with h | h <;> rw [h] at hct <;> exact hct
    obtain ⟨-, hge, hlt, -⟩ := hm
    rw [h0] at hge
    rw [hr] at hlt
    exact ⟨le_trans (min_le_left _ _) hge, hlt⟩
  · have hA : d.site ≠ .lenA := by rcases hs with h | h <;> rw [h] <;> simp
    have hB : d.site ≠ .lenB := by rcases hs with h | h <;> rw [h] <;> simp
    have hr := ix_rounds hp hX hσ hA hB
    have : i = roundsOf d.c.l0 d.c.l1 := by rcases hs with h | h <;> rw [h] at hct <;> exact hct
    rw [this]
    exact hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The source of an index warp's shuffle

`ix_shflSrc`: an index lane's shuffle receives the operand of the shuffle of the lane it sources
from, the same instance of its warp. The lanes of the warp make no ballot, and none exits before
the instance (`ix_exitCount`: an exit's count of shuffles is `3 + 2 ×` the CTA's blocks, above
the shuffle's own count). So the sender made the shuffle, with the receiver's word as its
operand. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **An exit of an index lane has made `3 + 2 ×` blocks shuffles.** -/
theorem ix_exitCount (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h j pc : Nat} (hh : h < L.threads) (hw : warpOf L h = 7)
    (he : X.get (h, j) = some ⟨pc, .exit⟩) :
    ((X.tr h).take j).countP Execution.isShfl = 3 + 2 * blocksOf P L (h / L.block) := by
  have hub : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw he hub
  rcases ix_cls hFw hh hw hσ with ⟨d, n, rfl, hW, hx⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · have hev' : Startup.Ev L h d ⟨pc, .exit⟩ := hev
    exact absurd rfl (Startup.ev_quiet hev' hx).2.1
  · rcases hs with rfl | rfl
    · obtain ⟨inst, hk⟩ := (show Wg1.Ev L h .smr ⟨pc, .exit⟩ from hev)
      cases hk
    · obtain ⟨r, ok, hk⟩ := (show Wg1.Ev L h .hsh ⟨pc, .exit⟩ from hev)
      cases hk
  · have hev' : Index.Ev P L h d ⟨pc, .exit⟩ := hev
    obtain ⟨b, hsh, -, -, -, -, h3⟩ := ix_facts hp hX hFw (noUbBefore_of_get hX he) hσ hh hw
    obtain ⟨-, hK⟩ := hev'
    have hs : d.site = .exit := by
      obtain ⟨site, el, ac, c⟩ := d
      cases site <;> simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
        Index.StoreEv] at hK ⊢
    have hb := h3 (.inr hs)
    have hc : n .shfl = ((X.tr h).take j).countP Execution.isShfl := state_count hσ .shfl
    rw [← hc, hsh, hb, hs]
    rfl

/-- The warp of a lane in the warp of an index lane (same CTA) is warp 7. -/
theorem warpOf_of_inWarp (hp : Pre P L m) {g h : Nat} (hw : warpOf L g = 7)
    (hh : h % L.block / 32 = g % L.block / 32) : warpOf L h = 7 := by
  simp only [warpOf, tidOf_eq hp] at hw ⊢
  rw [hp.block] at hh
  omega

/-- **An index lane makes no ballot.** -/
theorem ix_noVote (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h j : Nat} {e : Event} (hh : h < L.threads) (hw : warpOf L h = 7)
    (he : X.get (h, j) = some e) (hne : ∀ f, e.kind ≠ .ub f) : voteClass e.kind = none := by
  obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw he hne
  rcases ix_cls hFw hh hw hσ with ⟨d, n, rfl, hW, hx⟩ | ⟨s, n, rfl, hs⟩ | ⟨d, n, rfl⟩
  · exact (Startup.ev_coll (show Startup.Ev L h d e from hev) hx).1
  · rcases hs with rfl | rfl
    · obtain ⟨inst, hk⟩ := (show Wg1.Ev L h .smr e from hev)
      simp [hk, voteClass]
    · obtain ⟨r, ok, hk⟩ := (show Wg1.Ev L h .hsh e from hev)
      simp [hk, voteClass]
  · obtain ⟨-, hK⟩ := (show Index.Ev P L h d e from hev)
    obtain ⟨pc1, kd⟩ := e
    obtain ⟨site, el, ac, c⟩ := d
    simp only at hK ⊢
    cases site <;> simp only [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
      Index.StoreEv] at hK <;> cases kd <;> simp_all [voteClass]

/-- **The source of an index lane's shuffle** is a lane of its warp, in the same CTA, that made
the shuffle of the same instance, sending the receiver's word. -/
theorem ix_shflSrc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k pc : Nat} {md : ShflMode} {a r : Value} {b c : Nat} {ok : Bool}
    {d : Index.D} {n : Cls → Nat}
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c r ok⟩)
    (hσ : threadStateAt P L X g k = some (some (idxState P L g d n))) :
    ∃ j pc' b' c' r' o',
      X.get (g - PTX.laneOf L g + (shflSource md (PTX.laneOf L g) b c).1, j) =
        some ⟨pc', .shfl md r b' c' r' o'⟩ ∧
      V5.Frame.FollowedAt (threadSite P L) (table P L).J X
        (g - PTX.laneOf L g + (shflSource md (PTX.laneOf L g) b c).1) j ∧
      ((X.tr (g - PTX.laneOf L g + (shflSource md (PTX.laneOf L g) b c).1)).take j).countP
        Execution.isShfl = ((X.tr g).take k).countP Execution.isShfl ∧
      g - PTX.laneOf L g + (shflSource md (PTX.laneOf L g) b c).1 < L.threads ∧
      warpOf L (g - PTX.laneOf L g + (shflSource md (PTX.laneOf L g) b c).1) = 7 := by
  have hg := V5.Frame.lt_of_get hX he
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have hF := follow_site_iff.mp hFw
  obtain ⟨hev, hgate, h3⟩ := ix_evAt hp hX hFw he (fun f h => by cases h) hσ
  have hw7 : warpOf L g = 7 := by simpa [subOk] using hgate
  have hsite := ix_shflSite hev (md := md) (a := a) (b := b) (c := c) (r := r) (ok := ok) rfl
  have hfacts := ix_facts hp hX hFw (noUbBefore_of_get hX he) hσ hg hw7
  have hcnt : n .shfl = ((X.tr g).take k).countP Execution.isShfl := state_count hσ .shfl
  obtain ⟨j, pc', b', c', r', o', hsj, hG, hcs, -⟩ := VFrame.shfl_src
    (nv := ((X.tr g).take k).countP (voteWith (2 ^ 32 - 1))) hb hX hg rfl he rfl
    (fun h j hw _ => hF h hw.1 j)
    (fun h j e hw hblk hej hv hG hcs hcv => by
      have hwh := warpOf_of_inWarp hp hw7 hw.2
      have hne : ∀ f, e.kind ≠ .ub f := fun f hf => by
        simp [voteWith, voteClass, hf] at hv
      have := ix_noVote hp hX hFw hw.1 hwh hej hne
      simp [voteWith, this] at hv)
    (fun h j pc2 hw hblk hex hG hcs hcv => by
      have hh := hw.1
      have hwh := warpOf_of_inWarp hp hw7 hw.2
      have hcount := ix_exitCount hp hX hFw hh hwh hex
      obtain ⟨b0, hsh, -, -, h1, h2, -⟩ := hfacts
      simp only [VFrame.cnt] at hcs
      rw [← hcnt] at hcs
      rw [hcount, hsh, hblk] at hcs
      rcases hsite with hs | hs | hs | hs
      · have := (h1 (.inl hs)).2; simp [Index.soff, hs] at hcs; omega
      · have := (h1 (.inr hs)).2; simp [Index.soff, hs] at hcs; omega
      · have := (h2 (.inl hs)).2; simp [Index.soff, hs] at hcs; omega
      · have := (h2 (.inr hs)).2; simp [Index.soff, hs] at hcs; omega)
  obtain ⟨hsT, hsW, -, -, -⟩ := VFrame.lane_facts hb hg rfl
    (Step.shflSource_lt md (show PTX.laneOf L g < 32 from Nat.mod_lt _ (by decide)) b c)
  exact ⟨j, pc', b', c', r', o', hsj, hG, hcs,
    hsT, warpOf_of_inWarp hp hw7 hsW⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

-- domain: consistent
public section

/-! # The index warp's collectives: the state at a collective, and the times

`ix_at`, `ix_time_at`, `ix_time_lt`, `ix_exit`: the facts of `CollCls` for the lanes of warp 7 of
a CTA, over the startup's, the head's and the index code's states. The slot of the `n`-th
collective is the startup's and the head's for `n < 3`, then block `(n - 3) / 2`'s shuffle
(`ixSlot`: `frame` of the block plus the shuffle's place, 7 or 8). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The slots of warp 7's collectives. -/
@[expose]
def ixSlot (n : Nat) : Nat :=
  if n < 3 then idleSlot n else idleBase + ixBlk0 + stride * ((n - 3) / 2) + 7 + (n - 3) % 2

theorem ixSlot_blk (b r : Nat) (hr : r < 2) :
    ixSlot (3 + 2 * b + r) = idleBase + ixBlk0 + stride * b + 7 + r := by
  have h1 : (3 + 2 * b + r - 3) / 2 = b := by omega
  have h2 : (3 + 2 * b + r - 3) % 2 = r := by omega
  have h3 : ¬ (3 + 2 * b + r < 3) := by omega
  simp only [ixSlot, h1, h2, h3, ite_false]

theorem ixSlot_ge {b n : Nat} (hn : 3 + 2 * b ≤ n) :
    idleBase + ixBlk0 + stride * b + 7 ≤ ixSlot n := by
  have h3 : ¬ (n < 3) := by omega
  have : stride * b ≤ stride * ((n - 3) / 2) := Nat.mul_le_mul_left _ (by omega)
  simp only [ixSlot, h3, ite_false]
  omega

theorem ixSlot_ge2 {b n : Nat} (hn : 5 + 2 * b ≤ n) :
    idleBase + ixBlk0 + stride * b + 128 + 7 ≤ ixSlot n := by
  have h3 : ¬ (n < 3) := by omega
  have : stride * (b + 1) ≤ stride * ((n - 3) / 2) := Nat.mul_le_mul_left _ (by omega)
  have h4 : stride * (b + 1) = stride * b + 128 := by simp [stride, Nat.mul_add]
  simp only [ixSlot, h3, ite_false]
  omega

theorem idleSlot_le (n : Nat) : idleSlot n ≤ 101 := by
  unfold idleSlot
  split_ifs with h
  · interval_cases n <;> simp
  · omega

theorem ixSlot_mono {a b c : Nat} (hab : a < b) (hb : (ixCn P L c b).isSome = true) :
    ixSlot a < ixSlot b := by
  have hb3 : b < 3 ∨ 3 ≤ b := by omega
  rcases hb3 with hb3 | hb3
  · interval_cases b <;> interval_cases a <;> simp [ixSlot, idleSlot]
  · by_cases ha : a < 3
    · have := idleSlot_le a
      have h5 := ixSlot_ge (b := 0) (n := b) (by omega)
      have ea : ixSlot a = idleSlot a := by simp [ixSlot, ha]
      simp only [ixBlk0, idleBase, roleBase, loopBase, ixOff, ixOrg, stride] at h5
      omega
    · simp only [ixSlot, ha, show ¬ b < 3 by omega, ite_false, stride]
      omega

/-- A site's pc is a collective's exactly at a shuffle site. -/
theorem ix_coll_site {d : Index.D} {n : Cls → Nat} :
    CollAt P L x (ixS P L x d n) ↔ (d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨
      d.site = .sB2) := by
  rw [collAt_iff]
  change d.site.pc ∈ collPcs ↔ _
  cases d.site <;> simp [IxSite.pc, collPcs]

/-- **A state of a lane of warp 7**, with the head's ghost count. -/
theorem ix_cls2 (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x = 7) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
    (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n) ∧ (s = .smr ∨ s = .hsh) ∧ n .shfl = 2) ∨
      ∃ d n, σ = ixS P L x d n := by
  rcases ix_cls hFw hx hw hσ with h | ⟨s, n, rfl, hs⟩ | h
  · exact .inl h
  · right; left
    have hJ := (follow_iff.mp hFw x hx k).2 _ hσ
    obtain ⟨-, hR, -, -⟩ := hJ
    refine ⟨s, n, rfl, hs, ?_⟩
    rcases hs with rfl | rfl
    · exact (show Wg1.HRef L x .smr (n .shfl) from hR).1
    · exact (show Wg1.HRef L x .hsh (n .shfl) from hR).1
  · exact .inr (.inr h)

theorem startup_shfl_two {d : Startup.D} {n : Cls → Nat} (hW : Startup.RefW L x d (n .shfl))
    (h : ∀ j, d.site ≠ .sh j) : n .shfl = 2 := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => exact absurd rfl (h j)
  | _ => exact hW.1

/-- **A state of a lane of warp 7 is at a collective exactly when its pc is the list's entry at
its ghost count.** -/
theorem ix_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    CollAt P L x σ ↔ ixCn P L (x / L.block) (σ.2 .shfl) = some ((thread P L x).pc σ) := by
  rcases ix_cls2 hFw hx hw hσ with ⟨d, n, rfl, hW, hxd⟩ | ⟨s, n, rfl, hs, hn⟩ | ⟨d, n, rfl⟩
  · rw [collAt_iff, pc_startup]
    show d.site.pc ∈ collPcs ↔ ixCn P L (x / L.block) (n .shfl) = some d.site.pc
    by_cases hc : d.site.pc ∈ collPcs
    · obtain ⟨j, hj⟩ := sh_site (by omega) hW hc
      obtain ⟨site, x1, x2⟩ := d
      simp only at hj
      subst hj
      obtain ⟨h1, -⟩ := hW
      simp only [hc, true_iff, h1]
      fin_cases j <;> simp [ixCn, Startup.Site.pc]
    · simp only [hc, false_iff]
      have h2 := startup_shfl_two hW fun j hj => hc (by rw [hj]; exact (by fin_cases j <;> decide))
      have hle := Startup.Site.pc_le d.site fun r hr => by simp [Startup.exitOf, hr] at hxd
      rw [h2]
      simp [ixCn]
      omega
  · rcases hs with rfl | rfl
    · rw [collAt_iff, pc_smr]
      change _ ↔ ixCn P L (x / L.block) (n .shfl) = _
      rw [hn]
      simp [ixCn, collPcs]
    · rw [collAt_iff, pc_hsh]
      change _ ↔ ixCn P L (x / L.block) (n .shfl) = _
      rw [hn]
      simp [ixCn, collPcs]
  · obtain ⟨b, hsh, -, hel, h1, h2, h3⟩ := ix_facts hp hX hFw (noUbBefore_of_noUb hub) hσ hx hw
    rw [ix_coll_site]
    show _ ↔ ixCn P L (x / L.block) (n .shfl) = some d.site.pc
    rw [hsh]
    by_cases hs : d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨ d.site = .sB2
    · rcases hs with hs | hs | hs | hs
      · obtain ⟨hM, hR⟩ := h1 (.inl hs)
        rw [hs]
        have h0 := ixCn_blk (P := P) (L := L) (x / L.block) b 0 (by omega)
        rw [Nat.add_zero] at h0
        simp [Index.soff, h0, hM, hR, IxSite.pc]
      · obtain ⟨hM, hR⟩ := h1 (.inr hs)
        rw [hs]
        have := ixCn_blk (P := P) (L := L) (x / L.block) b 1 (by omega)
        rw [show 3 + 2 * b + Index.soff .sA2 = 3 + 2 * b + 1 from rfl, this]
        simp [hM, hR, IxSite.pc]
      · obtain ⟨hM, hR⟩ := h2 (.inl hs)
        rw [hs]
        have h0 := ixCn_blk (P := P) (L := L) (x / L.block) b 0 (by omega)
        rw [Nat.add_zero] at h0
        simp [Index.soff, h0, not_lt.mpr hM, hR, IxSite.pc]
      · obtain ⟨hM, hR⟩ := h2 (.inr hs)
        rw [hs]
        have := ixCn_blk (P := P) (L := L) (x / L.block) b 1 (by omega)
        rw [show 3 + 2 * b + Index.soff .sB2 = 3 + 2 * b + 1 from rfl, this]
        simp [not_lt.mpr hM, hR, IxSite.pc]
    · simp only [hs, false_iff]
      intro h
      rcases ixCn_val h with ⟨h3', -⟩ | h4
      · omega
      · revert hs h4
        cases d.site <;> simp [IxSite.pc]

theorem ixSlot_two {n : Nat} (hn : 2 ≤ n) : 101 ≤ ixSlot n := by
  by_cases h : n < 3
  · have : n = 2 := by omega
    subst this
    simp [ixSlot, idleSlot]
  · have := ixSlot_ge (b := 0) (n := n) (by omega)
    simp only [ixBlk0, idleBase, roleBase, loopBase, ixOff, ixOrg, stride] at this
    omega

theorem placeAt_le0 {b el : Nat} {s : IxSite} (hel : el < s.elems) (h1 : Index.soff s = 0)
    (h2 : s ≠ .bar) (h3 : s ≠ .exit) (h4 : s ≠ .sA1) (h5 : s ≠ .sB1) :
    Index.placeAt b s el ≤ ixBlk0 + stride * b + 6 := by
  cases s <;> simp_all [Index.placeAt, Index.ord, IxSite.elems, Index.soff] <;> omega

theorem placeAt_le {b el : Nat} {s : IxSite} (hel : el < s.elems)
    (h2 : s ≠ .bar) (h3 : s ≠ .exit) : Index.placeAt b s el ≤ ixBlk0 + stride * b + 13 := by
  cases s <;> simp_all [Index.placeAt, Index.ord, IxSite.elems] <;> omega

/-- **The time of a state at a collective is its slot.** -/
theorem ix_time_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : CollAt P L x σ) : time P L x σ = ixSlot (σ.2 .shfl) := by
  have hc' := collAt_iff.mp hc
  rcases ix_cls2 hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨s, n, rfl, hs, hn⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    show Startup.time d = ixSlot (n .shfl)
    obtain ⟨site, x1, x2⟩ := d
    simp only at hj
    subst hj
    obtain ⟨h1, -⟩ := hW
    rw [Startup.time_of_ne (by simp), h1]
    fin_cases j <;> simp [Startup.Site.pc, ixSlot, idleSlot]
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hc'; simp [collPcs] at hc'
    · change _ = ixSlot (n .shfl)
      rw [hn]
      simp [time, fragTime, wg1Time, Wg1.time, roleBase, ixSlot, idleSlot]
  · obtain ⟨b, hsh, hbl, hel, h1, h2, h3⟩ := ix_facts hp hX hFw (noUbBefore_of_noUb hub) hσ hx hw
    have hs := ix_coll_site.mp hc
    show idleBase + Index.time L x d (fun c => n (.index c)) = ixSlot (n .shfl)
    rw [hsh]
    unfold Index.time Index.place
    rw [hbl]
    rcases hs with hs | hs | hs | hs <;> rw [hs] at hel ⊢ <;> simp only [IxSite.elems] at hel <;>
      have hel0 : d.el = 0 := by omega
    all_goals
      first
        | rw [show 3 + 2 * b + Index.soff .sA1 = 3 + 2 * b + 0 from rfl, ixSlot_blk b 0 (by omega)]
        | rw [show 3 + 2 * b + Index.soff .sA2 = 3 + 2 * b + 1 from rfl, ixSlot_blk b 1 (by omega)]
        | rw [show 3 + 2 * b + Index.soff .sB1 = 3 + 2 * b + 0 from rfl, ixSlot_blk b 0 (by omega)]
        | rw [show 3 + 2 * b + Index.soff .sB2 = 3 + 2 * b + 1 from rfl, ixSlot_blk b 1 (by omega)]
    all_goals simp [Index.placeAt, Index.ord, hel0]; omega

theorem ix_time_lt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ))
    (hc : ¬ CollAt P L x σ) {n : Nat} (hn : (ixCn P L (x / L.block) n).isSome = true)
    (hle : σ.2 .shfl ≤ n) : time P L x σ < ixSlot n := by
  rcases ix_cls2 hFw hx hw hσ with ⟨d, n0, rfl, hW, hxd⟩ | ⟨s, n0, rfl, hs, hn0⟩ | ⟨d, n0, rfl⟩
  · have hc' : (thread P L x).pc (.inl d, n0) ∉ collPcs := fun h => hc (collAt_iff.mpr h)
    rw [pc_startup] at hc'
    have h2 := startup_shfl_two hW fun j hj => hc' (by rw [hj]; fin_cases j <;> decide)
    have hlt := Startup.time_lt hxd
    have := ixSlot_two (n := n) (by simp only at hle; omega)
    show Startup.time d < _
    omega
  · rcases hs with rfl | rfl
    · have := ixSlot_two (n := n) (by simp only at hle; omega)
      simp only [time, fragTime, wg1Time, Wg1.time, roleBase]
      omega
    · exact absurd (collAt_iff.mpr (by rw [pc_hsh]; simp [collPcs])) hc
  · obtain ⟨b, hsh, hbl, hel, h1, h2, h3⟩ := ix_facts hp hX hFw (noUbBefore_of_noUb hub) hσ hx hw
    have hcs : ¬ (d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨ d.site = .sB2) :=
      fun h => hc (ix_coll_site.mpr h)
    have hle' : 3 + 2 * b + Index.soff d.site ≤ n := by
      have : (ixS P L x d n0).2 .shfl = n0 .shfl := rfl
      omega
    show idleBase + Index.time L x d (fun c => n0 (.index c)) < _
    unfold Index.time Index.place
    rw [hbl]
    by_cases hbe : d.site = .bar ∨ d.site = .exit
    · exfalso
      have hR := h3 hbe
      have hs0 : Index.soff d.site = 0 := by rcases hbe with h | h <;> rw [h] <;> rfl
      have := ixCn_none hn (by omega)
      omega
    · push Not at hbe
      by_cases hs0 : Index.soff d.site = 0
      · have := placeAt_le0 (b := b) hel hs0 hbe.1 hbe.2 (fun h => hcs (.inl h))
          (fun h => hcs (.inr (.inr (.inl h))))
        have := ixSlot_ge (b := b) (n := n) (by omega)
        omega
      · have := placeAt_le (b := b) hel hbe.1 hbe.2
        have hs2 : Index.soff d.site = 2 := by
          cases hsite : d.site <;> simp_all [Index.soff]
        have := ixSlot_ge2 (b := b) (n := n) (by omega)
        omega

theorem ix_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7)
    {k pc : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) {n : Nat}
    (hn : (ixCn P L (x / L.block) n).isSome = true) : n < σ.2 .shfl := by
  have hpc : pc = (thread P L x).pc σ :=
    thread_event_pc hp hX he hσ (fun f h => by cases h)
  have h3 : pc = 3611 := exit_event_pc hX he
  rcases ix_cls2 hFw hx hw hσ with ⟨d, n0, rfl, hW, hxd⟩ | ⟨s, n0, rfl, hs, hn0⟩ | ⟨d, n0, rfl⟩
  · have hle := Startup.Site.pc_le d.site fun r hr => by simp [Startup.exitOf, hr] at hxd
    rw [pc_startup] at hpc
    omega
  · rcases hs with rfl | rfl
    · rw [pc_smr] at hpc; omega
    · rw [pc_hsh] at hpc; omega
  · obtain ⟨b, hsh, hbl, hel, h1, h2, h3'⟩ := ix_facts hp hX hFw (noUbBefore_of_noUb hub) hσ hx hw
    have hs : d.site = .exit := by
      have : 3611 = d.site.pc := by rw [← h3]; exact hpc
      revert this
      cases d.site <;> simp [IxSite.pc]
    have hR := h3' (.inr hs)
    show n < n0 .shfl
    rw [hsh, hs]
    by_cases hn3 : n < 3
    · simp [Index.soff]; omega
    · have := ixCn_none hn (by omega)
      simp [Index.soff]
      omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The words an index lane's shuffles receive are 32-bit

`ix_op`: the shuffle of an index lane's window sends a 32-bit word (the strict state before it
satisfies the tag invariant), given the window's well-formedness up to it (`ix_win`).
`ix_shRecv`: by induction on the number of shuffles before it, every shuffle of a window receives a
32-bit word: its source lane (`ix_shflSrc`) made the shuffle of the same instance, which sends a
32-bit word (`ix_op`, with fewer shuffles before its window events). -/

/-! # The events of an index lane's window are well formed

`ShRecv X c`: every shuffle of an index lane's window with fewer than `c` shuffles before it
receives a 32-bit word. `ix_evWf`: an event in the window is well formed (`IxWfT`) when the window
before it is and, if it is a shuffle, it receives a 32-bit word: the loads by the allocation of the
words they read (`index_ncWord`), the head's shuffle by the launch's warp word (`hsh_wf`).
`ix_win`: with `ShRecv X c`, the window of every lane up to a position with at most `c` shuffles
before it is well formed. -/

/-! # The head's shuffle of an index lane is well formed

`hsh_wf`: the head's shuffle of a lane whose warp is the index warp receives the launch's warp word
(`head_recv_follow`), which is the 32-bit word `7` (`IxWfT`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The head's event at the shuffle state of an index lane is well formed.** -/
theorem hsh_wf (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hgate : subOk L g .index = true) {k : Nat} {e : Event} {n : Cls → Nat}
    (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (hshState P L g n))) : IxWfT P e := by
  by_cases hub : ∀ f, e.kind ≠ .ub f
  · obtain ⟨σ, hσ', hJ, -, hev, -⟩ := ev_at hp hX hFw he hub
    rw [hσ] at hσ'
    obtain rfl := Option.some.inj (Option.some.inj hσ')
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨-, hJ1, -, -⟩ := hJ
    change Wg1.HRef L g .hsh (n .shfl) at hJ1
    obtain ⟨hsh, hwg⟩ := hJ1
    obtain ⟨r, ok, hk⟩ := (show Wg1.Ev L g .hsh e from hev)
    have hc : VFrame.cnt X Execution.isShfl g k = 2 := by
      rw [← hsh]
      exact (state_count hσ .shfl).symm
    have hr : r = w32 (warpW L g) := by
      obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      exact head_recv_follow hp hX hFw he hc hwg
    have hw7 : warpOf L g = 7 := by simpa [subOk] using hgate
    refine ⟨⟨fun x bs h => ?_, fun _ x bs y h => ?_, fun md av bv cv recv ok' h => ?_⟩,
      fun md av bv cv recv ok' _ h => ?_⟩
    · rw [hk] at h; cases h
    · rw [hk] at h; cases h
    · rw [hk] at h
      obtain ⟨-, -, -, -, rfl, -⟩ := Kind.shfl.inj h
      exact ⟨_, hr⟩
    · rw [hk] at h
      obtain ⟨-, -, -, -, rfl, -⟩ := Kind.shfl.inj h
      refine ⟨_, hr, ?_⟩
      simp only [warpW, hw7]
      decide
  · obtain ⟨f, hf⟩ := not_forall.mp hub
    have hf := not_not.mp hf
    refine ⟨⟨fun x bs h => ?_, fun _ x bs y h => ?_, fun md av bv cv recv ok' h => ?_⟩,
      fun md av bv cv recv ok' _ h => ?_⟩ <;> rw [hf] at h <;> cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The receive facts below `c`**: a shuffle of an index lane's window, with fewer than `c`
shuffles before it, receives a 32-bit word. -/
@[expose]
def ShRecv (P : Params) (L : Launch) (X : Execution) (c : Nat) : Prop :=
  ∀ (h k0 i : Nat) (n0 : Cls → Nat) (e : Event) (md : ShflMode) (a : Value) (b cc : Nat)
    (r : Value) (ok : Bool), h < L.threads → warpOf L h = 7 →
    threadStateAt P L X h k0 = some (some (hshState P L h n0)) → k0 < i →
    X.get (h, i) = some e → e.kind = .shfl md a b cc r ok →
    ((X.tr h).take i).countP Execution.isShfl < c → ∃ y, r = .bits 32 y

/-- **The window of lane `h` up to position `i`** is well formed. -/
@[expose]
def IxWin (P : Params) (X : Execution) (h k0 i : Nat) : Prop :=
  ∀ e ∈ ((X.tr h).drop k0).take (i - k0), IxWfT P e

theorem subOk_of_warp {h : Nat} (hw : warpOf L h = 7) : subOk L h .index = true := by
  simp [subOk, hw]

/-- **An event of the window is well formed** when the window before it is and, if it is a
shuffle, it receives a 32-bit word. -/
theorem ix_evWf (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h k0 i : Nat} {n0 : Cls → Nat} (hh : h < L.threads)
    (hw : warpOf L h = 7)
    (hk0 : threadStateAt P L X h k0 = some (some (hshState P L h n0))) (hlt : k0 < i)
    {e : Event} (he : X.get (h, i) = some e) (hW : IxWin P X h k0 i)
    (hrecv : ∀ md a b cc r ok, e.kind = .shfl md a b cc r ok → ∃ y, r = .bits 32 y) :
    IxWfT P e := by
  have hgate := subOk_of_warp hw
  by_cases hub : ∀ f, e.kind ≠ .ub f
  · obtain ⟨σ, hσ, -⟩ := ev_at hp hX hFw he hub
    obtain ⟨hok, -⟩ := ix_windowAt hp hX hh hgate hk0 hlt hσ he hW
    rcases hok with ⟨-, n', rfl⟩ | ⟨d, n, rfl, -⟩
    · exact hsh_wf hp hX hFw hgate he hσ
    · obtain ⟨hev, -, -⟩ := ix_evAt hp hX hFw he hub hσ
      have hat : ∀ a bs, e.kind = .nc a bs → MbarRow.IndexAt L h e.pc := fun a bs hk =>
        ⟨hw, ix_pcRange hev (by rw [hk]; intro h'; cases h')⟩
      refine ⟨⟨fun a bs hk => (index_ncWord hp hX hFw he (hat a bs hk) hk).1,
        fun hpc a bs y hk hr hy => (index_ncWord hp hX hFw he (hat a bs hk) hk).2 hpc y hr hy,
        hrecv⟩, fun md av bv cv recv ok hpc hk => ?_⟩
      have := ix_shflPc hev (ix_shflSite hev hk)
      omega
  · obtain ⟨f, hf⟩ := not_forall.mp hub
    have hf := not_not.mp hf
    refine ⟨⟨fun x bs h => ?_, fun _ x bs y h => ?_, fun md av bv cv recv ok' h => ?_⟩,
      fun md av bv cv recv ok' _ h => ?_⟩ <;> rw [hf] at h <;> cases h

/-- The shuffle count before the next position. -/
theorem cnt_succ {es : List Event} {i : Nat} {e : Event} (he : es[i]? = some e) :
    (es.take (i + 1)).countP Execution.isShfl =
      (es.take i).countP Execution.isShfl + if Execution.isShfl e then 1 else 0 := by
  rw [List.take_add_one, he]
  simp [List.countP_append]

/-- **The window of an index lane is well formed** up to a position with at most `c` shuffles
before it, when every shuffle of a window with fewer than `c` before it receives a 32-bit word. -/
theorem ix_win (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c : Nat} (hSR : ShRecv P L X c) {h k0 : Nat} {n0 : Cls → Nat}
    (hh : h < L.threads) (hw : warpOf L h = 7)
    (hk0 : threadStateAt P L X h k0 = some (some (hshState P L h n0))) :
    ∀ d, ((X.tr h).take (k0 + d)).countP Execution.isShfl ≤ c → IxWin P X h k0 (k0 + d) := by
  intro d
  induction d with
  | zero => intro _ e he; simp at he
  | succ d ih =>
    intro hc e hmem
    have hmono : ((X.tr h).take (k0 + d)).countP Execution.isShfl ≤
        ((X.tr h).take (k0 + (d + 1))).countP Execution.isShfl := by
      rw [← Nat.add_assoc, List.take_add_one]
      simp [List.countP_append]
    have hW := ih (le_trans hmono hc)
    rw [show k0 + (d + 1) - k0 = d + 1 by omega, List.take_add_one] at hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact hW e (by rwa [show k0 + d - k0 = d by omega])
    · have hge : (X.tr h)[k0 + d]? = some e := by
        rw [List.getElem?_drop] at hm
        cases hq : (X.tr h)[k0 + d]? with
        | none => rw [hq] at hm; simp at hm
        | some e' => rw [hq] at hm; simp at hm; rw [hm]
      have hge' : X.get (h, k0 + d) = some e := hge
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact hsh_wf hp hX hFw (subOk_of_warp hw) (by simpa using hge') hk0
      · refine ix_evWf hp hX hFw hh hw hk0 (by omega) hge' hW ?_
        intro md a b cc r ok hk
        refine hSR h k0 (k0 + d) n0 e md a b cc r ok hh hw hk0 (by omega) hge' hk ?_
        have hs := cnt_succ hge
        have hc' : ((X.tr h).take (k0 + d + 1)).countP Execution.isShfl ≤ c := hc
        have : Execution.isShfl e = true := by obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk; rfl
        simp [this] at hs
        omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A shuffle of an index lane's window sends a 32-bit word.** -/
theorem ix_op (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c : Nat} (hSR : ShRecv P L X c) {h i k0 : Nat} {n0 : Cls → Nat}
    (hh : h < L.threads) (hw : warpOf L h = 7)
    (hk0 : threadStateAt P L X h k0 = some (some (hshState P L h n0))) (hlt : k0 < i)
    {e : Event} {md : ShflMode} {a : Value} {b cc : Nat} {r : Value} {ok : Bool} {d : Index.D}
    {n : Cls → Nat} (he : X.get (h, i) = some e) (hk : e.kind = .shfl md a b cc r ok)
    (hσ : threadStateAt P L X h i = some (some (idxState P L h d n)))
    (hc : ((X.tr h).take i).countP Execution.isShfl ≤ c) : ∃ y, a = .bits 32 y := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f hf => by rw [hk] at hf; cases hf
  have hW := ix_win hp hX hFw hSR hh hw hk0 (i - k0) (by rwa [show k0 + (i - k0) = i by omega])
  rw [show k0 + (i - k0) = i by omega] at hW
  obtain ⟨-, t1, o', hgood, hq, hes⟩ :=
    ix_windowAt hp hX hh (subOk_of_warp hw) hk0 hlt hσ he hW
  obtain ⟨ins, hc', hf⟩ := thread_fired_of_good hp hgood hes
  obtain ⟨hev, -, -⟩ := ix_evAt hp hX hFw he hub hσ
  have hsite := ix_shflSite hev hk
  obtain ⟨-, -, -, -, hF⟩ := hgood.1
  obtain ⟨recv, ok', he'⟩ := ix_shflSends (P := P) (by rw [hp.block]) hF hsite hc' hf
  rw [he'] at hk
  obtain ⟨-, rfl, -⟩ := Kind.shfl.inj hk
  exact ix_sendBits d.c hsite

theorem refW_le {g : Nat} {d : Startup.D} {sh : Nat} (h : Startup.RefW L g d sh) : sh ≤ 2 := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    have := j.isLt
    simp only [Startup.RefW] at h
    omega
  | _ => simp only [Startup.RefW] at h; omega

/-- **Every shuffle of an index lane's window receives a 32-bit word.** -/
theorem ix_shRecv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : ∀ c, ShRecv P L X c := by
  intro c
  induction c with
  | zero =>
    intro h k0 i n0 e md a b cc r ok _ _ _ _ _ _ hcs
    exact absurd hcs (Nat.not_lt_zero _)
  | succ c ih =>
    intro h k0 i n0 e md a b cc r ok hh hw hk0 hlt he hk hcs
    rcases Nat.lt_or_ge (((X.tr h).take i).countP Execution.isShfl) c with hlt' | hge
    · exact ih h k0 i n0 e md a b cc r ok hh hw hk0 hlt he hk hlt'
    have hcc : ((X.tr h).take i).countP Execution.isShfl = c := by omega
    have hub : ∀ f, e.kind ≠ .ub f := fun f hf => by rw [hk] at hf; cases hf
    obtain ⟨σ, hσ, -⟩ := ev_at hp hX hFw he hub
    have hW := ix_win hp hX hFw ih hh hw hk0 (i - k0)
      (by rw [show k0 + (i - k0) = i by omega]; omega)
    rw [show k0 + (i - k0) = i by omega] at hW
    obtain ⟨hok, -⟩ := ix_windowAt hp hX hh (subOk_of_warp hw) hk0 hlt hσ he hW
    rcases hok with ⟨-, n', rfl⟩ | ⟨d, n, rfl, -⟩
    · exact (hsh_wf hp hX hFw (subOk_of_warp hw) he hσ).1.shfl md a b cc r ok hk
    · obtain ⟨pc, kd⟩ := e
      simp only at hk
      subst hk
      obtain ⟨hev, -, h3⟩ := ix_evAt hp hX hFw he hub hσ
      obtain ⟨j, pc', b', c', r', o', hsj, hG, hcs', hsT, hsW⟩ := ix_shflSrc hp hX hFw he hσ
      have hubs : ∀ f, (⟨pc', .shfl md r b' c' r' o'⟩ : Event).kind ≠ .ub f :=
        fun f hf => by cases hf
      obtain ⟨σs, hσs, -⟩ := ev_at hp hX hFw hsj hubs
      have hcnt : n .shfl = c := (state_count hσ .shfl).trans hcc
      rcases ix_cls2 hFw hsT hsW hσs with ⟨ds, ns, rfl, hRW, -⟩ | ⟨s, ns, rfl, -, hn2⟩ |
          ⟨ds, ns, rfl⟩
      · have h1 := refW_le hRW
        have h2 : ns .shfl = c := (state_count hσs .shfl).trans (hcs'.trans hcc)
        omega
      · have h2 : ns .shfl = c := (state_count hσs .shfl).trans (hcs'.trans hcc)
        omega
      · obtain ⟨k0', n0', hk0lt, hk0'⟩ := index_origin hσs
        exact ix_op hp hX hFw ih hsT hsW hk0' hk0lt hsj rfl hσs (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # What an index event is, from its strictly good state

`ix_event`: the event at an index state is the site's (`Index.Ev`), no undefined behaviour, its
stores write the bytes of 32-bit (coordinates) or 8-bit (validity byte) values (`Index.Bits`), and
its loaded words are 32-bit. -/

/-! # An event at an index state fires from a strictly good state

`ix_strictAt`: at any position of an index lane, the state before the event is strictly good and
satisfies the tag invariant and the window's invariant, and fires its event; the event's own
well-formedness (`IxWfT`) holds. The window from the head's shuffle (`index_origin`) is
well formed (`ix_win` with `ix_shRecv`, counting the shuffles before the position). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The strict state before an index event.** -/
theorem ix_strictAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : Index.D}
    {n : Cls → Nat} (hσ : threadStateAt P L X g k = some (some (idxState P L g d n))) :
    warpOf L g = 7 ∧ IxWfT P e ∧ IxInv P d ∧
      ∃ t1 o', (thread P L g).Good (some (idxState P L g d n)) t1 ∧ QT ixQt t1 ∧
        EStep kernel Assumptions.all L g t1 e o' := by
  have hg := V5.Frame.lt_of_get hX he
  have hF := follow_iff.mp hFw g hg k
  obtain ⟨-, hR, -, -⟩ := hF.2 _ hσ
  obtain ⟨-, hgate, -⟩ : 3 ≤ n .shfl ∧ subOk L g .index = true ∧
      (n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) := hR
  have hw : warpOf L g = 7 := by simpa [subOk] using hgate
  obtain ⟨k0, n0, hlt, hk0⟩ := index_origin hσ
  have hW := ix_win hp hX hFw (ix_shRecv hp hX hFw (((X.tr g).take k).countP Execution.isShfl))
    hg hw hk0 (k - k0) (by rw [show k0 + (k - k0) = k by omega])
  rw [show k0 + (k - k0) = k by omega] at hW
  have hwf := ix_evWf hp hX hFw hg hw hk0 hlt he hW (fun md a b cc r ok hk =>
    ix_shRecv hp hX hFw (((X.tr g).take k).countP Execution.isShfl + 1) g k0 k n0 e md a b cc r ok
      hg hw hk0 hlt he hk (Nat.lt_succ_self _))
  obtain ⟨hok, t1, o', hgood, hq, hes⟩ := ix_windowAt hp hX hg hgate hk0 hlt hσ he hW
  rcases hok with ⟨-, n', h'⟩ | ⟨d', n', h', hi⟩
  · exact absurd (congrArg (fun x => x.1) h') (by simp)
  · obtain ⟨-, hd⟩ := Prod.mk.inj h'
    simp only [idxState, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      at h'
    obtain ⟨rfl, -⟩ := h'
    exact ⟨hw, hwf, hi, t1, o', hgood, hq, hes⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The event at an index state.** -/
theorem ix_event (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {d : Index.D}
    {n : Cls → Nat} (hσ : threadStateAt P L X g k = some (some (idxState P L g d n))) :
    Index.Ev P L g d e ∧ (∀ f, e.kind ≠ .ub f) ∧ Index.Bits d e ∧
      (∀ a bs, e.kind = .nc a bs → ∃ y, rebuild 3 bs = .ok (.bits 32 y)) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hwf, hi, t1, o', hgood, hq, hes⟩ := ix_strictAt hp hX hFw he hσ
  have hubK := noUbBefore_of_get hX he
  obtain ⟨-, hR, -, -⟩ := (follow_iff.mp hFw g hg k).2 _ hσ
  obtain ⟨-, -, hR'⟩ : 3 ≤ n .shfl ∧ subOk L g .index = true ∧
      (n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) := hR
  obtain ⟨i, -, -, -, -, hct⟩ := hR' (state_noUb hubK hσ) (state_noUbIx hubK hσ)
  obtain ⟨hok, -, -⟩ := ix_ok hp hX hσ d n rfl
  have hA : d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false := fun hs => by
    simp only [ixLenOk, hs] at hok
    exact hok.1
  have hB : d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false := fun hs => by
    simp only [ixLenOk, hs] at hok
    exact hok.1
  have hal : Index.isLd d.site = true → (truncBits 64 (Index.ldAddr P L g d) +
      BitVec.ofInt 64 0).toNat % 8 = 0 := fun hl => by
    have hA' : d.site ≠ .lenA := fun h => by rw [h] at hl; simp [Index.isLd] at hl
    have hB' : d.site ≠ .lenB := fun h => by rw [h] at hl; simp [Index.isLd] at hl
    obtain ⟨h0, h1⟩ := ix_words_of hA' hB' hok
    exact Index.ldAddr_m8 hp hct.1 hl h0 h1
  obtain ⟨ins, hc, hf⟩ := thread_fired_of_good hp hgood hes
  obtain ⟨hat, hinv⟩ := hgood
  have hnb := Index.noUbq_site hp d hA hB hal t1 ins e o' hat hinv.1 hc hq hf
  obtain ⟨hev, -, -⟩ := ix_evAt hp hX hFw he hnb.1 hσ
  exact ⟨hev, hnb.1, hnb.2, hwf.1.nc⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The words an index lane receives are its partners' validity bits

`vbit P L y b e`: the validity of the slot at position `e` (0 or 1) of lane `y`'s pair in block `b`
(the main cache's slot `64 b + 2 lane + e`, from the main cache's block count on the extra
cache's `64 (b - M) + 2 lane + e`). A lane's first shuffle of block `b` (its `3 + 2 b`-th)
receives the word its partner `lane ^^^ 1` sent, the cvt of its quad word of `vbit`s
(`ix_recv1`); the second receives its partner `lane ^^^ 2`'s `or` of its quad word with the
first word it received (`ix_recv2`). -/

/-! # The validity tests of an index lane's state

At a state of the index warp's block `b` past the poll (`sA1`, `sA2`, `stA`, `bA`: the main
cache's blocks, `sB1`, `sB2`, `stB`, `bB`: the extra cache's), the shuffles made are `3 + 2 b`
and the site's, and the two tests of the lane's positions (`okM0`, `okM1`; `okE0`, `okE1`) are
the validity of the slots at the lane's positions `64 b + 2 lane + e` of the main cache (of the
extra cache, `64 (b - M) + 2 lane + e`), `M` the main cache's blocks. -/

/-! # The source of a received word of an index lane

`ix_recvSrc`: a word a lane of the index warp received as its `cnt`-th shuffle (`3 ≤ cnt`) is the
word its partner lane's shuffle of the same count sent, the partner (`lane ^^^ b`, `b` the
distance of the lane's own shuffle site) being a lane of the warp at a shuffle site, and the word
the operand fact of that site. -/

/-! # The word an index lane's shuffle sends

`ix_sent`: the shuffle of an index lane at a state (a shuffle site) sends the word its operand
register's fact names, `ixVal c (sendReg site)` (`ix_shflSends`), a butterfly of the site's
distance over the full warp. Every shuffle of a lane's window has well-formed receives
(`ix_shRecv`), so the strict state before it is good. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A shuffle of an index lane sends the word of its site's fact.** -/
theorem ix_sent (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h i : Nat} {n : Cls → Nat} {d : Index.D} {e : Event} {md : ShflMode}
    {a : Value} {b cc : Nat} {r : Value} {ok : Bool} (hh : h < L.threads) (hw : warpOf L h = 7)
    (he : X.get (h, i) = some e) (hk : e.kind = .shfl md a b cc r ok)
    (hσ : threadStateAt P L X h i = some (some (idxState P L h d n))) :
    (d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨ d.site = .sB2) ∧
      a = ixVal P L h d.c (sendReg d.site) ∧ b = sendDist d.site ∧ cc = 31 ∧ md = .bfly := by
  obtain ⟨k0, n0, hlt, hk0⟩ := index_origin hσ
  have hW := ix_win hp hX hFw (ix_shRecv hp hX hFw _) hh hw hk0 (i - k0)
    (by rw [show k0 + (i - k0) = i by omega])
  rw [show k0 + (i - k0) = i by omega] at hW
  obtain ⟨-, t1, o', hgood, hq, hes⟩ := ix_windowAt hp hX hh (subOk_of_warp hw) hk0 hlt hσ he hW
  obtain ⟨ins, hc', hf⟩ := thread_fired_of_good hp hgood hes
  have hub : ∀ f, e.kind ≠ .ub f := fun f hf => by rw [hk] at hf; cases hf
  obtain ⟨hev, -, -⟩ := ix_evAt hp hX hFw he hub hσ
  have hsite := ix_shflSite hev hk
  obtain ⟨-, -, -, -, hF⟩ := hgood.1
  obtain ⟨recv, ok', he'⟩ := ix_shflSends (P := P) (by rw [hp.block]) hF hsite hc' hf
  rw [he'] at hk
  obtain ⟨h1, h2, h3, h4, -⟩ := Kind.shfl.inj hk
  exact ⟨hsite, h2.symm, h3.symm, h4.symm, h1.symm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A shuffle of an index lane is at an index state** (past the three first shuffles). -/
theorem ix_stateAtShfl (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h j pc : Nat} {md : ShflMode} {a : Value} {b cc : Nat} {r : Value}
    {ok : Bool} (hh : h < L.threads) (hw : warpOf L h = 7)
    (he : X.get (h, j) = some ⟨pc, .shfl md a b cc r ok⟩)
    (hc : 3 ≤ ((X.tr h).take j).countP Execution.isShfl) :
    ∃ d n, threadStateAt P L X h j = some (some (idxState P L h d n)) := by
  have hub : ∀ f, (⟨pc, .shfl md a b cc r ok⟩ : Event).kind ≠ .ub f := fun f hf => by cases hf
  obtain ⟨σ, hσ, -⟩ := ev_at hp hX hFw he hub
  rcases ix_cls2 hFw hh hw hσ with ⟨ds, ns, rfl, hRW, -⟩ | ⟨s, ns, rfl, -, hn2⟩ | ⟨ds, ns, rfl⟩
  · have h1 := refW_le hRW
    have h2 : ns .shfl = ((X.tr h).take j).countP Execution.isShfl := state_count hσ .shfl
    omega
  · have h2 : ns .shfl = ((X.tr h).take j).countP Execution.isShfl := state_count hσ .shfl
    omega
  · exact ⟨ds, ns, hσ⟩

/-- The source lane of a full-warp butterfly of a distance below 32. -/
theorem shflSource_bfly {lane b : Nat} (hl : lane < 32) (hb : b < 32) :
    (shflSource .bfly lane b 31).1 = lane ^^^ b := by
  have hx : lane ^^^ b < 32 := Nat.xor_lt_two_pow (n := 5) hl hb
  have e1 : b % 32 = b := Nat.mod_eq_of_lt hb
  simp only [shflSource, e1]
  have e2 : (31 : Nat) % 32 = 31 := rfl
  have e3 : (31 : Nat) / 256 % 32 = 0 := rfl
  rw [e2, e3]
  have e4 : (lane &&& 0) ||| (31 &&& (31 - 0)) = 31 := by simp
  rw [e4]
  simp only [show lane ^^^ b ≤ 31 by omega, ↓reduceIte]

/-- **The source of a received word.** -/
theorem ix_recvSrc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g cnt : Nat} {v : Value} (hx : g < L.threads) (hw : warpOf L g = 7)
    (hcnt : 3 ≤ cnt) (hr : RecvAt X g cnt v) :
    ∃ j d n, threadStateAt P L X g j = some (some (idxState P L g d n)) ∧
      NoUbBefore X g j ∧ ((X.tr g).take j).countP Execution.isShfl = cnt ∧
      (d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .sB1 ∨ d.site = .sB2) ∧
      ∃ gp jp dp np, gp = g - PTX.laneOf L g + (PTX.laneOf L g ^^^ sendDist d.site) ∧
        gp < L.threads ∧ warpOf L gp = 7 ∧
        threadStateAt P L X gp jp = some (some (idxState P L gp dp np)) ∧
        NoUbBefore X gp jp ∧ ((X.tr gp).take jp).countP Execution.isShfl = cnt ∧
        (dp.site = .sA1 ∨ dp.site = .sA2 ∨ dp.site = .sB1 ∨ dp.site = .sB2) ∧
        v = ixVal P L gp dp.c (sendReg dp.site) := by
  obtain ⟨j, pc, md, a, b, cc, ok, hget, hc⟩ := hr
  obtain ⟨d, n, hσ⟩ := ix_stateAtShfl hp hX hFw hx hw hget (by omega)
  obtain ⟨hs, ha, hb, hcc, hmd⟩ := ix_sent hp hX hFw hx hw hget rfl hσ
  subst hmd hcc
  obtain ⟨jp, pc', b', c', r', o', hsj, -, hcs, hsT, hsW⟩ := ix_shflSrc hp hX hFw hget hσ
  have hl : PTX.laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hb32 : b < 32 := by
    rw [hb]; rcases hs with h | h | h | h <;> rw [h] <;> decide
  rw [shflSource_bfly hl hb32] at hsj hcs hsT hsW
  refine ⟨j, d, n, hσ, noUbBefore_of_get hX hget, hc, hs,
    g - PTX.laneOf L g + (PTX.laneOf L g ^^^ b), jp, ?_⟩
  rw [hc] at hcs
  obtain ⟨dp, np, hσp⟩ := ix_stateAtShfl hp hX hFw hsT hsW hsj (by omega)
  obtain ⟨hsp, hap, -⟩ := ix_sent hp hX hFw hsT hsW hsj rfl hσp
  exact ⟨dp, np, by rw [hb], hsT, hsW, hσp, noUbBefore_of_get hX hsj, hcs, hsp, hap⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The tests of a state in the main cache's blocks.** -/
@[expose]
def MainOk (P : Params) (L : Launch) (g : Nat) (d : Index.D) (b : Nat) : Prop :=
  b < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ∧
    (okM0 d.c = true ↔ slotValid P (ctaidY L g) (ctaidX L g) false
      (64 * b + Index.lane2 L g)) ∧
    (okM1 d.c = true ↔ slotValid P (ctaidY L g) (ctaidX L g) false
      (64 * b + Index.lane2 L g + 1))

/-- **The tests of a state in the extra cache's blocks.** -/
@[expose]
def ExtraOk (P : Params) (L : Launch) (g : Nat) (d : Index.D) (b : Nat) : Prop :=
  FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ≤ b ∧
    (okE0 d.c = true ↔ slotValid P (ctaidY L g) (ctaidX L g) true
      (64 * (b - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
        Index.lane2 L g)) ∧
    (okE1 d.c = true ↔ slotValid P (ctaidY L g) (ctaidX L g) true
      (64 * (b - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
        Index.lane2 L g + 1))

/-- **The shuffles and tests of an index state in a block's main or extra part.** -/
theorem ix_blk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} (hub : NoUbBefore X g k) {d : Index.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k = some (some (idxState P L g d n)))
    (hx : g < L.threads) (hw : warpOf L g = 7) :
    ∃ b, n .shfl = 3 + 2 * b + Index.soff d.site ∧
      n (.index .st) = (2 + Index.sgB L g) * b + Index.stDone L g d.site d.el ∧
      ((d.site = .bA ∨ d.site = .bB) → ixSkipB L g = false) ∧
      ((d.site = .sA1 ∨ d.site = .sA2 ∨ d.site = .stA ∨ d.site = .bA) → MainOk P L g d b) ∧
      ((d.site = .sB1 ∨ d.site = .sB2 ∨ d.site = .stB ∨ d.site = .bB) → ExtraOk P L g d b) := by
  obtain ⟨b, hn, hbl, -⟩ := ix_facts hp hX hFw hub hσ hx hw
  have hJ := (follow_iff.mp hFw g hx k).2 _ hσ
  obtain ⟨-, hR, -, -⟩ := hJ
  obtain ⟨-, -, hR'⟩ : 3 ≤ n .shfl ∧ subOk L g .index = true ∧
      (n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) := hR
  obtain ⟨i, -, -, -, hc, hct, hst⟩ := hR' (state_noUb hub hσ) (state_noUbIx hub hσ)
  have hbi : b = i := hbl.symm.trans (Index.blockOf_eq' hc)
  subst hbi
  obtain ⟨iv, hctv, hV⟩ := ix_val hp hX hFw hσ
  obtain ⟨hok, -, -⟩ := ix_ok hp hX hσ d n rfl
  obtain ⟨hwa, hwb, -, -, -⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hwa hwb
  have hl2 : Index.lane2 L g < 64 := by
    have := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
    simp only [Index.lane2]; omega
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨hst1, -, hst2⟩ := hst
  refine ⟨b, hn, hst1, hst2, fun hs => ?_, fun hs => ?_⟩
  · dsimp only at hs
    have hA : site ≠ .lenA := by rcases hs with h | h | h | h <;> rw [h] <;> simp
    have hB : site ≠ .lenB := by rcases hs with h | h | h | h <;> rw [h] <;> simp
    obtain ⟨h0, h1⟩ := ix_words_of (d := ⟨site, el, ac, c⟩) hA hB hok
    dsimp only at h0 h1
    have hm : Index.MainW P L g c b := by
      rcases hs with h | h | h | h <;> subst h <;> exact hct
    have hmv : Index.MainW P L g c iv := by
      rcases hs with h | h | h | h <;> subst h <;> exact hctv
    obtain rfl : iv = b := Index.mainW_inj hmv hm
    have hrow : Index.MRow P L g c iv := by
      rcases hs with h | h | h | h <;> subst h <;> exact hV.1
    obtain ⟨hr0, hr1, hrw⟩ := hrow
    have hMn : Index.nMain c.l0 = FlashMlaSparseDecodeH64.numOrigBlocks
        (P.topkLen (ctaidY L g)) := nMain_lane hp h0
    have hbnd := (Index.nMain_bnd c.l0).2.1
    have hlt := hm.1
    have hmin : Index.nMin c.l0 c.l1 ≤ Index.nMain c.l0 := Nat.min_le_left _ _
    have hlen : c.l0 = W (P.topkLen (ctaidY L g)) := h0.trans hwa
    refine ⟨by omega, ?_, ?_⟩
    · refine ixOk_main_iff hp hr0 ?_ hlen (by omega)
      have e1 := addi_negW (a := Index.lane2 L g + 1 + 64 * iv) (k := 1) (by omega) (by omega)
      rw [show Index.lane2 L g + 1 + 64 * iv - 1 = 64 * iv + Index.lane2 L g by omega] at e1
      rw [hrw]
      exact e1
    · refine ixOk_main_iff hp hr1 ?_ hlen (by omega)
      rw [hrw, show Index.lane2 L g + 1 + 64 * iv = 64 * iv + Index.lane2 L g + 1 by omega]
  · dsimp only at hs
    have hA : site ≠ .lenA := by rcases hs with h | h | h | h <;> rw [h] <;> simp
    have hB : site ≠ .lenB := by rcases hs with h | h | h | h <;> rw [h] <;> simp
    obtain ⟨h0, h1⟩ := ix_words_of (d := ⟨site, el, ac, c⟩) hA hB hok
    dsimp only at h0 h1
    have hx0 : Index.XW L g c b := by
      rcases hs with h | h | h | h <;> subst h <;> exact hct
    have hxv : Index.XW L g c iv := by
      rcases hs with h | h | h | h <;> subst h <;> exact hctv
    obtain rfl : iv = b := Index.xw_inj hxv hx0
    have hrow : Index.ERow P L g c (iv - Index.nMain c.l0) := by
      rcases hs with h | h | h | h <;> subst h <;> exact hV.1
    obtain ⟨hr0, hr1⟩ := hrow
    have hMn : Index.nMain c.l0 = FlashMlaSparseDecodeH64.numOrigBlocks
        (P.topkLen (ctaidY L g)) := nMain_lane hp h0
    obtain ⟨-, hge, hlr, -, -, hxa⟩ := hx0
    have hrl := Index.rounds_lt c.l0 c.l1
    have hxa' : c.xa = W (Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0)) := by
      rw [hxa, ixXa0_val hp g, toNat_W (by omega)]
      show W _ = W _
      rw [Nat.mod_eq_of_lt (by simp only [Index.lane2] at hl2 ⊢; omega)]
      simp only [Index.lane2]
      rw [show tidOf L g % 32 * 2 = 2 * (tidOf L g % 32) by omega]
    have hlen : c.l1 = W (P.extraTopkLen (ctaidY L g)) := h1.trans hwb
    refine ⟨by omega, ?_, ?_⟩
    · rw [← hMn]
      refine ixOk_extra_iff hp hr0 ?_ hlen (by omega)
      have e1 := addi_negW (a := Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0)) (k := 64)
        (by omega) (by omega)
      rw [show Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0) - 64 =
        64 * (iv - Index.nMain c.l0) + Index.lane2 L g by omega] at e1
      rw [hxa']
      exact e1
    · rw [← hMn]
      refine ixOk_extra_iff hp hr1 ?_ hlen (by omega)
      have e1 := addi_negW (a := Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0)) (k := 63)
        (by omega) (by omega)
      rw [show Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0) - 63 =
        64 * (iv - Index.nMain c.l0) + Index.lane2 L g + 1 by omega] at e1
      rw [hxa']
      exact e1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The validity of the slot of lane `y`'s position `e` in block `b`. -/
@[expose]
def vbit (P : Params) (L : Launch) (y b e : Nat) : Bool :=
  if b < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L y)) then
    decide (slotValid P (ctaidY L y) (ctaidX L y) false (64 * b + Index.lane2 L y + e))
  else
    decide (slotValid P (ctaidY L y) (ctaidX L y) true
      (64 * (b - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L y))) +
        Index.lane2 L y + e))

theorem ixVal_606 {g : Nat} (c : IxCtl) :
    ixVal P L g c 606 = cvts8 (ixQuadW L g (okM0 c) (okM1 c)) := rfl

theorem ixVal_609 {g : Nat} (c : IxCtl) :
    ixVal P L g c 609 = cvts8 (or32 (rvw c.rv1) (ixQuadW L g (okM0 c) (okM1 c))) := rfl

theorem ixVal_645 {g : Nat} (c : IxCtl) :
    ixVal P L g c 645 = cvts8 (ixQuadW L g (okE0 c) (okE1 c)) := rfl

theorem ixVal_648 {g : Nat} (c : IxCtl) :
    ixVal P L g c 648 = cvts8 (or32 (rvw c.rv1) (ixQuadW L g (okE0 c) (okE1 c))) := rfl

theorem okMain_vbit {y b : Nat} {d : Index.D} (h : MainOk P L y d b) :
    okM0 d.c = vbit P L y b 0 ∧ okM1 d.c = vbit P L y b 1 := by
  obtain ⟨hl, h0, h1⟩ := h
  simp only [vbit, hl, ↓reduceIte, Nat.add_zero]
  exact ⟨Bool.eq_iff_iff.mpr (by simpa using h0), Bool.eq_iff_iff.mpr (by simpa using h1)⟩

theorem okExtra_vbit {y b : Nat} {d : Index.D} (h : ExtraOk P L y d b) :
    okE0 d.c = vbit P L y b 0 ∧ okE1 d.c = vbit P L y b 1 := by
  obtain ⟨hl, h0, h1⟩ := h
  simp only [vbit, show ¬ b < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L y))
    from by omega, ↓reduceIte, Nat.add_zero]
  exact ⟨Bool.eq_iff_iff.mpr (by simpa using h0), Bool.eq_iff_iff.mpr (by simpa using h1)⟩

/-- **The first shuffle of block `b` receives the partner's quad word.** -/
theorem ix_recv1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g b : Nat} {v : Value} (hx : g < L.threads) (hw : warpOf L g = 7)
    (hr : RecvAt X g (3 + 2 * b) v) :
    ∃ y, y = g - PTX.laneOf L g + (PTX.laneOf L g ^^^ 1) ∧ y < L.threads ∧ warpOf L y = 7 ∧
      v = cvts8 (ixQuadW L y (vbit P L y b 0) (vbit P L y b 1)) := by
  obtain ⟨j, d, n, hσ, hnu, hc, hs, gp, jp, dp, np, hgp, hxp, hwp, hσp, hnup, hcp, hsp, hv⟩ :=
    ix_recvSrc hp hX hFw hx hw (by omega) hr
  obtain ⟨b0, hn0, -, -, -, -⟩ := ix_blk hp hX hFw hnu hσ hx hw
  have hcn : n .shfl = 3 + 2 * b := (state_count hσ .shfl).trans hc
  have hsd : sendDist d.site = 1 := by
    rcases hs with h | h | h | h <;> simp only [h, sendDist, Index.soff_sA1, Index.soff_sA2,
      Index.soff_sB1, Index.soff_sB2] at hn0 ⊢ <;> omega
  obtain ⟨b1, hn1, -, -, hM, hE⟩ := ix_blk hp hX hFw hnup hσp hxp hwp
  have hcn1 : np .shfl = 3 + 2 * b := (state_count hσp .shfl).trans hcp
  refine ⟨gp, by rw [hgp, hsd], hxp, hwp, ?_⟩
  rw [hv]
  rcases hsp with h | h | h | h
  · rw [h] at hn1
    simp only [Index.soff_sA1] at hn1
    obtain rfl : b1 = b := by omega
    obtain ⟨e0, e1⟩ := okMain_vbit (hM (Or.inl h))
    rw [h]
    show ixVal P L gp dp.c 606 = _
    rw [ixVal_606, e0, e1]
  · rw [h] at hn1
    simp only [Index.soff_sA2] at hn1
    omega
  · rw [h] at hn1
    simp only [Index.soff_sB1] at hn1
    obtain rfl : b1 = b := by omega
    obtain ⟨e0, e1⟩ := okExtra_vbit (hE (Or.inl h))
    rw [h]
    show ixVal P L gp dp.c 645 = _
    rw [ixVal_645, e0, e1]
  · rw [h] at hn1
    simp only [Index.soff_sB2] at hn1
    omega

/-- **The second shuffle of block `b` receives the partner's `or`**: of its quad word with the
first word it received from its own partner. -/
theorem ix_recv2 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g b : Nat} {v : Value} (hx : g < L.threads) (hw : warpOf L g = 7)
    (hr : RecvAt X g (3 + 2 * b + 1) v) :
    ∃ y z, y = g - PTX.laneOf L g + (PTX.laneOf L g ^^^ 2) ∧
      z = y - PTX.laneOf L y + (PTX.laneOf L y ^^^ 1) ∧ y < L.threads ∧ z < L.threads ∧
      warpOf L y = 7 ∧ warpOf L z = 7 ∧
      v = cvts8 (or32 (rvw (cvts8 (ixQuadW L z (vbit P L z b 0) (vbit P L z b 1))))
        (ixQuadW L y (vbit P L y b 0) (vbit P L y b 1))) := by
  obtain ⟨j, d, n, hσ, hnu, hc, hs, gp, jp, dp, np, hgp, hxp, hwp, hσp, hnup, hcp, hsp, hv⟩ :=
    ix_recvSrc hp hX hFw hx hw (by omega) hr
  obtain ⟨b0, hn0, -, -, -, -⟩ := ix_blk hp hX hFw hnu hσ hx hw
  have hcn : n .shfl = 3 + 2 * b + 1 := (state_count hσ .shfl).trans hc
  have hsd : sendDist d.site = 2 := by
    rcases hs with h | h | h | h <;> simp only [h, sendDist, Index.soff_sA1, Index.soff_sA2,
      Index.soff_sB1, Index.soff_sB2] at hn0 ⊢ <;> omega
  obtain ⟨b1, hn1, -, -, hM, hE⟩ := ix_blk hp hX hFw hnup hσp hxp hwp
  have hcn1 : np .shfl = 3 + 2 * b + 1 := (state_count hσp .shfl).trans hcp
  have hrv := (ix_rv hp hX hFw hnup hσp).1
  rw [hcp] at hrv
  rcases hsp with h | h | h | h
  · rw [h] at hn1
    simp only [Index.soff_sA1] at hn1
    omega
  · rw [h] at hn1
    simp only [Index.soff_sA2] at hn1
    obtain rfl : b1 = b := by omega
    obtain ⟨e0, e1⟩ := okMain_vbit (hM (Or.inr (Or.inl h)))
    have hr1 := hrv (by rw [h]; simp)
    rw [h] at hr1
    simp only [Index.soff_sA2, show 3 + 2 * b1 + 1 - 1 = 3 + 2 * b1 from rfl] at hr1
    obtain ⟨z, hz, hzt, hzw, hvz⟩ := ix_recv1 hp hX hFw hxp hwp hr1
    refine ⟨gp, z, by rw [hgp, hsd], hz, hxp, hzt, hwp, hzw, ?_⟩
    rw [hv, h]
    show ixVal P L gp dp.c 609 = _
    rw [ixVal_609, e0, e1, hvz]
  · rw [h] at hn1
    simp only [Index.soff_sB1] at hn1
    omega
  · rw [h] at hn1
    simp only [Index.soff_sB2] at hn1
    obtain rfl : b1 = b := by omega
    obtain ⟨e0, e1⟩ := okExtra_vbit (hE (Or.inr (Or.inl h)))
    have hr1 := hrv (by rw [h]; simp)
    rw [h] at hr1
    simp only [Index.soff_sB2, show 3 + 2 * b1 + 1 - 1 = 3 + 2 * b1 from rfl] at hr1
    obtain ⟨z, hz, hzt, hzw, hvz⟩ := ix_recv1 hp hX hFw hxp hwp hr1
    refine ⟨gp, z, by rw [hgp, hsd], hz, hxp, hzt, hwp, hzw, ?_⟩
    rw [hv, h]
    show ixVal P L gp dp.c 648 = _
    rw [ixVal_648, e0, e1, hvz]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

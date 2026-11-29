-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Protocol.MbarInit
public import Lemmas.Protocol.MbarRingItems
public import Lemmas.Protocol.PollIndex

@[expose] public section

/-! # Generic mbarrier-ring object-history lemmas (`MbarRing`)

Upstreams the object-history lemmas shared across every Blackwell kernel's `Protocol/*Ring/`
(`stateBefore_lt`, `ring_state_after_init`, `ring_expected_of_init`, `ring_state_at_pos`,
`ring_pos_of_ne_init`, `poll_clean_of_init`, `poll_alternates_of_init`), parameterized over an
arbitrary first-record initialization hypothesis. -/

namespace PTX.V5
open PTX PTX.Flow PTX.AsyncCopy PTX.MBarrier

noncomputable section

/-- A defined `stateBefore log k` implies `1 ≤ k ≤ log.length`. -/
theorem stateBefore_lt {ι : Type} {log : List (Record ι)} {k : Nat} {st : State}
    (hs : stateBefore log k = some st) : 1 ≤ k ∧ k ≤ log.length := by
  unfold stateBefore at hs
  split_ifs at hs with h0
  obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.mp hs
  have := (List.getElem?_eq_some_iff.mp hr).1
  omega

/-- After its first record (a successful `.init count`), a ring barrier's history has a state
expecting `count`. -/
theorem ring_state_after_init {ι : Type} {log : List (Record ι)} {count : Nat}
    (hchk : CheckedLog log) (hni : NoInval log)
    (hinit : ∀ r ∈ log,
      ∃ r0, log[0]? = some r0 ∧ r0.action = .init count ∧ r0.fault = none)
    {r : Record ι} (hr : r ∈ log) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ log.length) :
    ∃ s, stateBefore log j = some s ∧ s.expected = count := by
  obtain ⟨r0, h0, ha, hf⟩ := hinit r hr
  exact ObjectInit.checked_expected_after_init hchk hni h0 ha hf (by omega) hj

/-- Every state of an initialized ring barrier expects its initialized count. -/
theorem ring_expected_of_init {ι : Type} {log : List (Record ι)} {count : Nat}
    (hchk : CheckedLog log) (hni : NoInval log)
    (hinit : ∀ r ∈ log,
      ∃ r0, log[0]? = some r0 ∧ r0.action = .init count ∧ r0.fault = none)
    {k : Nat} {st : State} (hs : stateBefore log k = some st) : st.expected = count := by
  obtain ⟨hk1, hkl⟩ := stateBefore_lt hs
  obtain ⟨r, hr⟩ : ∃ r, log[0]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨s, hs', he⟩ := ring_state_after_init hchk hni hinit (List.mem_of_getElem? hr) hk1 hkl
  rw [hs] at hs'
  cases hs'
  exact he

/-- Any record of an initialized ring barrier at a positive index has a state before it. -/
theorem ring_state_at_pos {ι : Type} {log : List (Record ι)} {count : Nat}
    (hchk : CheckedLog log) (hni : NoInval log)
    (hinit : ∀ r ∈ log,
      ∃ r0, log[0]? = some r0 ∧ r0.action = .init count ∧ r0.fault = none)
    {i : Nat} {r : Record ι} (hi : log[i]? = some r) (hpos : 0 < i) :
    ∃ s, stateBefore log i = some s := by
  have hl := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨s, hs, -⟩ :=
    ring_state_after_init hchk hni hinit (List.mem_of_getElem? hi) hpos (by omega)
  exact ⟨s, hs⟩

/-- Any record of an initialized ring barrier whose action is not `.init` is at a positive index. -/
theorem ring_pos_of_ne_init {ι : Type} {log : List (Record ι)} {count : Nat}
    (hinit : ∀ r ∈ log,
      ∃ r0, log[0]? = some r0 ∧ r0.action = .init count ∧ r0.fault = none)
    {i : Nat} {r : Record ι} (hi : log[i]? = some r) (hne : ∀ n, r.action ≠ .init n) :
    0 < i := by
  obtain ⟨r0, h0, ha, -⟩ := hinit r (List.mem_of_getElem? hi)
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [h0] at hi
    cases hi
    exact absurd ha (hne _)
  · exact h

/-- Polls of an initialized ring barrier do not fault: they follow its initialization. -/
theorem poll_clean_of_init {ι : Type} {log : List (Record ι)} {count : Nat}
    (hchk : CheckedLog log) (hni : NoInval log)
    (hinit : ∀ r ∈ log,
      ∃ r0, log[0]? = some r0 ∧ r0.action = .init count ∧ r0.fault = none) :
    ∀ q ∈ log, (∃ p ok, q.action = .pollParity p ok) → q.fault = none := by
  rintro q hq ⟨p, ok, ha⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨s, hs⟩ := ring_state_at_pos hchk hni hinit hi
    (ring_pos_of_ne_init hinit hi (by rw [ha]; intro n h; cases h))
  have hok := hchk.at hi
  rw [hs] at hok
  unfold RecordOk at hok
  rw [ha] at hok
  simp only [perform, pure, Except.pure] at hok
  exact hok.2

/-- A thread's successful polls of an initialized ring barrier alternate parity with offset `δ`. -/
theorem poll_alternates_of_init {L : Launch} {K : Kernel} {A : List Assumption}
    {mem0 : Mem0} {X : Execution} {m : Loc} {g count δ : Nat}
    (hX : Consistent L K A mem0 X) (hni : NoInval (X.objects m))
    (hinit : ∀ r ∈ X.objects m,
      ∃ r0, (X.objects m)[0]? = some r0 ∧ r0.action = .init count ∧ r0.fault = none)
    (hpar : ∀ k pc p acq sc, X.get (g, k) = some ⟨pc, .wait m p true acq sc⟩ →
      p % 2 = (Flow.okPolls m ((X.tr g).take k) + δ) % 2) :
    SelectedAlternates (objectThreadSelected g) (X.objects m) δ :=
  MbarRing.Poll.alternates hX
    (poll_clean_of_init (hX.tma.2.2.1 m).1 hni hinit) hpar

end
end PTX.V5

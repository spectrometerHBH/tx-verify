-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.SupportNot
public import Lemmas.V5.Machine
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.Order.JointWaits
public import Lemmas.Isa.Tmpl
public import Core.Sync.Vote
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith

public section

/-! # Flow-free proof support for `FlashAttn4Fwd`

The FA4 upper layers use generic helpers of the retired `Lemmas/Flow/*` modules that have no
drop-in analogue in `Lemmas/V5`. This file keeps them, under their old names, without importing
`Lemmas.Flow` (`Lemmas/` is read-only): generic lemmas are copied verbatim, the rest re-proved
over the V5 machine (`PTX.V5.SiteMachine`, `PTX.V5.Core.Machine`). The `Not*` family is in
`Proof/SupportNot.lean`.

Old module -> where the names live now (`PTX.Flow` unless stated; `open PTX.Flow` as before):
* `Flow.Elect`: `PTX.ElectOk.deterministic`.
* `Flow.ElectLead`, `EventCount`, `CountFirst`, `CountTake`, `CountSplit`, `CountWindow`,
  `NodupIdx`, `SplitJoin`, `WarpAgree`, `RegBits` (`PTX.Value.regBits`), `VoteMask`, `VoteSeq`
  (`isBallot` is a copy of `PTX.V5.Progress.isBallot`): verbatim.
* `Flow.UbStop`: `Machine.Trace.fired_some` -> `PTX.V5.Core.Machine.Trace.fired_some` (dot
  notation on V5 traces).
* `Flow.EventCont`: `fires_pc`.
* `Flow.Compose`: `Code.run_inv_live` -> `PTX.Flow.Code.run_inv_live` over a `SiteMachine` (no
  `hUb` argument: only continuing events are followed); `Machine.Trace.live_induction` ->
  `PTX.V5.Core.Machine.Trace.live_induction`.
* `Flow.CommitTarget`: `commit_resolves`, `target_cta`, `Code.fired_op` (over a `SiteMachine`);
  `out_ev` is `PTX.V5.Core.out_ev`.
* `Flow.ElemAccess`: `fires_ld_size fires_stv32_off fires_tcSt_len fires_tcSt_vals` (+ helpers).
* `Flow.TensorStoreBase`: `fires_tensorStore_base`. `Flow.TensorLoadFacts`: `fires_cpTensor_copy
  tensorLoadCopy_origin_all tensorLoadCopy_origin_regs tensorMapAddress_param sharedEffAddr_ptr`.
* `Flow.StoreValue`: `fires_st_val`. `Flow.BarRegAny`: `fires_barArrive_reg_any`.
  `Flow.TcStBytes`: `fires_tcSt_bytes`.
* `Flow.AccessLocal`: `fires_read_loc fires_write_loc globalMemOp globalMemOp_space
  globalMemOp_dynamic` (+ `loadSpace`, which now gives every `.matrix` instruction the shared
  space, the space of all its reads).
* `Flow.WaitTmpl`: `eventTmpl_mbarWait_cases eventTmpl_mbarWait_ok Run.no_end` (`Ends` is
  `PTX.V5.EventEnds`). -/

/-! ## `Flow.Elect` -/

namespace PTX

/-- Equal masks in one warp have equal results, across dynamic instances and source
positions. -/
theorem ElectOk.deterministic {L : Launch} {X : Execution} (h : ElectOk L X)
    {e f : EvId} {pc pc' mask inst inst' leader leader' : Nat}
    (he : X.Elect e pc mask inst leader) (hf : X.Elect f pc' mask inst' leader')
    (hw : SameWarp L e.1 f.1) :
    leader = leader' := h.2.2 e f pc pc' mask inst inst' leader leader' he hf hw

end PTX

/-! ## `Flow.ElectLead` -/

namespace PTX.Flow
open PTX

noncomputable section

/-- Every election in `es` returned the lane of thread `g`. -/
@[expose] def ElectLead (L : Launch) (g : Nat) (es : List Event) : Prop :=
  ∀ e ∈ es, ∀ mask inst ld, e.kind = .elect mask inst ld → ld = laneOf L g

/-- No election in `es` returned the lane of thread `g`. -/
@[expose] def ElectNonLead (L : Launch) (g : Nat) (es : List Event) : Prop :=
  ∀ e ∈ es, ∀ mask inst ld, e.kind = .elect mask inst ld → ld ≠ laneOf L g

/-- Every election in `es` uses the member mask `m`. -/
@[expose] def ElectMask (m : Nat) (es : List Event) : Prop :=
  ∀ e ∈ es, ∀ mask inst ld, e.kind = .elect mask inst ld → mask = m

/-- Some election in `es` returned lane `ld`. -/
@[expose] def Elected (es : List Event) (ld : Nat) : Prop :=
  ∃ e ∈ es, ∃ mask inst, e.kind = .elect mask inst ld

variable {L : Launch} {g : Nat}

@[simp] theorem electLead_nil : ElectLead L g [] := fun _ h => absurd h List.not_mem_nil
@[simp] theorem electNonLead_nil : ElectNonLead L g [] := fun _ h => absurd h List.not_mem_nil

theorem electLead_append {a b : List Event} :
    ElectLead L g (a ++ b) ↔ ElectLead L g a ∧ ElectLead L g b := by
  simp only [ElectLead, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem electNonLead_append {a b : List Event} :
    ElectNonLead L g (a ++ b) ↔ ElectNonLead L g a ∧ ElectNonLead L g b := by
  simp only [ElectNonLead, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem ElectLead.of_sublist {a b : List Event} (h : ElectLead L g b) (hs : a.Sublist b) :
    ElectLead L g a :=
  fun e he => h e (hs.subset he)

theorem ElectNonLead.of_sublist {a b : List Event} (h : ElectNonLead L g b) (hs : a.Sublist b) :
    ElectNonLead L g a :=
  fun e he => h e (hs.subset he)

theorem ElectLead.take {es : List Event} (h : ElectLead L g es) (k : Nat) :
    ElectLead L g (es.take k) :=
  h.of_sublist (List.take_sublist k es)

theorem ElectNonLead.take {es : List Event} (h : ElectNonLead L g es) (k : Nat) :
    ElectNonLead L g (es.take k) :=
  h.of_sublist (List.take_sublist k es)

theorem ElectLead.of_snoc {es : List Event} {e : Event} (h : ElectLead L g (es ++ [e])) :
    ElectLead L g es :=
  (electLead_append.mp h).1

theorem ElectNonLead.of_snoc {es : List Event} {e : Event} (h : ElectNonLead L g (es ++ [e])) :
    ElectNonLead L g es :=
  (electNonLead_append.mp h).1

/-- An event that is no election changes neither case. -/
theorem electLead_snoc_of_ne {es : List Event} {e : Event}
    (he : ∀ mask inst ld, e.kind ≠ .elect mask inst ld) :
    ElectLead L g (es ++ [e]) ↔ ElectLead L g es :=
  ⟨ElectLead.of_snoc, fun h => electLead_append.mpr ⟨h, fun e' he' mask inst ld hk => by
    rw [List.mem_singleton.mp he'] at hk; exact absurd hk (he mask inst ld)⟩⟩

theorem electNonLead_snoc_of_ne {es : List Event} {e : Event}
    (he : ∀ mask inst ld, e.kind ≠ .elect mask inst ld) :
    ElectNonLead L g (es ++ [e]) ↔ ElectNonLead L g es :=
  ⟨ElectNonLead.of_snoc, fun h => electNonLead_append.mpr ⟨h, fun e' he' mask inst ld hk => by
    rw [List.mem_singleton.mp he'] at hk; exact absurd hk (he mask inst ld)⟩⟩

/-- An election keeps `ElectLead` exactly when it returns this lane. -/
theorem electLead_snoc_elect {es : List Event} {e : Event} {mask inst ld : Nat}
    (he : e.kind = .elect mask inst ld) :
    ElectLead L g (es ++ [e]) ↔ ElectLead L g es ∧ ld = laneOf L g := by
  rw [electLead_append]
  refine and_congr_right fun _ => ⟨fun h => h e (List.mem_singleton_self e) mask inst ld he,
    fun h e' he' mask' inst' ld' hk => ?_⟩
  rw [List.mem_singleton.mp he', he] at hk
  cases hk
  exact h

/-- An election keeps `ElectNonLead` exactly when it returns another lane. -/
theorem electNonLead_snoc_elect {es : List Event} {e : Event} {mask inst ld : Nat}
    (he : e.kind = .elect mask inst ld) :
    ElectNonLead L g (es ++ [e]) ↔ ElectNonLead L g es ∧ ld ≠ laneOf L g := by
  rw [electNonLead_append]
  refine and_congr_right fun _ => ⟨fun h => h e (List.mem_singleton_self e) mask inst ld he,
    fun h e' he' mask' inst' ld' hk => ?_⟩
  rw [List.mem_singleton.mp he', he] at hk
  cases hk
  exact h

/-- A trace with an election is not in both cases. -/
theorem not_electLead_and_nonLead {es : List Event} {ld : Nat} (he : Elected es ld)
    (h1 : ElectLead L g es) (h2 : ElectNonLead L g es) : False := by
  obtain ⟨e, hm, mask, inst, hk⟩ := he
  exact h2 e hm mask inst ld hk (h1 e hm mask inst ld hk)

variable {X : Execution}

/-- An election in a thread's trace is an election event of the execution. -/
theorem elect_of_mem {e : Event} {mask inst ld : Nat} (hm : e ∈ X.tr g)
    (hk : e.kind = .elect mask inst ld) : ∃ j, X.Elect (g, j) e.pc mask inst ld := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  refine ⟨j, ?_⟩
  show (X.tr g)[j]? = some ⟨e.pc, .elect mask inst ld⟩
  rw [List.getElem?_eq_getElem hj, he, ← hk]

theorem sameWarp_self {h : Nat} (hh : h < L.threads) : SameWarp L h h := ⟨⟨hh, hh, rfl⟩, rfl⟩

/-- Two elections of one warp with one mask, in the traces of `g` and `h`, return one
leader. -/
theorem leader_eq (hok : ElectOk L X) {h m ld ld' : Nat} (hw : g = h ∨ SameWarp L g h)
    (hmg : ElectMask m (X.tr g)) (hmh : ElectMask m (X.tr h)) (he : Elected (X.tr g) ld)
    (hf : Elected (X.tr h) ld') : ld = ld' := by
  obtain ⟨e, hme, mask, inst, hke⟩ := he
  obtain ⟨f, hmf, mask', inst', hkf⟩ := hf
  obtain ⟨j, hj⟩ := elect_of_mem hme hke
  obtain ⟨j', hj'⟩ := elect_of_mem hmf hkf
  have h1 := hmg e hme mask inst ld hke
  have h2 := hmh f hmf mask' inst' ld' hkf
  subst h1 h2
  have hw' : SameWarp L g h := hw.elim (fun h' => h' ▸ sameWarp_self (hok.1 _ _ _ _ _ hj).1) id
  exact hok.deterministic hj hj' hw'

/-- **The two cases.** A thread all of whose elections use one mask either led every election
in its trace or none. -/
theorem electLead_or_nonLead (hok : ElectOk L X) {m : Nat} (hm : ElectMask m (X.tr g)) :
    ElectLead L g (X.tr g) ∨ ElectNonLead L g (X.tr g) := by
  by_cases h : Elected (X.tr g) (laneOf L g)
  · refine .inl fun e he mask inst ld hk => ?_
    exact leader_eq hok (.inl rfl) hm hm ⟨e, he, mask, inst, hk⟩ h
  · exact .inr fun e he mask inst ld hk hl => h (hl ▸ ⟨e, he, mask, inst, hk⟩)

/-- **Which case.** Let some thread `g` of the warp have seen leader `ld`. A thread `h` of the
warp that elected with the same mask leads exactly when its lane is `ld`. -/
theorem electLead_iff (hok : ElectOk L X) {h m ld ld' : Nat} (hw : SameWarp L g h)
    (hmg : ElectMask m (X.tr g)) (hmh : ElectMask m (X.tr h)) (he : Elected (X.tr g) ld)
    (hf : Elected (X.tr h) ld') : ElectLead L h (X.tr h) ↔ laneOf L h = ld := by
  have hl := leader_eq hok (.inr hw) hmg hmh he hf
  subst hl
  constructor
  · intro hd
    obtain ⟨f, hmf, mask, inst, hk⟩ := hf
    exact (hd f hmf mask inst _ hk).symm
  · intro hlane e hme mask inst ld hk
    rw [hlane]
    exact leader_eq hok (.inl rfl) hmh hmh ⟨e, hme, mask, inst, hk⟩ hf

/-- **One leader.** Two threads of a warp that elected with one mask and led their elections
are one thread. -/
theorem electLead_unique (hok : ElectOk L X) {h m ld ld' : Nat} (hw : SameWarp L g h)
    (hmg : ElectMask m (X.tr g)) (hmh : ElectMask m (X.tr h)) (he : Elected (X.tr g) ld)
    (hf : Elected (X.tr h) ld') (hg : ElectLead L g (X.tr g)) (hh : ElectLead L h (X.tr h)) :
    g = h := by
  have hlg : laneOf L g = ld := by
    obtain ⟨e, hme, mask, inst, hk⟩ := he
    exact (hg e hme mask inst ld hk).symm
  have hlh := (electLead_iff hok hw hmg hmh he hf).mp hh
  exact sameWarp_eq_of_lane_eq hw (hlg.trans hlh.symm)

end
end PTX.Flow

/-! ## `Flow.EventCount` -/

namespace PTX.Flow
open PTX

/-- Whether `e` is a named-barrier event on barrier `id` with count `cnt` in mode `m`. -/
@[expose] def barIs (id cnt : Nat) (m : BarMode) (e : Event) : Bool :=
  match e.kind with
  | .bar id' (some cnt') m' => decide (id' = id ∧ cnt' = cnt ∧ m' = m)
  | _ => false

/-- The named-barrier events on barrier `id` with count `cnt` in mode `m` among `es`. -/
@[expose] def barEvents (id cnt : Nat) (m : BarMode) (es : List Event) : Nat :=
  es.countP (barIs id cnt m)

/-- Whether `e` is a `tcgen05.ld` at an address in `[lo, hi)`. -/
@[expose] def tcLdAt (lo hi : Nat) (e : Event) : Bool :=
  match e.kind with
  | .tc (.ld a _ _) => decide (lo ≤ a ∧ a < hi)
  | _ => false

/-- The `tcgen05.ld` events at addresses in `[lo, hi)` among `es`. -/
@[expose] def tcLdsIn (lo hi : Nat) (es : List Event) : Nat := es.countP (tcLdAt lo hi)

/-- Whether `e` is a `tcgen05.st` at an address in `[lo, hi)`. -/
@[expose] def tcStAt (lo hi : Nat) (e : Event) : Bool :=
  match e.kind with
  | .tc (.st a _ _) => decide (lo ≤ a ∧ a < hi)
  | _ => false

/-- The `tcgen05.st` events at addresses in `[lo, hi)` among `es`. -/
@[expose] def tcStsIn (lo hi : Nat) (es : List Event) : Nat := es.countP (tcStAt lo hi)

/-- Whether `e` is a `tcgen05.wait::st`. -/
@[expose] def isWaitSt (e : Event) : Bool :=
  match e.kind with
  | .tc .waitSt => true
  | _ => false

/-- The `tcgen05.wait::st` events among `es`. -/
@[expose] def tcWaitSts (es : List Event) : Nat := es.countP isWaitSt

/-- Whether `e` is a write at location `l`. -/
@[expose] def writeAt (l : Loc) (e : Event) : Bool :=
  match e.kind with
  | .wr a _ => decide (a.loc = l)
  | _ => false

/-- The writes at location `l` among `es`. -/
@[expose] def writesAt (l : Loc) (es : List Event) : Nat := es.countP (writeAt l)

end PTX.Flow

/-! ## `Flow.CountFirst`, `CountTake`, `CountSplit`, `CountWindow`, `NodupIdx` -/

namespace PTX.Flow

/-- **A count splits** along a disjoint cover of the selected entries. -/
theorem countP_split {α : Type} {p q r : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = (q x || r x)) (hd : ∀ x ∈ l, ¬ (q x = true ∧ r x = true)) :
    l.countP p = l.countP q + l.countP r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have hdx := hd x (List.mem_cons_self ..)
    rw [List.countP_cons, List.countP_cons, List.countP_cons,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun y hy => hd y (List.mem_cons_of_mem _ hy)), hx]
    cases hq : q x <;> cases hr : r x <;> simp only [hq, hr] at hdx ⊢ <;> simp at hdx ⊢ <;>
      omega

/-- **The first selected entry of a prefix**: when the first `k` entries hold one that `p`
selects, the first of them has no selected entry before it. -/
theorem first_countP {α : Type} {p : α → Bool} {l : List α} {k : Nat}
    (h : 0 < (l.take k).countP p) :
    ∃ b < k, ∃ x, l[b]? = some x ∧ p x = true ∧ (l.take b).countP p = 0 := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases h0 : 0 < (l.take k).countP p
    · obtain ⟨b, hb, x, hx, hp, hc⟩ := ih h0
      exact ⟨b, by omega, x, hx, hp, hc⟩
    · have hk : k < l.length := by
        by_contra hl
        rw [List.take_of_length_le (by omega)] at h
        rw [List.take_of_length_le (by omega)] at h0
        exact h0 h
      have ht : l.take (k + 1) = l.take k ++ [l[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
      rw [ht, List.countP_append] at h
      refine ⟨k, by omega, l[k], List.getElem?_eq_getElem hk, ?_, by omega⟩
      by_contra hp
      exact h0 (by simpa [hp] using h)

/-- **The entry of a prefix with `n` selected entries before it**: when the first `k` entries
hold more than `n` that `p` selects, one of them has exactly `n` before it. -/
theorem nth_countP {α : Type} {p : α → Bool} {l : List α} {k n : Nat}
    (h : n < (l.take k).countP p) :
    ∃ b < k, ∃ x, l[b]? = some x ∧ p x = true ∧ (l.take b).countP p = n := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases h0 : n < (l.take k).countP p
    · obtain ⟨b, hb, x, hx, hp, hc⟩ := ih h0
      exact ⟨b, by omega, x, hx, hp, hc⟩
    · have hk : k < l.length := by
        by_contra hl
        rw [List.take_of_length_le (by omega)] at h
        rw [List.take_of_length_le (by omega)] at h0
        exact h0 h
      have ht : l.take (k + 1) = l.take k ++ [l[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
      rw [ht, List.countP_append] at h
      cases hp : p l[k]
      · simp [hp] at h; omega
      · simp only [hp, List.countP_singleton, ite_true] at h
        exact ⟨k, by omega, l[k], List.getElem?_eq_getElem hk, hp, by omega⟩

/-- **The growth of a count is at most the growth of a weaker count.** -/
theorem countP_take_sub_le {α : Type} {p q : α → Bool} (hpq : ∀ x, p x = true → q x = true)
    (l : List α) {a b : Nat} (hab : a ≤ b) :
    (l.take b).countP p - (l.take a).countP p ≤ (l.take b).countP q - (l.take a).countP q := by
  have hs : l.take b = l.take a ++ (l.take b).drop a := by
    conv_lhs => rw [← List.take_append_drop a (l.take b)]
    rw [List.take_take, Nat.min_eq_left hab]
  rw [hs, List.countP_append, List.countP_append]
  have := List.countP_mono_left (l := (l.take b).drop a) (fun x _ => hpq x)
  omega

/-- **An event outside the predicate leaves the prefix count unchanged.** -/
theorem countP_take_succ_false {X : Execution} {p : Event → Bool} {g j : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hp : p e = false) :
    ((X.tr g).take (j + 1)).countP p = ((X.tr g).take j).countP p := by
  have he' : (X.tr g)[j]? = some e := he
  rw [List.take_add_one, he', Option.toList_some, List.countP_append]
  simp [hp]

/-- **The count of a disjoint union is the sum of the counts.** -/
theorem countP_or_disj {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, ¬ (p x = true ∧ q x = true)) →
      l.countP (fun x => p x || q x) = l.countP p + l.countP q
  | [], _ => by simp
  | a :: l, h => by
    have ih := countP_or_disj (p := p) (q := q) (l := l) (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    simp only [List.countP_cons, ih]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

/-- **A multiple plus a smaller remainder fixes both.** -/
theorem mul_add_inj {a i i' r r' : Nat} (hr : r < a) (hr' : r' < a)
    (h : a * i + r = a * i' + r') : i = i' ∧ r = r' := by
  rcases Nat.lt_trichotomy i i' with hlt | rfl | hlt
  · have := Nat.mul_le_mul_left a (show i + 1 ≤ i' by omega)
    rw [Nat.mul_add] at this; omega
  · omega
  · have := Nat.mul_le_mul_left a (show i' + 1 ≤ i by omega)
    rw [Nat.mul_add] at this; omega

theorem countP_split3 {α : Type} {p q1 q2 q3 : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, (if p x then 1 else 0) =
      (if q1 x then 1 else 0) + (if q2 x then 1 else 0) + (if q3 x then 1 else 0)) →
      l.countP p = l.countP q1 + l.countP q2 + l.countP q3
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := countP_split3 (l := l) fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons, ih]
    omega

/-- The positions below `k` of elements satisfying `p` with at least `c` earlier ones. -/
theorem card_window {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    ∀ k, ((Finset.range k).filter fun n =>
      (l[n]?).any p = true ∧ c ≤ (l.take n).countP p).card = (l.take k).countP p - c
  | 0 => by simp
  | k + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert, List.take_add_one, List.countP_append]
    cases h : l[k]? with
    | none => simp [card_window l p c k]
    | some x =>
      by_cases hx : p x = true
      · by_cases hk : c ≤ (l.take k).countP p
        · rw [ite_eq_left ⟨by simp [hx], hk⟩, Finset.card_insert_of_notMem (by simp)]
          simp only [Option.toList_some, List.countP_singleton, hx, ↓reduceIte]
          rw [card_window l p c k]
          omega
        · rw [ite_eq_right (by simp [hk])]
          simp only [Option.toList_some, List.countP_singleton, hx, ↓reduceIte]
          rw [card_window l p c k]
          omega
      · rw [ite_eq_right (by simp [hx])]
        simp [hx, card_window l p c k]

theorem nodup_filter_map_idx {α β : Type} {p : α → Bool} {f : α → β} :
    ∀ {l : List α}, ((l.filter p).map f).Nodup → ∀ {i j : Nat} (hi : i < l.length)
      (hj : j < l.length), p l[i] = true → p l[j] = true → f l[i] = f l[j] → i = j
  | [], _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, hnd, i, j, hi, hj, hpi, hpj, hf => by
    have htail : ((l.filter p).map f).Nodup := by
      by_cases ha : p a = true
      · rw [List.filter_cons_of_pos ha, List.map_cons] at hnd
        exact (List.nodup_cons.mp hnd).2
      · rw [List.filter_cons_of_neg ha] at hnd
        exact hnd
    have hmem : ∀ k (hk : k < l.length), p l[k] = true → p a = true → f l[k] ≠ f a := by
      intro k hk hpk ha he
      rw [List.filter_cons_of_pos ha, List.map_cons] at hnd
      refine (List.nodup_cons.mp hnd).1 ?_
      rw [← he]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hk, hpk⟩)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpi hpj hf
        exact absurd hf.symm (hmem j (by simp at hj; omega) hpj hpi)
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpi hpj hf
        exact absurd hf (hmem i (by simp at hi; omega) hpi hpj)
      | succ j =>
        simp only [List.getElem_cons_succ] at hpi hpj hf
        exact congrArg (· + 1)
          (nodup_filter_map_idx htail (by simp at hi; omega) (by simp at hj; omega) hpi hpj hf)

end PTX.Flow

/-! ## `Flow.SplitJoin`, `Flow.WarpAgree`, `Flow.RegBits` -/

namespace PTX.Flow
open PTX

/-- **A 32-bit pattern packed with itself splits back into two copies.** -/
theorem split_join_bits {b : BitVec 64} (hb : b.toNat < 2 ^ 32) :
    splitValue 64 (joinValue (.bits 32 b) (.bits 32 b)) = (.bits 32 b, .bits 32 b) := by
  have hs : (b <<< 32).toNat = b.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hx : (b ||| b <<< 32).toNat = b.toNat * 2 ^ 32 + b.toNat := by
    rw [BitVec.toNat_or, hs, Nat.or_comm, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]
  have hd : (b.toNat * 2 ^ 32 + b.toNat) / 2 ^ 32 = b.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hm : (b.toNat * 2 ^ 32 + b.toNat) % 2 ^ 32 = b.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  simp only [joinValue, splitValue, truncBits, and_self, Nat.reduceMul, Nat.reduceLeDiff,
    ↓reduceIte, Nat.reduceDiv, hx, hd, hm, Prod.mk.injEq, Value.bits.injEq]
  constructor <;> refine ⟨trivial, BitVec.eq_of_toNat_eq ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;>
    omega

/-- **A function of the key** exists when threads with one key relate each point to one
value. -/
theorem exists_fun_of_agree {κ α β : Type} [Inhabited β] (key : Nat → κ)
    (R : Nat → α → β → Prop)
    (hagree : ∀ {g h a b b'}, key g = key h → R g a b → R h a b' → b = b') :
    ∃ F : κ → α → β, ∀ {g a b}, R g a b → F (key g) a = b := by
  classical
  refine ⟨fun k a => if h : ∃ g b, key g = k ∧ R g a b then h.choose_spec.choose else default,
    fun {g a b} hR => ?_⟩
  beta_reduce
  split
  · rename_i hex
    obtain ⟨hk, hR'⟩ := hex.choose_spec.choose_spec
    exact hagree hk hR' hR
  · rename_i hne
    exact absurd ⟨g, b, rfl, hR⟩ hne

/-- **Two lists that agree where both have entries are one a prefix of the other.** -/
theorem prefix_of_agree {α : Type} {l1 l2 : List α}
    (h : ∀ (n : Nat) (x y : α), l1[n]? = some x → l2[n]? = some y → x = y) :
    l1 <+: l2 ∨ l2 <+: l1 := by
  induction l1 generalizing l2 with
  | nil => exact .inl (List.nil_prefix)
  | cons a l1 ih =>
    cases l2 with
    | nil => exact .inr (List.nil_prefix)
    | cons b l2 =>
      have hab : a = b := h 0 a b rfl rfl
      subst hab
      rcases ih (fun n x y hx hy => h (n + 1) x y hx hy) with hp | hp
      · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

/-- **A bound fixed by the key**: when the threads of a key that reach their exit reach it with
one count, above every ordinal of the key's threads, some number fixed by the key is above every
ordinal of its threads and at most each exit count. Threads are those below `n`; `ord g o` says
thread `g` has an event of ordinal `o`, each thread's ordinals being below `top g`. -/
theorem exists_bound_of_exit {κ : Type} (key : Nat → κ) (n : Nat) (ord : Nat → Nat → Prop)
    (top : Nat → Nat) (htop : ∀ {g o}, g < n → ord g o → o < top g)
    (exitc : Nat → Nat → Prop)
    (hagree : ∀ {g h c c'}, g < n → h < n → key g = key h → exitc g c → exitc h c' →
      c = c')
    (habove : ∀ {g h c o}, g < n → h < n → key g = key h → exitc h c → ord g o →
      o < c) :
    ∃ T : κ → Nat, (∀ {g o}, g < n → ord g o → o < T (key g)) ∧
      (∀ {g c}, g < n → exitc g c → T (key g) ≤ c) := by
  classical
  let M : Nat := (Finset.range n).sup top
  refine ⟨fun k => if h : ∃ g c, g < n ∧ key g = k ∧ exitc g c then h.choose_spec.choose
      else M,
    fun {g o} hg ho => ?_, fun {g c} hg hc => ?_⟩
  · beta_reduce
    split
    · rename_i hex
      obtain ⟨hg', hk, hc⟩ := hex.choose_spec.choose_spec
      exact habove hg hg' hk.symm hc ho
    · have h1 := htop hg ho
      have h2 : top g ≤ M := Finset.le_sup (f := top) (Finset.mem_range.mpr hg)
      omega
  · beta_reduce
    split
    · rename_i hex
      obtain ⟨hg', hk, hc'⟩ := hex.choose_spec.choose_spec
      exact (hagree hg' hg hk hc' hc).le
    · rename_i hne
      exact absurd ⟨g, c, hg, rfl, hc⟩ hne

noncomputable section

/-- The bits a register holding `v` reads as (`readBits` of a register, before truncation). -/
@[expose] def _root_.PTX.Value.regBits : Value → Option (BitVec 64)
  | .bits _ x => some x
  | .ptr .. => none
  | v => v.bitPattern.map (BitVec.ofNat 64)

variable {L : Launch} {g : Nat} {t : TState}

/-- A register whose value has a pattern reads as it. -/
theorem readBits_regBits {w r : Nat} {v : Value} {x : BitVec 64} (hr : t.regs r = some v)
    (hv : v.regBits = some x) : readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v with
  | bits w' y =>
    simp only [Value.regBits, Option.some.injEq] at hv
    subst hv
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [Value.regBits] at hv
  | policy => simp [Value.regBits, Value.bitPattern] at hv
  | _ =>
    simp only [Value.regBits] at hv
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

/-- A register whose value has no pattern does not read as bits. -/
theorem readBits_regBits_none {w r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : v.regBits = none) : ∃ f, readBits L g t w (.reg r) = .error f := by
  cases v with
  | bits => simp [Value.regBits] at hv
  | ptr => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | policy => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | _ =>
    simp only [Value.regBits, Option.map_eq_none_iff] at hv
    refine ⟨.typeMismatch, ?_⟩
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hv]
    rfl

end
end PTX.Flow

/-! ## `Flow.VoteMask`, `Flow.VoteSeq` -/

namespace PTX.Flow
open PTX PTX.V5.Core


/-- **A ballot event has the full member mask.** -/
theorem fires_vote_mask {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {d a : Nat} {neg : Bool} {mask : Opnd} {m : Nat} {p : Bool}
    {b : BitVec 32} {ty : Option DType}
    (hf : Fires pc (eventTmpl A L g t
      (.warp ⟨.vote .ballot neg, ty, [some d], [.reg a], some mask⟩)) e o)
    (hk : e.kind = .vote m p b) : m = 2 ^ 32 - 1 := by
  simp only [eventTmpl, warpTmpl_vote, voteTmpl] at hf
  split at hf
  · split_ifs at hf with hm
    · simp only [Fires] at hf
      obtain ⟨b', he, -⟩ := hf
      rw [he] at hk
      injection hk with h1
      rw [← h1]; exact hm.1
    · simp only [Fires] at hf
      rw [hf.1] at hk
      cases hk
  all_goals simp only [Fires] at hf
  all_goals rw [hf.1] at hk
  all_goals cases hk

noncomputable section

variable {L : Launch} {X : Execution}

/-- A ballot event (`vote.sync.ballot.b32`); the same function as `PTX.V5.Progress.isBallot`,
which this file does not import (its module reaches `Lemmas.Kernel.Progress`). -/
@[expose] def isBallot (e : Event) : Bool :=
  match e.kind with
  | .vote .. => true
  | _ => false

/-- A ballot event with a nonzero ballot. -/
@[expose] def isNzVote (e : Event) : Bool :=
  match e.kind with
  | .vote _ _ b => b != 0
  | _ => false

/-- Whether thread `g`'s ballot event with `k` earlier ones has a nonzero ballot. -/
@[expose] def voteNz (X : Execution) (g k : Nat) : Bool :=
  match X.get (g, nthEv X isBallot g k) with
  | some e => isNzVote e
  | none => false

/-- **The nonzero ballots of a prefix are those of its ballot events by ordinal.** -/
theorem countP_nz_take (g j : Nat) :
    ((X.tr g).take j).countP isNzVote =
      (List.range (((X.tr g).take j).countP isBallot)).countP (voteNz X g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j (X.tr g).length with hj | hj
    · have he : X.get (g, j) = some (X.tr g)[j] := List.getElem?_eq_getElem hj
      rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
        List.countP_append, List.countP_append, ih]
      by_cases hv : isBallot (X.tr g)[j] = true
      · simp only [List.countP_singleton, hv, ↓reduceIte, List.range_succ, List.countP_append]
        have hn := nthEv_eq he hv
        have hz : voteNz X g (((X.tr g).take j).countP isBallot) =
            isNzVote (X.tr g)[j] := by
          rw [voteNz, hn, he]
        rw [hz]
      · have hnz : isNzVote (X.tr g)[j] = false := by
          revert hv
          rcases (X.tr g)[j] with ⟨pc, k⟩
          cases k <;> simp [isNzVote, isBallot]
        simp [hv, hnz]
    · rw [List.take_of_length_le hj, List.take_of_length_le (by omega)] at *
      exact ih

/-- Threads of one warp start at one thread of the launch: their lane numbers count from the
same position. -/
theorem sameWarp_warpStart {g h : Nat} (hs : SameWarp L g h) :
    h - laneOf L h = g - laneOf L g := by
  obtain ⟨⟨-, -, hc⟩, hw⟩ := hs
  have h1 := Nat.div_add_mod g L.block
  have h2 := Nat.div_add_mod h L.block
  have h3 := Nat.div_add_mod (g % L.block) 32
  have h4 := Nat.div_add_mod (h % L.block) 32
  simp only [laneOf]
  rw [← hc] at h2
  omega

/-- **The `k`-th full-mask ballots of two lanes of a warp are equal** when the instance they
belong to takes part with one input function and no lane of the warp exited before its `k`-th
such ballot event. -/
theorem ballot_eq (hv : VoteOk L X) (hblk : L.block % 32 = 0) {g h j j' k pc pc' : Nat}
    {a a' : Bool} {b b' : BitVec 32} {part : Nat → Option Bool} (hs : SameWarp L g h)
    (he : X.get (g, j) = some ⟨pc, .vote (2 ^ 32 - 1) a b⟩)
    (hk : X.MaskK voteClass (g, j) (2 ^ 32 - 1) k)
    (he' : X.get (h, j') = some ⟨pc', .vote (2 ^ 32 - 1) a' b'⟩)
    (hk' : X.MaskK voteClass (h, j') (2 ^ 32 - 1) k)
    (hpart : MaskInstance L voteClass X g (2 ^ 32 - 1) k .ballot part)
    (hall : ∀ y, SameWarp L g y → ¬ MaskExited voteClass X y (2 ^ 32 - 1) k) : b = b' := by
  have hsw : SameWarp L g h := hs
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  obtain ⟨⟨hg, -, -⟩, -⟩ := hs
  -- the lane `l` of the warp
  set y := g - laneOf L g + l with hy
  have hbpos : 0 < L.block := by
    rcases Nat.eq_zero_or_pos L.block with h0 | h0
    · simp [Launch.threads, h0] at hg
    · exact h0
  obtain ⟨q, hq⟩ : ∃ q, L.block = 32 * q := ⟨L.block / 32, by omega⟩
  have hgm := Nat.mod_lt g hbpos
  have hlt : 32 * (g % L.block / 32) + l < L.block := by
    rw [hq] at hgm ⊢
    omega
  have h1 := Nat.div_add_mod g L.block
  have hy' : y = L.block * (g / L.block) + (32 * (g % L.block / 32) + l) := by
    simp only [hy, laneOf]; omega
  have hgy : g / L.block = y / L.block ∧ g % L.block / 32 = y % L.block / 32 ∧
      laneOf L y = l := by
    simp only [laneOf]
    rw [hy', Nat.mul_add_div hbpos, Nat.div_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    refine ⟨by simp, by omega, by omega⟩
  have hyt : y < L.threads := by
    have hgc : g / L.block < L.grid := by
      rw [Nat.div_lt_iff_lt_mul hbpos]; exact hg
    have : L.block * (g / L.block) + L.block ≤ L.threads := by
      simp only [Launch.threads]
      calc L.block * (g / L.block) + L.block = (g / L.block + 1) * L.block := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        _ ≤ L.grid * L.block := Nat.mul_le_mul_right _ hgc
    omega
  have hsy : SameWarp L g y := ⟨⟨hg, hyt, hgy.1⟩, hgy.2.1⟩
  -- the two lanes share one warp start
  have hbase := sameWarp_warpStart hsw
  have hpart' : MaskInstance L voteClass X h (2 ^ 32 - 1) k .ballot part := by
    intro lane hlane
    exact hbase ▸ hpart lane hlane
  have hfull : (2 ^ 32 - 1 : Nat).testBit l = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hl
  obtain ⟨v, hvpart⟩ : ∃ v, part l = some v := by
    rcases (hpart l hl).1 hfull with ⟨j1, p1, k1, v, -, -, -, hp⟩ | ⟨hx, -⟩
    · exact ⟨v, hp⟩
    · exact absurd hx (hall y hsy)
  have hbg := (hv g j k pc (2 ^ 32 - 1) a b he hk part hpart l hl).1 v hvpart
  have hbh := (hv h j' k pc' (2 ^ 32 - 1) a' b' he' hk' part hpart' l hl).1 v hvpart
  rw [hbg, hbh]

end
end PTX.Flow

/-! ## V5 traces: `fired_some`, `live_induction` (`Flow.UbStop`, `Flow.Compose`) -/

namespace PTX.V5.Core.Machine.Trace

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- An event that a later event follows fires from the state reached before it, continuing in a
state. -/
theorem fired_some {M : Machine K A L g} {σ : M.St} {es : List Event} (h : M.Trace σ es) :
    ∀ {j : Nat} {e : Event}, es[j]? = some e → j + 1 < es.length →
      ∃ τ u, M.after σ (es.take j) = some τ ∧ M.Fired τ e (some u) := by
  induction h with
  | nil σ => intro j e hj; simp at hj
  | step hf hn _ ih =>
    intro j e hj hl
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨_, _, rfl, hf⟩
    | succ j =>
      simp only [List.take_succ_cons, Machine.after_cons, hn, Option.bind_some]
      exact ih (by simpa using hj) (by simp at hl; omega)
  | last hf => intro j e hj hl; simp at hl
  | dead hf hn hlen _ =>
    intro j e hj hl
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨_, _, rfl, hf⟩
    | succ j => simp at hl; omega

/-- Along a trace, an invariant kept by the continuing events holds at the state before each
event. -/
theorem live_induction {M : Machine K A L g} {σ : M.St}
    {es : List Event} (h : M.Trace σ es) (Q : M.St → List Event → Prop) {pre : List Event}
    (h0 : Q σ pre)
    (hs : ∀ σ pre e σ' u, Q σ pre → M.Fired σ e (some u) → M.next σ e = some σ' →
      Q σ' (pre ++ [e])) :
    ∀ j < es.length, ∀ τ, M.after σ (es.take j) = some τ → Q τ (pre ++ es.take j) := by
  induction h generalizing pre with
  | nil => intro j hj; simp at hj
  | step hf hn _ ih =>
    intro j hj τ hτ
    cases j with
    | zero => simp only [List.take_zero, Machine.after_nil, Option.some.injEq] at hτ; subst hτ
              simpa using h0
    | succ j =>
      simp only [List.take_succ_cons, Machine.after_cons, hn, Option.bind_some] at hτ
      have := ih (hs _ _ _ _ _ h0 hf hn) j (by simp at hj; omega) τ hτ
      simpa using this
  | last _ =>
    intro j hj τ hτ
    obtain rfl : j = 0 := by simp at hj; omega
    simp only [List.take_zero, Machine.after_nil, Option.some.injEq] at hτ; subst hτ
    simpa using h0
  | dead _ hn _ _ =>
    intro j hj τ hτ
    cases j with
    | zero => simp only [List.take_zero, Machine.after_nil, Option.some.injEq] at hτ; subst hτ
              simpa using h0
    | succ j => simp [Machine.after_cons, hn] at hτ

end PTX.V5.Core.Machine.Trace

/-! ## Site machines: `Code.run_inv_live`, `Code.fired_op` (`Flow.Compose`, `Flow.CommitTarget`) -/

namespace PTX.Flow.Code
open PTX PTX.V5 PTX.V5.Core

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A run invariant kept by the continuing events** holds at the state before each event of a
run of a sound site machine. -/
theorem run_inv_live {C : SiteMachine mode K A L g} (hC : C.Sound) {es : List Event}
    (htr : C.toMachine.Trace (some C.init) es) (J : C.D → List Event → Prop)
    (h0 : J C.init [])
    (hs : ∀ {d d' : C.D} {pre : List Event} {e : Event} {t u : TState} {ins : Instr},
      J d pre → C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) → C.next d e = some (some d') →
      J d' (pre ++ [e])) :
    ∀ j < es.length, ∀ d, C.toMachine.after (some C.init) (es.take j) = some (some d) →
      J d (es.take j) := by
  have h := Core.Machine.Trace.live_induction htr (fun σ es => ∀ d, σ = some d → J d es)
    (pre := []) (fun d hd => by cases hd; exact h0) ?_
  · intro j hj d hd
    simpa using h j hj _ hd d rfl
  intro σ pre e σ' u hq hf hn d' hd'
  subst hd'
  cases σ with
  | none => cases hn
  | some d =>
    obtain ⟨t, ins, hat, hinv, hc, hfire⟩ := C.fired_site_some hC hf
    exact hs (hq d rfl) hat hinv hc hfire hn

/-- **An event a site machine fires** is undefined behaviour or the event of the instruction at
its thread state's program counter. -/
theorem fired_op {C : SiteMachine mode K A L g} {σ : Option C.D} {e : Event} {o : Option TState}
    (hf : C.toMachine.Fired σ e o) :
    (∃ pc f, e = ⟨pc, .ub f⟩) ∨
      ∃ t ins, K.code[t.pc]? = some ins ∧ Fires t.pc (eventTmpl A L g t ins.op) e o := by
  obtain ⟨t, hg, hfire⟩ := hf
  have hub : ∀ f, Fires t.pc (.ub f) e o → ∃ pc f, e = ⟨pc, .ub f⟩ :=
    fun f h => ⟨_, f, h.1⟩
  have hout : ∀ m, out K A L g t = .ev m → Fires t.pc m e o →
      (∃ pc f, e = ⟨pc, .ub f⟩) ∨
        ∃ t' ins, K.code[t'.pc]? = some ins ∧ Fires t'.pc (eventTmpl A L g t' ins.op) e o := by
    intro m hm hfm
    rcases out_ev hm with ⟨f, rfl⟩ | ⟨ins, hc, rfl⟩
    · exact .inl (hub f hfm)
    · exact .inr ⟨t, ins, hc, hfm⟩
  cases σ with
  | none =>
    obtain ⟨m, hm⟩ := hg
    change Fires t.pc (SiteMachine.tmpl C none t) e o at hfire
    simp only [SiteMachine.tmpl, hm] at hfire
    exact hout m hm hfire
  | some d =>
    change Fires t.pc (SiteMachine.tmpl C (some d) t) e o at hfire
    cases mode with
    | inline =>
      simp only [SiteMachine.tmpl] at hfire
      split at hfire
      · rename_i ins hc
        rw [← C.atD_pc hg.1] at hc
        exact .inr ⟨t, ins, hc, hfire⟩
      · exact .inl (hub _ hfire)
    | deferred =>
      simp only [SiteMachine.tmpl] at hfire
      split at hfire
      · rename_i m hm
        exact hout m hm hfire
      · exact .inl (hub _ hfire)

end PTX.Flow.Code

/-! ## Event facts (`Flow.EventCont`, `Flow.CommitTarget`, `Flow.WaitTmpl`) -/

namespace PTX.Flow
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- A fired event is at the instruction's program counter. -/
theorem fires_pc {pc : Nat} {e : Event} {m : Tmpl} {o : Option TState} (h : Fires pc m e o) :
    e.pc = pc := by
  cases m <;> simp only [Fires] at h <;> aesop

/-- A template whose commit, if it is one, resolves over CTA `issuer` with group `group`. -/
@[expose] def CommitResolves (L : Launch) (group : CtaGroup) (issuer : Nat) : Tmpl → Prop
  | .tc (.commit s) _ => ∃ m bits, TcCommit.resolve L group issuer m bits = some s
  | _ => True

theorem ofExec_commitResolves {L : Launch} {group : CtaGroup} {issuer : Nat} {r : Exec Tmpl}
    (h : PTX.EventFrame.AllOk (CommitResolves L group issuer) r) :
    CommitResolves L group issuer (ofExec r) := by
  cases r with
  | error => trivial
  | ok m => exact h

/-- A `tcgen05.commit` fires a commit whose specification resolves over the issuer's CTA. -/
theorem tcCommit_resolves {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {group : CtaGroup} {base : Nat} {off : Int} {mask : Option Opnd} {pc : Nat} {e : Event}
    {o : Option TState} {s : TcCommit.Spec}
    (hf : Fires pc (eventTmpl A L g t (.tcCommit group base off mask)) e o)
    (hk : e.kind = .tc (.commit s)) :
    ∃ m bits, TcCommit.resolve L group (g / L.block) m bits = some s := by
  have hr : CommitResolves L group (g / L.block) (eventTmpl A L g t (.tcCommit group base off mask))
    := by
    simp only [eventTmpl, tcCommitTmpl]
    repeat' first
      | trivial
      | (apply ofExec_commitResolves)
      | (apply PTX.EventFrame.allOk_bind; intro _)
      | exact ⟨_, _, ‹_›⟩
      | split
  generalize eventTmpl A L g t (.tcCommit group base off mask) = m at hf hr
  cases m <;> simp only [Fires] at hf <;> (try simp only [CommitResolves] at hr) <;>
    first
      | (obtain ⟨rfl, -⟩ := hf; cases hk; exact hr)
      | aesop

/-- Every commit event's specification resolves over the issuer's CTA. -/
theorem commit_resolves {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} {s : TcCommit.Spec}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .tc (.commit s)) :
    ∃ group m bits, TcCommit.resolve L group (g / L.block) m bits = some s := by
  cases hop : commitOp op
  · exact absurd hk (fires_notCommit (eventTmpl_notCommit (commitOp_ne hop)) hf s)
  · cases op <;> simp only [commitOp, Bool.false_eq_true] at hop
    obtain ⟨m, bits, h⟩ := tcCommit_resolves hf hk
    exact ⟨_, m, bits, h⟩

/-- A target of a resolved commit is a CTA of the issuer's cluster: rank `r` of that cluster. -/
theorem target_cta {L : Launch} {group : CtaGroup} {issuer : Nat} {mbar : Loc}
    {bits : BitVec 16} {s : TcCommit.Spec} {r : Fin 16} {m : Loc}
    (hs : TcCommit.resolve L group issuer mbar bits = some s) (ht : TcCommit.target s r = some m) :
    r.val < L.clusterSizeOf issuer ∧
      m.cta = L.clusterStart (L.clusterOfCta issuer) + r.val := by
  unfold TcCommit.resolve at hs
  split_ifs at hs
  cases hs
  unfold TcCommit.target at ht
  split_ifs at ht with hr
  cases ht
  exact ⟨hr.1, rfl⟩

/-- **The template of a poll instruction**: undefined behaviour, or a wait with a parity below 2
and the instruction's acquire flag. -/
theorem eventTmpl_mbarWait_cases {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} :
    (∃ f, eventTmpl A L g t (.mbarWait p b off par acq sc) = .ub f) ∨
      ∃ m q k sc', q < 2 ∧
        eventTmpl A L g t (.mbarWait p b off par acq sc) = .wait m q k acq sc' := by
  simp only [eventTmpl, tmaTmpl, bind, Except.bind, pure, Except.pure]
  cases hm : mbarLoc L g t b off with
  | error f =>
    left
    simp only [ofExec, widenMbarScope, ite_self]
    exact ⟨f, rfl⟩
  | ok m =>
    cases hq : readBits L g t 32 par with
    | error f =>
      left
      simp only [ofExec, widenMbarScope, ite_self]
      exact ⟨f, rfl⟩
    | ok q =>
      right
      simp only [ofExec]
      cases acq <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;>
        exact ⟨m, _, _, _, Nat.mod_lt _ (by decide), rfl⟩

/-- **A poll instruction whose address and parity operands evaluate** has a wait template. -/
theorem eventTmpl_mbarWait_ok {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope} {m : Loc} {q : BitVec 64}
    (hm : mbarLoc L g t b off = .ok m) (hq : readBits L g t 32 par = .ok q) :
    ∃ k sc', eventTmpl A L g t (.mbarWait p b off par acq sc) =
      .wait m (q.toNat % 2) k acq sc' := by
  simp only [eventTmpl, tmaTmpl, hm, hq, bind, Except.bind, pure, Except.pure, ofExec]
  cases acq <;> cases sc <;> simp only [widenMbarScope] <;> split_ifs <;> exact ⟨_, _, rfl⟩

/-- **A run that ends in a state** has no event that ends the thread. -/
theorem Run.no_end {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {t t' : TState}
    {es : List Event} (hr : Run K A L g t es (some t')) : ∀ e ∈ es, ¬ EventEnds e := by
  generalize ho : some t' = o at hr
  induction hr with
  | nil => simp
  | step hl hs hrest ih =>
    intro e he hend
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨m, -, hf⟩ := hs
      cases fires_end_none hf hend
    · exact ih ho e he hend
  | last hl hs => cases ho

end
end PTX.Flow

/-! ## Footprints and values of accesses (`Flow.ElemAccess`, `StoreValue`, `TcStBytes`,
`TensorStoreBase`, `TensorLoadFacts`, `BarRegAny`) -/

namespace PTX.Flow
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- An element access has the element's size. -/
theorem elemAcc_size {base : Loc} {n count j : Nat} {a : Acc} (h : elemAcc base n count j = .ok a) :
    a.size = n := by
  unfold elemAcc at h
  split_ifs at h
  cases h
  rfl

/-- **A load of width `w` reads `w / 8` bytes.** The access is a weak load that THREAD-ACCESS
accepts, at a global or shared location through a register. -/
theorem fires_ld_size {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {a : MemAccess} {sp : Space} {base bw : Nat} {ac : Acc}
    {bs : List (Option Byte)} (hf : Fires pc (eventTmpl A L g t (.mem a)) e o)
    (hk : e.kind = .rd ac bs) (hr : a.rule = some .threadAccess := by rfl)
    (hs : a.locSpace? = some sp := by rfl) (hb : a.addr.base = .reg base bw := by rfl)
    (hl : a.kind = .load := by rfl) (hnc : a.nc = false := by rfl)
    (hsem : a.sem = .weak := by rfl) : ac.size = a.elem.width / 8 := by
  rw [eventTmpl, memTmpl_load hr hs hb hl hsem] at hf
  simp only [loadTmpl, hnc] at hf
  cases h : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.regs.length t.sub) with
  | error f =>
    rw [h] at hf
    simp only [Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok a' =>
    rw [h] at hf
    simp only [Bool.false_eq_true, ↓reduceIte, Fires] at hf
    obtain ⟨bs', -, he, -⟩ := hf
    rw [he] at hk
    injection hk with h1
    subst h1
    cases ha : effAddr L g t sp base a.addr.off with
    | error f => rw [ha] at h; cases h
    | ok loc =>
      rw [ha] at h
      exact elemAcc_size h

/-- **Element `t.sub` of a 32-bit shared vector store at an offset**: its footprint and bytes. -/
theorem fires_stv32_off {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {base a n : Nat} {off : Int} {srcs : List Opnd}
    {ik : IType} (hr : t.regs base = some (b32 a)) (hoff : off = (n : Int))
    (ha : a + n < 2 ^ 32) (hn : srcs.length = 1 ∨ srcs.length = 2 ∨ srcs.length = 4)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        vec := srcs.length, addr := ⟨.reg base 32, off⟩, srcs := srcs })) e o) :
    ∀ acc bs, e.kind = .wr acc bs →
      acc.loc = ⟨.shared, g / L.block, a + n + 4 * t.sub⟩ ∧ acc.size = 4 ∧
        ∀ r v, srcs[t.sub]? = some (.reg r) → t.regs r = some v → v.bytes = 32 / 8 →
          bs = v.toBytes := by
  subst hoff
  intro acc bs hk
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik 32, vec := srcs.length,
                                addr := ⟨.reg base 32, (n : Int)⟩, srcs := srcs } =
      some .threadAccess := by
    rcases hn with h | h | h <;> cases ik <;> simp [MemAccess.rule,
      memTypeOk, DType.width, h]
  rw [eventTmpl, memTmpl_store (sp := .shared) (base := base) (w := 32) hrule rfl rfl rfl
    (by simp)] at hf
  simp only [DType.width, storeTmpl, effAddr_shared_off hr ha, bind, Except.bind] at hf
  cases hea : elemAcc ⟨.shared, g / L.block, a + n⟩ (32 / 8) srcs.length t.sub with
  | error f =>
    simp only [hea, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok a' =>
    simp only [hea] at hf
    have hloc : a'.loc = ⟨.shared, g / L.block, a + n + 4 * t.sub⟩ ∧ a'.size = 4 := by
      unfold elemAcc at hea
      split_ifs at hea
      all_goals simp only [pure, Except.pure, Except.ok.injEq] at hea
      all_goals subst hea
      all_goals exact ⟨by simp [Loc.at], rfl⟩
    cases hs : srcs[t.sub]? with
    | none =>
      simp only [hs, Fires] at hf
      rw [hf.1] at hk
      cases hk
    | some op =>
      simp only [hs] at hf
      cases hv : readValue L g t 32 op with
      | error f =>
        simp only [hv, Fires] at hf
        rw [hf.1] at hk
        cases hk
      | ok v =>
        cases hsv : storeValue 32 v with
        | error f =>
          simp only [hv, hsv, Fires] at hf
          rw [hf.1] at hk
          cases hk
        | ok v' =>
          simp only [hv, hsv, Fires] at hf
          rw [hf.1] at hk
          injection hk with h1 h2
          subst h1 h2
          refine ⟨hloc.1, hloc.2, fun r v'' hr' hv' hb4 => ?_⟩
          obtain rfl : op = .reg r := Option.some.inj hr'
          simp only [readValue, readReg, hv', pure, Except.pure, Except.ok.injEq] at hv
          subst hv
          simp only [storeValue, hb4, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hsv
          rw [hsv]

/-- A successful `mapM` in `Except` returns one result per element. -/
theorem mapM_except_length {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hb : f a with
    | error e => rw [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [Except.ok.injEq] at h
        subst h
        simp [mapM_except_length hl]

/-- A successful `mapM` in `Except` returns, at each position, the result of the element there. -/
theorem mapM_except_get {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ {p : Nat} {x : α}, l[p]? = some x →
      ∃ y, f x = .ok y ∧ r[p]? = some y
  | [], r, _, p, x, hx => by simp at hx
  | a :: l, r, h, p, x, hx => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hb : f a with
    | error e => rw [hb] at h; cases h
    | ok b =>
      rw [hb] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [Except.ok.injEq] at h
        subst h
        cases p with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨b, hb, rfl⟩
        | succ p =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact mapM_except_get hl hx

/-- Invert a store event to the Core store template, ignoring any preceding load wait. -/
theorem fires_tcSt_core {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ta pc : Nat} {ss : List Opnd} {sh : TcShape} {k : TcKind}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc k) (hw : k ≠ .waitLd) :
    ∃ u, u.regs = t.regs ∧ Fires pc (tcTmpl L g u (.tcSt ta ss sh)) e o := by
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · split at hf
    · split at hf
      · rw [hf.1] at hk
        exact False.elim (hw (Kind.tc.inj hk).symm)
      · rw [hf.1] at hk
        cases hk
    · exact ⟨{ t with sub := 0 }, rfl, hf⟩
  · exact ⟨t, rfl, hf⟩

/-- **A `tcgen05.st` stores one value per source.** The shape is not `.packed16`, whose event
stores the values unpacked. -/
theorem fires_tcSt_len {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {ta a : Nat} {ss : List Opnd} {sh sh' : TcShape}
    {vals : List Value} (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc (.st a vals sh')) :
    vals.length = ss.length := by
  obtain ⟨u, _, hf⟩ := fires_tcSt_core hf hk (by intro h; cases h)
  rw [tcTmpl_tcSt_plain hsh] at hf
  cases ha : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
    simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf <;>
    split_ifs at hf <;> simp only [Fires] at hf <;> rw [hf.1] at hk <;>
    simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq] at hk
  rename_i vs _ _ _
  rw [← hk.2.1, mapM_except_length hm]

/-- **A `tcgen05.st` stores its source registers' values.** -/
theorem fires_tcSt_vals {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {ta a : Nat} {ss : List Opnd} {sh sh' : TcShape}
    {vals : List Value} (hsh : ∀ s, sh ≠ .packed16 s)
    (hf : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) e o)
    (hk : e.kind = .tc (.st a vals sh'))
    {p r : Nat} {v : Value} (hs : ss[p]? = some (.reg r)) (hv : t.regs r = some v) :
    vals[p]? = some v := by
  obtain ⟨u, hu, hf⟩ := fires_tcSt_core hf hk (by intro h; cases h)
  rw [tcTmpl_tcSt_plain hsh] at hf
  cases ha : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
    simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hf <;>
    split_ifs at hf <;> simp only [Fires] at hf <;> rw [hf.1] at hk <;>
    simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq] at hk
  rename_i vs _ _ _ _
  rw [← hk.2.1]
  obtain ⟨y, hy, hget⟩ := mapM_except_get hm hs
  simp only [readValue, readReg, hu, hv, pure, Except.pure, Except.ok.injEq] at hy
  rw [hget, hy]

/-- **Every value of a Tensor Memory store event fills 4 bytes.** -/
theorem fires_tcSt_bytes {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Nat} {vals : List Value} {sh : TcShape} (hk : e.kind = .tc (.st a vals sh))
    (hsh : ∀ s, sh ≠ .packed16 s) :
    ∀ v ∈ vals, v.bytes = 4 := by
  have hop := fires_tcSt_op hf hk
  cases op <;> simp only [tcStOp, Bool.false_eq_true] at hop
  rename_i ta ss s
  obtain ⟨u, _, hf⟩ := fires_tcSt_core hf hk (by intro h; cases h)
  cases s with
  | packed16 s' =>
    simp only [tcTmpl] at hf
    cases hr : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
      simp only [ofExec, hr, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf <;>
      split_ifs at hf <;> simp only [Fires] at hf <;> rw [hf.1] at hk <;>
      simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq] at hk
    exact absurd hk.2.2.symm (hsh s')
  | s32x32b | s16x64b | s16x128b | s16x256b | s16x32bx2 n =>
    simp only [tcTmpl] at hf
    cases hr : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
      simp only [ofExec, hr, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf <;>
      split_ifs at hf <;> simp only [Fires] at hf <;> rw [hf.1] at hk <;>
      simp only [reduceCtorEq, Kind.tc.injEq, TcKind.st.injEq] at hk
    rename_i vs _ _ h4
    rw [← hk.2.1]
    simpa using List.all_eq_true.mp h4

/-- A scalar shared store that continues writes `w / 8` bytes of its source register's value: the
value's own bytes when it is `w / 8` long, the low bytes of a wider one (`storeValue`). -/
theorem fires_st_val {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {w : Nat}
    {base a off src : Nat} {v : Value} {ik : IType} {pc : Nat} {e : Event}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (hs : t.sub = 0)
    (hv : t.regs src = some v)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik w,
        addr := ⟨.reg base 32, (off : Int)⟩, srcs := [.reg src] })) e (some u))
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by decide) :
    ∃ v', storeValue w v = .ok v' ∧
      ∃ acc, e.kind = .wr acc v'.toBytes ∧ acc.loc = ⟨.shared, g / L.block, a + off⟩ ∧
        acc.size = w / 8 := by
  have hrule : MemAccess.rule { kind := .store, space := some (.shared .cta), sem := .weak,
                                elem := .int ik w, addr := ⟨.reg base 32, (off : Int)⟩,
                                srcs := [.reg src] } = some .threadAccess := by
    rcases hw with rfl | rfl | rfl | rfl <;> cases ik <;> rfl
  rw [eventTmpl, memTmpl_store (sp := .shared) (base := base) (w := 32) hrule rfl rfl rfl
    (by simp)] at hf
  simp only [DType.width, storeTmpl, effAddr_shared_off hr ha, bind, Except.bind, elemAcc, hs,
    Nat.mul_zero] at hf
  split_ifs at hf
  · simp [Fires, throw, throwThe, MonadExceptOf.throw] at hf
  · simp only [pure, Except.pure, List.getElem?_singleton, readValue, readReg, ite_true] at hf
    simp only [hv] at hf
    cases hsv : storeValue w v with
    | error f => simp only [hsv, Fires] at hf; exact absurd hf.2 (by simp)
    | ok v' =>
      simp only [hsv, Fires] at hf
      exact ⟨_, rfl, _, by rw [hf.1], by simp [Loc.at], rfl⟩

/-- The source of a tensor store specification is in the thread's own CTA. -/
theorem tensorStoreSpec_base {L : Launch} {g : Nat} {t : TState} {map : Opnd} {cs : List Opnd}
    {src : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode}
    {reduce : Option AtomOp} {a : Nat} {s : TensorStore.Spec}
    (h : tensorStoreSpec L g t map cs src off policy mode reduce = .ok (a, s)) :
    s.sharedBase.cta = g / L.block := by
  unfold tensorStoreSpec at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (first | split at h | (cases h; done))
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals exact (sharedEffAddr_local ‹sharedEffAddr L g t false src off = .ok _›).2

/-- **A tensor store's source is in its issuer's CTA.** -/
theorem fires_tensorStore_base {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Nat} {s : TensorStore.Spec} (hk : e.kind = .tensorStore a s) :
    s.sharedBase.cta = g / L.block := by
  have hop := fires_tensorStore_op hf hk
  cases op <;> simp only [V5.Domain.tensorStoreOp, Bool.false_eq_true] at hop
  rename_i map cs src off policy mode reduce
  simp only [eventTmpl, tensorStoreTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases h : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f =>
    simp only [h, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
  | ok p =>
    obtain ⟨a', s'⟩ := p
    simp only [h, ofExec, Fires] at hf
    rw [hf.1] at hk
    cases hk
    exact tensorStoreSpec_base h

/-- The copy a firing tensor load issues is the copy `tensorLoadCopy` computes. -/
theorem fires_cpTensor_copy {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {o : Option TState} {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e o)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s) := by
  have hf' : Fires pc (tensorTmpl L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      o := hf
  simp only [tensorTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf'
  rcases hp : cachePolicyRead L g t pol with f | ⟨⟩ <;> rw [hp] at hf'
  · simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk
  · rcases hc : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with f | ⟨a', s'⟩ <;>
      rw [hc] at hf'
    · simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk
    · dsimp only at hf'
      split_ifs at hf'
      · simp only [Fires] at hf'
        rw [hf'.1] at hk
        cases hk
        rfl
      · simp only [Fires] at hf'; rw [hf'.1] at hk; cases hk

/-- Every event `bar.arrive r, n` fires, with the barrier id in register `r` (below 16) and an
immediate thread count (a multiple of the warp size, neither zero nor the block), is
`bar id n` (arrive). -/
theorem fires_barArrive_reg_any {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {pc : Nat} {e : Event} {r id n : Nat} {al : Bool} {o : Option TState}
    (hr : t.regs r = some (b32 id)) (hid : id < 16) (hn : n < 2 ^ 31) (hn32 : n % 32 = 0)
    (hn0 : n ≠ 0) (hnb : n ≠ L.block)
    (hf : Fires pc (eventTmpl A L g t (.barArrive (.reg r) (.imm n) al)) e o) :
    e = ⟨pc, .bar id (some n) .arrive⟩ := by
  have himm : readBits L g t 32 (Opnd.imm (n : Int)) = .ok (BitVec.ofNat 64 n) := by
    simp only [readBits, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    omega
  simp only [eventTmpl, barTmpl, readBits_b32 hr (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), himm,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at hf
  simp only [show ¬ 16 ≤ id by omega, ↓reduceIte, hn32, hn0, hnb, or_self, ne_eq,
    not_false_eq_true, implies_true, and_self, Fires] at hf
  exact hf.1

end
end PTX.Flow

/-! ## Where accesses are (`Flow.AccessLocal`) -/

namespace PTX.Flow
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The space an instruction reads, if it reads: the space a load names, shared memory for a
warp matrix instruction. -/
@[expose] def loadSpace : Op → Option Space
  | .mem a => match a.kind with
    | .load => a.locSpace?
    | _ => none
  | .matrix _ => some .shared
  | _ => none

/-- An effective address is in the space it is computed for; a shared one in the thread's CTA. -/
theorem effAddr_local {L : Launch} {g : Nat} {t : TState} {sp : Space} {base : Nat} {off : Int}
    {loc : Loc} (h : effAddr L g t sp base off = .ok loc) :
    loc.space = sp ∧ (sp = .shared → loc.cta = g / L.block) := by
  refine ⟨effAddr_space h, ?_⟩
  rintro rfl
  exact (sharedEffAddr_local (by simpa only [effAddr] using h)).2

/-- The access of a load is at its effective address. -/
theorem loadTmpl_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {sp : Space}
    {nc : Bool} {w : Nat} {ds : List Nat} {base : Nat} {off : Int} {a : Acc}
    {k : List (Option Byte) → TState}
    (h : loadTmpl A L g t sp nc w ds base off = .read a k) :
    a.loc.space = sp ∧ (sp = .shared → a.loc.cta = g / L.block) := by
  unfold loadTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    simp only [bind, Except.bind] at heq
    split at heq
    · cases heq
    · rename_i loc hloc
      unfold elemAcc at heq
      split at heq
      · cases heq
      · simp only [pure, Except.pure, Except.ok.injEq] at heq
        subst heq
        repeat' (first | split at h | (cases h; done))
        all_goals (simp only [Tmpl.read.injEq] at h; obtain ⟨rfl, -⟩ := h)
        all_goals exact effAddr_local (loc := loc) hloc

/-- The access of a store is at its effective address. -/
theorem storeTmpl_loc {L : Launch} {g : Nat} {t : TState} {sp : Space} {w : Nat}
    {base : Nat} {off : Int} {srcs : List Opnd} {a : Acc} {bs : List Byte} {u : TState}
    (h : storeTmpl L g t sp w base off srcs = .write a bs u) :
    a.loc.space = sp ∧ (sp = .shared → a.loc.cta = g / L.block) := by
  unfold storeTmpl at h
  split at h
  · cases h
  · rename_i a' heq
    simp only [bind, Except.bind] at heq
    split at heq
    · cases heq
    · rename_i loc hloc
      unfold elemAcc at heq
      split at heq
      · cases heq
      · simp only [pure, Except.pure, Except.ok.injEq] at heq
        subst heq
        repeat' (first | split at h | (cases h; done))
        simp only [Tmpl.write.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact effAddr_local (loc := loc) hloc

/-- An atomic read-modify-write fires no read event of its own: its event is `.rmw` (`atomTmpl`). -/
theorem atomTmpl_noRead {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} {acc : Acc} {k : List (Option Byte) → TState} :
    atomTmpl A L g t a ≠ .read acc k := by
  unfold atomTmpl
  dsimp only
  repeat' first
    | split
    | (intro h; cases h)

/-- A `movmatrix` that loads reads the `16` bytes of a row of the thread's own shared memory
window (`matrixMoveTmpl`). -/
theorem matrixMoveTmpl_read_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {m : MatrixMove} {a : Acc} {k : List (Option Byte) → TState}
    (h : matrixMoveTmpl L g t i m = .read a k) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block := by
  unfold matrixMoveTmpl at h
  dsimp only at h
  split at h
  · repeat' (first | split at h | cases h)
  · split at h
    · split at h
      · cases h
      · rename_i loc hl
        simp only [Tmpl.read.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨h1, h2, -⟩ := matrixRowLoc_spec hl
        exact ⟨h1, h2⟩
    · cases h

/-- A warp matrix read is of a row of the thread's own shared memory window (`matrixTmpl`). -/
theorem matrixTmpl_read_spec {L : Launch} {g : Nat} {t : TState} {i : MatrixInstr}
    {a : Acc} {k : List (Option Byte) → TState} (h : matrixTmpl L g t i = .read a k) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block := by
  unfold matrixTmpl at h
  split at h
  · split at h
    · exact matrixMoveTmpl_read_spec h
    all_goals (first | (repeat' (first | split at h | cases h)))
  · cases h

/-- **A read is in its load's space**, of the thread's CTA when shared, unless the load is a
dynamic access. -/
theorem fires_read_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .rd a bs) :
    (loadSpace op = some a.loc.space ∧ (a.loc.space = .shared → a.loc.cta = g / L.block)) ∨
      dynamicAccess op = true := by
  by_cases hd : dynamicAccess op = true
  · exact .inr hd
  left
  have hq := fires_read_op hf hk
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  obtain ⟨k, hm⟩ := fires_read_tmpl hf
  cases op <;> simp only [readOp, Bool.false_eq_true] at hq
  case mem ma =>
    simp only [eventTmpl, memTmpl] at hm
    split at hm
    · rename_i sp base _ _ hs _
      split at hm
      · have hk : ma.kind = .load := by assumption
        simp only [acquireLoadTmpl] at hm
        split at hm
        · rename_i a0 k0 h0
          simp only [Tmpl.read.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          obtain ⟨h1, h2⟩ := loadTmpl_loc h0
          exact ⟨by simp only [loadSpace, hk, hs, ← h1], fun hs' => h2 (h1 ▸ hs')⟩
        · rename_i hne
          exact absurd hm (hne a k)
      · have hk : ma.kind = .load := by assumption
        obtain ⟨h1, h2⟩ := loadTmpl_loc hm
        exact ⟨by simp only [loadSpace, hk, hs, h1], fun hs' => h2 (h1 ▸ hs')⟩
      · have hk : ma.kind = .store := by assumption
        simp [hk] at hq
      · have hk : ma.kind = .store := by assumption
        simp [hk] at hq
      · -- a strong access: only a load reads
        cases hk : ma.kind
        case load =>
          unfold accessTmpl at hm
          simp only [hk] at hm
          split at hm
          · cases hm
          · rename_i acc hacc
            split at hm
            · split at hm <;> cases hm
            · simp only [Tmpl.read.injEq] at hm
              obtain ⟨rfl, -⟩ := hm
              obtain ⟨h1, h2⟩ := accessAcc_local hs hacc
              exact ⟨by simp only [loadSpace, hk, hs, ← h1], fun hs' => h2 (h1 ▸ hs')⟩
        case store => simp [hk] at hq
        all_goals (simp [MemAccess.locSpace?, hk] at hs)
    · exact absurd hm atomTmpl_noRead
    · split at hm
      · exact absurd (dynamicAccess_of' (by assumption) (by assumption)) hd
      · cases hm
  case matrix i =>
    obtain ⟨h1, h2⟩ := matrixTmpl_read_spec hm
    exact ⟨by simp [loadSpace, h1], fun _ => h2⟩

/-- **A write is in its store's space**, of the thread's CTA when shared, unless the store is a
dynamic access. -/
theorem fires_write_loc {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    {a : Acc} {bs : List Byte} (hk : e.kind = .wr a bs) :
    (storeSpace op = some a.loc.space ∧ (a.loc.space = .shared → a.loc.cta = g / L.block)) ∨
      dynamicAccess op = true := by
  rcases fires_write_space hf hk with hsp | hd
  swap
  · exact .inr hd
  by_cases hd : dynamicAccess op = true
  · exact .inr hd
  left
  refine ⟨hsp, fun hsh => ?_⟩
  have hop := fires_write_op hf hk
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  rcases fires_write_tmpl hf with ⟨u, hm⟩ | ⟨u, hm, -⟩
  swap
  · cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
    case mem ma =>
      have := memTmpl_isMem (A := A) (L := L) (g := g) (t := t) (a := ma)
      simp only [eventTmpl] at hm
      rw [hm] at this
      exact this.elim
    case matrix m =>
      simp only [eventTmpl, matrixTmpl, matrixMoveTmpl] at hm
      repeat' (first | split at hm | cases hm)
    case tcAlloc group base off nc =>
      simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hm
      repeat' (first | split at hm | (simp [ofExec] at hm; done))
      simp only [ofExec, Tmpl.tcAllocStore.injEq] at hm
      obtain ⟨hloc, -⟩ := hm
      rw [← hloc]
      exact (effAddr_local (by assumption)).2 rfl
  cases op <;> simp only [writeOp, Bool.false_eq_true] at hop
  case mem ma =>
    simp only [eventTmpl, memTmpl] at hm
    split at hm
    · rename_i sp base _ _ hs _
      split at hm
      · have hk : ma.kind = .load := by assumption
        simp [hk] at hop
      · have hk : ma.kind = .load := by assumption
        simp [hk] at hop
      · simp only [releaseStoreTmpl] at hm
        split at hm
        · rename_i a0 bs0 t0 h0
          simp only [Tmpl.write.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          obtain ⟨h1, h2⟩ := storeTmpl_loc h0
          exact h2 (h1 ▸ hsh)
        · rename_i hne
          exact absurd hm (hne a bs u)
      · obtain ⟨h1, h2⟩ := storeTmpl_loc hm
        exact h2 (h1 ▸ hsh)
      · -- a strong access
        cases hk : ma.kind
        case store =>
          unfold accessTmpl at hm
          simp only [hk] at hm
          split at hm
          · cases hm
          · rename_i acc hacc
            repeat' (first | split at hm | (cases hm; done))
            simp only [Tmpl.write.injEq] at hm
            obtain ⟨rfl, -, -⟩ := hm
            obtain ⟨h1, h2⟩ := accessAcc_local hs hacc
            exact h2 (h1 ▸ hsh)
        case load => simp [hk] at hop
        all_goals (simp [MemAccess.locSpace?, hk] at hs)
    · exact absurd hm atomTmpl_noWrite
    · split at hm
      · exact absurd (dynamicAccess_of' (by assumption) (by assumption)) hd
      · cases hm
  case matrix i => exact (matrixTmpl_write_spec hm).2.1
  case tcAlloc group base off nc =>
    simp only [eventTmpl, tcTmpl, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hm
    repeat' (first | split at hm | simp [ofExec] at hm)

/-- Whether an instruction may access memory outside shared memory: it loads or stores a space
other than shared memory, or it is a dynamic access. -/
@[expose] def globalMemOp (op : Op) : Bool :=
  !(loadSpace op == none || loadSpace op == some .shared) ||
    !(storeSpace op == none || storeSpace op == some .shared) || dynamicAccess op

/-- An instruction that accesses only shared memory names shared memory. -/
theorem globalMemOp_space {op : Op} {sp : Space} (hg : globalMemOp op = false)
    (hs : loadSpace op = some sp ∨ storeSpace op = some sp) : sp = .shared := by
  simp only [globalMemOp, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true,
    beq_iff_eq] at hg
  rcases hs with hs | hs <;> simp_all

/-- An instruction that accesses only shared memory is not a dynamic access. -/
theorem globalMemOp_dynamic {op : Op} (hg : globalMemOp op = false) :
    dynamicAccess op = false := by
  simp only [globalMemOp, Bool.or_eq_false_iff] at hg
  exact hg.2

end
end PTX.Flow

/-! ## Fields of a tensor load (`Flow.TensorLoadFacts`) -/

namespace PTX.Flow
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The coordinates of a tensor load's origin are its coordinate operands' low 32 bits. -/
theorem tensorLoadCopy_origin_all {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb : Nat} {off moff : Int} {map : Opnd} {cs : List Opnd} {lm : TensorMode} {a : Nat}
    {s : TensorCopy.Spec} {vs : List (BitVec 64)}
    (h : tensorLoadCopy L g t ca grp dst off map cs mb moff lm = .ok (a, s))
    (hvs : cs.mapM (readBits L g t 32) = .ok vs) :
    ∀ i : Fin (s.outer + 1), s.origin i = (BitVec.ofNat 32 (vs.getD i.val 0).toNat).toInt := by
  unfold tensorLoadCopy at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    hvs] at h
  rcases hm : tensorMap L g t map cs lm with f | ⟨a', outer, d⟩ <;> rw [hm] at h
  · cases h
  rcases hd : sharedEffAddr L g t ca dst off with f | dl <;> simp only [hd] at h
  · cases h
  all_goals repeat' (split at h <;> (try (cases h; done)))
  all_goals cases h
  all_goals intro i
  all_goals rfl

/-- The origin of a four-coordinate tensor load whose coordinate registers hold 32-bit values
below `2 ^ 31`: those values. -/
theorem tensorLoadCopy_origin_regs {L : Launch} {g : Nat} {t : TState} {ca grp : Bool}
    {dst mb r0 r1 r2 r3 x0 x1 x2 x3 : Nat} {off moff : Int} {map : Opnd} {lm : TensorMode}
    {a : Nat} {s : TensorCopy.Spec}
    (h : tensorLoadCopy L g t ca grp dst off map [.reg r0, .reg r1, .reg r2, .reg r3] mb moff lm =
      .ok (a, s))
    (h0 : t.regs r0 = some (b32 x0)) (h1 : t.regs r1 = some (b32 x1))
    (h2 : t.regs r2 = some (b32 x2)) (h3 : t.regs r3 = some (b32 x3)) (hx0 : x0 < 2 ^ 31)
    (hx1 : x1 < 2 ^ 31) (hx2 : x2 < 2 ^ 31) (hx3 : x3 < 2 ^ 31) :
    ∀ i : Fin (s.outer + 1), s.origin i = ([x0, x1, x2, x3].getD i.val 0 : Nat) := by
  have hv := tensorLoadCopy_origin_all h (vs := [BitVec.ofNat 64 x0, BitVec.ofNat 64 x1,
    BitVec.ofNat 64 x2, BitVec.ofNat 64 x3]) (by
      simp only [List.mapM_cons, List.mapM_nil, readBits_b32 h0 (by omega),
        readBits_b32 h1 (by omega), readBits_b32 h2 (by omega), readBits_b32 h3 (by omega),
        bind, Except.bind, pure, Except.pure])
  have key : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt = x := by
    intro x hx
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact toInt_ofNat_lt32 hx
  intro i
  rw [hv i]
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  · exact key x0 hx0
  · exact key x1 hx1
  · exact key x2 hx2
  · exact key x3 hx3
  · simp [List.getD]

/-- A tensor map register holding a parameter pointer resolves to that parameter's object. -/
theorem tensorMapAddress_param {L : Launch} {g : Nat} {t : TState} {rm a : Nat} {name : String}
    (hr : t.regs rm = some (.ptr 64 true (.param name) 0))
    (h : tensorMapAddress L g t (.reg rm) = .ok a) :
    ∃ decl, L.paramObjects name = some (decl, a) := by
  simp only [tensorMapAddress, readValue, readReg, hr, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, true_and] at h
  rcases ho : L.paramObjects name with _ | ⟨decl, base⟩ <;> simp only [ho] at h
  · cases h
  · split_ifs at h <;> (simp only [Except.ok.injEq] at h; subst h; exact ⟨decl, rfl⟩)

/-- A shared pointer register plus an immediate offset, as a cluster address. -/
theorem sharedEffAddr_ptr {L : Launch} {g : Nat} {t : TState} {base cta a o : Nat} {off : Int}
    (hr : t.regs base = some (.ptr 32 false (.shared (g / L.block) cta) (BitVec.ofNat 64 a)))
    (hg : g < L.threads) (hcta : cta < L.grid)
    (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block)) (ha : a + o < 2 ^ 32)
    (ho : off = o) :
    sharedEffAddr L g t true base off = .ok ⟨.shared, cta, a + o⟩ := by
  subst ho
  have h64 : a < 2 ^ 64 := by omega
  have hoff : (BitVec.ofNat 64 a).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; omega
  have hl := readSharedAddress_ptr (gen := false) (cl := true) hr (.inl rfl) hg hcta hcl
    (.inl rfl) (.inr rfl) hoff
  have hv : (truncBits 32 (BitVec.ofNat 64 a + BitVec.ofInt 64 (o : Int))).toNat = a + o := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_add]
    omega
  simp only [sharedEffAddr, readReg, hr, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, bind,
    Except.bind, pure, Except.pure, hv]
end
end PTX.Flow

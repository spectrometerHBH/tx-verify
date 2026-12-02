-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbOut
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefNext
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Sites
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepLd2
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockFull
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepAll

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

-- domain: valid-rows
public section

/-! # The event before an event of a block's body

The pcs of the sites between the score loads (pc 278) and the vote (pc 578): a lane's event at
such a pc is preceded by an event at one of the pcs of `w0Prev` (the chain's step relation `succOk`
of the data machine, read off by a table over the sites). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

/-- The pcs of the sites of a block's body: from the score loads to the closing arrival. -/
@[expose]
def w0BodyPcs : List Nat :=
  [278, 280, 283, 285, 286, 287, 289, 403, 413, 423, 433, 443, 453, 463, 473, 475,
    477, 482, 487, 492, 497, 502, 507, 512, 566, 569, 571, 572, 578, 704, 705, 706, 707, 711,
    716, 717, 814, 815, 817, 818, 915, 916, 918, 919, 1016, 1017, 1019, 1020, 1117, 1118,
    1119, 1120, 1122]

/-- Whether `p` is a pc of the body. -/
@[expose]
def w0Body (p : Nat) : Bool := p ∈ w0BodyPcs

/-- **The lane's events up to `N` are no undefined behaviour** (an alive prefix). -/
@[expose]
def LaneAlive (X : Execution) (g N : Nat) : Prop :=
  ∀ j f, X.get (g, j) = some f → j ≤ N → ∀ x, f.kind ≠ .ub x

theorem LaneAlive.of_noUb {X : Execution} (h : ¬ HasUb X) (g N : Nat) : LaneAlive X g N :=
  fun _ _ hf _ => noUb_kind h hf

/-- The events up to an event, itself included, are no undefined behaviour. -/
theorem LaneAlive.of_get {X : Execution} {g k : Nat} {e : Event} (hal : LaneUbFree X g k)
    (he : X.get (g, k) = some e) (hub : ∀ u, e.kind ≠ .ub u) : LaneAlive X g k :=
  fun j f hf hj x => by
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact hal.ne h hf x
    · obtain rfl := Option.some.inj (hf.symm.trans he)
      exact hub x

/-- The pcs of the events that can come right before an event of the body at pc `p`. -/
@[expose]
def w0Prev (p : Nat) : List Nat :=
  if p = 278 ∨ p = 283 then [275]
  else if p = 280 then [278] else if p = 285 then [283]
  else if p = 286 then [280, 285] else if p = 287 then [286] else if p = 289 then [287]
  else if p = 403 then [289]
  else if 413 ≤ p ∧ p ≤ 473 then [p - 10]
  else if p = 475 then [473] else if p = 477 then [475, 477]
  else if 482 ≤ p ∧ p ≤ 512 then [p - 5, p]
  else if p = 566 then [512] else if p = 569 then [566] else if p = 571 then [569]
  else if p = 572 then [571] else if p = 578 then [572]
  else if 704 ≤ p ∧ p ≤ 707 then [if p = 704 then 578 else p - 1, p]
  else if p = 711 then [707] else if p = 716 then [711] else if p = 717 then [716]
  else if p = 814 then [717] else if p = 815 then [814] else if p = 817 then [815]
  else if p = 818 then [817] else if p = 915 then [818] else if p = 916 then [915]
  else if p = 918 then [916] else if p = 919 then [918] else if p = 1016 then [919]
  else if p = 1017 then [1016] else if p = 1019 then [1017] else if p = 1020 then [1019]
  else if p = 1117 then [1020] else if p = 1118 then [1117] else if p = 1119 then [1118]
  else if p = 1120 then [1119, 707] else if p = 1122 then [1120] else []

namespace Wg0
open Wg0.Data

set_option maxRecDepth 100000 in
private theorem prev_tbl : ∀ s ∈ allSites, ∀ s' ∈ allSites, ∀ el ∈ [0, 1, 4],
    succOk {site := s, el := el} {site := s'} = true → w0Body s'.pc = true →
      s.pc ∈ w0Prev s'.pc := by decide +kernel

private theorem body_site : ∀ p ∈ w0BodyPcs,
    ∃ s ∈ allSites, s.pc = p := by decide +kernel

private theorem body_inner : ∀ s ∈ allSites, w0Body s.pc = true → innerSite s = true := by
  decide +kernel

private theorem body_not_start : ∀ s ∈ allSites, w0Body s.pc = true →
    s ≠ .bar0 ∧ s ≠ .ebar0 := by decide +kernel

private theorem succOk_norm (c c' : Control.D) :
    succOk c c' = succOk {site := c.site, el := if c.el = 0 then 0 else if c.el + 1 < 4 then 1
      else 4} {site := c'.site} := by
  unfold succOk
  cases c.site <;> simp only [] <;> (split_ifs <;> simp_all)

private theorem from_arrS {P : Params} {L : Launch} {g : Nat} {c c' : Control.D} {f : Event}
    (h : Control.succ P L g (warpW L g) c f = some (some c')) (hc : c.site = .arrS)
    (hn : c'.site ≠ .bar0 ∧ c'.site ≠ .ebar0) : False := by
  simp only [Control.succ, hc] at h
  split at h <;> cases h <;> simp_all

private theorem prev_ok {c c' : Control.D} (h : succOk c c' = true)
    (hb : w0Body c'.site.pc = true) :
    c.site.pc ∈ w0Prev c'.site.pc := by
  rw [succOk_norm] at h
  refine prev_tbl _ (mem_allSites _) _ (mem_allSites _) _ ?_ h hb
  split_ifs <;> simp

end Wg0

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The event before an event of the body**: the event at index `j` of a lane of warpgroup 0
has a pc of `w0Prev` of the pc of the event after it (the prefix up to it is valid). -/
theorem w0_prev_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e' : Event}
    (he' : X.get (g, j + 1) = some e') (hub : ∀ f, e'.kind ≠ .ub f) (hb : w0Body e'.pc = true)
    (hv : W0Valid P.scale ((X.tr g).take (j + 1))) :
    ∃ f, X.get (g, j) = some f ∧ f.pc ∈ w0Prev e'.pc := by
  obtain ⟨s, -, hsp⟩ := Wg0.body_site e'.pc (by simpa [w0Body] using hb)
  have hs : ∀ s' : Wg0.Site, s'.pc = e'.pc → s' = s := fun s' h =>
    Wg0.site_pc_inj (h.trans hsp.symm)
  have hbs : w0Body s.pc = true := by rw [hsp]; exact hb
  have hge : 103 ≤ e'.pc := by
    simp only [w0Body, w0BodyPcs, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hb
    omega
  obtain ⟨f, c, d, hf, hpcf, hds, hsucc, hc⟩ := Wg0.w0_step_into_hub hp hX hFw hw he' hub hge hv hs
    (Wg0.body_inner s (Wg0.mem_allSites s) hbs)
  refine ⟨f, hf, ?_⟩
  rcases hc with hc | hc
  · refine (Wg0.from_arrS hsucc hc ?_).elim
    rw [hds]
    exact Wg0.body_not_start s (Wg0.mem_allSites s) hbs
  · have := Wg0.prev_ok hc (by rw [hds]; exact hbs)
    rw [← hpcf, hds, hsp] at *
    simpa [hsp] using this

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # An event that reads no word keeps a lane's trace valid

`W0Valid.snoc_quiet`: appending an event whose pc is none of the pcs that the words of a block
(`w0Words`), the block cut (`w0Fin`) or the epilogue's words read changes none of them, so the
trace stays valid. `W0Valid.snoc` is the general step: the three clauses of the extended trace
(`W0Now`, `W0Early`, `W0EpiOk`) and the validity of the trace give the validity of the extended
trace. A canonical block of valid words (`w0Ok_canon`) shows a block in progress that has read
nothing is early-valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- An event at none of the pcs a block's words and the block cut read. -/
structure W0QuietW (f : Event) : Prop where
  cut : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc
  lo : f.pc ≠ 280 ∧ f.pc ≠ 283
  hi : f.pc ≠ 278 ∧ f.pc ≠ 285
  mw : f.pc ≠ 289
  pm : f.pc ≠ 572
  vt : f.pc ≠ 578
  pw : ∀ k, k < 8 → f.pc ≠ 477 + 5 * k

/-- An event at none of the pcs the epilogue's peer sum and accumulator words read. -/
structure W0QuietE (f : Event) : Prop where
  pe : f.pc ≠ 1157
  eo : f.pc ∉ w0OPcs

/-- An event at none of the pcs the words, the block cut and the epilogue read. -/
structure W0Quiet (f : Event) : Prop extends W0QuietW f, W0QuietE f where
  sk : f.pc ≠ 103 ∧ f.pc ≠ 156

/-- **A block of valid words** (for a positive scale). -/
theorem w0Ok_canon {sc : ℝ} (hsc : 0 < sc) : ∃ w : W0Words, W0Ok sc w := by
  have hc : V5.Core.Clean (.float .f32 0) := ⟨by simp [Value.bytes, FloatFmt.bytes],
    fun _ _ _ => by simp, fun _ _ h => by cases h⟩
  have hf : W0Fin (.float .f32 0) := ⟨0, by simp [valFloat]; rfl⟩
  have hget' : ∀ n c : Nat, c < n → (List.replicate n (Value.float .f32 0)).getD c (.pred false) =
      .float .f32 0 := by
    intro n c hc'
    simp [List.getD_eq_getElem?_getD, hc']
  have hget : ∀ c < 32, (List.replicate 32 (Value.float .f32 0)).getD c (.pred false) =
      .float .f32 0 := hget' 32
  refine ⟨⟨List.replicate 32 (.float .f32 0), List.replicate 32 (.float .f32 0),
    .bits 32 (BitVec.ofNat 64 0), fun _ => (.pair (.float .f32 0) (.float .f32 0),
      .pair (.float .f32 0) (.float .f32 0)), .float .f32 0, false⟩, hsc, by simp, ?_, by simp, ?_,
    ⟨0, by norm_num, rfl⟩, ?_, ⟨hc, Or.inl hf⟩⟩
  · intro c hc'
    simp only [hget c hc']
    exact ⟨hc, hf⟩
  · intro c hc'
    simp only [hget c hc']
    trivial
  · intro k hk
    simp only [W0PeerOk, splitValue]
    exact ⟨hf, hf, hf, hf⟩

theorem w0Words_nil : (w0Words []).lo = [] ∧ (w0Words []).hi = [] ∧
    (w0Words []).mw = .pred false ∧ (∀ k < 8, (w0Words []).pw k = (.pred false, .pred false)) ∧
    (w0Words []).pm = .pred false := by
  refine ⟨by simp [w0Words, w0Last], by simp [w0Words, w0Last], by simp [w0Words, w0Last],
    fun k hk => ?_, by simp [w0Words, w0Last]⟩
  simp [w0Words, w0Peer, lastN]


variable {l : List Event} {f : Event}

theorem w0Fin_snoc_quiet (hf : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc) :
    w0Fin (l ++ [f]) = ((w0Fin l).1, (w0Fin l).2 ++ [f]) := by
  rw [w0Fin_snoc]
  simp [hf.1, hf.2]

theorem w0Scan_snoc_quiet (hf : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc) :
    w0Scan (l ++ [f]) = ((w0Scan l).1, (w0Scan l).2 ++ [f]) := by
  rw [w0Scan_snoc]
  simp [hf.1]

theorem w0Last_snoc_quiet {α : Type} (g : Event → Option α) {pcs : List Nat} {seg : List Event}
    (h : f.pc ∉ pcs) : w0Last g pcs (seg ++ [f]) = w0Last g pcs seg := by
  simp [w0Last, List.filterMap_append, h]

theorem w0Words_snoc_quiet {seg : List Event} (hf : W0QuietW f) :
    w0Words (seg ++ [f]) = w0Words seg := by
  have hpw : ∀ k, k < 8 → w0Peer (seg ++ [f]) k = w0Peer seg k := fun k hk => by
    have := hf.pw k hk
    simp [w0Peer, List.filter_append, this]
  have hlo : f.pc ∉ [280, 283] := by simp [hf.lo.1, hf.lo.2]
  have hhi : f.pc ∉ [278, 285] := by simp [hf.hi.1, hf.hi.2]
  have hmw : f.pc ∉ [289] := by simp [hf.mw]
  have hpm : f.pc ∉ [572] := by simp [hf.pm]
  have hvt : f.pc ∉ [578] := by simp [hf.vt]
  unfold w0Words
  simp only [w0Last_snoc_quiet _ hlo, w0Last_snoc_quiet _ hhi, w0Last_snoc_quiet _ hmw,
    w0Last_snoc_quiet _ hpm, w0Last_snoc_quiet _ hvt]
  congr 1
  funext k
  by_cases hk : k < 8
  · simp [hk, hpw k hk]
  · simp [hk]

theorem w0SkWord_snoc_quiet (hf : f.pc ≠ 103 ∧ f.pc ≠ 156) : w0SkWord (l ++ [f]) = w0SkWord l := by
  have : w0SkOf f = none := by simp [w0SkOf, hf.1, hf.2]
  simp [w0SkWord, List.filterMap_append, this]

theorem w0SkRaw_snoc_quiet (hf : f.pc ≠ 103 ∧ f.pc ≠ 156) : w0SkRaw (l ++ [f]) = w0SkRaw l := by
  have : w0SkRawOf f = none := by simp [w0SkRawOf, hf.2]
  simp [w0SkRaw, List.filterMap_append, this]

theorem W0Now.snoc_quiet {sc : ℝ} (hf : W0QuietW f) (h : W0Now sc l) : W0Now sc (l ++ [f]) := by
  refine ⟨?_, fun hv => ?_⟩
  · rw [w0Fin_snoc_quiet hf.cut]
    exact h.1
  · rw [w0Fin_snoc_quiet hf.cut] at hv ⊢
    obtain ⟨e, he, hpc⟩ := hv
    rw [w0Words_snoc_quiet hf]
    refine h.2 ⟨e, ?_, hpc⟩
    rcases List.mem_append.mp he with h1 | h1
    · exact h1
    · simp only [List.mem_singleton] at h1
      subst h1
      exact absurd hpc hf.vt

theorem W0Early.snoc_quiet {sc : ℝ} (hsc : 0 < sc) (hf : W0QuietW f) (h : W0Early sc l) :
    W0Early sc (l ++ [f]) := by
  unfold W0Early
  rw [w0Fin_snoc_quiet hf.cut]
  simp only [w0Words_snoc_quiet hf, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
    false_or]
  rcases h with h0 | ⟨w', hw', hr⟩
  · obtain ⟨w', hw'⟩ := w0Ok_canon hsc
    obtain ⟨hlo, hhi, hmw, hpw, hpm⟩ := w0Words_nil
    rw [h0]
    exact ⟨w', hw', Or.inl hlo, Or.inl hhi, Or.inl hmw, fun k hk => Or.inl (hpw k hk),
      Or.inl hpm⟩
  · exact ⟨w', hw', hr⟩

/-- The sink words of the extended trace are valid; the rest is unchanged. -/
theorem W0EpiOk.snoc_sk {sc : ℝ} (hw : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc)
    (hf : W0QuietE f) (h : W0EpiOk sc l)
    (hsk : w0SkWord (l ++ [f]) = w0NegInf ∨ ∃ sk, Rd (w0SkWord (l ++ [f])) sk)
    (hraw : ∀ v, w0SkRaw (l ++ [f]) = some v → ∃ x, Rd v x) : W0EpiOk sc (l ++ [f]) := by
  have hpe : f.pc ∉ [1157] := by simp [hf.pe]
  have hpe' : w0EpiPe (w0Scan (l ++ [f])).2 = w0EpiPe (w0Scan l).2 := by
    rw [w0Scan_snoc_quiet hw]
    simp only [w0EpiPe, w0Last_snoc_quiet _ hpe]
  have heo : w0EpiO (w0Scan (l ++ [f])).2 = w0EpiO (w0Scan l).2 := by
    rw [w0Scan_snoc_quiet hw]
    simp only [w0EpiO, w0Last_snoc_quiet _ hf.eo]
  unfold W0EpiOk
  rw [hpe', heo, w0Fin_snoc_quiet hw]
  obtain ⟨-, hpe0, heo0, -⟩ := h
  exact ⟨hsk, hpe0, heo0, hraw⟩

/-- An event that reads none of the epilogue's words keeps them valid. -/
theorem W0EpiOk.snoc_nosk {sc : ℝ} (hc : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc) (hq : W0QuietE f)
    (hs : f.pc ≠ 103 ∧ f.pc ≠ 156) (h : W0EpiOk sc l) : W0EpiOk sc (l ++ [f]) := by
  refine h.snoc_sk hc hq ?_ ?_
  · rw [w0SkWord_snoc_quiet hs]
    exact h.1
  · rw [w0SkRaw_snoc_quiet hs]
    obtain ⟨-, -, -, hr⟩ := h
    exact hr

theorem W0EpiOk.snoc_quiet {sc : ℝ} (hf : W0Quiet f) (h : W0EpiOk sc l) :
    W0EpiOk sc (l ++ [f]) :=
  h.snoc_nosk hf.cut hf.toW0QuietE hf.sk

/-- An event below pc 578 in a block with no event past it does not start the vote's clause. -/
theorem W0Now.snoc_lt {sc : ℝ} (hc : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc) (hlt : f.pc < 578)
    (hno : ∀ a ∈ (w0Fin l).2, 103 ≤ a.pc → a.pc ≤ f.pc) (h : W0Now sc l) :
    W0Now sc (l ++ [f]) := by
  refine ⟨?_, ?_⟩
  · rw [w0Fin_snoc_quiet hc]
    exact h.1
  · rintro ⟨a, ha, hpa⟩
    rw [w0Fin_snoc_quiet hc] at ha
    rcases List.mem_append.mp ha with h1 | h1
    · have := hno a h1 (by omega)
      omega
    · simp only [List.mem_singleton] at h1
      subst h1
      omega

/-- **The general step**: the clauses of the extended trace and the validity of the trace. -/
theorem W0Valid.snoc {sc : ℝ} (h : W0Valid sc l) (hn : W0Now sc (l ++ [f]))
    (he : W0Early sc (l ++ [f])) (hp : W0EpiOk sc (l ++ [f])) : W0Valid sc (l ++ [f]) := by
  have key : ∀ j ≤ (l ++ [f]).length, (j ≤ l.length ∧ (l ++ [f]).take j = l.take j) ∨
      (l ++ [f]).take j = l ++ [f] := fun j hj => by
    by_cases hjl : j ≤ l.length
    · exact Or.inl ⟨hjl, List.take_append_of_le_length hjl⟩
    · refine Or.inr ?_
      simp only [List.length_append, List.length_singleton] at hj
      exact List.take_of_length_le (by simp; omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases key j hj with ⟨hjl, he'⟩ | he'
    · rw [he']; exact h.1 j hjl
    · rw [he']; exact hn
  · rcases key j hj with ⟨hjl, he'⟩ | he'
    · rw [he']; exact h.2.1 j hjl
    · rw [he']; exact he
  · rcases key j hj with ⟨hjl, he'⟩ | he'
    · rw [he']; exact h.2.2 j hjl
    · rw [he']; exact hp

/-- The trace through event `e` is the trace before it with `e` appended. -/
theorem trace_take_succ {X : Execution} {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (X.tr g).take (k + 1) = (X.tr g).take k ++ [e] := by
  obtain ⟨hl, hk⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp [hk]

/-- **An event that changes only the sink words**, to valid ones, keeps a trace valid. -/
theorem W0Valid.snoc_sk {sc : ℝ} (hsc : 0 < sc) (hw : W0QuietW f) (hf : W0QuietE f)
    (h : W0Valid sc l) (hsk : w0SkWord (l ++ [f]) = w0NegInf ∨ ∃ sk, Rd (w0SkWord (l ++ [f])) sk)
    (hraw : ∀ v, w0SkRaw (l ++ [f]) = some v → ∃ x, Rd v x) : W0Valid sc (l ++ [f]) :=
  h.snoc (h.now.snoc_quiet hw) (h.early.snoc_quiet hsc hw) (h.epi.snoc_sk hw.cut hf hsk hraw)

/-- **A quiet event keeps a trace valid.** -/
theorem W0Valid.snoc_quiet {sc : ℝ} (hsc : 0 < sc) (hf : W0Quiet f) (h : W0Valid sc l) :
    W0Valid sc (l ++ [f]) :=
  h.snoc (h.now.snoc_quiet hf.toW0QuietW) (h.early.snoc_quiet hsc hf.toW0QuietW)
    (h.epi.snoc_quiet hf)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's memory accesses

`memRow_wg0` (`MemRow.Wg0`): from the shape table (`Wg0/Ev.lean`, through `wg0_at`), case by
site; the shared address words are workspace offsets by `Wg0/Addr.lean`, the valid-mask slot is
the block's (`Ref`'s `LoopOk`).

The consumers' facts: `wg0_mem_region` (each shared access lies in `tokenValid`, `pExchange`,
`rowMax` or `dequant 1` of the lane's CTA; the LSE store is its global word) and
`wg0_mem_noMbar` (no access of the lane covers a byte of the mbarriers: the wg0 part of
`bytes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MemRow.Wg0`**. -/
theorem memRow_wg0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Wg0 P L X := by
  intro g k e _ he hat hm
  obtain ⟨hw4, hr⟩ := hat
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw4
  obtain ⟨d, hR, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (Wg0.memEvent_noUb hm) hr
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc
  subst hpc
  cases s
  case vm =>
    obtain ⟨r, ⟨-, -, -, -, -, hv, -⟩, -⟩ := hc
    obtain ⟨a, bs, hk, hw⟩ := Wg0.rdAt_ws hm hE (Wg0.vm_loc hp ht (d := ⟨.vm, el, a0, l0, l1, cnt,
      bi, vs, pv, sl, ps, vt⟩) hv (Nat.mod_lt _ (by decide)))
    exact .inr (.inl ⟨a, bs, hk, .inl ⟨rfl, r % 4, Nat.mod_lt _ (by decide), hw⟩⟩)
  case pld k =>
    obtain ⟨hel, hE⟩ := hE
    obtain ⟨a, bs, hk, hw⟩ := Wg0.rdAt_ws hm hE (Wg0.r17_loc hp ht k.isLt)
    exact .inr (.inl ⟨a, bs, hk, .inr (.inl ⟨k.val, k.isLt, el, hel, rfl, hw⟩)⟩)
  case mld | eld =>
    obtain ⟨a, bs, hk, hw⟩ := Wg0.rdAt_ws hm hE (Wg0.r14_loc hp ht)
    exact .inr (.inl ⟨a, bs, hk, .inr (.inr ⟨by simp [Wg0.Site.pc], hw⟩)⟩)
  case pst k =>
    obtain ⟨a, bs, hk, hw⟩ := Wg0.wrAt_ws hm hE (Wg0.pst_loc hp ht k)
    exact .inr (.inr (.inl ⟨a, bs, hk, .inl ⟨k.val, k.isLt, rfl, hw⟩⟩))
  case mst | est =>
    obtain ⟨a, bs, hk, hw⟩ := Wg0.wrAt_ws hm hE (Wg0.r13_loc hp ht)
    exact .inr (.inr (.inl ⟨a, bs, hk, .inr (.inl ⟨by simp [Wg0.Site.pc], hw⟩)⟩))
  case ost k =>
    obtain ⟨hel, hE⟩ := hE
    obtain ⟨a, bs, hk, hw⟩ := Wg0.wrAt_ws hm hE (Wg0.r16_loc hp ht k.isLt)
    exact .inr (.inr (.inl ⟨a, bs, hk, .inr (.inr ⟨k.val, k.isLt, el, hel, rfl, hw⟩)⟩))
  case lse =>
    rcases hE with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hf⟩
    · refine .inr (.inr (.inr ⟨a, bs, hk, .inl ⟨rfl, ?_, hs⟩⟩))
      rw [hl, Wg0.lseAddr_eq hp]
      simp only [W, BitVec.toNat_ofNat]
      rfl
    · exact absurd hf (Wg0.memEvent_noUb hm f)
  case ost2 c j =>
    obtain ⟨hel, hE⟩ := hE
    rcases hE with ⟨a, bs, hk, hl, hs⟩ | ⟨f, hf⟩
    · refine .inr (.inr (.inr ⟨a, bs, hk, .inr ⟨c.val, c.isLt, j.val, j.isLt, el, hel, rfl, ?_,
        hs⟩⟩))
      have e := Wg0.stW_eq hp ht j.isLt
      have ho : Wg0.ost2Off c = MemRow.wg0OutOff c.val := rfl
      simp only [tidOf] at e
      rw [hl, e, ho]
      simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]
      omega
    · exact absurd hf (Wg0.memEvent_noUb hm f)
  all_goals
    rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
    simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv] at hE ⊢

/-- **Each access lies in an allocated region**: a memory event of a lane of warpgroup 0 is a
non-coherent read, the LSE's global write at its word, or a shared read or write lying in
`tokenValid`, `pExchange`, `rowMax` or (the staging stores) `dequant 1` of the lane's CTA. -/
theorem wg0_mem_region (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hat : MbarRow.Wg0At L g e.pc) (hm : MemRow.MemEvent e) :
    (∃ a bs, e.kind = .nc a bs) ∨ (∃ a bs, e.kind = .wr a bs ∧ MemRow.Wg0Lse P L g e.pc a) ∨
      ∃ (a : Acc) (r : Region), ((∃ bs, e.kind = .rd a bs) ∨ ∃ bs, e.kind = .wr a bs) ∧
      ((r = .tokenValid ∨ r = .pExchange ∨ r = .rowMax) ∨ r = .dequant 1) ∧
      MemRow.SharedIn L (g / L.block) r a := by
  have hw := hat.1
  rcases memRow_wg0 hp hX hFw hg he hat hm with h | ⟨a, bs, hk, h⟩ | ⟨a, bs, hk, h⟩ |
    ⟨a, bs, hk, h | h⟩
  · exact .inl h
  · rcases MemRow.wg0Rd_in hw h with h | h | h
    · exact .inr (.inr ⟨a, _, .inl ⟨bs, hk⟩, .inl (.inl rfl), h⟩)
    · exact .inr (.inr ⟨a, _, .inl ⟨bs, hk⟩, .inl (.inr (.inl rfl)), h⟩)
    · exact .inr (.inr ⟨a, _, .inl ⟨bs, hk⟩, .inl (.inr (.inr rfl)), h⟩)
  · rcases MemRow.wg0Wr_in hw h with h | h
    · exact .inr (.inr ⟨a, _, .inr ⟨bs, hk⟩, .inl (.inr (.inl rfl)), h⟩)
    · exact .inr (.inr ⟨a, _, .inr ⟨bs, hk⟩, .inl (.inr (.inr rfl)), h⟩)
  · exact .inr (.inl ⟨a, bs, hk, h⟩)
  · exact .inr (.inr ⟨a, _, .inr ⟨bs, hk⟩, .inr rfl, MemRow.wg0Stage_in hw h⟩)

/-- **No access covers an mbarrier's bytes** (the warpgroup-0 part of `bytes`): a memory event
of a lane of warpgroup 0 is a non-coherent read, a global write, or a shared access ending at or
below the first mbarrier of the lane's CTA. -/
theorem wg0_mem_noMbar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hat : MbarRow.Wg0At L g e.pc) (hm : MemRow.MemEvent e) :
    (∃ a bs, e.kind = .nc a bs) ∨ (∃ a bs, e.kind = .wr a bs ∧ a.loc.space = .global) ∨
      ∃ a : Acc, ((∃ bs, e.kind = .rd a bs) ∨ ∃ bs, e.kind = .wr a bs) ∧ a.loc.space = .shared ∧
      a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
        a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  rcases wg0_mem_region hp hX hFw hg he hat hm with h | ⟨a, bs, hk, -, hl, -⟩ |
    ⟨a, r, hk, hr | rfl, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨a, bs, hk, by rw [hl]⟩)
  · exact .inr (.inr ⟨a, hk, MemRow.sharedIn_below h hr⟩)
  · obtain ⟨hs, hc, hlo, hhi⟩ := h
    refine .inr (.inr ⟨a, hk, hs, hc, by omega, ?_⟩)
    simp only [Region.lo, Region.size] at hhi ⊢
    omega

/-- **The source of an output TMA store**: a tensor store of a lane of warpgroup 0 is chunk `c`'s
(pcs 1358, 1516, 1673, 1831), reads from `65536 + 16384 w + wg0OutOff c` of the lane's CTA
(`w` the lane's warp) and writes through the O map (`Pre.mapOBind`). -/
theorem wg0_tensorStore_src (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.Wg0At L g e.pc) {a : Nat} {s : TensorStore.Spec}
    (hk : e.kind = .tensorStore a s) :
    ∃ c < 4, e.pc = [1358, 1516, 1673, 1831].getD c 0 ∧
      s.sharedBase =
        wsLoc L (g / L.block) (65536 + 16384 * MbarRow.warp L g + MemRow.wg0OutOff c) ∧
      (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨3, mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass⟩ := by
  obtain ⟨hw4, hr⟩ := hat
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw4
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hr
  obtain ⟨st, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hpc hk
  cases st
  case otma c =>
    rcases hE with ⟨a', s', hk', hs', ha, d, hmap, hd, -⟩ | ⟨f, hf⟩
    · cases hk'
      refine ⟨c.val, c.isLt, by fin_cases c <;> rfl, by rw [hs', Wg0.otma_loc hp ht c]; rfl, ?_⟩
      have hr := hp.param1Range
      have ha' : a = P.param1Base + 512 := by
        rw [ha, W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [ha', hp.mapOBind, Option.some.injEq] at hmap
      rw [hd, hmap]
    · cases hf
  all_goals simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv, RdAt, WrAt,
    GenWrAt, GWrAt] at hE

/-- **The source bytes of an output TMA store**: chunk `c`'s store of a lane of warpgroup 0 reads
slot `(x, y, z)` (column, row, byte) from the byte
`128 y + 16 ((x / 8) ^^^ y % 8) + 2 (x % 8) + z` of its 8192-byte tile at
`65536 + 16384 w + wg0OutOff c` (`w` the lane's warp), the place of the staging store `x / 8`,
element `(2 (x % 8) + z) / 4` of thread `64 w + y` (`MemRow.Wg0Stage`). -/
theorem wg0_store_readEq (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.Wg0At L g e.pc) {a : Nat} {s : TensorStore.Spec}
    (hk : e.kind = .tensorStore a s) :
    ∃ c < 4, e.pc = [1358, 1516, 1673, 1831].getD c 0 ∧ ∀ x y z, x < 64 → y < 64 → z < 2 →
      TensorStore.readLoc s x y z = some (wsLoc L (g / L.block) (65536 + 16384 *
        MbarRow.warp L g + MemRow.wg0OutOff c +
        (128 * y + 16 * ((x / 8) ^^^ (y % 8)) + 2 * (x % 8) + z))) := by
  obtain ⟨hw4, hr⟩ := hat
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw4
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hr
  obtain ⟨st, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hpc hk
  cases st
  case otma c =>
    rcases hE with ⟨a', s', hk', hs', ha, dd, hdd, hde, -⟩ | ⟨f, hf⟩
    · cases hk'
      have hW : (W (P.param1Base + 512)).toNat = P.param1Base + 512 :=
        Nat.mod_eq_of_lt (by have := hp.param1Range; omega)
      rw [ha, hW, hp.mapOBind, Option.some.injEq] at hdd
      have hsb : s.sharedBase =
          wsLoc L (g / L.block) (65536 + 16384 * MbarRow.warp L g + MemRow.wg0OutOff c) := by
        rw [hs', Wg0.otma_loc hp ht c]
        rfl
      have hal : s.sharedBase.addr % 1024 = 0 := by
        have h1 := hp.sharedAlignment
        have h2 : MemRow.wg0OutOff c % 1024 = 0 := by fin_cases c <;> decide
        rw [hsb]
        simp only [wsLoc, hp.sharedBase]
        omega
      have hd : (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
          ⟨3, mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass⟩ := by
        rw [hde]
        exact hdd.symm
      refine ⟨c.val, c.isLt, by fin_cases c <;> rfl, fun x y z hx hy hz => ?_⟩
      obtain ⟨slot, h1, h2, h3, hsl⟩ := outDesc_slot hd hx hy hz
      have hl := outBox_sharedLoc_eq hd hal slot
      simp only [TensorStore.readLoc, hsl, Option.map_some, Option.some.injEq]
      rw [hl, h1, h2, h3]
      simp only [hsb, wsLoc, Loc.mk.injEq, true_and]
      omega
    · cases hf
  all_goals simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv, RdAt, WrAt,
    GenWrAt, GWrAt] at hE

/-- **The source bytes of an output TMA store**: chunk `c`'s store of a lane of warpgroup 0 reads
each slot from byte `y` of element `el` of the 16-byte chunk `k ^^^ h % 8` of row `h` of its
8192-byte tile at `65536 + 16384 w + wg0OutOff c` (`w` the lane's warp), the place of the
staging store `k`, element `el` of thread `64 w + h` (`MemRow.Wg0Stage`). -/
theorem wg0_tensorStore_slot (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.Wg0At L g e.pc) {a : Nat} {s : TensorStore.Spec}
    (hk : e.kind = .tensorStore a s) :
    ∃ c < 4, e.pc = [1358, 1516, 1673, 1831].getD c 0 ∧ ∀ slot, ∃ h < 64, ∃ k < 8, ∃ el < 4,
      ∃ y < 4, s.sharedLoc slot = wsLoc L (g / L.block) (65536 + 16384 * MbarRow.warp L g +
        MemRow.wg0OutOff c + (128 * h + 16 * (k ^^^ h % 8) + 4 * el + y)) := by
  obtain ⟨hw4, hr⟩ := hat
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw4
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hr
  obtain ⟨st, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hpc hk
  cases st
  case otma c =>
    rcases hE with ⟨a', s', hk', hs', ha, dd, hdd, hde, -⟩ | ⟨f, hf⟩
    · cases hk'
      have hW : (W (P.param1Base + 512)).toNat = P.param1Base + 512 :=
        Nat.mod_eq_of_lt (by have := hp.param1Range; omega)
      rw [ha, hW, hp.mapOBind, Option.some.injEq] at hdd
      have hsb : s.sharedBase =
          wsLoc L (g / L.block) (65536 + 16384 * MbarRow.warp L g + MemRow.wg0OutOff c) := by
        rw [hs', Wg0.otma_loc hp ht c]
        rfl
      have hal : s.sharedBase.addr % 1024 = 0 := by
        have h1 := hp.sharedAlignment
        have h2 : MemRow.wg0OutOff c % 1024 = 0 := by fin_cases c <;> decide
        rw [hsb]
        simp only [wsLoc, hp.sharedBase]
        omega
      have hd : (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
          ⟨3, mapO P.outBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.oClass⟩ := by
        rw [hde]
        exact hdd.symm
      refine ⟨c.val, c.isLt, by fin_cases c <;> rfl, fun slot => ?_⟩
      obtain ⟨h, hh, k, hk8, el, hel, y, hy, hl⟩ := outBox_sharedLoc hd hal slot
      refine ⟨h, hh, k, hk8, el, hel, y, hy, ?_⟩
      rw [hl]
      simp only [hsb, wsLoc, Loc.mk.injEq, true_and]
      omega
    · cases hf
  all_goals simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv, RdAt, WrAt,
    GenWrAt, GWrAt] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A block's end names its rescale arm

A lane of warpgroup 0 at its arrival on `soReady` (pc 1122) of block `r` was, 18 events before it,
at the vote's successor with the arm skipped, or 36 events before it at the vote with the arm run
(the block is not the first and the vote is true): the machine's sites are visited in a fixed
order (`Wg0.pred_fpx` to `Wg0.pred_ost0`), 16 probability stores, the arm's `rsf`, the four
chunks' load, wait, store, wait, `rsfb`, `fpx`. No site on the way fires an arrival: so the arm's
stores (`wg0_arm`: chunk `c`'s at `ia - 16 + 4 c`) have the arrival's counts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

private theorem site_arrS (s : Wg0.Site) (h : s.pc = 1122) : s = .arrS := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- The event of a state: its kind (not undefined behaviour) and pc. -/
private theorem evk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {t : Nat} {d : Wg0.Control.D} {n : Cls → Nat}
    {e : Event} (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (he : X.get (y, t) = some e) (hr : 103 ≤ d.site.pc ∧ d.site.pc < 1842) :
    Wg0.EvK P L y (warpW L y) d e ∧ (∀ f, e.kind ≠ .ub f) ∧ e.pc = d.site.pc := by
  have hub := noUb_kind hnu he
  obtain ⟨σ, hσ', hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ'
  cases hσ'
  have hpc' : e.pc = d.site.pc := hpc
  obtain ⟨d', n', h, -, hE, -⟩ := wg0_state hJ hi hev hpc (by omega)
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨hE.2, hub, hpc'⟩

/-- **A step back**: the state before a state of warpgroup 0 that is not the first. -/
private theorem back (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4)
    (hy : y < L.threads) {t : Nat} {d : Wg0.Control.D} {n : Cls → Nat}
    (ht : t ≤ (X.tr y).length)
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hne : d.site ≠ .smr) :
    ∃ (t' : Nat) (d' : Wg0.Control.D) (n' : Cls → Nat) (e : Event), t = t' + 1 ∧
      X.get (y, t') = some e ∧
      threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
      Wg0.Control.succ P L y (warpW L y) d' e = some (some d) := by
  rcases wg0_pred hFw hnu hw hy ht hσ with ⟨t', ht', d', n', e, he, hs', hS⟩ | hs
  · exact ⟨t', d', n', e, ht', he, hs', hS⟩
  · exact absurd hs hne

/-- A step back off a site of the sequence below `17` leaves the arrivals unchanged. -/
private theorem back_arr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {t' : Nat} {d' : Wg0.Control.D} {n' : Cls → Nat}
    {e : Event} {p : Nat} (he : X.get (y, t') = some e)
    (hσ : threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')))
    (ho : Wg0.ppos d' = some p) (hp17 : p ≠ 17) :
    ∀ l, arrivals l ((X.tr y).take (t' + 1)) = arrivals l ((X.tr y).take t') := by
  obtain ⟨hE, hub, -⟩ := evk hp hX hFw hnu hσ he (Wg0.ppos_pc ho)
  intro l
  unfold arrivals
  have hget : (X.tr y)[t']? = some e := he
  rw [List.take_add_one, hget, Option.toList_some, List.countP_append]
  have hn : arrivesOn l e = false := by
    have := Wg0.ppos_noArr ho hp17 hE
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp only [arrivesOn, sourceArrive]
    rename_i m' tx' n' rel' sc'
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact this _ tx' n' rel' sc' rfl
  simp [hn]


/-- The element of a probability store is below four. -/
private theorem ost_el (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {t : Nat} {d : Wg0.Control.D} {n : Cls → Nat}
    {e : Event} {k : Fin 4}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (he : X.get (y, t) = some e) (hs : d.site = .ost k) : d.el < 4 := by
  obtain ⟨hE, -, -⟩ := evk hp hX hFw hnu hσ he (by rw [hs]; fin_cases k <;> decide)
  simp only [Wg0.EvK, hs] at hE
  exact hE.1

/-- **Back through the probability stores**: from the state at `ost k`, element `el`, the state
`4 k + el` events earlier is at `ost 0`, element `0`, with no arrival between. -/
private theorem back_ost (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hy : y < L.threads) :
    ∀ (q : Nat) {t : Nat} {d : Wg0.Control.D} {n : Cls → Nat} {k : Fin 4},
    t < (X.tr y).length →
    threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)) →
    d.site = .ost k → d.el < 4 → 4 * k.val + d.el = q →
    ∃ (d0 : Wg0.Control.D) (n0 : Cls → Nat), q ≤ t ∧
      threadStateAt P L X y (t - q) = some (some (.inr ⟨.inl .wg0, d0⟩, n0)) ∧
      d0.site = .ost 0 ∧ d0.el = 0 ∧ Wg0.ArmSame d d0 ∧
      ∀ l, arrivals l ((X.tr y).take (t - q)) = arrivals l ((X.tr y).take t) := by
  intro q
  induction q with
  | zero =>
    intro t d n k ht hσ hs hel hq
    have hk : k = 0 := by
      apply Fin.ext
      omega
    subst hk
    exact ⟨d, n, by omega, by simpa using hσ, hs, by omega, ⟨rfl, rfl⟩, fun _ => rfl⟩
  | succ q ih =>
    intro t d n k ht hσ hs hel hq
    obtain ⟨t', d', n', e, htt, he, hσ', hS⟩ := back hFw hnu hw hy ht.le hσ (by rw [hs]; simp)
    subst htt
    by_cases h0 : 0 < d.el
    · obtain ⟨hs', hel', hsm⟩ := Wg0.pred_ostEl hS hs h0
      have hel4 : d'.el < 4 := ost_el hp hX hFw hnu hσ' he hs'
      obtain ⟨d0, n0, hle, hσ0, hs0, he0, hsm0, hA⟩ :=
        ih (by omega) hσ' hs' hel4 (by omega)
      have hpp : Wg0.ppos d' = some (4 * k.val + min d'.el 3) := by simp [Wg0.ppos, hs']
      have hA' := back_arr hp hX hFw hnu he hσ' hpp (by omega)
      refine ⟨d0, n0, by omega, ?_, hs0, he0, ⟨hsm.1.trans hsm0.1, hsm.2.trans hsm0.2⟩, fun l => ?_⟩
      · rwa [show t' + 1 - (q + 1) = t' - q by omega]
      · rw [show t' + 1 - (q + 1) = t' - q by omega, hA l, hA' l]
    · have hel0 : d.el = 0 := by omega
      have hk1 : 1 ≤ k.val := by omega
      obtain ⟨k', hk', hs', hge, hsm1⟩ : ∃ k' : Fin 4, k'.val + 1 = k.val ∧ d'.site = .ost k' ∧
          3 ≤ d'.el ∧ Wg0.ArmSame d d' := by
        fin_cases k
        · simp at hq
          omega
        · exact ⟨0, rfl, Wg0.pred_ost1 hS hs hel0⟩
        · exact ⟨1, rfl, Wg0.pred_ost2 hS hs hel0⟩
        · exact ⟨2, rfl, Wg0.pred_ost3 hS hs hel0⟩
      have hel4 : d'.el < 4 := ost_el hp hX hFw hnu hσ' he hs'
      obtain ⟨d0, n0, hle, hσ0, hs0, he0, hsm0, hA⟩ :=
        ih (by omega) hσ' hs' hel4 (by omega)
      have hpp : Wg0.ppos d' = some (4 * k'.val + min d'.el 3) := by simp [Wg0.ppos, hs']
      have hA' := back_arr hp hX hFw hnu he hσ' hpp (by omega)
      refine ⟨d0, n0, by omega, ?_, hs0, he0, ⟨hsm1.1.trans hsm0.1, hsm1.2.trans hsm0.2⟩,
        fun l => ?_⟩
      · rwa [show t' + 1 - (q + 1) = t' - q by omega]
      · rw [show t' + 1 - (q + 1) = t' - q by omega, hA l, hA' l]


/-- **Back through a chunk of the arm**: from the state at `rstw c`, the store (`t - 1`), the wait
and the load, three events earlier at `rld c`; no arrival on the way. -/
private theorem back_chunk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hy : y < L.threads) {ia t : Nat}
    {d : Wg0.Control.D} {n : Cls → Nat} {c : Fin 4} (hlt : t < (X.tr y).length)
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hs : d.site = .rstw c)
    (hA : ∀ l, arrivals l ((X.tr y).take t) = arrivals l ((X.tr y).take ia)) :
    ∃ (d3 : Wg0.Control.D) (n3 : Cls → Nat), 3 ≤ t ∧
      threadStateAt P L X y (t - 3) = some (some (.inr ⟨.inl .wg0, d3⟩, n3)) ∧
      d3.site = .rld c ∧ Wg0.ArmSame d d3 ∧
      (∃ a vals sh, X.get (y, t - 1) = some ⟨[814, 915, 1016, 1117].getD c.val 0,
        .tc (.st a vals sh)⟩) ∧
      (∀ l, arrivals l ((X.tr y).take (t - 1)) = arrivals l ((X.tr y).take ia)) ∧
      ∀ l, arrivals l ((X.tr y).take (t - 3)) = arrivals l ((X.tr y).take ia) := by
  obtain ⟨t1, d1, n1, e1, rfl, he1, hσ1, hS1⟩ := back hFw hnu hw hy hlt.le hσ (by rw [hs]; simp)
  obtain ⟨hs1, hsm1⟩ := Wg0.pred_rstw hS1 hs
  have hr1 : 103 ≤ d1.site.pc ∧ d1.site.pc < 1842 := by
    rw [hs1]; fin_cases c <;> decide
  obtain ⟨hE1, hub1, hpc1⟩ := evk hp hX hFw hnu hσ1 he1 hr1
  have hpp1 : Wg0.ppos d1 = some 16 := by simp [Wg0.ppos, hs1]
  have hA1 := back_arr hp hX hFw hnu he1 hσ1 hpp1 (by omega)
  have hA1' : ∀ l, arrivals l ((X.tr y).take t1) = arrivals l ((X.tr y).take ia) :=
    fun l => (hA1 l).symm.trans (hA l)
  obtain ⟨t2, d2, n2, e2, rfl, he2, hσ2, hS2⟩ :=
    back hFw hnu hw hy (by omega) hσ1 (by rw [hs1]; simp)
  obtain ⟨hs2, hsm2⟩ := Wg0.pred_rst hS2 hs1
  have hr2 : 103 ≤ d2.site.pc ∧ d2.site.pc < 1842 := by
    rw [hs2]; fin_cases c <;> decide
  have hpp2 : Wg0.ppos d2 = some 16 := by simp [Wg0.ppos, hs2]
  have hA2 := back_arr hp hX hFw hnu he2 hσ2 hpp2 (by omega)
  have hA2' : ∀ l, arrivals l ((X.tr y).take t2) = arrivals l ((X.tr y).take ia) :=
    fun l => (hA2 l).symm.trans (hA1' l)
  obtain ⟨t3, d3, n3, e3, rfl, he3, hσ3, hS3⟩ :=
    back hFw hnu hw hy (by omega) hσ2 (by rw [hs2]; simp)
  obtain ⟨hs3, hsm3⟩ := Wg0.pred_rldw hS3 hs2
  have hpp3 : Wg0.ppos d3 = some 16 := by simp [Wg0.ppos, hs3]
  have hA3 := back_arr hp hX hFw hnu he3 hσ3 hpp3 (by omega)
  have hA3' : ∀ l, arrivals l ((X.tr y).take t3) = arrivals l ((X.tr y).take ia) :=
    fun l => (hA3 l).symm.trans (hA2' l)
  refine ⟨d3, n3, by omega, ?_, hs3, ⟨hsm1.1.trans (hsm2.1.trans hsm3.1),
    hsm1.2.trans (hsm2.2.trans hsm3.2)⟩, ?_, ?_, ?_⟩
  · rwa [show t3 + 1 + 1 + 1 - 3 = t3 by omega]
  · obtain ⟨pc, kd⟩ := e1
    simp only [Wg0.EvK, hs1] at hE1
    rcases hE1 with ⟨vals, hk⟩ | ⟨f, hf⟩
    · simp only at hk hpc1
      refine ⟨64 * c.val, vals, .s32x32b, ?_⟩
      rw [show t3 + 1 + 1 + 1 - 1 = t3 + 1 + 1 by omega, he1, hk, hpc1, hs1]
      rfl
    · exact absurd hf (hub1 f)
  · intro l
    rw [show t3 + 1 + 1 + 1 - 1 = t3 + 1 + 1 by omega]
    exact hA1' l
  · intro l
    rw [show t3 + 1 + 1 + 1 - 3 = t3 by omega]
    exact hA3' l


/-- **A step back keeping the arrivals**: the step off a site of the sequence below `17`. -/
private theorem back16 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hy : y < L.threads) {ia t : Nat}
    {d : Wg0.Control.D} {n : Cls → Nat} (hlt : t < (X.tr y).length)
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hne : d.site ≠ .smr)
    (hpd : ∀ (d0 : Wg0.Control.D) (e0 : Event),
      Wg0.Control.succ P L y (warpW L y) d0 e0 = some (some d) →
        ∃ p, Wg0.ppos d0 = some p ∧ p ≠ 17)
    (hA : ∀ l, arrivals l ((X.tr y).take t) = arrivals l ((X.tr y).take ia)) :
    ∃ (t' : Nat) (d' : Wg0.Control.D) (n' : Cls → Nat) (e : Event), t = t' + 1 ∧
      X.get (y, t') = some e ∧
      threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
      Wg0.Control.succ P L y (warpW L y) d' e = some (some d) ∧
      ∀ l, arrivals l ((X.tr y).take t') = arrivals l ((X.tr y).take ia) := by
  obtain ⟨t', d', n', e, ht, he, hσ', hS⟩ := back hFw hnu hw hy hlt.le hσ hne
  obtain ⟨p, hp1, hp2⟩ := hpd d' e hS
  have := back_arr hp hX hFw hnu he hσ' hp1 hp2
  refine ⟨t', d', n', e, ht, he, hσ', hS, fun l => ?_⟩
  rw [← ht] at this
  exact (this l).symm.trans (hA l)

/-- **Back to the vote** from the first probability store. -/
private theorem back_vote (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hy : y < L.threads) {t : Nat}
    {d : Wg0.Control.D} {n : Cls → Nat} (hlt : t < (X.tr y).length)
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hs : d.site = .ost 0) (hel : d.el = 0) :
    ∃ t' q mm a r, t = t' + 1 ∧ X.get (y, t') = some ⟨578, .voteMode q mm a r⟩ ∧ d.vt = r := by
  obtain ⟨t', d', n', e, rfl, he, hσ', hS⟩ := back hFw hnu hw hy hlt.le hσ (by rw [hs]; simp)
  obtain ⟨hs', hvt, -⟩ := Wg0.pred_ost0 hS hs hel
  obtain ⟨hE, hub, hpc⟩ := evk hp hX hFw hnu hσ' he (by rw [hs']; decide)
  simp only [Wg0.EvK, hs'] at hE
  rcases hE with ⟨a, r, hk⟩ | ⟨f, hf⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hk hpc
    subst hk
    rw [hs'] at hpc
    exact ⟨t', _, _, a, r, rfl, by rw [he, hpc]; rfl, hvt _ _ _ _ rfl⟩
  · exact absurd hf (hub f)

/-- **A block's end names its rescale arm.** At the arrival on `soReady` at `ia` of block `r`
(the lane's arrivals there are the uses before `r`), the vote is 18 events before it and the arm
was skipped (the block is the first or the vote is false), or the vote is 36 events before it,
true, the block is not the first, and the four stores (chunk `c`'s at `ia - 16 + 4 c`) lie
between with the arrival's counts. -/
theorem wg0_arm (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) {ia tx cnt : Nat} {l : Loc}
    {rel : Bool} {sc : MbarScope}
    (he : X.get (y, ia) = some ⟨1122, .arrive l tx cnt rel sc⟩) :
    ∃ r, (∀ j : Fin 2, arrivals (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take ia) =
        ringUses 2 j r) ∧
      ((18 ≤ ia ∧ ∃ q mm a res, X.get (y, ia - 18) = some ⟨578, .voteMode q mm a res⟩ ∧
          (r = 0 ∨ res = false) ∧
          ∀ l', arrivals l' ((X.tr y).take (ia - 18)) = arrivals l' ((X.tr y).take ia)) ∨
       (36 ≤ ia ∧ 1 ≤ r ∧ (∃ q mm a, X.get (y, ia - 36) = some ⟨578, .voteMode q mm a true⟩) ∧
        ∀ c : Fin 4, ∃ a vals sh, X.get (y, ia - 16 + 4 * c.val) =
            some ⟨[814, 915, 1016, 1117].getD c.val 0, .tc (.st a vals sh)⟩ ∧
          ∀ l', arrivals l' ((X.tr y).take (ia - 16 + 4 * c.val)) =
            arrivals l' ((X.tr y).take ia))) := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX he
  have hil : ia < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  have hr : 103 ≤ 1122 ∧ (1122 : Nat) < 1842 := by omega
  have hub : ∀ f, (⟨1122, .arrive l tx cnt rel sc⟩ : Event).kind ≠ .ub f := fun _ h => by
    cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hRn, -, -⟩ := wg0_state hJ hi hev hpc hr
  have hs : d.site = .arrS := site_arrS _ hpc.symm
  have hR := hRn (state_ub hX hσ he)
  rw [show (fun c => n (.wg0 c)) = fun c => ((X.tr y).take ia).countP (Wg0.cls c) from
    funext fun c => state_count hσ (.wg0 c)] at hR
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  simp only [Wg0.RefCore, hs, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hc
  obtain ⟨r, ⟨-, hRo, hrR, hbi, -⟩, hq, ha⟩ := hc
  simp only [Wg0.Control.D.words] at hbi hRo hrR
  have harr : ∀ j : Fin 2, arrivals (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take ia) =
      ringUses 2 j r := fun j =>
    (wg0_arrivals hp hX hFw hw _ _).trans ((ha _).trans (Wg0.arr_so hp _ _ _ _))
  have hbr : scmpi .eq .b d.bi 1 = decide (r = 0) := by
    rw [hbi, scmpi_eq_b_W (n := 1) (by omega) (by omega) (by omega)]
    simp only [Int.toNat_one, decide_eq_decide]
    omega
  refine ⟨r, harr, ?_⟩
  obtain ⟨t1, d1, n1, e1, ht1, he1, hσ1, hS1⟩ := back hFw hnu hw hy hil.le hσ (by rw [hs]; simp)
  obtain ⟨hs1, hsm1⟩ := Wg0.pred_arrS_same hS1 hs
  have hpp1 : Wg0.ppos d1 = some 16 := by simp [Wg0.ppos, hs1]
  have hA1 := back_arr hp hX hFw hnu he1 hσ1 hpp1 (by omega)
  have hA1' : ∀ l, arrivals l ((X.tr y).take t1) = arrivals l ((X.tr y).take ia) := fun l => by
    rw [ht1]; exact (hA1 l).symm
  obtain ⟨t2, d2, n2, e2, ht2, he2, hσ2, hS2⟩ :=
    back hFw hnu hw hy (by omega) hσ1 (by rw [hs1]; simp)
  obtain ⟨hpre, hsm2⟩ := Wg0.pred_fpx hS2 hs1
  have hb2 : d.bi = d2.bi := hsm1.2.trans hsm2.2
  have hv2 : d.vt = d2.vt := hsm1.1.trans hsm2.1
  rcases hpre with hrsfb | ⟨hos, hge, hcond⟩
  · subst ht2
    have hpp2 : Wg0.ppos d2 = some 16 := by simp [Wg0.ppos, hrsfb]
    have hA2 : ∀ l, arrivals l ((X.tr y).take t2) = arrivals l ((X.tr y).take ia) := fun l =>
      ((back_arr hp hX hFw hnu he2 hσ2 hpp2 (by omega)) l).symm.trans (hA1' l)
    have hp16 : ∀ {s : Wg0.Site} {d0 : Wg0.Control.D}, d0.site = s →
        (s = .rsfb ∨ s = .rstw 0 ∨ s = .rstw 1 ∨ s = .rstw 2 ∨ s = .rstw 3 ∨ s = .rsf) →
        Wg0.ppos d0 = some 16 ∧ (16 : Nat) ≠ 17 := fun h hs => by
      refine ⟨?_, by omega⟩
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Wg0.ppos, h]
    -- rsfb, the last chunk's store wait
    obtain ⟨t3, d3, n3, e3, ht3, he3, hσ3, hS3, hA3⟩ := back16 hp hX hFw hnu hw hy (by omega) hσ2
      (by rw [hrsfb]; simp) (fun d0 e0 h => ⟨16, (hp16 (Wg0.pred_rsfb h hrsfb).1
        (.inr (.inr (.inr (.inr (.inl rfl)))))).1, by omega⟩) (fun l => (hA2 l))
    obtain ⟨hs3, hsm3⟩ := Wg0.pred_rsfb hS3 hrsfb
    -- chunk 3
    obtain ⟨d4, n4, h4, hσ4, hs4, hsm4, ⟨a3, v3, sh3, hst3⟩, hAs3, hA4⟩ :=
      back_chunk hp hX hFw hnu hw hy (ia := ia) (by omega) hσ3 hs3 hA3
    obtain ⟨t5, d5, n5, e5, ht5, he5, hσ5, hS5, hA5⟩ := back16 hp hX hFw hnu hw hy (by omega) hσ4
      (by rw [hs4]; simp) (fun d0 e0 h => ⟨16, (hp16 (Wg0.pred_rld3 h hs4).1
        (.inr (.inr (.inr (.inl rfl))))).1, by omega⟩) hA4
    obtain ⟨hs5, hsm5⟩ := Wg0.pred_rld3 hS5 hs4
    -- chunk 2
    obtain ⟨d6, n6, h6, hσ6, hs6, hsm6, ⟨a2, v2, sh2, hst2⟩, hAs2, hA6⟩ :=
      back_chunk hp hX hFw hnu hw hy (ia := ia) (by omega) hσ5 hs5 hA5
    obtain ⟨t7, d7, n7, e7, ht7, he7, hσ7, hS7, hA7⟩ := back16 hp hX hFw hnu hw hy (by omega) hσ6
      (by rw [hs6]; simp) (fun d0 e0 h => ⟨16, (hp16 (Wg0.pred_rld2 h hs6).1
        (.inr (.inr (.inl rfl)))).1, by omega⟩) hA6
    obtain ⟨hs7, hsm7⟩ := Wg0.pred_rld2 hS7 hs6
    -- chunk 1
    obtain ⟨d8, n8, h8, hσ8, hs8, hsm8, ⟨a1, v1, sh1, hst1⟩, hAs1, hA8⟩ :=
      back_chunk hp hX hFw hnu hw hy (ia := ia) (by omega) hσ7 hs7 hA7
    obtain ⟨t9, d9, n9, e9, ht9, he9, hσ9, hS9, hA9⟩ := back16 hp hX hFw hnu hw hy (by omega) hσ8
      (by rw [hs8]; simp) (fun d0 e0 h => ⟨16, (hp16 (Wg0.pred_rld1 h hs8).1
        (.inr (.inl rfl))).1, by omega⟩) hA8
    obtain ⟨hs9, hsm9⟩ := Wg0.pred_rld1 hS9 hs8
    -- chunk 0
    obtain ⟨d10, n10, h10, hσ10, hs10, hsm10, ⟨a0, v0, sh0, hst0⟩, hAs0, hA10⟩ :=
      back_chunk hp hX hFw hnu hw hy (ia := ia) (by omega) hσ9 hs9 hA9
    obtain ⟨t11, d11, n11, e11, ht11, he11, hσ11, hS11, hA11⟩ := back16 hp hX hFw hnu hw hy
      (by omega) hσ10 (by rw [hs10]; simp) (fun d0 e0 h => ⟨16, (hp16 (Wg0.pred_rld0 h hs10).1
        (.inr (.inr (.inr (.inr (.inr rfl)))))).1, by omega⟩) hA10
    obtain ⟨hs11, hsm11⟩ := Wg0.pred_rld0 hS11 hs10
    obtain ⟨t12, d12, n12, e12, ht12, he12, hσ12, hS12, hA12⟩ := back16 hp hX hFw hnu hw hy
      (by omega) hσ11 (by rw [hs11]; simp) (fun d0 e0 h => ⟨4 * 3 + min d0.el 3, by
        simp [Wg0.ppos, (Wg0.pred_rsf h hs11).1], by omega⟩) hA11
    obtain ⟨hos, hge, hcond, hsm12⟩ := Wg0.pred_rsf hS12 hs11
    have hel4 := ost_el hp hX hFw hnu hσ12 he12 hos
    obtain ⟨d0, n0, hle, hσ0, hs0, he0, hsm0, -⟩ :=
      back_ost hp hX hFw hnu hw hy (4 * 3 + d12.el) (by omega) hσ12 hos hel4 rfl
    obtain ⟨t', q, mm, a, res, ht', hv, hvt⟩ :=
      back_vote hp hX hFw hnu hw hy (by omega) hσ0 hs0 he0
    have hall : Wg0.ArmSame d d12 :=
      hsm1.trans (hsm2.trans (hsm3.trans (hsm4.trans (hsm5.trans (hsm6.trans (hsm7.trans
        (hsm8.trans (hsm9.trans (hsm10.trans (hsm11.trans hsm12))))))))))
    have hvd : d.vt = res := hall.1.trans (hsm0.1.trans hvt)
    rw [← hall.2, ← hall.1, hbr] at hcond
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not,
      Bool.not_false] at hcond
    right
    refine ⟨by omega, by omega, ⟨q, mm, a, ?_⟩, ?_⟩
    · rw [show ia - 36 = t' by omega, hv, ← hvd, hcond.2]
    · intro c
      obtain ⟨cv, hcv⟩ := c
      interval_cases cv
      · refine ⟨a0, v0, sh0, ?_, ?_⟩
        · dsimp only
          rw [show ia - 16 + 4 * 0 = t9 - 1 by omega]
          exact hst0
        · dsimp only
          rw [show ia - 16 + 4 * 0 = t9 - 1 by omega]
          exact hAs0
      · refine ⟨a1, v1, sh1, ?_, ?_⟩
        · dsimp only
          rw [show ia - 16 + 4 * 1 = t7 - 1 by omega]
          exact hst1
        · dsimp only
          rw [show ia - 16 + 4 * 1 = t7 - 1 by omega]
          exact hAs1
      · refine ⟨a2, v2, sh2, ?_, ?_⟩
        · dsimp only
          rw [show ia - 16 + 4 * 2 = t5 - 1 by omega]
          exact hst2
        · dsimp only
          rw [show ia - 16 + 4 * 2 = t5 - 1 by omega]
          exact hAs2
      · refine ⟨a3, v3, sh3, ?_, ?_⟩
        · dsimp only
          rw [show ia - 16 + 4 * 3 = t3 - 1 by omega]
          exact hst3
        · dsimp only
          rw [show ia - 16 + 4 * 3 = t3 - 1 by omega]
          exact hAs3
  · have hel4 := ost_el hp hX hFw hnu hσ2 he2 hos
    have hpp2 : Wg0.ppos d2 = some (4 * 3 + min d2.el 3) := by simp [Wg0.ppos, hos]
    have hA2 := back_arr hp hX hFw hnu he2 hσ2 hpp2 (by omega)
    obtain ⟨d0, n0, hle, hσ0, hs0, he0, hsm0, hA0⟩ :=
      back_ost hp hX hFw hnu hw hy (4 * 3 + d2.el) (by omega) hσ2 hos hel4 rfl
    obtain ⟨t', q, mm, a, res, ht', hv, hvt⟩ :=
      back_vote hp hX hFw hnu hw hy (by omega) hσ0 hs0 he0
    left
    have hvA : ∀ l, arrivals l ((X.tr y).take (t' + 1)) = arrivals l ((X.tr y).take t') :=
      fun l => by
        have hget := hv
        change (X.tr y)[t']? = _ at hget
        simp [arrivals, List.take_add_one, hget, arrivesOn, sourceArrive]
    refine ⟨by omega, q, mm, a, res, ?_, ?_, fun l => ?_⟩
    · rw [show ia - 18 = t' by omega]
      exact hv
    · rw [← hb2, hbr] at hcond
      have hvd : d.vt = res := hv2.trans (hsm0.1.trans hvt)
      rw [← hv2] at hcond
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      rcases hcond with h | h
      · exact .inl h
      · exact .inr (hvd.symm.trans h)
    · have i1 : t' + 1 = t2 - (4 * 3 + d2.el) := ht'.symm
      have i2 : t2 + 1 = t1 := by omega
      rw [show ia - 18 = t' by omega, ← hvA l, i1, hA0 l, ← hA2 l, i2]
      exact hA1' l

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # What warpgroup 0's epilogue stores

The staging store `ost2 c j` writes four words of output chunk `c`, each the bf16 pair of two of
the accumulator words the chunk's load returned, times the factor
`w0Fac (w0ESum r l + p) sk m` (`w0EpiF`): from the statistics the loop carried (`m`, `l`, the
true maximum `r`, `CarryW`), the sink word (`InvSk`), the peer's row-sum word `p` and the words
of the chunk's load (`InvE`), all read as numbers over the trace only. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

/-- The element `q` of a staging store reads the register of its word. -/
private def OStoreOk (a : MemAccess) (c : Fin 4) (j : Nat) : Prop :=
  a.rule = some .threadAccess ∧ a.locSpace? = none ∧ a.kind = .store ∧
    (∀ q < 4, a.srcs[q]? = some (.reg (eStart c + 3 * (4 * j + q)))) ∧ a.elem.width = 32

private theorem ostc {pc j : Nat} {c : Fin 4} {a : MemAccess}
    (h : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hk : OStoreOk a c j := by
      refine ⟨rfl, rfl, rfl, fun q hq => ?_, rfl⟩
      match q, hq with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl) :
    ∃ a, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧ OStoreOk a c j := ⟨a, h, hk⟩

private def LStoreOk (a : MemAccess) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.srcs[0]? = some (.reg 1733) ∧ a.elem.width = 32

private theorem lse_code : ∃ a, kernel.code[1178]? = some ⟨none, .mem a⟩ ∧ LStoreOk a :=
  ⟨_, Shard2.code_store_14, rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩

private def EStoreOk (a : MemAccess) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.srcs[0]? = some (.reg 1727) ∧ a.elem.width = 32

private theorem est_code : ∃ a, kernel.code[1155]? = some ⟨none, .mem a⟩ ∧ EStoreOk a :=
  ⟨_, Shard2.code_store_13, rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩

private def MStoreOk (a : MemAccess) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.srcs[0]? = some (.reg 1109) ∧ a.elem.width = 32

private theorem mst_code : ∃ a, kernel.code[566]? = some ⟨none, .mem a⟩ ∧ MStoreOk a :=
  ⟨_, Shard1.code_store_8, rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem ostore_code (c : Fin 4) (j : Fin 8) :
    ∃ a, kernel.code[ost2Base c + j.val]? = some ⟨none, .mem a⟩ ∧ OStoreOk a c j.val := by
  fin_cases c <;> fin_cases j
  exacts [
    ostc (mla_code% 1331), ostc (mla_code% 1332), ostc (mla_code% 1333), ostc (mla_code% 1334),
    ostc (mla_code% 1335), ostc (mla_code% 1336), ostc (mla_code% 1337), ostc (mla_code% 1338),
    ostc (mla_code% 1491), ostc (mla_code% 1492), ostc (mla_code% 1493), ostc (mla_code% 1494),
    ostc (mla_code% 1495), ostc (mla_code% 1496), ostc (mla_code% 1497), ostc (mla_code% 1498),
    ostc (mla_code% 1649), ostc (mla_code% 1650), ostc (mla_code% 1651), ostc (mla_code% 1652),
    ostc (mla_code% 1653), ostc (mla_code% 1654), ostc (mla_code% 1655), ostc (mla_code% 1656),
    ostc (mla_code% 1806), ostc (mla_code% 1807), ostc (mla_code% 1808), ostc (mla_code% 1809),
    ostc (mla_code% 1810), ostc (mla_code% 1811), ostc (mla_code% 1812), ostc (mla_code% 1813)]

/-- **The state of a lane at an epilogue site** (`hs`: the site with the event's pc): the statistics
the finished blocks carried, the peer's word and the loads of the block in progress, the sink word,
and the facts of the site hold in the thread's registers. -/
private theorem epi_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hge : 103 ≤ e.pc)
    (hv : W0Valid P.scale ((X.tr g).take k)) {s : Site}
    (hs : ∀ s' : Site, s'.pc = e.pc → s' = s) (hin : innerSite s = true)
    (hear : earlyS s = false) :
    ∃ d : D, ∃ (t : TState) (ins : Instr) (o : Option TState), d.c.site = s ∧ d.ok = true ∧
      InvE ((X.tr g).take k) d ∧ InvSk ((X.tr g).take k) d ∧
      Rd d.b.m ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 : ℝ) ∧
      Rd d.b.l ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 : ℝ) ∧
      Rd d.b.mx (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1) ∧ Scal d.b.l ∧
      Holds t.regs (dF L d) ∧ t.sub = d.c.el ∧ d.c.el < Control.elems s ∧
      kernel.code[s.pc]? = some ins ∧ Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧
      InvW ((X.tr g).take k) d ∧ ∃ n : Cls → Nat,
        threadStateAt P L X g k = some (some (.inr ⟨.inl .wg0, d.c⟩, n)) := by
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ := followW hp hX hFw hw he hub (w0_scale_rd hp) hv k le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  obtain ⟨hIW, hOk, hCar, hVote, hIE, hSk⟩ := hI d rfl
  have hsite : d.c.site = s := hs _ hpc'.symm
  have hok : d.ok = true := hOk (by rw [hsite]; exact hin)
  obtain ⟨hm, hl, hmx, hsl⟩ := hCar hok (by rw [hsite]; exact hear)
  obtain ⟨-, hsub, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L d) at hF
  have hel : d.c.el < Control.elems d.c.site := hinv
  rw [hsite] at hel
  have h2 : (threadD P L g).pc (.inr ⟨.inl .wg0, d⟩, n) = s.pc := by
    change d.c.site.pc = _
    rw [hsite]
  rw [h2] at hcode hf
  exact ⟨d, t, ins, o, hsite, hok, hIE, hSk, hm, hl, hmx, hsl,
    ((holds_append _ _ _).mp hF).2, hsub, hel, hcode, hf, hIW, n, control_of_data hst⟩

end Wg0

open Wg0 Wg0.Data in
/-- **The words a lane of warpgroup 0 stages** (valid rows): the staging store `ost2 c j` writes
word `4 j + q` of output chunk `c` for some element `q < 4`: the bf16 pair of the accumulator words
`2 w` and `2 w + 1` times the factor `w0EpiF`. The statistics are those of the trace before the
store (`w0Carry`, `w0MxCarry`); the sink word, the peer's row-sum word (the last read at pc 1157)
and the words of the last load of the chunk read as numbers `sk`, `p`, `O i`; a row without a kept
column has no peer sum (`hrp`). -/
theorem w0_ost2_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) {c : Fin 4} {j : Fin 8} (hpc : e.pc = ost2Base c + j.val)
    (hv : W0Valid P.scale ((X.tr g).take k)) {p : ℝ} {sk : EReal} {O : Nat → ℝ}
    (hpe : Rd (w0EpiPe (w0Scan ((X.tr g).take k)).2) (p : EReal)) (hp0 : 0 ≤ p)
    (hsk : Rd (w0SkWord ((X.tr g).take k)) sk)
    (hrp : w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 = ⊥ → p = 0)
    (hlen : (w0EpiO (w0Scan ((X.tr g).take k)).2).length = 64)
    (hO : ∀ i < 64, Rd ((w0EpiO (w0Scan ((X.tr g).take k)).2).getD i (.pred false)) (O i)) :
    ∀ a bs, e.kind = .wr a bs → ∃ q < 4, a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
        (65536 + 16384 * (tidOf L g / 64) + 128 * (tidOf L g % 64) +
          16 * (j.val ^^^ tidOf L g % 8) + MemRow.wg0OutOff c.val + 4 * q) ∧
      bs = (Assumptions.bf16Pair
      (O (2 * (4 * j.val + q)) * w0EpiF P.scale ((X.tr g).take k) p sk)
      (O (2 * (4 * j.val + q) + 1) * w0EpiF P.scale ((X.tr g).take k) p sk)).toBytes := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hsite : ∀ s' : Site, s'.pc = e.pc → s' = .ost2 c j := fun s' h =>
    site_pc_ost2 (h.trans hpc)
  have hge : 103 ≤ e.pc := by
    rw [hpc]; fin_cases c <;> simp [ost2Base] <;> omega
  obtain ⟨d, t, ins, o, hds, hok, hIE, hSk, hm, hl, hmx, -, hF, hsub, hel, hcode, hf, -, n0,
      hctl⟩ := epi_at hp hX hFw hw he hub hge hv hsite (by simp [innerSite, onChain, isStart])
      (by simp [earlyS])
  obtain ⟨a', hc', hr', hl', hk', hsrc', hw'⟩ := ostore_code c j
  rw [show (Site.ost2 c j).pc = ost2Base c + j.val from rfl, hc'] at hcode
  cases hcode
  have hdF : dF L d = f_os c.val (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe
      d.b.o := by
    unfold dF
    simp only [hok, ↓reduceIte]
    unfold wF wcls
    rw [hds]
    rfl
  have hel4 : d.c.el < 4 := by
    simpa [Control.elems] using hel
  rw [hdF] at hF
  have hmem : eStart c + 3 * (4 * j.val + d.c.el) ∈ (f_os c.val (lookupD (f_car (scX L) d.b.m
      d.b.l d.b.mx d.b.sk)) d.b.pe d.b.o).map Prod.fst := by
    unfold f_os
    rw [List.map_append]
    exact List.mem_append_left _ (es_out_key c _ (by omega))
  have hreg := Data.holds_of_mem hF hmem
  rw [w0e_os_word c (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.pe d.b.o hm hl hmx (hSk.sk ▸ hsk)
    (hIE.pe ▸ hpe) (w0Carry_l_nonneg _ _) hp0 hrp (hIE.o ▸ hlen) (hIE.o ▸ hO)
    (4 * j.val + d.c.el) (by omega)] at hreg
  let packed := Assumptions.bf16Pair
    (O (2 * (4 * j.val + d.c.el)) * w0EpiF P.scale ((X.tr g).take k) p sk)
    (O (2 * (4 * j.val + d.c.el) + 1) * w0EpiF P.scale ((X.tr g).take k) p sk)
  change _ = some packed at hreg
  have hbytes : packed.bytes = a'.elem.width / 8 := by
    rw [hw']
    simp [packed, Assumptions.bf16Pair, Value.bytes, FloatFmt.bytes]
  have hsrc := hsrc' _ hel4
  have hstored : bs = packed.toBytes := by
    rw [eventTmpl] at hf
    simp only [memTmpl, hr', hl', ite_true, accessTmpl, hk'] at hf
    split at hf
    · rename_i f _
      exact False.elim (hub f (congrArg Event.kind hf.1))
    · simp only [hsub, hsrc, readValue, readReg, hreg, bind, Except.bind, pure, Except.pure,
        storeValue_of_bytes hbytes, Fires] at hf
      exact (Kind.wr.inj (hk.symm.trans (congrArg Event.kind hf.1))).2
  obtain ⟨σ, hσ, hJ, hi, hev, hpc0⟩ := ev_at hp hX hFw he hub
  obtain ⟨d1, n1, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc0
    ⟨hge, by rw [hpc]; fin_cases c <;> simp [ost2Base] <;> omega⟩
  rw [hσ] at hctl
  simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
    true_and] at hctl
  obtain ⟨rfl, -⟩ := hctl
  obtain ⟨-, ⟨a2, bs2, hk2, ha2, hl2⟩ | ⟨f, hf2⟩⟩ :=
    Proof.Wg0.ost2_acc hp (MemRow.wg0_tid hw) hds hE.2
  · rw [hk] at hk2
    cases hk2
    exact ⟨d.c.el, hel4, ha2, hl2, hstored⟩
  · exact absurd hf2 (hub f)

open Wg0 Wg0.Data in
/-- **The LSE word a lane of warpgroup 0 stores** (valid rows): the store at pc 1178 writes the
bytes of `w0EpiLse`, from the statistics of the trace before the store and the peer's row-sum
word `p`. -/
theorem w0_lse_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 1178)
    (hv : W0Valid P.scale ((X.tr g).take k)) {p : ℝ}
    (hpe : Rd (w0EpiPe (w0Scan ((X.tr g).take k)).2) (p : EReal)) (hp0 : 0 ≤ p) :
    ∀ a bs, e.kind = .wr a bs → bs = (w0EpiLse P.scale ((X.tr g).take k) p).toBytes := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hsite : ∀ s' : Site, s'.pc = e.pc → s' = .lse := fun s' h => site_pc_1178 (h.trans hpc)
  obtain ⟨d, t, ins, o, hds, hok, hIE, hSk, hm, hl, hmx, -, hF, hsub, hel, hcode, hf, -⟩ :=
    epi_at hp hX hFw hw he hub (by omega) hv hsite (by simp [innerSite, onChain, isStart])
      (by simp [earlyS])
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b', w', hb'⟩, hk', hsem', hsrc', hw'⟩ := lse_code
  rw [show Site.lse.pc = 1178 from rfl, hc'] at hcode
  cases hcode
  have hdF : dF L d = f_lse (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe := by
    unfold dF
    simp only [hok, ↓reduceIte]
    unfold wF wcls
    rw [hds]
    rfl
  rw [hdF] at hF
  have hmem : 1733 ∈ (f_lse (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe).map
      Prod.fst := by
    unfold f_lse
    rw [List.map_append]
    refine List.mem_append_left _ ?_
    simp only [Gen.e4_facts1, List.map_cons, List.map_nil]
    decide
  have hreg := Data.holds_of_mem hF hmem
  have hw0 := w0e_lse (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe (r := _)
    (m := (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1)
    (l := (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2) (p := p)
    (by simpa [lookupD, f_car, List.lookup] using hmx)
    (by simpa [lookupD, f_car, List.lookup] using hm)
    (by simpa [lookupD, f_car, List.lookup] using hl) (hIE.pe ▸ hpe)
    (w0Carry_l_nonneg _ _) hp0
  rw [hw0] at hreg
  have hbytes : (w0LseV (w0ESum (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1)
      (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 + p) (w0EMax (w0MxCarry P.scale
      (w0Fin ((X.tr g).take k)).1) (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1)).bytes =
      a'.elem.width / 8 := by
    rw [hw']
    unfold w0LseV
    split_ifs <;> simp [Value.bytes, FloatFmt.bytes]
  have hel1 : d.c.el = 0 := by
    have : d.c.el < 1 := by simpa [Control.elems] using hel
    omega
  have hbytes_eq := Wg0.weakStore_payload hr' hs' hb' hk' hsem'
    (by rw [hsub, hel1]; exact hsrc') hbytes hreg hf hk
  subst bs
  rfl

open Wg0 Wg0.Data in
/-- **The row-sum word a lane of warpgroup 0 exchanges** (valid rows): the store at pc 1155 writes
a word that reads as `w0ESum r l`, the carried sum `l` (zero for a row without a kept column,
`r = w0MxCarry` its true maximum), from the statistics of the trace before the store. -/
theorem w0_est_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 1155)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧
      Rd v ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1)
        (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 : ℝ) : EReal) := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hsite : ∀ s' : Site, s'.pc = e.pc → s' = .est := fun s' h => site_pc_1155 (h.trans hpc)
  obtain ⟨d, t, ins, o, hds, hok, hIE, hSk, hm, hl, hmx, hsl, hF, hsub, hel, hcode, hf, -⟩ :=
    epi_at hp hX hFw hw he hub (by omega) hv hsite (by simp [innerSite, onChain, isStart])
      (by simp [earlyS])
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b', w', hb'⟩, hk', hsem', hsrc', hw'⟩ := est_code
  rw [show Site.est.pc = 1155 from rfl, hc'] at hcode
  cases hcode
  have hdF : dF L d = f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) := by
    unfold dF
    simp only [hok, ↓reduceIte]
    unfold wF wcls
    rw [hds]
    rfl
  rw [hdF] at hF
  have hmem : 1727 ∈ (f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))).map
      Prod.fst := by
    unfold f_exit
    rw [List.map_append]
    refine List.mem_append_left _ ?_
    simp only [Gen.e1_facts1, List.map_cons, List.map_nil]
    decide
  have hreg := Data.holds_of_mem hF hmem
  have hw1 := (w0e_e1 (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) (r := _)
    (m := (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1)
    (l := (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2)
    (by simpa [lookupD, f_car, List.lookup] using hmx)
    (by simpa [lookupD, f_car, List.lookup] using hm)
    (by simpa [lookupD, f_car, List.lookup] using hl)).2
  have hel1 : d.c.el = 0 := by
    have : d.c.el < 1 := by simpa [Control.elems] using hel
    omega
  have hrd : Rd (lookupD (f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))) 1727)
      ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1)
        (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 : ℝ) : EReal) := by
    unfold f_exit
    rw [lk_head_mem (by simp only [Gen.e1_facts1, List.map_cons, List.map_nil]; decide)]
    exact hw1
  have hbytes : (lookupD (f_exit (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))) 1727).bytes =
      a'.elem.width / 8 := by
    rw [hw']
    exact hrd.1.1
  have hbytes_eq := Wg0.weakStore_payload hr' hs' hb' hk' hsem'
    (by rw [hsub, hel1]; exact hsrc') hbytes hreg hf hk
  subst bs
  refine ⟨_, rfl, scal_est_word _ _ _ _ _ hsl, hrd⟩

open Wg0 Wg0.Data in
/-- **The row maximum a lane of warpgroup 0 exchanges** (valid rows): the store at pc 566 writes
a word that reads as `w0Loc` of a valid block `w` that has the block's high words, mask word and
peer pairs (`hhi`, `hmw`, `hpw`: what the store's value depends on), and is a number or negative
infinity (the score-word predicate). The word is scalar. -/
theorem w0_mst_valueW (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 566)
    (hv : W0Valid P.scale ((X.tr g).take k)) {w : W0Words} (hwok : W0Ok P.scale w)
    (hhi : (w0Words (w0Fin ((X.tr g).take k)).2).hi = w.hi)
    (hmw : (w0Words (w0Fin ((X.tr g).take k)).2).mw = w.mw)
    (hpw : ∀ j, (w0Words (w0Fin ((X.tr g).take k)).2).pw j = w.pw j) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧
      Rd v (w0Loc P.scale w) ∧ ScoreWord v := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hsite : ∀ s' : Site, s'.pc = e.pc → s' = .mst := fun s' h => site_pc_566 (h.trans hpc)
  obtain ⟨d, t, ins, o, hds, hok, hIE, hSk, hm, hl, hmx, hsl, hF, hsub, hel, hcode, hf, hIW, -⟩ :=
    epi_at hp hX hFw hw he hub (by omega) hv hsite (by simp [innerSite, onChain, isStart])
      (by simp [earlyS])
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b', w', hb'⟩, hk', hsem', hsrc', hw'⟩ := mst_code
  rw [show Site.mst.pc = 566 from rfl, hc'] at hcode
  cases hcode
  have hdF : dF L d = f_mst (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) := by
    unfold dF
    simp only [hok, ↓reduceIte]
    unfold wF wcls
    rw [hds]
    rfl
  rw [hdF] at hF
  have hmem : 1109 ∈ (f_mst (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7)).map
      Prod.fst := by
    unfold f_mst
    rw [List.map_append]
    refine List.mem_append_left _ ?_
    simp only [Gen.rmax_facts2, List.map_cons, List.map_nil]
    decide
  have hreg := Data.holds_of_mem hF hmem
  have hbi : d.b.hi = w.hi := by rw [hIW.hi, ← w0Fin_snd]; exact hhi
  have hbm : d.b.mw = w.mw := by rw [hIW.mw, ← w0Fin_snd]; exact hmw
  have hbp : ∀ j, d.b.pw j = w.pw j := fun j => by rw [hIW.pw, ← w0Fin_snd]; exact hpw j
  have hhas := w0_block_mst_has hwok (w0_scale_rd hp) (b := d.b) (x := scX L) hbi hbm hbp
    hm hl hmx
  have hrd := w0_block_mst hwok (w0_scale_rd hp) (b := d.b) (x := scX L) hbi hbm hbp
    hm hl hmx
  have hbytes : (lookupD (f_mst (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7)) 1109).bytes =
      a'.elem.width / 8 := by
    rw [hw']
    exact hrd.1.1
  have hel1 : d.c.el = 0 := by
    have : d.c.el < 1 := by simpa [Control.elems] using hel
    omega
  have hbytes_eq := Wg0.weakStore_payload hr' hs' hb' hk' hsem'
    (by rw [hsub, hel1]; exact hsrc') hbytes hreg hf hk
  subst bs
  refine ⟨_, rfl, ?_, hrd, hhas⟩
  unfold f_mst
  rw [lk_head_mem (by simp only [Gen.rmax_facts2, List.map_cons, List.map_nil]; decide)]
  exact scal_mst_word _


open Wg0 Wg0.Data in
/-- **The row maximum a lane of warpgroup 0 exchanges** (valid rows): the store at pc 566 of a block
writes a word that reads as the lane's own scaled maximum `w0Loc` of the block's words, which are
valid (`hwok`). The trace `take k'` extends the store's through events at the pcs 566 to 1121
(`hmid`), so its block in progress is the same block with its words complete. -/
theorem w0_mst_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k k' : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 566) (hkk : k ≤ k')
    (hmid : ∀ f ∈ ((X.tr g).take k').drop k, 566 ≤ f.pc ∧ f.pc < 1122)
    (hv : W0Valid P.scale ((X.tr g).take k))
    (hwok : W0Ok P.scale (w0Words (w0Fin ((X.tr g).take k')).2)) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧
      Rd v (w0Loc P.scale (w0Words (w0Fin ((X.tr g).take k')).2)) := by
  set ex := ((X.tr g).take k').drop k with hex
  have htk : (X.tr g).take k' = (X.tr g).take k ++ ex := by
    have h1 : ((X.tr g).take k').take k = (X.tr g).take k := by
      rw [List.take_take, Nat.min_eq_left hkk]
    conv_lhs => rw [← List.take_append_drop k ((X.tr g).take k'), h1]
  have hfin : w0Fin ((X.tr g).take k') = ((w0Fin ((X.tr g).take k)).1,
      (w0Fin ((X.tr g).take k)).2 ++ ex) := by
    rw [htk]
    exact w0Fin_ext _ _ (fun f hf' => by
      have := hmid f hf'
      unfold w0ArrSPc w0ArrLPc
      omega)
  obtain ⟨-, hhi, hmw, hpw⟩ :=
    w0Words_ext (w0Fin ((X.tr g).take k)).2 ex (fun f hf' => (hmid f hf').1)
  intro a bs hk
  obtain ⟨v, h1, h2, h3, -⟩ := w0_mst_valueW hp hX hFw hw he hpc hv hwok
    (by rw [hfin]; exact hhi.symm) (by rw [hfin]; exact hmw.symm)
    (fun j => by rw [hfin]; exact (hpw j).symm) a bs hk
  exact ⟨v, h1, h2, h3⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The events around the row-maximum exchange follow the code's chain

Consecutive events of a lane of warpgroup 0 sit at consecutive sites of the code's chain: the store
at pc 566 (`mst`) is followed by the barrier at 569, the epilogue's store at 1155 by the barrier
at 1156 (`w0_next_566`, `w0_next_1155`), and an event at 569 or 1156 follows a store at 566 or
1155 (`w0_prev_569`, `w0_prev_1156`). Read off `PrevPc` of the data machine (`FollowW`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem W0Trace.take {P : Params} {X : Execution} {g : Nat} (h : W0Trace P X g) (j : Nat) :
    W0Valid P.scale ((X.tr g).take j) := W0Valid.take h

namespace Wg0
open Wg0.Data

private theorem site_of_pc (s : Site) (h : s.pc = 566 ∨ s.pc = 569 ∨ s.pc = 1155 ∨ s.pc = 1156) :
    s = .mst ∨ s = .bar2 ∨ s = .est ∨ s = .ebar1 := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

private theorem succOk_ebar1 {c c' : Control.D} (h : succOk c c' = true)
    (hs : c'.site = .ebar1) : c.site = .est := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

private theorem arrS_not {c c' : Control.D} {f : Event} {s : Site}
    (h : Control.succ P L g (warpW L g) c f = some (some c')) (hc : c.site = .arrS)
    (hs : c'.site = s) (hn : s ≠ .bar0 ∧ s ≠ .ebar0) : False := by
  simp only [Control.succ, hc] at h
  split at h <;> cases h <;> simp_all

/-- **An event at pc 569 follows the store at pc 566.** -/
theorem w0_prev_569 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e' : Event}
    (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u) (hpc : e'.pc = 569)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) :
    ∃ f, X.get (g, j) = some f ∧ f.pc = 566 := by
  obtain ⟨f, hf, hm⟩ := w0_prev_pc hp hX hFw hw he' hub (by rw [hpc]; decide) hv0
  rw [hpc] at hm
  exact ⟨f, hf, by simpa [w0Prev] using hm⟩

/-- **An event at pc 1156 follows the store at pc 1155.** -/
theorem w0_prev_1156 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e' : Event}
    (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u) (hpc : e'.pc = 1156)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) :
    ∃ f, X.get (g, j) = some f ∧ f.pc = 1155 := by
  obtain ⟨f, c, d, hf, hpcf, hs, hsucc, hc⟩ := w0_step_into_hub hp hX hFw hw he' hub (by omega)
    hv0 (s := .ebar1) (fun s' h => by
      rcases site_of_pc s' (by omega) with h1 | h1 | h1 | h1 <;> subst h1 <;>
        first | rfl | (exfalso; revert h; rw [hpc]; decide))
    (by decide)
  refine ⟨f, hf, ?_⟩
  rcases hc with hc | hc
  · exact (arrS_not hsucc hc hs (by simp)).elim
  · rw [← hpcf, succOk_ebar1 hc hs]; rfl

/-- **The step out of an event**: from the event at index `j` at a site `s` of pc `pcs` the next
event's data state is reached through the control step. -/
private theorem w0_step_out (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u)
    (hge : 103 ≤ f.pc)
    (hv : W0Valid P.scale ((X.tr g).take (j + 1))) :
    ∃ (c : Control.D) (d : D), c.site.pc = f.pc ∧ e'.pc = d.c.site.pc ∧
      Control.succ P L g (warpW L g) c f = some (some d.c) := by
  obtain ⟨st, hst, hslot, hpre, hI, hPrev, -⟩ :=
    followW hp hX hFw hw he' hub (w0_scale_rd hp) hv (j + 1) le_rfl
  have hpc' := valueThread_event_pc hp hX he' hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    have hmem : f ∈ (X.tr g).take (j + 1) := by
      have : (X.tr g)[j]? = some f := hf
      rw [List.mem_iff_getElem?]
      exact ⟨j, by rw [List.getElem?_take]; simpa using this⟩
    have := hpre b rfl f hmem
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  rcases hPrev d rfl j rfl with ⟨-, hlt⟩ | ⟨f', c, hf', hpcf, hsucc, -⟩
  · have hmem : f ∈ (X.tr g).take (j + 1) := by
      have : (X.tr g)[j]? = some f := hf
      rw [List.mem_iff_getElem?]
      exact ⟨j, by rw [List.getElem?_take]; simpa using this⟩
    have := hlt f hmem
    omega
  · have hff : f' = f := by
      have : (X.tr g)[j]? = some f := hf
      rw [this] at hf'
      exact (Option.some.inj hf').symm
    subst hff
    exact ⟨c, d, hpcf, hpc', hsucc⟩

/-- **The store at pc 566 is followed by the barrier at pc 569.** -/
theorem w0_next_566 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (hpc : f.pc = 566) (he' : X.get (g, j + 1) = some e')
    (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) : e'.pc = 569 := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) hv0
  have hs : c.site = .mst := by
    rcases site_of_pc c.site (by omega) with h | h | h | h <;>
      first | exact h | (exfalso; rw [h, hpc] at hc; exact absurd hc (by decide))
  rw [he]
  simp only [Control.succ, hs] at hsucc
  have := Option.some.inj (Option.some.inj hsucc)
  rw [← this]
  rfl

/-- The only site at pc 572 is the exchange load. -/
private theorem site_of_pc_572 (s : Site) (h : s.pc = 572) : s = .mld := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The exchange load at pc 572 is followed by the vote at pc 578.** -/
theorem w0_next_572 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (hpc : f.pc = 572) (he' : X.get (g, j + 1) = some e')
    (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) : e'.pc = 578 := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) hv0
  have hs : c.site = .mld := site_of_pc_572 _ (hc.trans hpc)
  rw [he]
  simp only [Control.succ, hs, Control.dataRd] at hsucc
  split at hsucc
  · have := Option.some.inj (Option.some.inj hsucc)
    rw [← this]
    rfl
  · have := Option.some.inj (Option.some.inj hsucc)
    rw [← this]
    rfl
  · cases hsucc

/-- **The vote at pc 578 is followed by an event past it** (the first site of the output
stores). -/
theorem w0_next_578 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (hpc : f.pc = 578) (he' : X.get (g, j + 1) = some e')
    (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Trace P X g) : 578 < e'.pc := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) (hv0.take (j + 1))
  have hs : c.site = .vote := site_vote_of_pc (hc.trans hpc)
  rw [he]
  simp only [Control.succ, hs] at hsucc
  split at hsucc
  · have := Option.some.inj (Option.some.inj hsucc)
    rw [← this]
    show 578 < Site.pc (.ost 0)
    decide
  · cases hsucc

/-- **The store at pc 1155 is followed by the barrier at pc 1156.** -/
theorem w0_next_1155 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (hpc : f.pc = 1155) (he' : X.get (g, j + 1) = some e')
    (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) : e'.pc = 1156 := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) hv0
  have hs : c.site = .est := by
    rcases site_of_pc c.site (by omega) with h | h | h | h <;>
      first | exact h | (exfalso; rw [h, hpc] at hc; exact absurd hc (by decide))
  rw [he]
  simp only [Control.succ, hs] at hsucc
  have := Option.some.inj (Option.some.inj hsucc)
  rw [← this]
  rfl

/-- **The barrier at pc 1156 is followed by the row-sum load at pc 1157.** -/
theorem w0_next_1156 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (hpc : f.pc = 1156) (he' : X.get (g, j + 1) = some e')
    (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Trace P X g) : e'.pc = 1157 := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) (hv0.take (j + 1))
  have hs : c.site = .ebar1 := by
    rcases site_of_pc c.site (by omega) with h | h | h | h <;>
      first | exact h | (exfalso; rw [h, hpc] at hc; exact absurd hc (by decide))
  rw [he]
  simp only [Control.succ, hs] at hsucc
  have := Option.some.inj (Option.some.inj hsucc)
  rw [← this]
  rfl

/-- **The row-sum load at pc 1157 is followed by the log-sum-exp store or the wait after it.** -/
theorem w0_next_1157 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {f e' : Event}
    (hf : X.get (g, j) = some f) (hpc : f.pc = 1157) (he' : X.get (g, j + 1) = some e')
    (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Trace P X g) : e'.pc = 1178 ∨ e'.pc = 1184 := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) (hv0.take (j + 1))
  have hs : c.site = .eld := Data.site_pc_1157 (hc.trans hpc)
  rw [he]
  simp only [Control.succ, hs, Control.dataRd] at hsucc
  split at hsucc
  all_goals first
    | (cases hsucc)
    | (have h2 := Option.some.inj (Option.some.inj hsucc)
       rw [← h2]
       rcases Control.site_afterEld (L := L) (g := g) c with h | h <;> simp [h, Site.pc])

/-- A valid prefix has valid shorter prefixes. -/
theorem W0Valid.take_le {sc : ℝ} {l : List Event} {k m : Nat} (h : W0Valid sc (l.take k))
    (hm : m ≤ k) : W0Valid sc (l.take m) := by
  have := h.take (j := m)
  rwa [List.take_take, Nat.min_eq_left hm] at this

/-- **The pcs of a block do not go back**: between the events at indices `i` and `i + n` of a lane
of warpgroup 0, none of the first `n` at the arrival pc 1122, the pc does not fall. -/
theorem w0_pc_mono (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {N : Nat}
    (hv0 : W0Valid P.scale ((X.tr g).take N)) {i : Nat} :
    ∀ (n : Nat) {f f' : Event}, i + n ≤ N → X.get (g, i) = some f → X.get (g, i + n) = some f' →
      (∀ u, f'.kind ≠ .ub u) → 103 ≤ f.pc → (∀ q < n, ∀ ev, X.get
      (g, i + q) = some ev → ev.pc ≠ 1122) → f.pc ≤ f'.pc
  | 0, f, f', _, hf, hf', _, _, _ => by
    rw [Nat.add_zero, hf] at hf'
    cases hf'
    exact le_rfl
  | n + 1, f, f', hN, hf, hf', hub, hge, hno => by
    have hlen : i + n < (X.tr g).length := by
      have hf2 : (X.tr g)[i + (n + 1)]? = some f' := hf'
      have := (List.getElem?_eq_some_iff.mp hf2).1
      omega
    obtain ⟨f'', hf''⟩ : ∃ f'', X.get (g, i + n) = some f'' :=
      ⟨_, List.getElem?_eq_getElem hlen⟩
    have hub'' := NoUbBefore.ne (noUbBefore_of_get hX hf') (Nat.lt_succ_self _) hf''
    have h1 := w0_pc_mono hp hX hFw hw hv0 n (by omega) hf hf'' hub'' hge
      (fun q hq ev hev => hno q (by omega) ev hev)
    obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf'' hf' hub (by omega)
      (W0Valid.take_le hv0 (by omega))
    have hs : c.site ≠ .arrS := fun h => hno n (by omega) f'' hf'' (by
      rw [← hc, h]; rfl)
    have := Control.succ_pc_mono hsucc hs
    rw [he]
    omega

/-- **A block's pcs stay in the block**: from an event at pc 566 to 1121, no event at the arrival
pc 1122 up to the event `n` later, that event is at pc 566 to 1121. -/
theorem w0_loop_stays (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hv0 : W0Trace P X g) {i : Nat}
    {f : Event} (hf : X.get (g, i) = some f) (h1 : 566 ≤ f.pc) (h2 : f.pc ≤ 1121) :
    ∀ (n : Nat) {f' : Event}, X.get (g, i + n) = some f' → (∀ u, f'.kind ≠ .ub u) →
      (∀ q ≤ n, ∀ ev, X.get (g, i + q) = some ev → ev.pc ≠ 1122) →
      566 ≤ f'.pc ∧ f'.pc ≤ 1121
  | 0, f', hf', _, _ => by
    rw [Nat.add_zero, hf] at hf'
    cases hf'
    exact ⟨h1, h2⟩
  | n + 1, f', hf', hub, hno => by
    have hlen : i + n < (X.tr g).length := by
      have hf2 : (X.tr g)[i + (n + 1)]? = some f' := hf'
      have := (List.getElem?_eq_some_iff.mp hf2).1
      omega
    obtain ⟨f'', hf''⟩ : ∃ f'', X.get (g, i + n) = some f'' :=
      ⟨_, List.getElem?_eq_getElem hlen⟩
    have hub'' := NoUbBefore.ne (noUbBefore_of_get hX hf') (Nat.lt_succ_self _) hf''
    obtain ⟨hl, hu⟩ := w0_loop_stays hp hX hFw hw hv0 hf h1 h2 n hf'' hub''
      (fun q hq ev hev => hno q (by omega) ev hev)
    obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf'' hf' hub (by omega)
      (hv0.take (i + n + 1))
    have hs : c.site ≠ .arrS := fun h => by rw [h] at hc; simp [Site.pc] at hc; omega
    have hm := Control.succ_pc_mono hsucc hs
    have hb := Control.succ_loop hsucc (by omega) (by omega)
    have hne := hno (n + 1) le_rfl f' hf'
    rw [he]
    omega

/-- No event of a lane of warpgroup 0 at a pc of its loop is its first. -/
theorem w0_not_first (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {e : Event} (he : X.get (g, 0) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hr : 103 ≤ e.pc ∧ e.pc < 1842) : False := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d0, n0, hσe, -⟩ := wg0_state hJ hi hev hpc hr
  rw [threadState_zero] at hσ
  have h0 := Option.some.inj (Option.some.inj hσ)
  rw [hσe] at h0
  simp [thread, V5.SiteMachine.enter, selectRole, startupEnter, Startup.exitOf] at h0

/-- **A rescale store follows its load and the load's wait**: the events before a store of
warpgroup 0 at the pc of chunk `c`'s rescale store are the chunk's load (a `tcgen05.ld`) and its
wait, the two events before it. -/
theorem w0_rst_prev (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat}
    (hv0 : W0Valid P.scale ((X.tr g).take k))
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ u, e.kind ≠ .ub u) {c : Fin 4}
    (hpc : e.pc = [814, 915, 1016, 1117].getD c.val 0) :
    ∃ (j : Nat) (f0 f1 : Event) (a : Nat) (vals : List Value) (sh : TcShape), k = j + 2 ∧
      X.get (g, j) = some f0 ∧ f0.pc = [716, 817, 918, 1019].getD c.val 0 ∧
      f0.kind = .tc (.ld a vals sh) ∧ X.get (g, j + 1) = some f1 ∧
      f1.pc = [717, 818, 919, 1020].getD c.val 0 := by
  have hpcs : ∀ c : Fin 4, 103 ≤ [814, 915, 1016, 1117].getD c.val 0 ∧
      [814, 915, 1016, 1117].getD c.val 0 < 1842 := by decide
  obtain ⟨j1, rfl⟩ : ∃ j1, k = j1 + 1 := by
    cases k with
    | zero => exact (w0_not_first hp hX hFw he hub (hpc ▸ hpcs c)).elim
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨f1, c1, d1, hf1, hpcf1, hs1, hsucc1, hc1⟩ := w0_step_into_hub hp hX hFw hw he hub
    (by rw [hpc]; exact (hpcs c).1) hv0 (s := .rst c)
    (fun s' h => site_pc_inj (h.trans hpc)) (by fin_cases c <;> decide)
  have hub1 : ∀ u, f1.kind ≠ .ub u := NoUbBefore.ne (noUbBefore_of_get hX he)
    (Nat.lt_succ_self _) hf1
  have hrldw : c1.site = .rldw c := by
    rcases hc1 with hc1 | hc1
    · exact (arrS_not hsucc1 hc1 hs1 (by simp)).elim
    · exact succOk_rst hc1 hs1
  have hpcf1' : f1.pc = [717, 818, 919, 1020].getD c.val 0 := by
    rw [← hpcf1, hrldw]; rfl
  obtain ⟨j0, rfl⟩ : ∃ j0, j1 = j0 + 1 := by
    cases j1 with
    | zero =>
      refine (w0_not_first hp hX hFw hf1 hub1 ?_).elim
      rw [hpcf1']
      fin_cases c <;> decide
    | succ j => exact ⟨j, rfl⟩
  obtain ⟨f0, c0, d0, hf0, hpcf0, hs0, hsucc0, hc0⟩ := w0_step_into_hub hp hX hFw hw hf1 hub1
    (by rw [hpcf1']; fin_cases c <;> decide) (W0Valid.take_le hv0 (by omega)) (s := .rldw c)
    (fun s' h => site_pc_inj (h.trans hpcf1')) (by fin_cases c <;> decide)
  have hrld : c0.site = .rld c := by
    rcases hc0 with hc0 | hc0
    · exact (arrS_not hsucc0 hc0 hs0 (by simp)).elim
    · exact succOk_rldw hc0 hs0
  have hsl : Control.succ P L g (warpW L g) c0 f0 = some (some d0.c) := hsucc0
  have hkind : ∃ a vals sh, f0.kind = .tc (.ld a vals sh) := by
    simp only [Control.succ, hrld, Control.tcLoad] at hsl
    split at hsl
    · rename_i a vals sh hk
      exact ⟨a, vals, sh, hk⟩
    · cases hsl
  obtain ⟨a, vals, sh, hk⟩ := hkind
  refine ⟨j0, f0, f1, a, vals, sh, rfl, hf0, ?_, hk, hf1, hpcf1'⟩
  rw [← hpcf0, hrld]
  rfl


/-- The sites at the peer stores' pcs and the pair barrier's pc. -/
private theorem site_pst_of_pc (s : Site) (h : (∃ k < 8, s.pc = 403 + 10 * k) ∨ s.pc = 475) :
    (∃ k : Fin 8, s = .pst k) ∨ s = .bar1 := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

private theorem innerSite_pst (k : Fin 8) : innerSite (.pst k) = true := by
  fin_cases k <;> rfl

private theorem succOk_pst {c c' : Control.D} (h : succOk c c' = true) {k : Fin 8}
    (hk : k.val < 7) (hs : c'.site = .pst ⟨k.val + 1, by omega⟩) : c.site = .pst k := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  obtain ⟨k, hk8⟩ := k
  simp only at hk
  interval_cases k <;> cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

/-- **The store at pc `403 + 10 k` is followed by the store `k + 1` or the barrier at pc 475.** -/
theorem w0_next_pst (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j k : Nat} {f e' : Event}
    (hk : k < 8) (hf : X.get (g, j) = some f) (hpc : f.pc = 403 + 10 * k)
    (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) :
    e'.pc = if k < 7 then 403 + 10 * (k + 1) else 475 := by
  obtain ⟨c, d, hc, he, hsucc⟩ := w0_step_out hp hX hFw hw hf he' hub (by omega) hv0
  have hs : c.site = .pst ⟨k, hk⟩ := by
    rcases site_pst_of_pc c.site (.inl ⟨k, hk, hc.trans hpc⟩) with ⟨k', h⟩ | h
    · rw [h] at hc ⊢
      have : k'.val = k := by simp only [Site.pc] at hc; omega
      exact congrArg _ (Fin.ext this)
    · rw [h] at hc
      simp only [Site.pc] at hc
      omega
  rw [he]
  simp only [Control.succ, hs] at hsucc
  have := Option.some.inj (Option.some.inj hsucc)
  rw [← this]
  interval_cases k <;> rfl

/-- **An event at the store `k + 1` follows the store `k`.** -/
theorem w0_prev_pst (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j k : Nat} {e' : Event}
    (hk : k < 7) (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u)
    (hpc : e'.pc = 403 + 10 * (k + 1))
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) :
    ∃ f, X.get (g, j) = some f ∧ f.pc = 403 + 10 * k := by
  obtain ⟨f, hf, hm⟩ := w0_prev_pc hp hX hFw hw he' hub (by
    rw [hpc]; interval_cases k <;> decide) hv0
  rw [hpc] at hm
  refine ⟨f, hf, ?_⟩
  interval_cases k <;> simpa [w0Prev] using hm

/-- **An event at the pair barrier (pc 475) follows the store 7.** -/
theorem w0_prev_bar1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e' : Event}
    (he' : X.get (g, j + 1) = some e') (hub : ∀ u, e'.kind ≠ .ub u) (hpc : e'.pc = 475)
    (hv0 : W0Valid P.scale ((X.tr g).take (j + 1))) :
    ∃ f, X.get (g, j) = some f ∧ f.pc = 473 := by
  obtain ⟨f, hf, hm⟩ := w0_prev_pc hp hX hFw hw he' hub (by rw [hpc]; decide) hv0
  rw [hpc] at hm
  exact ⟨f, hf, by simpa [w0Prev] using hm⟩

end Wg0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

-- domain: valid-rows
public section

/-! # The last sink event of a lane

The sink word `w0SkWord` of the events before a late event of a lane of warpgroup 0 is `-inf`
when the sink pointer is null, and else the scaled word of the one sink load (pc 156), the event
after the `setmaxnreg` (pc 103). Read off the control machine's steps (`PrevPc` of the data
machine): the sink load is at the site after the `setmaxnreg` when the pointer is set, and no
later site is at pc 103 or 156. -/

/-! # The sink load of warpgroup 0 reads its head's word of the sink array

An event of a lane of warpgroup 0 at pc 156 is the `.nc` read of the four bytes at
`sinkBase + 4 (tid % 64)`, with the sink pointer set (`Wg0.sink_read`); `Pre` gives the bytes
(`paramSink`) and the `f32` word they are. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The sink load reads the head's word**: the event at pc 156 is a `.nc` read, the sink
pointer is set, and the word is `ReadsLaunchWord` at the head's address. -/
theorem wg0_sink_reads (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : Wg0At L g e.pc) (hpc : e.pc = 156) :
    ∃ (x : Nat) (a : Acc) (bs : List (Option Byte)), P.sinkBase = some x ∧ e.kind = .nc a bs ∧
      ReadsLaunchWord e (x + 4 * (tidOf L g % 64)) bs := by
  have hub := noUb_kind hnu he
  have hg := V5.Frame.lt_of_get hX he
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, n, rfl, -, hE, hw⟩ := wg0_state hJ hi hev hpcσ ⟨hlo, hhi⟩
  obtain ⟨t, ins, o, hat', hinv, hc', hf⟩ :=
    thread_fired_site hp hX he hσ hub
  have hs : d.site = .sink := Wg0.Data.site_pc_156 (hpcσ.symm.trans hpc)
  have hK := hE.2
  unfold Wg0.EvK at hK
  rw [hs] at hK
  obtain ⟨a, bs, hk⟩ : ∃ a bs, e.kind = .nc a bs := by
    rcases hK with h | ⟨f, hf'⟩
    · exact h
    · exact absurd hf' (hub f)
  rcases wg0_pred hFw hnu hw hg hkl.le hσ with ⟨-, -, d', -, e', -, -, hS⟩ | h
  · obtain ⟨-, hptr, -⟩ := Wg0.sink_pred hS hs
    obtain ⟨x, hx⟩ := len_ptr hptr
    obtain ⟨bs', hr⟩ := Wg0.sink_read hp hx hs hat' hinv hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact ⟨x, a, bs, hx, hk, hr⟩
  · rw [hs] at h; cases h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0

/-- The invariant at the pc `p` of the next event after the events `l`: before the sink load
the word is `-inf`; at it the pointer is set; after it the word is `-inf` for a null pointer, else
the scaled word of a sink load among `l`. -/
@[expose]
def SinkInv (P : Params) (l : List Event) (p : Nat) : Prop :=
  (p ≤ 156 → w0SkWord l = w0NegInf) ∧ (p = 156 → ∃ x, P.sinkBase = some x) ∧
    (157 ≤ p → (P.sinkBase = none ∧ w0SkWord l = w0NegInf) ∨
      ∃ f ∈ l, ∃ (a : Acc) (bs : List (Option Byte)) (x : Nat), f.pc = 156 ∧
        f.kind = .nc a bs ∧ P.sinkBase = some x ∧ w0SkOf f = some (w0SkWord l))

private theorem site_ge (s : Site) : s.pc = 103 ∨ s.pc = 156 ∨ 157 ≤ s.pc := by
  cases s
  all_goals first
    | (simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> simp [Site.pc]; done)
    | (rename_i a k; fin_cases a <;> fin_cases k <;> simp [Site.pc, ost2Base])

private theorem eqz_W {x : Nat} (h0 : 0 < x) (h : x < 2 ^ 64) : eqz64 (W x) = false := by
  simp only [eqz64, PTX.compare, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.ofInt_ofNat]
  simp only [decide_eq_false_iff_not]
  intro he
  omega

/-- With the sink pointer set the site after the `setmaxnreg` is the sink. -/
private theorem afterSmr_sink (hp : Pre P L m) {x : Nat} (hx : P.sinkBase = some x)
    {w : BitVec 64} (c : Control.D) : (Control.afterSmr P L g w c).site = .sink := by
  obtain ⟨hx0, -, hx64⟩ := hp.sinkAddressable x hx
  have h1 : eqz64 (pw8 (P.sinkBase.getD 0)) = false := by
    rw [hx, Option.getD_some, pw8_eq x (by omega)]
    exact eqz_W hx0 (by omega)
  have h2 : scmp .ge .s (Control.r10W L g) (pw 64) = false := by
    have e1 : Control.r10W L g = W (tidOf L g % 64) :=
      andi_W_low (k := 6) (tidOf_lt hp g) (by decide)
    have e2 : pw 64 = W 64 := by
      simp only [pw, leNat_eq, pow_zero, Nat.div_one]; rfl
    have h3 := tidOf_lt hp g
    rw [e1, e2]
    have h4 : tidOf L g % 64 < 64 := Nat.mod_lt _ (by norm_num)
    simp only [scmp, PTX.compare, r32_W (show tidOf L g % 64 < 2 ^ 32 by omega),
      r32_W (show 64 < 2 ^ 32 by omega), toSigned, toNat_W (show tidOf L g % 64 < 2 ^ 64 by omega),
      toNat_W (show 64 < 2 ^ 64 by omega), decide_eq_false_iff_not]
    split_ifs <;> omega
  simp [Control.afterSmr, h1, h2]

/-- **One step of the invariant** along the control machine's step `c -> c'` at the event `f`. -/
private theorem sinkInv_step (hp : Pre P L m) {l : List Event} {f : Event} {c c' : Control.D}
    (hI : SinkInv P l f.pc) (hpc : c.site.pc = f.pc)
    (hs : Control.succ P L g (warpW L g) c f = some (some c'))
    (hnc : f.pc = 156 → ∃ (a : Acc) (bs : List (Option Byte)) (x : Nat),
      f.kind = .nc a bs ∧ P.sinkBase = some x) : SinkInv P (l ++ [f]) c'.site.pc := by
  obtain ⟨hI1, hI2, hI3⟩ := hI
  rcases site_ge c.site with h | h | h
  · have hsite : c.site = .smr := Data.site_pc_103 h
    have hf : f.pc = 103 := hpc ▸ h
    have hsk : w0SkWord (l ++ [f]) = w0NegInf := by
      simp [Data.w0SkWord_snoc, w0SkOf, hf, w0NegInf]
    simp only [Control.succ, hsite, Option.some.injEq] at hs
    subst hs
    refine ⟨fun _ => hsk, fun h156 => ?_, fun h157 => ?_⟩
    · obtain ⟨-, hptr, -⟩ := sink_pred (P := P) (L := L) (g := g) (w := warpW L g) (d := c)
        (e := f) (d' := Control.afterSmr P L g (warpW L g) c)
        (by simp [Control.succ, hsite]) (Data.site_pc_156 h156)
      exact len_ptr hptr
    · rcases hn : P.sinkBase with _ | x
      · exact Or.inl ⟨rfl, hsk⟩
      · exfalso
        have := afterSmr_sink (g := g) (w := warpW L g) hp hn c
        rw [this] at h157
        simp [Site.pc] at h157
  · have hsite : c.site = .sink := Data.site_pc_156 h
    have hf : f.pc = 156 := hpc ▸ h
    obtain ⟨a, bs, x, hk, hx⟩ := hnc hf
    have hsk : w0SkOf f = some (w0SkWord (l ++ [f])) := by
      have h1 : w0SkOf f ≠ none := by
        simp [w0SkOf, hf, hk]
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h1
      rw [Data.w0SkWord_snoc, hv]
      simp
    simp only [Control.succ, hsite, Control.dataRd, hk, Option.some.injEq] at hs
    subst hs
    have h3 : 157 ≤ (Control.afterSink P L g (warpW L g) c).site.pc := by
      rcases Control.site_afterSink (P := P) (L := L) (g := g) (w := warpW L g) c with
        h | h | h | h | h <;> simp [h, Site.pc]
    refine ⟨fun h4 => by omega, fun h4 => by omega, fun _ => Or.inr ⟨f, ?_, a, bs, x, ?_⟩⟩
    · simp
    · exact ⟨hf, hk, hx, hsk⟩
  · have h1 : f.pc ≠ 103 := by omega
    have h2 : f.pc ≠ 156 := by omega
    have hsk : w0SkWord (l ++ [f]) = w0SkWord l := by
      rw [Data.w0SkWord_snoc]
      simp [w0SkOf, h1, h2]
    have hf : 157 ≤ f.pc := by omega
    have hc : 157 ≤ c'.site.pc := by
      by_cases ha : c.site = .arrS
      · rcases Control.succ_arrS hs ha with h | h <;> simp [h, Site.pc]
      · have := Control.succ_pc_mono hs ha
        omega
    refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
    rcases hI3 hf with ⟨hn, hw⟩ | ⟨f', hf', a, bs, x, h1', h2', h3', h4'⟩
    · exact Or.inl ⟨hn, hsk.trans hw⟩
    · exact Or.inr ⟨f', List.mem_append_left _ hf', a, bs, x, h1', h2', h3', by rw [hsk]; exact h4'⟩

/-- Events before the `setmaxnreg` leave the sink word `-inf`. -/
private theorem skWord_pre {l : List Event} (h : ∀ f ∈ l, f.pc < 103) :
    w0SkWord l = w0NegInf := by
  have : l.filterMap w0SkOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    have := h x hx
    simp [w0SkOf, show x.pc ≠ 103 by omega, show x.pc ≠ 156 by omega]
  rw [w0SkWord, this]
  rfl

/-- The role entered from the startup's first state starts at its first site. -/
private theorem enter_smr {b : Startup.D} {d : Data.D}
    (h : enterTable (startupCode P L g) (valuePartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) b = .inr ⟨.inl .wg0, d⟩) :
    d.c.site = .smr := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h
    rfl
  · cases h

end Wg0

/-- **The sink word at a late event of a lane** (valid trace): at an event at pc 157 or later, the
sink word of the events before it is `-inf` when the sink pointer is null, and else the scaled
word of the lane's sink load (pc 156, an earlier event, a `.nc` read). -/
theorem w0_sink_order (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv0 : W0Trace P X g)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hge : 157 ≤ e.pc) :
    (P.sinkBase = none ∧ w0SkWord ((X.tr g).take k) = w0NegInf) ∨
      ∃ (j : Nat) (f : Event) (x : Nat) (a : Acc) (bs : List (Option Byte)), j < k ∧
        X.get (g, j) = some f ∧ f.pc = 156 ∧ f.kind = .nc a bs ∧ P.sinkBase = some x ∧
        w0SkOf f = some (w0SkWord ((X.tr g).take k)) := by
  have hub := noUb_kind hnu he
  have hF := followW hp hX hFw hw he hub (w0_scale_rd hp) (hv0.take (j := k))
  have hnc : ∀ j f, X.get (g, j) = some f → f.pc = 156 →
      ∃ (a : Acc) (bs : List (Option Byte)) (x : Nat), f.kind = .nc a bs ∧ P.sinkBase = some x :=
    fun j f hf h156 => by
      obtain ⟨x, a, bs, hx, hk, -⟩ := wg0_sink_reads hp hX hFw hnu hf ⟨hw, by omega, by omega⟩ h156
      exact ⟨a, bs, x, hk, hx⟩
  have hstart : ∀ j f s (b : Startup.D) n, X.get (g, j) = some f →
      valueStateAt P L X g j = some (some s) → s = (Sum.inl b, n) → f.pc < 103 := by
    intro j f s b n hf hst hs
    have hubf := noUb_kind hnu hf
    have hpc' := valueThread_event_pc hp hX hf hst hubf
    subst hs
    obtain ⟨t, ins, o, hat, hinv, hcode, hf'⟩ := valueThread_fired_site hp hX hf hst hubf
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : f.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  have key : ∀ j ≤ k, ∀ f, X.get (g, j) = some f →
      Wg0.SinkInv P ((X.tr g).take j) f.pc := by
    intro j
    induction j with
    | zero =>
      intro _ f hf
      obtain ⟨s, hst, hslot, hpre, -, -, -⟩ := hF 0 (Nat.zero_le _)
      have hpc' := valueThread_event_pc hp hX hf hst (noUb_kind hnu hf)
      obtain ⟨q0, n⟩ := s
      rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
      · obtain rfl : q0 = .inl b := hb
        have hlt := hstart 0 f _ b n hf hst rfl
        exact ⟨fun _ => Wg0.skWord_pre (hpre b rfl), fun h => by omega, fun h => by omega⟩
      · obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
        have hin := congrArg Prod.fst (Option.some.inj (Option.some.inj hst))
        have h0 := Wg0.enter_smr (P := P) (L := L) (g := g) (b := (startupCode P L g).init) hin
        have hp103 : f.pc = 103 := by
          have : f.pc = d.c.site.pc := hpc'
          rw [this, h0]; rfl
        exact ⟨fun _ => Wg0.skWord_pre (fun f hf => by simp at hf), fun h => by omega,
          fun h => by omega⟩
    | succ j ih =>
      intro hj f hf
      obtain ⟨s, hst, hslot, hpre, -, hPrev, -⟩ := hF (j + 1) hj
      have hpc' := valueThread_event_pc hp hX hf hst (noUb_kind hnu hf)
      obtain ⟨q0, n⟩ := s
      rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
      · obtain rfl : q0 = .inl b := hb
        have hlt := hstart (j + 1) f _ b n hf hst rfl
        exact ⟨fun _ => Wg0.skWord_pre (hpre b rfl), fun h => by omega, fun h => by omega⟩
      · obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
        have hp' : f.pc = d.c.site.pc := hpc'
        rcases hPrev d rfl j rfl with ⟨hs, hlt⟩ | ⟨f', c, hf', hpcf, hsucc, -⟩
        · have hp103 : f.pc = 103 := by rw [hp', hs]; rfl
          exact ⟨fun _ => Wg0.skWord_pre hlt, fun h => by omega, fun h => by omega⟩
        · have hfj : X.get (g, j) = some f' := hf'
          have h1 := Wg0.sinkInv_step hp (ih (by omega) f' hfj) hpcf hsucc (hnc j f' hfj)
          rw [← trace_take_succ hfj] at h1
          rw [hp']
          exact h1
  obtain ⟨-, -, h3⟩ := key k le_rfl e he
  rcases h3 hge with h | ⟨f, hfm, a, bs, x, h1, h2, h3, h4⟩
  · exact Or.inl h
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hfm
    rw [List.getElem?_take] at hj
    split at hj
    · exact Or.inr ⟨j, f, x, a, bs, by omega, hj, h1, h2, h3, h4⟩
    · cases hj

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidCore
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepLd2
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Lemmas.Kernel.FullVote
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbOut
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockFull
import Lemmas.V5.Step.Matrix
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
import Lemmas.V5.Core.Tmpl
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefCount
import Lemmas.Protocol.UnitHandoff
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.PayEpi
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepAll

section

section

-- domain: consistent
public section

/-! # The finished blocks of a trace

The finished blocks `(w0Fin l).1` of a prefix of a lane of warpgroup 0 are the blocks cut at the
arrivals at pc 1122 (no block closes before the arrival at pc 200: `w0_noEarly`), so a later
prefix extends them, and the block closed by the event at index `K0` is the entry of index
`(w0Fin (take K0)).1.length` of every later prefix's finished blocks (`w0Fin_block_of_close`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem w0Scan_length (l : List Event) : (w0Scan l).1.length = w0Closed l := by
  induction l using List.reverseRecOn with
  | nil => simp [w0Scan, w0Closed]
  | append_singleton l e ih =>
    unfold w0Closed at ih ⊢
    rw [w0Scan_snoc, List.countP_append]
    by_cases h1 : e.pc = w0ArrSPc <;> simp [h1, ih]

/-- Under no early close the finished blocks are the scan's. -/
theorem w0Fin_eq_scan {l : List Event} (h : W0NoEarlyClose l) : w0Fin l = w0Scan l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have ih := ih h.init
    have hne : ¬ (w0ArrLPc = w0ArrSPc) := by unfold w0ArrLPc w0ArrSPc; decide
    rw [w0Fin_snoc, w0Scan_snoc, ih]
    by_cases h1 : e.pc = w0ArrSPc
    · simp [h1]
    · by_cases h2 : e.pc = w0ArrLPc
      · have h0 := h l.length (by simp) (by simp [h2])
        simp only [List.take_left'] at h0
        have hl : (w0Scan l).1.length = 0 := by rw [w0Scan_length]; exact h0
        have hl' := List.length_eq_zero_iff.mp hl
        simp [h2, hl']
      · simp [h1, h2]

theorem w0Scan_prefix (l ex : List Event) : (w0Scan l).1 <+: (w0Scan (l ++ ex)).1 := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex e ih =>
    rw [← List.append_assoc, w0Scan_snoc]
    by_cases h1 : e.pc = w0ArrSPc
    · simp only [h1, ite_true]
      exact ih.trans (List.prefix_append _ _)
    · simp only [h1, ite_false]
      exact ih

/-- **A closed block is an entry of every later prefix's finished blocks**: the event at index
`K0` at pc 1122 closes the block in progress before it, the entry of index
`(w0Fin (take K0)).1.length` of the finished blocks of the prefix of length `k > K0`. -/
theorem w0Fin_block_of_close (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {K0 k : Nat} {c0 : Event}
    (hc0 : X.get (g, K0) = some c0) (hpc : c0.pc = 1122) (hk : K0 < k)
    (hal : LaneUbFree X g k) :
    (w0Fin ((X.tr g).take k)).1[(w0Fin ((X.tr g).take K0)).1.length]? =
      some (w0Fin ((X.tr g).take K0)).2 := by
  have hpre : (X.tr g).take (K0 + 1) = (X.tr g).take K0 ++ [c0] := by
    have : (X.tr g)[K0]? = some c0 := hc0
    rw [List.take_add_one, this]; rfl
  have htk : (X.tr g).take k = (X.tr g).take (K0 + 1) ++ ((X.tr g).take k).drop (K0 + 1) := by
    have h1 : ((X.tr g).take k).take (K0 + 1) = (X.tr g).take (K0 + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    conv_lhs => rw [← List.take_append_drop (K0 + 1) ((X.tr g).take k), h1]
  have hs : w0Scan ((X.tr g).take (K0 + 1)) =
      ((w0Scan ((X.tr g).take K0)).1 ++ [(w0Scan ((X.tr g).take K0)).2], []) := by
    rw [hpre, w0Scan_snoc]
    simp [hpc, w0ArrSPc]
  have h1 := w0Scan_prefix ((X.tr g).take (K0 + 1)) (((X.tr g).take k).drop (K0 + 1))
  rw [hs] at h1
  obtain ⟨t, ht⟩ := h1
  rw [w0Fin_eq_scan (w0_noEarly_pre hp hX hFw hw hal), htk,
    w0Fin_eq_scan (w0_noEarly_pre hp hX hFw hw (hal.mono hk.le))]
  simp only at ht
  rw [← ht]
  simp

/-- **The first closing event after an index**: a closing event (pc 1122) at `K` after `j` has a
first one `K0 ≤ K`, no event between `j` and `K0` at pc 1122. -/
theorem w0_first_close {X : Execution} {g j K : Nat} {c : Event} (hK : X.get (g, K) = some c)
    (hc : c.pc = 1122) (hjK : j < K) :
    ∃ K0, j < K0 ∧ K0 ≤ K ∧ (∃ c0, X.get (g, K0) = some c0 ∧ c0.pc = 1122) ∧
      ∀ q, j < q → q < K0 → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122 := by
  have hex : ∃ n, ∃ ev, X.get (g, j + 1 + n) = some ev ∧ ev.pc = 1122 :=
    ⟨K - (j + 1), c, by rw [show j + 1 + (K - (j + 1)) = K by omega]; exact hK, hc⟩
  classical
  obtain ⟨c0, hc0, hc0pc⟩ := Nat.find_spec hex
  have hmin : ∀ q < Nat.find hex, ∀ ev, X.get (g, j + 1 + q) = some ev → ev.pc ≠ 1122 :=
    fun q hq ev hev h => Nat.find_min hex hq ⟨ev, hev, h⟩
  have hn0 : Nat.find hex ≤ K - (j + 1) := Nat.find_min' hex ⟨c, by
    rw [show j + 1 + (K - (j + 1)) = K by omega]; exact hK, hc⟩
  refine ⟨j + 1 + Nat.find hex, by omega, by omega, ⟨c0, hc0, hc0pc⟩, fun q hq1 hq2 ev hev => ?_⟩
  exact hmin (q - (j + 1)) (by omega) ev
    (by rw [show j + 1 + (q - (j + 1)) = q by omega]; exact hev)

/-- **No closing event between two indices**: the closed blocks of the prefixes are the same. -/
theorem w0Closed_take_eq {X : Execution} {g k K0 : Nat} (hkK : k ≤ K0)
    (h : ∀ q, k ≤ q → q < K0 → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    w0Closed ((X.tr g).take K0) = w0Closed ((X.tr g).take k) := by
  have h0 : ((X.tr g).take K0).take k = (X.tr g).take k := by
    rw [List.take_take, Nat.min_eq_left hkK]
  have h1 : (X.tr g).take K0 = (X.tr g).take k ++ ((X.tr g).take K0).drop k := by
    conv_lhs => rw [← List.take_append_drop k ((X.tr g).take K0), h0]
  have h2 : (((X.tr g).take K0).drop k).countP (fun e => e.pc = w0ArrSPc) = 0 := by
    refine List.countP_eq_zero.mpr fun a ha => ?_
    obtain ⟨q, hq, hqa⟩ := List.mem_iff_getElem.mp ha
    have hq0 := hq
    simp only [List.length_drop, List.length_take] at hq
    have hget : X.get (g, k + q) = some a := by
      have h3 : (((X.tr g).take K0).drop k)[q]? = some a := by
        rw [List.getElem?_eq_getElem hq0, hqa]
      rw [List.getElem?_drop, List.getElem?_take] at h3
      have hqK : k + q < K0 := by omega
      have h4 : (X.tr g)[k + q]? = some a := by simpa [hqK, Nat.add_comm] using h3
      exact h4
    have := h (k + q) (by omega) (by omega) a hget
    unfold w0ArrSPc
    simpa using this
  unfold w0Closed
  rw [h1, List.countP_append, h2]
  simp

theorem w0Closed_mono {l : List Event} {a b : Nat} (h : a ≤ b) :
    w0Closed (l.take a) ≤ w0Closed (l.take b) := by
  have : l.take a = (l.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  unfold w0Closed
  rw [this]
  exact (List.take_sublist _ _).countP_le

/-- **No closing event between two indices with the same closed count.** -/
theorem w0_noClose_between {X : Execution} {g k K : Nat}
    (h : w0Closed ((X.tr g).take K) = w0Closed ((X.tr g).take k)) :
    ∀ q, k ≤ q → q < K → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122 := by
  intro q hkq hqK ev hev hpc
  have hpre : (X.tr g).take (q + 1) = (X.tr g).take q ++ [ev] := by
    have : (X.tr g)[q]? = some ev := hev
    rw [List.take_add_one, this]; rfl
  have h1 : w0Closed ((X.tr g).take (q + 1)) = w0Closed ((X.tr g).take q) + 1 := by
    unfold w0Closed
    rw [hpre, List.countP_append]
    simp [hpc, w0ArrSPc]
  have h2 := w0Closed_mono (l := X.tr g) hkq
  have h3 := w0Closed_mono (l := X.tr g) (show q + 1 ≤ K by omega)
  omega

/-- **The carried row sum is nonnegative.** -/
theorem w0Carry_nonneg (sc : ℝ) (bs : List (List Event)) : 0 ≤ (w0Carry sc bs).2 :=
  Wg0.Data.w0Carry_l_nonneg sc bs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # Every closed block has its exchange load

The block closed by the event at pc 1122 at index `K` has an event at pc 572 before it
(`w0_boundSeen`), a read (`wg0_peerPlace`) after `2 r + 2` barrier-9 events, `r` the number of
blocks closed before (`w0_load_of_close`). The `t`-th closing event exists for every `t` below the
number of closed blocks (`w0_close_idx`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- An event of the block in progress is an entry of the list with no closing event after it. -/
theorem w0Scan_snd_idx {l : List Event} {f : Event} (h : f ∈ (w0Scan l).2) :
    ∃ i, l[i]? = some f ∧ w0Closed (l.take i) = w0Closed l := by
  induction l using List.reverseRecOn with
  | nil => simp [w0Scan] at h
  | append_singleton l e ih =>
    rw [w0Scan_snoc] at h
    by_cases h1 : e.pc = w0ArrSPc
    · simp [h1] at h
    · simp only [h1, ite_false, List.mem_append, List.mem_singleton] at h
      have hc : w0Closed (l ++ [e]) = w0Closed l := by
        unfold w0Closed; rw [List.countP_append]; simp [h1]
      rcases h with h | h
      · obtain ⟨i, hi, hc'⟩ := ih h
        have hil : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
        refine ⟨i, by rw [List.getElem?_append_left hil]; exact hi, ?_⟩
        rw [List.take_append_of_le_length hil.le, hc, hc']
      · refine ⟨l.length, by simp [h], ?_⟩
        rw [List.take_left, hc]

/-- **The `t`-th closing event** of a list exists for `t` below its number of closed blocks. -/
theorem w0_close_idx {l : List Event} {t : Nat} (ht : t < w0Closed l) :
    ∃ K c, l[K]? = some c ∧ c.pc = 1122 ∧ w0Closed (l.take K) = t := by
  induction l using List.reverseRecOn with
  | nil => simp [w0Closed] at ht
  | append_singleton l e ih =>
    have hc : w0Closed (l ++ [e]) = w0Closed l + if e.pc = w0ArrSPc then 1 else 0 := by
      unfold w0Closed; rw [List.countP_append]; simp
    by_cases h1 : e.pc = w0ArrSPc
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : t < w0Closed l
      · obtain ⟨K, c, hK, hpc, hct⟩ := ih h2
        have hil : K < l.length := (List.getElem?_eq_some_iff.mp hK).1
        exact ⟨K, c, by rw [List.getElem?_append_left hil]; exact hK, hpc, by
          rw [List.take_append_of_le_length hil.le]; exact hct⟩
      · refine ⟨l.length, e, by simp, h1, ?_⟩
        rw [List.take_left]
        omega
    · simp only [h1, ↓reduceIte] at hc
      obtain ⟨K, c, hK, hpc, hct⟩ := ih (by omega)
      have hil : K < l.length := (List.getElem?_eq_some_iff.mp hK).1
      exact ⟨K, c, by rw [List.getElem?_append_left hil]; exact hK, hpc, by
        rw [List.take_append_of_le_length hil.le]; exact hct⟩

open Wg0 Wg0.Data in
/-- **A closed block has its exchange load**: the closing event at index `K` has an event at pc 572
before it, a read, in the same block, after `2 r + 2` barrier-9 events (`r` the blocks closed
before `K`). -/
theorem w0_load_of_close (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {K : Nat} (hal : LaneUbFree X g K)
    {c0 : Event} (hub0 : ∀ f, c0.kind ≠ .ub f) (hv : W0Valid P.scale ((X.tr g).take K))
    (hc0 : X.get (g, K) = some c0) (hpc : c0.pc = 1122) :
    ∃ k a bs, k < K ∧ X.get (g, k) = some ⟨572, .rd a bs⟩ ∧
      ((X.tr g).take k).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take K)).1.length + 2 := by
  obtain ⟨-, hs, -⟩ := w0_boundSeen hp hX hFw hw hc0 hub0 (by omega)
    hv
  obtain ⟨f, hfm, hf572⟩ := hs (by omega) (by omega)
  have hfs : f ∈ (w0Scan ((X.tr g).take K)).2 := by rw [← w0Fin_snd]; exact hfm
  obtain ⟨i, hi, hci⟩ := w0Scan_snd_idx hfs
  have hiK : i < K := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (g, i) = some f := by
    rw [List.getElem?_take_of_lt hiK] at hi
    exact hi
  have hat : MbarRow.Wg0At L g f.pc := ⟨hw, by omega, by omega⟩
  obtain ⟨-, hrd⟩ := wg0_peerPlace hp hX hFw hget (NoUbBefore.ne hal hiK hget) hat (by omega)
  obtain ⟨a, bs, hk, -⟩ := hrd (by omega)
  obtain ⟨pcf, kd⟩ := f
  simp only at hf572 hk
  subst hf572 hk
  refine ⟨i, a, bs, hiK, hget, ?_⟩
  have h1 := w0_cnt_exch hp hX hFw hw hget (NoUbBefore.ne hal hiK hget) (Or.inl rfl)
  rw [h1, w0Fin_length (w0_noEarly_pre hp hX hFw hw (hal.mono hiK.le)),
    w0Fin_length (w0_noEarly_pre hp hX hFw hw hal)]
  rw [List.take_take, Nat.min_eq_left hiK.le] at hci
  rw [hci]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The closing arrival of a finished block

A block `t` closed by a prefix (`t < w0Closed`) of lane `g` has its closing arrival at pc 1122
with the `soReady` arrivals of `t` blocks before it (`w0_block_arrive`), the premise of the
block-boundary facts (`wg0_arm`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The arrival that closes block `t`** (the lane `g`, a prefix `K` with more than `t` closed
blocks). -/
theorem w0_block_arrive (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g K t : Nat} (hw : warp L g < 4)
    (ht : t < w0Closed ((X.tr g).take K)) :
    ∃ ia l tx cnt rel sc, X.get (g, ia) = some ⟨1122, .arrive l tx cnt rel sc⟩ ∧
      w0Closed ((X.tr g).take ia) = t ∧
      ∀ b : Fin 2, arrivals (mbarLoc L (g / L.block) (.soReady b)) ((X.tr g).take ia) =
        ringUses 2 b.val t := by
  obtain ⟨ia, c, hc, hpc, hct⟩ := w0_close_idx ht
  have hlt : ia < K := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (g, ia) = some c := by
    rw [List.getElem?_take_of_lt hlt] at hc
    exact hc
  rw [List.take_take, Nat.min_eq_left hlt.le] at hct
  have harr := (arr_pc hp hX hFw hw hget (noUb_kind hnu hget)).1.mp hpc
  obtain ⟨pc, kd⟩ := c
  simp only at hpc
  subst hpc
  have key : ∃ l tx cnt rel sc, kd = .arrive l tx cnt rel sc := by
    cases kd <;> simp [arrivesOn, sourceArrive] at harr ⊢
  obtain ⟨l, tx, cnt, rel, sc, rfl⟩ := key
  obtain ⟨r, harr', -⟩ := wg0_arm hp hX hFw hnu hw hget
  have hrt : r = t := by
    have h1 := w0Closed_arrs hp hX hFw hw (k := ia) hnu
    unfold arrs2 at h1
    have h2 := harr' 0
    have h3 := harr' 1
    have e0 : loc L g (.soReady 0) = mbarLoc L (g / L.block) (.soReady 0) := rfl
    have e1 : loc L g (.soReady 1) = mbarLoc L (g / L.block) (.soReady 1) := rfl
    simp only [Fin.val_zero, Fin.val_one] at h2 h3
    unfold ringUses at h2 h3
    rw [e0, e1, h2, h3] at h1
    omega
  subst hrt
  exact ⟨ia, l, tx, cnt, rel, sc, hget, hct, harr'⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The block of a validity read

The validity read of warpgroup 0 at pc 289 reads the word of the slot `s` of its block `r`, the
number of blocks the lane has closed before it (`w0Closed`), at use `u = r / 4`: `r = 4 u + s`
(`wg0_vmBlk`; `wg0_vmUse` without the block). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The site at pc 289 is the validity read. -/
private theorem vm_of_pc' {s : Wg0.Site} (h : s.pc = 289) : s = .vm := by
  cases s with
  | sld a k => revert a k h; decide
  | pst k | pld k => revert k h; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c
    | otma c => revert c h; decide
  | ost2 c k => revert c k h; decide
  | _ => revert h; decide

/-- **The block of a validity read**: slot `s`, use `u`, and `4 u + s` blocks closed before it. -/
theorem wg0_vmBlk_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} (hal : LaneUbFree X g k) {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨289, .rd a bs⟩) (hat : MbarRow.Wg0At L g 289) :
    ∃ s : Fin 4, ∃ u, MemRow.WsAcc L (g / L.block)
        (221696 + 8 * s.val + 4 * ((L.tidOf g).x / 32 / 2)) 4 a ∧
      okPolls (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.coordFree s)) ((X.tr g).take k) = u ∧
      w0Closed ((X.tr g).take k) = 4 * u + s.val := by
  obtain ⟨hw4, hr⟩ := hat
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw4
  have hm : MemRow.MemEvent ⟨289, .rd a bs⟩ := .inl ⟨a, bs, rfl⟩
  obtain ⟨d, hR, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (Wg0.memEvent_noUb hm) hr
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hpc
  obtain rfl := vm_of_pc' hpc.symm
  simp only [Wg0.RefCore, Wg0.RefAt, Wg0.Site.reg, Wg0.Site.idx, Wg0.Control.D.words] at hc
  obtain ⟨r, ⟨-, -, -, -, -, hv, -⟩, hq, ha⟩ := hc
  dsimp only at hq ha
  have hr4 : r % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨a', bs', hk, hws⟩ := Wg0.rdAt_ws hm hE (Wg0.vm_loc hp ht (d := ⟨.vm, el, a0, l0, l1,
    cnt, bi, vs, pv, sl, ps, vt⟩) hv hr4)
  cases hk
  refine ⟨⟨r % 4, hr4⟩, r / 4, by simpa [tidOf] using hws, ?_, ?_, ?_⟩
  · show okPolls (MbarRow.loc L g (.coordReady ⟨r % 4, hr4⟩)) _ = _
    rw [wg0_okPolls hp hX hFw hw4, hq, Wg0.acq_ready hp]
    simp [Wg0.use, Wg0.ind, ringUses_here rfl hr4]
  · show arrivals (MbarRow.loc L g (.coordFree ⟨r % 4, hr4⟩)) _ = _
    rw [wg0_arrivals hp hX hFw hw4, ha, Wg0.arr_free hp]
    simp [Wg0.use, Wg0.ind, ringUses_here rfl hr4]
  · rw [w0Closed_arrs hp hX hFw hw4 hal]
    unfold MbarRow.arrs2
    rw [wg0_arrivals hp hX hFw hw4, wg0_arrivals hp hX hFw hw4, ha, ha,
      Wg0.arr_so hp _ _ _ 0, Wg0.arr_so hp _ _ _ 1]
    simp [ringUses]
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: complete
public section

/-! # The vote of every block of a complete lane

A lane of warpgroup 0 that exits has made one full-mask vote per block (`vote_cnt_exit`): for
each block `t` below the CTA's block count its `t`-th vote exists, is the `any` vote at pc 578
with the block's own `t` finished blocks before it, records `w0VoteIn` of the trace before it
(`w0_vote_input`), and is followed by the closing event of its block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- **The `t`-th vote of a lane** (complete, valid rows): the lane's `t`-th full-mask vote is at
pc 578, the `any` vote of the full mask, has `t` votes and `t` finished blocks before it, records
`w0VoteIn`, and the lane closes `t + 1` blocks in all. -/
theorem w0_vote_exists (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hy : y < L.threads)
    (hv : W0Trace P X y) (hC : Complete L X)
    (hex103 : ∀ k pc, X.get (y, k) = some ⟨pc, .exit⟩ → 103 ≤ pc)
    {t : Nat} (ht : t < blocksOf P L (y / L.block)) :
    ∃ j a r, X.get (y, j) = some ⟨578, .voteMode .any (2 ^ 32 - 1) a r⟩ ∧
      ((X.tr y).take j).countP (voteWith (2 ^ 32 - 1)) = t ∧
      (w0Fin ((X.tr y).take j)).1.length = t ∧ a = w0VoteIn P.scale ((X.tr y).take j) ∧
      t + 1 ≤ (w0Fin (X.tr y)).1.length := by
  obtain ⟨pcx, hlast⟩ := (hC.1 _ hy).resolve_left (noCanceled hX _)
  have hlast' := hlast
  rw [List.getLast?_eq_getElem?] at hlast'
  have hex : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hlast'
  have h103 := hex103 _ _ hex
  obtain ⟨σ, hσ, -, -, -, -⟩ := ev_at hp hX hFw hex (fun _ h => by cases h)
  have hcnt := vote_cnt_exit hp hX hFw hnu hw hy hσ hex
  obtain ⟨j, e, hjk, he, hvw, hc⟩ := exists_nthEv (X := X) (p := voteWith (2 ^ 32 - 1)) (g := y)
    (k := (X.tr y).length - 1) (n := t) (by unfold vCnt at hcnt; omega)
  obtain ⟨hpc, a, r, hk⟩ := w0_voteKind hp hX hFw hnu hw hy he hvw
  obtain ⟨hc2, -⟩ := w0_vote_ord hp hX hFw hnu hw he hpc
  have hin := w0_vote_input hp hX hFw hw he hpc (hv.take (j + 1)) _ a r hk
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hpc hk
  refine ⟨j, a, r, he, hc, hc2.symm.trans hc, hin, ?_⟩
  obtain ⟨K, c, hjK, hK, hKpc⟩ := w0_closed_of_exit hp hX hFw hw hv hlast h103 j _ he
    (by show 566 ≤ 578; omega) (by show 578 ≤ 1121; omega)
  have hno := w0_noEarly hp hX hFw hnu hw
  have h1 : w0Closed ((X.tr y).take (K + 1)) = w0Closed ((X.tr y).take K) + 1 := by
    have hpre : (X.tr y).take (K + 1) = (X.tr y).take K ++ [c] := by
      have : (X.tr y)[K]? = some c := hK
      rw [List.take_add_one, this]; rfl
    unfold w0Closed
    rw [hpre, List.countP_append]
    simp [hKpc, w0ArrSPc]
  have h2 := w0Closed_mono (l := X.tr y) (show j ≤ K by omega)
  have h3 := w0Closed_mono (l := X.tr y) (show K + 1 ≤ (X.tr y).length by
    exact (List.getElem?_eq_some_iff.mp hK).1)
  rw [List.take_length] at h3
  have hlt : (w0Fin (X.tr y)).1.length = w0Closed (X.tr y) := by
    have := w0Fin_length (hno (X.tr y).length)
    rwa [List.take_length] at this
  have hj : (w0Fin ((X.tr y).take j)).1.length = w0Closed ((X.tr y).take j) :=
    w0Fin_length (hno j)
  have hjt : (w0Fin ((X.tr y).take j)).1.length = t := hc2.symm.trans hc
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from EpiPe.lean
/-! # The epilogue's row-sum word

The load at pc 1157 is followed by pcs of at least 1178 (`w0_next_1157`), so the word the block in
progress holds as the peer's row sum (`w0EpiPe`) is the value of that load at any later event of
the epilogue, and the finished blocks are those before the load (`w0_epiPe_fin`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The peer's row-sum word at a later event**: the load at index `kp` (pc 1157), no closing event
before the event at `k`: the block's word `w0EpiPe` is the load's value and the finished blocks are
those at the load. -/
theorem w0_epiPe_fin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hv : W0Trace P X g)
    {kp k : Nat} {f : Event} {a : Acc} {bs : List (Option Byte)}
    (hf : X.get (g, kp) = some f) (hpc : f.pc = 1157) (hk : f.kind = .rd a bs) (hkp : kp < k)
    (hKl : k < (X.tr g).length)
    (hfirst : ∀ q, kp < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    w0EpiPe (w0Scan ((X.tr g).take k)).2 = (rebuild 3 bs).toOption.getD (.pred false) ∧
      (w0Fin ((X.tr g).take k)).1 = (w0Fin ((X.tr g).take kp)).1 := by
  obtain ⟨ex, hexpc, hfin, hl⟩ := w0_tail hp hX hFw hw (hv.take _) hf (by omega) (by omega)
    (lo := 1178) (by omega)
    (fun e' he' hu => by
      rcases w0_next_1157 hp hX hFw hw hf hpc he' hu hv with h | h <;> omega)
    hkp hKl hfirst
  refine ⟨?_, hl⟩
  rw [← w0Fin_snd, hfin]
  unfold w0EpiPe
  rw [w0Last_ext _ _ _ _ (fun f hf => by have := hexpc f hf; simp; omega), w0Last_snoc]
  simp [hpc, w0RdVal, hk]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from MstWord.lean
/-! # The words of the exchange stores, for the upper modules

`w0_mst_valueW` and `w0_est_value` of `EpiValue` with its role internals kept behind a private
import. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The word of the exchange store** (valid rows): see `w0_mst_valueW`. -/
theorem w0_mst_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 566)
    (hv : W0Valid P.scale ((X.tr g).take k)) {w : W0Words} (hwok : W0Ok P.scale w)
    (hhi : (w0Words (w0Fin ((X.tr g).take k)).2).hi = w.hi)
    (hmw : (w0Words (w0Fin ((X.tr g).take k)).2).mw = w.mw)
    (hpw : ∀ j, (w0Words (w0Fin ((X.tr g).take k)).2).pw j = w.pw j) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧ ScoreWord v := by
  intro a bs hk
  obtain ⟨v, h1, h2, -, h4⟩ := w0_mst_valueW hp hX hFw hw he hpc hv hwok hhi hmw hpw a bs hk
  exact ⟨v, h1, h2, h4⟩

/-- **The word of the row-sum store** (valid rows): see `w0_est_value`. -/
theorem w0_est_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 1155)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧
      Rd v ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1)
        (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 : ℝ) : EReal) :=
  w0_est_value hp hX hFw hw he hpc hv

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PeerWord.lean
/-! # The words a lane of warpgroup 0 exchanges

The store at pc 566 (the lane's scaled row maximum) or at pc 1155 (its carried row sum) writes a
clean scalar word that reads as `w0Loc` of the words of the lane's block that closes after the
store (`hcl`: every store at pc 566 has a closing event after it), resp. as `w0ESum`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

open Wg0 Wg0.Data in
/-- A store of the exchange (pc 566 or 1155) of a lane of warpgroup 0 writes a scalar word. -/
theorem peer_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {h : Nat} (hh : warp L h < 4) (hv : W0Trace P X h)
    (hcl : ∀ j f, X.get (h, j) = some f → f.pc = 566 →
      ∃ K c, j < K ∧ X.get (h, K) = some c ∧ c.pc = 1122)
    {j : Nat} {f : Event} {a' : Acc} {ws : List Byte} (hf : X.get (h, j) = some f)
    (hpc : f.pc = 566 ∨ f.pc = 1155) (hk : f.kind = .wr a' ws) :
    ∃ v : Value, ws = v.toBytes ∧ Scal v ∧ Clean v ∧
      ((f.pc = 566 ∧ ∃ K0 c0, j < K0 ∧ X.get (h, K0) = some c0 ∧ c0.pc = 1122 ∧
        (w0Fin ((X.tr h).take K0)).1 = (w0Fin ((X.tr h).take j)).1 ∧
        Rd v (w0Loc P.scale (w0Words (w0Fin ((X.tr h).take K0)).2))) ∨
      (f.pc = 1155 ∧ Rd v ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr h).take j)).1)
        (w0Carry P.scale (w0Fin ((X.tr h).take j)).1).2 : ℝ) : EReal))) := by
  rcases hpc with hpc | hpc
  · obtain ⟨K, c, hjK, hK, hc⟩ := hcl j f hf hpc
    obtain ⟨K0, hj0, -, ⟨c0, hc0, hc0pc⟩, hsame, hval⟩ :=
      w0_mst_value_fin hp hX hFw hh (hv.take (K + 1)) hf hpc hK (noUb_kind hnu hK) hc hjK
    obtain ⟨v, hv1, hv2, hv3⟩ := hval a' ws hk
    exact ⟨v, hv1, hv2, hv3.1, .inl ⟨hpc, K0, c0, hj0, hc0, hc0pc, hsame, hv3⟩⟩
  · obtain ⟨v, hv1, hv2, hv3⟩ := w0_est_value hp hX hFw hh hf hpc (hv.take j) a' ws hk
    exact ⟨v, hv1, hv2, hv3.1, .inr ⟨hpc, hv3⟩⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PStoreAt.lean
/-! # A P store writes four bytes at its place

A write event of a lane of warpgroup 0 at pc `704 + j` is the lane's P store `(j, el)` for some
`el < 4`: it writes 4 bytes at `4096 (w / 2) + 512 (w % 2) + 16 l + 1024 j + 4 el` of `pExchange`
(`Wg0.ost_acc`, the place of `wg0_pStores`, here for any event of the pc). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A write at pc `704 + j` is a P store at its place.** -/
theorem wg0_ostAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k j : Nat} {a : Acc} {bs : List Byte}
    (hw : warp L g < 4) (hj : j < 4) (he : X.get (g, k) = some ⟨704 + j, .wr a bs⟩) :
    ∃ el < 4, a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 / 2) + 512 * (tidOf L g / 32 % 2) +
        16 * (tidOf L g % 32) + 1024 * j + 4 * el) := by
  have hub : ∀ f, (⟨704 + j, .wr a bs⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc (by simp only; omega)
  have hs : d.site = .ost ⟨j, hj⟩ := Wg0.Data.site_pc_ost hj hpc.symm
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw
  obtain ⟨hel, a', bs', hkind, hsz, hloc⟩ := Wg0.ost_acc hp ht hs hE.2 hub
  simp only [Kind.wr.injEq] at hkind
  obtain ⟨rfl, -⟩ := hkind
  exact ⟨d.el, hel, hsz, hloc⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PmFin.lean
/-! # The partner's maximum a closed block holds

The exchange load at pc 572 of a block is the last event at pc 572 of the block in progress up to
its closing event (the arrival at pc 1122): after it the next event is at pc 578 and the pcs do not
fall (`w0_pc_mono`), so no later event of the block is at pc 572. The block's word `pm`
(`w0Words`) is therefore the value that load read. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The word `pm` of a closed block is the value of its exchange load**: the load at index `j`
(pc 572), the event `c0` at `K0 > j` closing the block (no event at pc 1122 between). -/
theorem w0_pm_fin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j K0 : Nat}
    (hv : W0Valid P.scale ((X.tr g).take K0)) {e c0 : Event} {a : Acc}
    {bs : List (Option Byte)} (he : X.get (g, j) = some e)
    (hpc : e.pc = 572) (hk : e.kind = .rd a bs) (hK : X.get (g, K0) = some c0)
    (hjK : j < K0)
    (hfirst : ∀ q, j < q → q < K0 → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    (w0Words (w0Fin ((X.tr g).take K0)).2).pm = (rebuild 3 bs).toOption.getD (.pred false) := by
  have hKl : K0 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨ex, hexpc, hfin, -⟩ := w0_tail hp hX hFw hw hv he (by omega) (by omega)
    (lo := 578) (by omega) (fun e' he' hu =>
      (w0_next_572 hp hX hFw hw he hpc he' hu (W0Valid.take_le hv (by omega))).ge) hjK hKl
    hfirst
  simp only [w0Words]
  rw [hfin, w0Last_ext _ _ _ _ (fun f hf => by have := hexpc f hf; simp; omega), w0Last_snoc]
  simp [hpc, w0RdVal, hk]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PmRd.lean
/-! # The exchange word of a closed block reads as its extended real

At the closing event of a block the block's words are valid (`W0Valid`), so its exchange word `pm`
reads as the extended real `w0FE pm` (`w0_pm_rd`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {X : Execution} {g : Nat}

/-- **The exchange word of a closed block** reads as `w0FE` of itself. -/
theorem w0_pm_rd {K0 : Nat}
    (hv : W0Valid P.scale ((X.tr g).take (K0 + 1))) {c0 : Event}
    (hK : X.get (g, K0) = some c0) (hc : c0.pc = 1122) :
    Rd (w0Words (w0Fin ((X.tr g).take K0)).2).pm
      (w0FE (w0Words (w0Fin ((X.tr g).take K0)).2).pm) := by
  have hpre : (X.tr g).take (K0 + 1) = (X.tr g).take K0 ++ [c0] := by
    have : (X.tr g)[K0]? = some c0 := hK
    rw [List.take_add_one, this]; rfl
  have hfin : w0Fin ((X.tr g).take K0 ++ [c0]) =
      ((w0Fin ((X.tr g).take K0)).1 ++ [(w0Fin ((X.tr g).take K0)).2], []) := by
    rw [w0Fin_snoc]; simp [hc, w0ArrSPc]
  have hwok : W0Ok P.scale (w0Words (w0Fin ((X.tr g).take K0)).2) := by
    have hvK := hv
    rw [hpre] at hvK
    exact hvK.now.1 _ (by rw [hfin]; simp)
  exact Wg0.Data.w0_rd_pm hwok

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PstAt.lean
/-! # A peer store writes sixteen bytes at its place

A write event of a lane of warpgroup 0 at pc `403 + 10 k` is the lane's peer store `k`: it writes
16 bytes at `4096 (w ^^^ 2) + 16 l + 512 k` of `pExchange` (`Wg0.pst_loc`, here for any event of
the pc). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An event at pc `403 + 10 k` is a peer store at its place**: a write of the 16 bytes of the
quadrant of the lane's partner warp. -/
theorem wg0_pstAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k k0 : Nat} {e : Event}
    (hw : MbarRow.warp L g < 4) (hk0 : k0 < 8) (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 403 + 10 * k0) :
    ∃ a bs, e.kind = .wr a bs ∧ MemRow.WsAcc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 ^^^ 2) + 16 * (tidOf L g % 32) + 512 * k0) 16 a := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' (by omega)
  have hs : d.site = .pst ⟨k0, hk0⟩ := site_pc_pst hk0 (by rw [← hpc]; exact hpc'.symm)
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw
  have hE2 := hE.2
  unfold Wg0.EvK at hE2
  rw [hs] at hE2
  rcases hE2 with ⟨a, bs, hk, hl, hz⟩ | ⟨f, hf⟩
  · refine ⟨a, bs, hk, ?_, hz⟩
    change a.loc = (smLoc L g (Wg0.pstW L g (warpW L g) ⟨k0, hk0⟩) 0).at _ at hl
    rw [hl, Wg0.pst_loc hp ht ⟨k0, hk0⟩]
    simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]
    omega
  · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

-- domain: valid-rows
public section

/-! # The epilogue's stores with the peer's row sum read off the trace

`w0_ost2_value` and `w0_lse_value` take the peer's row-sum word as a number `p` that the block in
progress holds (`w0EpiPe`), at least zero, and (for the staging stores) zero when the true maximum
is `-inf` (`hrp`). Here the word is read off the trace: the lane's load at pc 1157 (`kp`) returned
a word that reads as `w0ESum rP lP` (`lP` at least zero) and the finished blocks of the lane carry
the maximum `rP` (the partner's, `rmax_carry_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem w0ESum_nonneg {r : EReal} {l : ℝ} (h : 0 ≤ l) : 0 ≤ w0ESum r l := by
  unfold w0ESum
  split_ifs <;> simp [h]

theorem w0ESum_bot {l : ℝ} : w0ESum ⊥ l = 0 := by simp [w0ESum]

open Wg0 Wg0.Data in
/-- **The staging stores** with the peer's row sum read off the trace (`w0_ost2_value`, no
`hp0`, no `hrp`). -/
theorem w0_ost2_value_free (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hvt : W0Trace P X g)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) {c : Fin 4} {j : Fin 8}
    (hpc : e.pc = ost2Base c + j.val) {sk : EReal} {O : Nat → ℝ}
    (hsk : Rd (w0SkWord ((X.tr g).take k)) sk)
    (hlen : (w0EpiO (w0Scan ((X.tr g).take k)).2).length = 64)
    (hO : ∀ i < 64, Rd ((w0EpiO (w0Scan ((X.tr g).take k)).2).getD i (.pred false)) (O i))
    {kp : Nat} {f : Event} {a' : Acc} {bs' : List (Option Byte)}
    (hf : X.get (g, kp) = some f) (hf1157 : f.pc = 1157) (hfk : f.kind = .rd a' bs')
    (hkp : kp < k)
    (hfirst : ∀ q, kp < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122)
    {rP : EReal} {lP : ℝ} (hl : 0 ≤ lP)
    (hrd : Rd ((rebuild 3 bs').toOption.getD (.pred false)) ((w0ESum rP lP : ℝ) : EReal))
    (hcar : w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 = rP) :
    ∀ a bs, e.kind = .wr a bs → ∃ q < 4, a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
        (65536 + 16384 * (tidOf L g / 64) + 128 * (tidOf L g % 64) +
          16 * (j.val ^^^ tidOf L g % 8) + MemRow.wg0OutOff c.val + 4 * q) ∧
      bs = (Assumptions.bf16Pair
      (O (2 * (4 * j.val + q)) * w0EpiF P.scale ((X.tr g).take k) (w0ESum rP lP) sk)
      (O (2 * (4 * j.val + q) + 1) *
        w0EpiF P.scale ((X.tr g).take k) (w0ESum rP lP) sk)).toBytes := by
  have hKl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hpe, -⟩ := w0_epiPe_fin hp hX hFw hw hvt hf hf1157 hfk hkp hKl hfirst
  exact w0_ost2_value hp hX hFw hw he hpc (hvt.take k) (by rw [hpe]; exact hrd)
    (w0ESum_nonneg hl) hsk (fun h => by rw [hcar] at h; rw [h]; exact w0ESum_bot) hlen hO

open Wg0 Wg0.Data in
/-- **The log-sum-exp store** with the peer's row sum read off the trace (`w0_lse_value`). -/
theorem w0_lse_value_free (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hvt : W0Trace P X g)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hpc : e.pc = 1178)
    {kp : Nat} {f : Event} {a' : Acc} {bs' : List (Option Byte)}
    (hf : X.get (g, kp) = some f) (hf1157 : f.pc = 1157) (hfk : f.kind = .rd a' bs')
    (hkp : kp < k)
    (hfirst : ∀ q, kp < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122)
    {rP : EReal} {lP : ℝ} (hl : 0 ≤ lP)
    (hrd : Rd ((rebuild 3 bs').toOption.getD (.pred false)) ((w0ESum rP lP : ℝ) : EReal)) :
    ∀ a bs, e.kind = .wr a bs →
      bs = (w0EpiLse P.scale ((X.tr g).take k) (w0ESum rP lP)).toBytes := by
  have hKl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hpe, -⟩ := w0_epiPe_fin hp hX hFw hw hvt hf hf1157 hfk hkp hKl hfirst
  exact w0_lse_value hp hX hFw hw he hpc (hvt.take k) (by rw [hpe]; exact hrd)
    (w0ESum_nonneg hl)

/-- **The finished blocks at a later event**: no closing event between the row-sum read (index
`kp`, pc 1157) and the event at `k`, so the blocks finished at `k` are those at the read. -/
theorem w0_fin_epi (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hvt : W0Trace P X g)
    {kp k : Nat} {f : Event} {a' : Acc} {bs' : List (Option Byte)}
    (hf : X.get (g, kp) = some f) (hf1157 : f.pc = 1157) (hfk : f.kind = .rd a' bs')
    (hkp : kp < k) (hKl : k < (X.tr g).length)
    (hfirst : ∀ q, kp < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    (w0Fin ((X.tr g).take k)).1 = (w0Fin ((X.tr g).take kp)).1 :=
  (w0_epiPe_fin hp hX hFw hw hvt hf hf1157 hfk hkp hKl hfirst).2

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The events of a finished block

A finished block `t` of a lane's prefix `k` is the block in progress before the closing event
at index `K0` (`w0Fin_block_of_close`); its events are the entries before `K0` with `t` closed
blocks before them (`w0_seg_events`, the converse `w0Scan_mem_of_idx`). The ring counts of the
lane's `soReady` arrivals give the closed blocks (`w0Closed_of_ring`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The ring counts of the `so_ready` arrivals are the closed blocks**: `r` blocks. -/
theorem w0Closed_of_ring (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k r : Nat}
    (h : ∀ b : Fin 2, arrivals (mbarLoc L (g / L.block) (.soReady b)) ((X.tr g).take k) =
      ringUses 2 b.val r) (hal : LaneUbFree X g k) : w0Closed ((X.tr g).take k) = r := by
  rw [w0Closed_arrs hp hX hFw hw hal]
  have h0 := h 0
  have h1 := h 1
  unfold arrs2
  change arrivals (mbarLoc L (g / L.block) (.soReady 0)) _ +
    arrivals (mbarLoc L (g / L.block) (.soReady 1)) _ = r
  rw [h0, h1]
  simp only [ringUses]
  omega

/-- **The events of a finished block**: block `t` of the prefix `k` (ending with a lane's
exit-free prefix) is the block in progress before its closing event at `K0 < k`, and each of its
events is an entry before `K0` with `t` closed blocks before it. -/
theorem w0_seg_events (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k t : Nat} {seg : List Event}
    (hseg : (w0Fin ((X.tr g).take k)).1[t]? = some seg) (hal : LaneUbFree X g k) :
    ∃ K0 c0, X.get (g, K0) = some c0 ∧ c0.pc = 1122 ∧ K0 < k ∧
      (w0Fin ((X.tr g).take K0)).1.length = t ∧ seg = (w0Fin ((X.tr g).take K0)).2 ∧
      ∀ f ∈ seg, ∃ j < K0, X.get (g, j) = some f ∧ w0Closed ((X.tr g).take j) = t := by
  have hno := w0_noEarly_pre hp hX hFw hw hal
  have htl : t < w0Closed ((X.tr g).take k) := by
    have := (List.getElem?_eq_some_iff.mp hseg).1
    rwa [w0Fin_length hno] at this
  obtain ⟨K0, c0, hK0, hpc0, hcl0⟩ := w0_close_idx htl
  have hK0lt : K0 < k := by
    have := (List.getElem?_eq_some_iff.mp hK0).1
    simp only [List.length_take] at this
    omega
  have hc0 : X.get (g, K0) = some c0 := by
    have : (X.tr g)[K0]? = some c0 := by
      rw [List.getElem?_take_of_lt hK0lt] at hK0
      exact hK0
    exact this
  have hno0 := w0_noEarly_pre hp hX hFw hw (hal.mono hK0lt.le)
  have hlen0 : (w0Fin ((X.tr g).take K0)).1.length = t := by
    rw [w0Fin_length hno0, ← hcl0, List.take_take, Nat.min_eq_left hK0lt.le]
  have hblk := w0Fin_block_of_close hp hX hFw hw hc0 hpc0 hK0lt hal
  rw [hlen0, hseg] at hblk
  obtain rfl : seg = (w0Fin ((X.tr g).take K0)).2 := Option.some.inj hblk
  refine ⟨K0, c0, hc0, hpc0, hK0lt, hlen0, rfl, fun f hf => ?_⟩
  have hfs : f ∈ (w0Scan ((X.tr g).take K0)).2 := by rw [← w0Fin_snd]; exact hf
  obtain ⟨j, hj, hcj⟩ := w0Scan_snd_idx hfs
  have hjK : j < K0 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  refine ⟨j, hjK, ?_, ?_⟩
  · rw [List.getElem?_take_of_lt hjK] at hj
    exact hj
  · rw [List.take_take, Nat.min_eq_left hjK.le] at hcj
    rw [hcj, ← hcl0, List.take_take, Nat.min_eq_left hK0lt.le]

/-- **The last reading of a block at some pcs is of an event of the block at one of them.** -/
theorem w0Last_event {α : Type} {f : Event → Option α} {pcs : List Nat} {seg : List Event} {v : α}
    (h : w0Last f pcs seg = some v) : ∃ ev ∈ seg, ev.pc ∈ pcs ∧ f ev = some v := by
  unfold w0Last at h
  obtain ⟨ev, hev, hv⟩ := List.mem_filterMap.mp (List.mem_of_getLast? h)
  refine ⟨ev, hev, ?_, ?_⟩
  · by_contra hn
    simp [hn] at hv
  · by_cases hm : ev.pc ∈ pcs
    · simpa [hm] using hv
    · simp [hm] at hv

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The block a vote belongs to

A vote at pc 578 of lane `y` lies in the block with `t` finished blocks before it. At any later
prefix with more than `t` finished blocks, entry `t` of the finished blocks is that block: it has
the vote's result as its vote word and the words that the vote's input was made of (the exchange
word and the lane's own maximum). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- **The finished blocks of a prefix are a prefix of those of a longer one.** -/
theorem w0Fin_take_prefix (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) {K k : Nat} (hKk : K ≤ k) :
    (w0Fin ((X.tr y).take K)).1 <+: (w0Fin ((X.tr y).take k)).1 := by
  have hno := w0_noEarly hp hX hFw hnu hw
  have hdrop : (X.tr y).take k = (X.tr y).take K ++ ((X.tr y).take k).drop K := by
    have h1 : ((X.tr y).take k).take K = (X.tr y).take K := by
      rw [List.take_take, Nat.min_eq_left hKk]
    conv_lhs => rw [← List.take_append_drop K ((X.tr y).take k), h1]
  have hpf := w0Scan_prefix ((X.tr y).take K) (((X.tr y).take k).drop K)
  rw [← hdrop, ← w0Fin_eq_scan (hno K), ← w0Fin_eq_scan (hno k)] at hpf
  exact hpf

/-- **The finished block of a vote** (valid rows): the vote at index `j` (pc 578) with `t`
finished blocks before it is followed, at a prefix of `k` events with more than `t` finished
blocks, by entry `t` of those, whose vote word is the vote's result and whose own maximum and
exchange word are those of the block in progress at the vote. -/
theorem w0_vote_block (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hv : W0Trace P X y) {j k : Nat}
    {e : Event} (he : X.get (y, j) = some e) (hpc : e.pc = 578)
    (hk : (w0Fin ((X.tr y).take j)).1.length < (w0Fin ((X.tr y).take k)).1.length) :
    ∃ s, (w0Fin ((X.tr y).take k)).1[(w0Fin ((X.tr y).take j)).1.length]? = some s ∧
      (w0Fin ((X.tr y).take j)).1 =
        (w0Fin ((X.tr y).take k)).1.take (w0Fin ((X.tr y).take j)).1.length ∧
      (∀ q mm a r, e.kind = .voteMode q mm a r → (w0Words s).vt = r) ∧
      w0Loc P.scale (w0Words s) = w0Loc P.scale (w0Words (w0Fin ((X.tr y).take j)).2) ∧
      (w0Words s).pm = (w0Words (w0Fin ((X.tr y).take j)).2).pm := by
  have hno := w0_noEarly hp hX hFw hnu hw
  have hcj : w0Closed ((X.tr y).take j) = (w0Fin ((X.tr y).take j)).1.length :=
    (w0Fin_length (hno j)).symm
  have hck : (w0Fin ((X.tr y).take j)).1.length < w0Closed ((X.tr y).take k) := by
    rw [← w0Fin_length (hno k)]; exact hk
  obtain ⟨K, c, hKc, hKpc, hct⟩ := w0_close_idx hck
  have hKk : K < k := by
    have := (List.getElem?_eq_some_iff.mp hKc).1
    simp only [List.length_take] at this
    omega
  have hK : X.get (y, K) = some c := by
    rw [List.getElem?_take_of_lt hKk] at hKc
    exact hKc
  rw [List.take_take, Nat.min_eq_left hKk.le] at hct
  have hjK : j < K := by
    by_contra hge
    have hne : K ≠ j := fun h => by
      subst h; rw [he] at hK; cases hK; omega
    have hpre : (X.tr y).take (K + 1) = (X.tr y).take K ++ [c] := by
      have : (X.tr y)[K]? = some c := hK
      rw [List.take_add_one, this]; rfl
    have h1 : w0Closed ((X.tr y).take (K + 1)) = w0Closed ((X.tr y).take K) + 1 := by
      unfold w0Closed
      rw [hpre, List.countP_append]
      simp [hKpc, w0ArrSPc]
    have h2 := w0Closed_mono (l := X.tr y) (show K + 1 ≤ j by omega)
    omega
  have hfirst := w0_noClose_between (X := X) (g := y) (k := j) (K := K) (by rw [hct, hcj])
  have hKl : K < (X.tr y).length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨ex, hexpc, hfin2, hfin1⟩ := w0_tail hp hX hFw hw (hv.take _) he (by omega) (by omega)
    (lo := 579) (by omega) (fun e' he' hu =>
      Wg0.w0_next_578 hp hX hFw hw he hpc he' hu hv) hjK hKl
    (fun q hq => hfirst q hq.le)
  have hlen : (w0Fin ((X.tr y).take K)).1.length = (w0Fin ((X.tr y).take j)).1.length := by
    rw [hfin1]
  have hblk := w0Fin_block_of_close hp hX hFw hw hK hKpc hKk hnu
  rw [hlen] at hblk
  refine ⟨_, hblk, ?_, ?_⟩
  · rw [← hfin1]
    exact List.prefix_iff_eq_take.mp (w0Fin_take_prefix hp hX hFw hnu hw hKk.le)
  have hall : ∀ f ∈ [e] ++ ex, 578 ≤ f.pc := fun f hf => by
    rcases List.mem_append.mp hf with h | h
    · rw [List.mem_singleton.mp h, hpc]
    · have := (hexpc f h).1; omega
  have hfin2' : (w0Fin ((X.tr y).take K)).2 = (w0Fin ((X.tr y).take j)).2 ++ ([e] ++ ex) := by
    rw [hfin2, List.append_assoc]
  obtain ⟨-, hhi, hmw, hpw⟩ := w0Words_ext (w0Fin ((X.tr y).take j)).2 ([e] ++ ex)
    (fun f hf => by have := hall f hf; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro q mm a r hkd
    simp only [w0Words]
    rw [hfin2, w0Last_ext _ _ _ _ (fun f hf => by have := (hexpc f hf).1; simp; omega),
      Wg0.Data.w0Last_snoc]
    simp [hpc, w0VoteOf, hkd]
  · have hs : w0Score (w0Words (w0Fin ((X.tr y).take K)).2) =
        w0Score (w0Words (w0Fin ((X.tr y).take j)).2) := by
      funext i
      rw [hfin2']
      simp only [w0Score, w0PeerF, hhi, hmw, hpw]
    simp only [w0Loc, hs]
  · simp only [w0Words]
    rw [hfin2', w0Last_ext _ _ _ _ (fun f hf => by have := hall f hf; simp; omega)]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The barrier-9 event after an odd number of barrier-9 events

A warpgroup-0 lane's barrier-9 events sit at pc 256 (`bar0`, even counts `2 r`), 569 (`bar2`,
`2 r + 1`), 1154 (`2 R`), 1156 (`2 R + 1`) and the output's four barriers (`2 R + 2` and more).
So a barrier-9 event after `2 r + 1` earlier ones, `r` at most the CTA's block count `R`, is at pc
569 or 1156. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem nine_site (s : Wg0.Site)
    (h : s.pc ∈ [256, 569, 1154, 1156, 1342, 1502, 1659, 1817]) :
    s = .bar0 ∨ s = .bar2 ∨ s = .ebar0 ∨ s = .ebar1 ∨ ∃ c, s = .obar c := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **A barrier-9 event after `2 r + 1` barrier-9 events** (`r ≤ R`) is at pc 569 or 1156. -/
theorem wg0_bar9_odd (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc r : Nat} {kd : Kind}
    (he : X.get (g, k) = some ⟨pc, kd⟩) (hr : 103 ≤ pc ∧ pc < 1842)
    (hb : Execution.isBarId 9 ⟨pc, kd⟩ = true)
    (hcnt : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 1)
    (hrR : r ≤ blocksOf P L (g / L.block)) : pc = 569 ∨ pc = 1156 := by
  have hub : ∀ f, kd ≠ .ub f := fun f h => by subst h; simp [Execution.isBarId] at hb
  obtain ⟨d, hRf, ⟨hpc, hk⟩, hw⟩ := wg0_at hp hX hFw he hub hr
  obtain ⟨hC, hL, -, ht⟩ := hRf (wg0_take_noUb hX he)
  have hB : w0BarCnt X g k = Wg0.barOrd d := ht
  rw [w0_idCnt hp hX hFw hw (le_refl 9) (by omega) k (noUbBefore_of_get hX he), hB] at hcnt
  have hbar : Execution.isBar ⟨pc, kd⟩ = true := by
    revert hb; cases kd <;> simp [Execution.isBarId, Execution.isBar]
  simp only at hpc
  rcases Wg0.evK_bar hub hk hbar with ⟨hmem, -⟩ | ⟨-, hk2⟩ | ⟨-, hk2⟩
  · have hl2 : 2 ≤ d.site.lens := by
      rcases nine_site d.site hmem with h | h | h | h | ⟨c, h⟩ <;> rw [h] <;> simp [Wg0.Site.lens]
    have hepi : d.site.reg = Wg0.Reg.epi → Wg0.barOrd d = 3 * blocksOf P L (g / L.block) +
        d.site.bidx := fun hk => by
      have hR := Wg0.rounds_blocks hL hl2
      simp only [Wg0.barOrd, hk, hR]
    rcases nine_site d.site hmem with h | h | h | h | ⟨c, h⟩
    · obtain ⟨r', hrR', ho, -⟩ := barOrd_loop hC hL (by rw [h]; rfl) hl2
      simp only [h, Wg0.Site.bidx] at ho
      rw [ho, Nat.add_zero, w0Cnt9_loop _ _ _ hrR'.le] at hcnt
      omega
    · rw [h] at hpc
      exact .inl hpc
    · have ho := hepi (by rw [h]; rfl)
      simp only [h, Wg0.Site.bidx] at ho
      have h0 := w0Cnt9_epi (blocksOf P L (g / L.block)) (MbarRow.warp L g % 2) 0 (by omega)
      rw [ho] at hcnt
      simp only [Nat.add_zero] at hcnt h0
      omega
    · rw [h] at hpc
      exact .inr hpc
    · have ho := hepi (by rw [h]; rfl)
      simp only [h, Wg0.Site.bidx] at ho
      have hc4 := c.isLt
      have h0 := w0Cnt9_epi (blocksOf P L (g / L.block)) (MbarRow.warp L g % 2) (2 + c.val)
        (by omega)
      rw [ho] at hcnt
      omega
  · simp only at hk2
    subst hk2
    simp only [Execution.isBarId] at hb
    have := Wg0.barW_warp hp (g := g)
    simp only [beq_iff_eq] at hb
    omega
  · simp only at hk2
    subst hk2
    simp [Execution.isBarId] at hb
/-- **The events at pc 569 and 1156 are barrier-9 events.** -/
theorem wg0_bar9_of_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 569 ∨ e.pc = 1156) :
    Execution.isBarId 9 e = true := by
  obtain ⟨d, -, ⟨hpc', hk⟩, -⟩ := wg0_at hp hX hFw he hub (by omega)
  have hmem : d.site.pc ∈ [256, 569, 1154, 1156, 1342, 1502, 1659, 1817] := by
    rw [← hpc']
    rcases hpc with h | h <;> rw [h] <;> decide
  obtain ⟨pc, kd⟩ := e
  rcases nine_site d.site hmem with h | h | h | h | ⟨c, h⟩ <;>
    simp only [Wg0.EvK, h] at hk <;> simp [Execution.isBarId, hk]

/-- **The stores of the exchange (pc 566, 1155) are no barrier-9 events.** -/
theorem wg0_store_notBar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 566 ∨ e.pc = 1155) :
    Execution.isBarId 9 e = false := by
  by_cases hub : ∀ f, e.kind ≠ .ub f
  swap
  · obtain ⟨u, hu⟩ := not_forall.mp hub
    obtain ⟨pc, kd⟩ := e
    obtain rfl : kd = .ub u := not_not.mp hu
    rfl
  obtain ⟨d, -, ⟨hpc', hk⟩, -⟩ := wg0_at hp hX hFw he hub (by omega)
  have hs : d.site = .mst ∨ d.site = .est := by
    have h2 : d.site.pc = 566 ∨ d.site.pc = 1155 := by rw [← hpc']; exact hpc
    revert h2
    generalize d.site = s
    cases s
    all_goals repeat' (rename_i x; fin_cases x)
    all_goals decide
  obtain ⟨pc, kd⟩ := e
  rcases hs with h | h <;> simp only [Wg0.EvK, h, WrAt] at hk <;>
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩ <;> simp [Execution.isBarId]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A lane's P stores precede its arrival on `soReady`

An arrival of a lane of warpgroup 0 at pc 1122 (the end of block `r`) follows, in the lane's
trace, the lane's 16 P stores `(k, el)` of the block (`wg0_pStores`): the states before it are, by
`Wg0.ppos_pred` and a backward walk, the stores' states and the rescale arm's, which fire no
arrival. So the store's arrivals before it are the arrival's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem get_lt {y t : Nat} (h : t < (X.tr y).length) : ∃ e, X.get (y, t) = some e :=
  ⟨_, List.getElem?_eq_getElem h⟩

private theorem site_arrS (s : Wg0.Site) (h : s.pc = 1122) : s = .arrS := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- The event of a state of the sequence has the state's kind. -/
private theorem ev_of (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y t : Nat} {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    {p : Nat} (ho : Wg0.ppos d = some p) {e : Event} (he : X.get (y, t) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    Wg0.EvK P L y (warpW L y) d e ∧ (∀ f, e.kind ≠ .ub f) ∧ e.pc = d.site.pc := by
  obtain ⟨σ, hσ', hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ'
  cases hσ'
  have hpc' : e.pc = d.site.pc := hpc
  have hr := Wg0.ppos_pc ho
  obtain ⟨d', n', h, -, hE, -⟩ := wg0_state hJ hi hev hpc (by omega)
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨hE.2, hub, hpc'⟩

/-- **The backward walk**: a state at position `p` has, for each position `q < min p 16`, an earlier
state at `q` with no arrival between. -/
private theorem pwalk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {y : Nat} (hw : warp L y < 4)
    (hy : y < L.threads) :
    ∀ j, j < (X.tr y).length → ∀ (d : Wg0.Control.D) (n : Cls → Nat) (p : Nat),
      threadStateAt P L X y j = some (some (.inr ⟨.inl .wg0, d⟩, n)) →
      Wg0.ppos d = some p → ∀ q, q < p → q < 16 →
      ∃ i < j, ∃ (d' : Wg0.Control.D) (n' : Cls → Nat),
        threadStateAt P L X y i = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧
        Wg0.ppos d' = some q ∧
        ∀ l, arrivals l ((X.tr y).take i) = arrivals l ((X.tr y).take j) := by
  intro j
  induction j with
  | zero =>
    intro hj d n p hσ ho q hq _
    rcases wg0_pred_pre hFw (LaneUbFree.of_inner hnu hw hj) hw hy hj.le hσ with
      ⟨t', ht', -⟩ | hs
    · omega
    · simp [Wg0.ppos, hs] at ho
  | succ j ih =>
    intro hj d n p hσ ho q hq hq16
    rcases wg0_pred_pre hFw (LaneUbFree.of_inner hnu hw hj) hw hy hj.le hσ with
      ⟨t', ht', d', n', e, he, hs', hS⟩ | hs
    · obtain rfl : j = t' := by omega
      obtain ⟨p', hp', hrel⟩ := Wg0.ppos_pred hS ho (by omega)
      have hge : X.get (y, j) = some e := he
      obtain ⟨hE, hub, -⟩ := ev_of hp hX hFw hs' hp' hge
        (noUb_kind_of_lt hX hge (Nat.lt_succ_self j) hj)
      have hcnt : ∀ l, arrivals l ((X.tr y).take (j + 1)) = arrivals l ((X.tr y).take j) :=
        fun l => by
          have hn : arrivesOn l e = false := by
            have := Wg0.ppos_noArr hp' (by have := Wg0.ppos_le ho; omega) hE
            obtain ⟨pc, kd⟩ := e
            cases kd <;> simp only [arrivesOn, sourceArrive]
            rename_i m' tx' n' rel' sc'
            simp only [decide_eq_false_iff_not]
            rintro rfl
            exact this _ tx' n' rel' sc' rfl
          have hget : (X.tr y)[j]? = some e := hge
          simp [arrivals, List.take_add_one, hget, hn]
      by_cases hqp : q = p'
      · exact ⟨j, by omega, d', n', hs', by rw [hp', hqp], fun l => (hcnt l).symm⟩
      · obtain ⟨i, hi, d2, n2, h2, o2, hc⟩ := ih (by omega) d' n' p' hs' hp' q (by omega) hq16
        exact ⟨i, by omega, d2, n2, h2, o2, fun l => (hc l).trans (hcnt l).symm⟩
    · simp [Wg0.ppos, hs] at ho

/-- **A lane's arrival on `soReady` follows its 16 P stores of the block**: the store `(k, el)`
writes the four bytes `4 el` after the lane's place of store `k`, and no arrival lies between it
and the arrival. -/
theorem wg0_pStores (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h ia tx cnt : Nat} {l : Loc} {rel : Bool}
    {sc : MbarScope} (hw : warp L h < 4)
    (he : X.get (h, ia) = some ⟨1122, .arrive l tx cnt rel sc⟩) (k : Fin 4) (el : Fin 4) :
    ∃ i < ia, ∃ a bs, X.get (h, i) = some ⟨704 + k.val, .wr a bs⟩ ∧ a.size = 4 ∧
      a.loc = wsLoc L (h / L.block)
      (204800 + 4096 * (tidOf L h / 32 / 2) + 512 * (tidOf L h / 32 % 2) +
        16 * (tidOf L h % 32) + 1024 * k.val + 4 * el.val) ∧
      ∀ l', arrivals l' ((X.tr h).take i) = arrivals l' ((X.tr h).take ia) := by
  have hg := V5.Frame.lt_of_get hX he
  have hil : ia < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hr : 103 ≤ 1122 ∧ (1122 : Nat) < 1842 := by omega
  have hub : ∀ f, (⟨1122, .arrive l tx cnt rel sc⟩ : Event).kind ≠ .ub f := fun _ h => by
    cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, -, -⟩ := wg0_state hJ hi hev hpc hr
  have hs : d.site = .arrS := site_arrS _ hpc.symm
  have ho : Wg0.ppos d = some 17 := by simp [Wg0.ppos, hs]
  obtain ⟨i, hi', d', n', hσ', ho', hc⟩ := pwalk hp hX hFw (noUbInner hX) hw hg ia hil d n 17 hσ ho
    (4 * k.val + el.val) (by omega) (by omega)
  obtain ⟨e, he'⟩ := get_lt (X := X) (y := h) (t := i) (by omega)
  obtain ⟨hE, hub', hpcE⟩ := ev_of hp hX hFw hσ' ho' he' (noUb_kind_of_lt hX he' hi' hil)
  obtain ⟨k', hk', hq⟩ := Wg0.ppos_ost ho' (by omega)
  have ht : tidOf L h < 128 := MemRow.wg0_tid hw
  obtain ⟨hel, a, bs, hkind, hsz, hloc⟩ := Wg0.ost_acc hp ht hk' hE hub'
  have hkk : k'.val = k.val := by omega
  have hee : d'.el = el.val := by omega
  refine ⟨i, hi', a, bs, ?_, hsz, ?_, hc⟩
  · rw [he']
    obtain ⟨pc, kd⟩ := e
    simp only at hkind hpcE
    rw [hkind, hpcE, hk', show (Wg0.Site.ost k').pc = 704 + k'.val from rfl, hkk]
  · rw [hloc, hkk, hee]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The bytes of a peer store

The peer store `k` of a lane of warpgroup 0 (pc `403 + 10 k`) writes the 16 bytes of the pack of
the low words `4 k .. 4 k + 3` of its block in progress, the first word lowest
(`w0_pst_value`). The proof uses the data machine's register facts at the store and
the block's low half valid (`W0Early`, once the low half is loaded). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

/-- The store's instruction: one 128-bit weak store of register `4031 + k`. -/
private def PstOk (a : MemAccess) (k : Nat) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.srcs[0]? = some (.reg (4031 + k)) ∧ a.elem.width = 128

private theorem pstc {pc k : Nat} {a : MemAccess}
    (h : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hk : PstOk a k := by
      refine ⟨rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩) :
    ∃ a, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧ PstOk a k := ⟨a, h, hk⟩

private theorem pst_code (k : Fin 8) :
    ∃ a, kernel.code[403 + 10 * k.val]? = some ⟨none, .mem a⟩ ∧ PstOk a k.val := by
  fin_cases k
  exacts [pstc Shard0.code_store_0, pstc Shard0.code_store_1, pstc Shard0.code_store_2,
    pstc Shard0.code_store_3, pstc Shard0.code_store_4, pstc Shard0.code_store_5,
    pstc Shard0.code_store_6, pstc Shard0.code_store_7]

end Wg0

open Wg0 Wg0.Data in
/-- The low half of a block in progress with a loaded low half is valid. -/
private theorem pst_lo {sc : ℝ} {l : List Event} (hv : W0Valid sc l)
    (hne : (w0Words (w0Fin l).2).lo ≠ []) :
    (w0Words (w0Fin l).2).lo.length = 32 ∧
      ∀ c < 32, halfB ((w0Words (w0Fin l).2).lo.getD c (.pred false)) = true := by
  rcases hv.early with h | ⟨w', hw', hlo, -⟩
  · exact absurd (by rw [h]; simp [w0Words, w0Last]) hne
  · have hlo' := hlo.resolve_left hne
    exact ⟨by rw [hlo']; exact hw'.loLen, fun c hc => halfB_lo_early hw' (Or.inr hlo') hc hne⟩

open Wg0 Wg0.Data Wg0.Gen in
/-- **The bytes of a peer store** (valid rows): the store at pc `403 + 10 k0` of lane `g` writes
the 16 bytes of the pack of the low words `4 k0 .. 4 k0 + 3` of the block in progress, the first
word lowest, when the low half of the block is loaded (`hne`). -/
theorem w0_pst_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j k0 : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hk0 : k0 < 8) (hpc : e.pc = 403 + 10 * k0)
    (hv : W0Valid P.scale ((X.tr g).take j))
    (hne : (w0Words (w0Fin ((X.tr g).take j)).2).lo ≠ []) :
    ∀ a bs, e.kind = .wr a bs →
      bs = (Value.pair
        (.pair ((w0Words (w0Fin ((X.tr g).take j)).2).lo.getD (4 * k0) (.pred false))
          ((w0Words (w0Fin ((X.tr g).take j)).2).lo.getD (4 * k0 + 1) (.pred false)))
        (.pair ((w0Words (w0Fin ((X.tr g).take j)).2).lo.getD (4 * k0 + 2) (.pred false))
          ((w0Words (w0Fin ((X.tr g).take j)).2).lo.getD (4 * k0 + 3) (.pred false)))).toBytes := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hg := V5.Frame.lt_of_get hX he
  have hx := w0_scale_rd hp
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ := followW hp hX hFw hw he hub hx hv j le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  obtain ⟨hIW, hOk, -⟩ := hI d rfl
  have hsite : d.c.site = .pst ⟨k0, hk0⟩ := site_pc_pst hk0 (hpc'.symm.trans hpc)
  have hok : d.ok = true := hOk (by rw [hsite]; rfl)
  have hlo := hIW.lo
  rw [← w0Fin_snd] at hlo
  obtain ⟨hlen, hhalf⟩ := pst_lo hv hne
  have hlen' : d.b.lo.length = 32 := by rw [hlo]; exact hlen
  have hh' : ∀ c < 32, halfB (d.b.lo.getD c (.pred false)) = true := by
    rw [hlo]; exact hhalf
  obtain ⟨hmem, hval⟩ := pstPacked (scX L) d.b ⟨_, hk0⟩ hlen' hh'
  obtain ⟨-, hsub, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L d) at hF
  have hF' := ((holds_append _ _ _).mp hF).2
  have hdF : dF L d = wF (scX L) (.pst ⟨k0, hk0⟩) d.b := by
    unfold dF
    simp only [hok, ↓reduceIte, hsite]
  rw [hdF] at hF'
  have hreg := Data.holds_of_mem hF' hmem
  rw [hval] at hreg
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b', w', hb'⟩, hk', hsem', hsrc', hw'⟩ :=
    Wg0.pst_code ⟨k0, hk0⟩
  change kernel.code[d.c.site.pc]? = _ at hcode
  rw [hsite, show (Site.pst ⟨k0, hk0⟩).pc = 403 + 10 * k0 from rfl, hc'] at hcode
  cases hcode
  have hel : d.c.el < 1 := by
    have h1 : d.c.el < Control.elems d.c.site := hinv
    rw [hsite] at h1
    simpa [Control.elems] using h1
  have hs0 : t.sub = 0 := by
    rw [hsub]
    show d.c.el = 0
    omega
  have hb4 : ∀ c < 32, (d.b.lo.getD c (.pred false)).bytes = 4 := fun c hc =>
    halfB_bytes (hh' c hc)
  have hbytes : (Value.pair
      (.pair (d.b.lo.getD (4 * k0) (.pred false)) (d.b.lo.getD (4 * k0 + 1) (.pred false)))
      (.pair (d.b.lo.getD (4 * k0 + 2) (.pred false))
        (d.b.lo.getD (4 * k0 + 3) (.pred false)))).bytes = a'.elem.width / 8 := by
    rw [hw']
    simp only [Value.bytes, hb4 _ (by omega : 4 * k0 < 32), hb4 _ (by omega : 4 * k0 + 1 < 32),
      hb4 _ (by omega : 4 * k0 + 2 < 32), hb4 _ (by omega : 4 * k0 + 3 < 32)]
  have hbytes_eq := Wg0.weakStore_payload hr' hs' hb' hk' hsem'
    (by rw [hs0]; exact hsrc') hbytes hreg hf hk
  subst bs
  rw [← hlo]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # What a block has read when it votes

At the vote (pc 578) of a lane of warpgroup 0 the block in progress has an event at each of its
reading pcs: a score load of each half, the mask word, the exchange word, and at least two reads of
each peer pair (the chain gives one, the data machine's parity the second). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The peer reads of a pair are even in number** at an event of a lane of warpgroup 0 that is
no read of that pair. -/
theorem w0_pf_even (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hge : 103 ≤ e.pc)
    (hv : W0Valid P.scale ((X.tr g).take k)) (k0 : Nat) (hk0 : k0 < 8) (hnp : e.pc ≠ 477 + 5 * k0) :
    ((w0Scan ((X.tr g).take k)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length % 2 = 0 := by
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ :=
    followW hp hX hFw hw he hub (w0_scale_rd hp) hv k le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  obtain ⟨hIW, -⟩ := hI d rfl
  have hpar := hIW.par ⟨k0, hk0⟩
  simp only at hpar
  have : ¬ ((w0Pf (w0Scan ((X.tr g).take k)).2 k0).length % 2 = 1) := fun h => by
    have hs := (hpar.mp h).1
    have h3 : d.c.site.pc = e.pc := hpc'.symm
    rw [hs] at h3
    simp only [Wg0.Site.pc] at h3
    omega
  exact (by omega : ∀ n : Nat, ¬ n % 2 = 1 → n % 2 = 0) _ this

/-- **The block has read its words at the store of the exchange word and at the vote** (pcs 566
and 578): a load of each half (the low half at pc 280 or 283, the high half at pc 278 or 285), the
mask word (289), and at least two reads of each peer pair. -/
theorem w0_block_seen (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} (hal : LaneAlive X g k) (hw : warp L g < 4) {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 566 ∨ e.pc = 578)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    (∃ ev ∈ (w0Scan ((X.tr g).take k)).2, ev.pc = 280 ∨ ev.pc = 283) ∧
    (∃ ev ∈ (w0Scan ((X.tr g).take k)).2, ev.pc = 278 ∨ ev.pc = 285) ∧
    (∃ ev ∈ (w0Scan ((X.tr g).take k)).2, ev.pc = 289) ∧
    ∀ k0 < 8, 2 ≤ ((w0Scan ((X.tr g).take k)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero =>
      exfalso
      exact Wg0.w0_not_first hp hX hFw he (hal 0 e he (by omega)) (by omega)
    | succ j => exact ⟨j, rfl⟩
  have hb : w0Body e.pc = true := by rcases hpc with h | h <;> rw [h] <;> decide
  obtain ⟨f, hf, hfp⟩ := w0_prev_pc hp hX hFw hw he (hal (j + 1) e he le_rfl) hb hv
  have hfpc : f.pc = 512 ∨ f.pc = 572 := by
    rcases hpc with h | h <;> rw [h] at hfp <;> simp [w0Prev] at hfp <;> omega
  have hfb : w0Body f.pc = true := by rcases hfpc with h | h <;> rw [h] <;> decide
  have hm := w0_must hp hX hFw hal hw hv j (by omega) f hf hfb (by omega)
  have hg : ∀ p, (p = 512 ∨ p = 572) → [280, 283] ∈ w0Must p ∧ [278, 285] ∈ w0Must p ∧
      [289] ∈ w0Must p ∧ ∀ k0 < 8, [477 + 5 * k0] ∈ w0Must p := by
    intro p hp'; rcases hp' with rfl | rfl <;> decide
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hfpc
  refine ⟨?_, ?_, ?_, fun k0 hk0 => ?_⟩
  · obtain ⟨ev, h1, h2⟩ := hm [280, 283] g1
    exact ⟨ev, h1, by simpa using h2⟩
  · obtain ⟨ev, h1, h2⟩ := hm [278, 285] g2
    exact ⟨ev, h1, by simpa using h2⟩
  · obtain ⟨ev, h1, h2⟩ := hm [289] g3
    exact ⟨ev, h1, by simpa using h2⟩
  · obtain ⟨ev, h1, h2⟩ := hm _ (g4 k0 hk0)
    have h2' : ev.pc = 477 + 5 * k0 := by simpa using h2
    obtain ⟨i, hi, -⟩ := w0Scan_snd_idx h1
    have hik : i < j + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_take] at this
      omega
    have hget : X.get (g, i) = some ev := by
      rw [List.getElem?_take_of_lt hik] at hi
      exact hi
    obtain ⟨a, bs, el, hk, -⟩ := w0_pld_el hp hX hFw hw (Wg0.W0Valid.take_le hv (by omega))
      hk0 hget (hal i ev hget (by omega)) h2'
    have hmem : ev ∈ (w0Scan ((X.tr g).take (j + 1))).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome := by
      simp [List.mem_filter, h1, h2', w0RdVal, hk]
    have hpos := List.length_pos_of_mem hmem
    have hev := w0_pf_even hp hX hFw hw he (hal (j + 1) e he le_rfl)
      (by rcases hpc with h | h <;> omega) hv k0 hk0
      (by rcases hpc with h | h <;> omega)
    omega

/-- **The events of the block in progress are trace events** before the prefix. -/
theorem w0_block_events (X : Execution) (g k : Nat) :
    ∀ ev ∈ (w0Fin ((X.tr g).take k)).2, ∃ i, i < k ∧ X.get (g, i) = some ev := by
  intro ev hev
  rw [w0Fin_snd] at hev
  obtain ⟨i, hi, -⟩ := w0Scan_snd_idx hev
  have hik : i < k := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_take] at this
    omega
  refine ⟨i, hik, ?_⟩
  rw [List.getElem?_take_of_lt hik] at hi
  exact hi

/-- A block with an event at a reading pc that reads has a last reading there. -/
theorem w0Last_some {α : Type} {f : Event → Option α} {pcs : List Nat} {seg : List Event}
    (h : ∃ ev ∈ seg, ev.pc ∈ pcs ∧ (f ev).isSome) : ∃ v, w0Last f pcs seg = some v := by
  obtain ⟨ev, hev, hpc, hs⟩ := h
  unfold w0Last
  have hne : (seg.filterMap fun e => if e.pc ∈ pcs then f e else none) ≠ [] := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    intro h0
    have : v ∈ seg.filterMap fun e => if e.pc ∈ pcs then f e else none :=
      List.mem_filterMap.mpr ⟨ev, hev, by simp [hpc, hv]⟩
    rw [h0] at this
    cases this
  exact ⟨_, List.getLast?_eq_some_getLast hne⟩

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's row-maximum exchange between barrier 9's events

The bytes of `rowMax` (`221184 + 4 t`, thread `t` of the warpgroup) are written at pcs 566 and
1155 (`mst`, `est`) and read at 572 and 1157 (`mld`, `eld`) only (`wg0_rmaxUse`). Block `r`'s
`mst` is after `2 r + 1` and its `mld` after `2 r + 2` of the lane's barrier-9 events (the
epilogue's `est`, `eld` likewise with `r = R`, the CTA's block count): between the two lies the
block's last barrier 9, so the parity of the count tells a store from a load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem rmax_site {s : Wg0.Site}
    (h : s.pc = 566 ∨ s.pc = 572 ∨ s.pc = 1155 ∨ s.pc = 1157) :
    s = .mst ∨ s = .mld ∨ s = .est ∨ s = .eld := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The barrier-9 count before an exchange site**: block `r`'s (`r ≤ R`) is `2 r + 1` at a
store and `2 r + 2` at a load. -/
private theorem rmax_cnt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {kd : Kind}
    (he : X.get (g, k) = some ⟨pc, kd⟩) (hub : ∀ f, kd ≠ .ub f) (hr : 103 ≤ pc ∧ pc < 1842)
    (hs : pc = 566 ∨ pc = 572 ∨ pc = 1155 ∨ pc = 1157) :
    ∃ r ≤ blocksOf P L (g / L.block), ((X.tr g).take k).countP (Execution.isBarId 9) =
      if pc = 566 ∨ pc = 1155 then 2 * r + 1 else 2 * r + 2 := by
  obtain ⟨d, hRf, ⟨hpc, -⟩, hw⟩ := wg0_at hp hX hFw he hub hr
  obtain ⟨hC, hL, -, ht⟩ := hRf (wg0_take_noUb hX he)
  have hB : w0BarCnt X g k = Wg0.barOrd d := ht
  rw [w0_idCnt hp hX hFw hw (le_refl 9) (by omega) k (noUbBefore_of_get hX he), hB]
  simp only at hpc
  have hsite := rmax_site (s := d.site) (by rw [← hpc]; exact hs)
  have hl2 : 2 ≤ d.site.lens := by rcases hsite with h | h | h | h <;> rw [h] <;> decide
  rcases hsite with h | h | h | h
  · obtain ⟨r, hrR, ho, -⟩ := barOrd_loop hC hL (by rw [h]; rfl) hl2
    rw [h] at hpc
    simp only [Wg0.Site.pc] at hpc
    simp only [h, Wg0.Site.bidx] at ho
    rw [ho, (w0Cnt9_site _ _ hrR).1]
    exact ⟨r, hrR.le, by simp [hpc]⟩
  · obtain ⟨r, hrR, ho, -⟩ := barOrd_loop hC hL (by rw [h]; rfl) hl2
    rw [h] at hpc
    simp only [Wg0.Site.pc] at hpc
    simp only [h, Wg0.Site.bidx] at ho
    rw [ho, (w0Cnt9_site _ _ hrR).2]
    exact ⟨r, hrR.le, by simp [hpc]⟩
  all_goals
    have hR := Wg0.rounds_blocks hL hl2
    have hk : d.site.reg = Wg0.Reg.epi := by rw [h]; rfl
    have ho : Wg0.barOrd d = 3 * blocksOf P L (g / L.block) + d.site.bidx := by
      simp only [Wg0.barOrd, hk, hR]
    rw [h] at hpc
    simp only [Wg0.Site.pc] at hpc
    simp only [h, Wg0.Site.bidx] at ho
    rw [ho, w0Cnt9_epi _ _ _ (by omega)]
    exact ⟨blocksOf P L (g / L.block), le_refl _, by simp [hpc]⟩

/-- **A warpgroup-0 access of a `rowMax` byte** is a store (pc 566, 1155) after `2 r + 1`
barrier-9 events of the lane or a load (572, 1157) after `2 r + 2` (`r` at most the CTA's block
count), not a barrier event; a store's thread is named by the byte. The access reports its pc. -/
theorem wg0_rmaxUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} {a : Acc} {w : Bool} {l : Loc}
    (he : X.get (g, k) = some e) (hat : Wg0At L g e.pc) (hi : X.Access (g, k) a w)
    (hc : a.Covers l) (hl : MemRow.LocIn L (g / L.block) .rowMax l) :
    warp L g < 4 ∧ Execution.isBarId 9 e = false ∧ ∃ r ≤ blocksOf P L (g / L.block),
      ((X.tr g).take k).countP (Execution.isBarId 9) = (if w then 2 * r + 1 else 2 * r + 2) ∧
      (w = true → g % L.block = (l.addr - L.sharedBase - 221184) / 4) ∧
      (if w then e.pc = 566 ∨ e.pc = 1155 else e.pc = 572 ∨ e.pc = 1157) := by
  have hg := V5.Frame.lt_of_get hX he
  have ht := MemRow.wg0_tid hat.1
  have htx : (L.tidOf g).x = g % L.block := by rw [tidOf_x_eq hp, hp.block]
  obtain ⟨ev, hev, -, hm⟩ := access_event hi
  rw [he] at hev
  cases hev
  have hl0 := hl
  have hc0 := hc
  obtain ⟨hls, -, hl1, hl2⟩ := hl
  obtain ⟨hcs, -, hc1, hc2⟩ := hc
  simp only [Region.lo, Region.size] at hl1 hl2
  rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
    rw [h'] at he <;> cases he <;>
    rcases memRow_wg0 hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, hrd⟩ |
      ⟨_, _, hk, hwr⟩ | ⟨_, _, hk, hlse | hst⟩ <;> cases hk
  · have hpc : pc = 572 ∨ pc = 1157 := by
      rcases hrd with ⟨-, v, hv, hl'⟩ | ⟨k', hk', el, hel, -, hl'⟩ | ⟨h572, hl'⟩
      · obtain ⟨hl', hsz⟩ := hl'
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        omega
      · obtain ⟨hl', hsz⟩ := hl'
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        omega
      · exact h572
    obtain ⟨r, hr, hcnt⟩ := rmax_cnt hp hX hFw h' (fun _ h => by cases h) hat.2 (by omega)
    refine ⟨hat.1, rfl, r, hr, ?_, (fun h => by cases h), ?_⟩
    · rw [hcnt]
      rcases hpc with rfl | rfl <;> simp
    · simpa using hpc
  · have hw2 : (pc = 566 ∨ pc = 1155) ∧
        g % L.block = (l.addr - L.sharedBase - 221184) / 4 := by
      rcases hwr with ⟨k', hk', -, hl'⟩ | ⟨h566, hl'⟩ | ⟨k', hk', el, hel, -, hl'⟩
      · have hx : (L.tidOf g).x / 32 ^^^ 2 < 4 :=
          Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
        obtain ⟨hl', hsz⟩ := hl'
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        omega
      · obtain ⟨hl', hsz⟩ := hl'
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        exact ⟨h566, by omega⟩
      · obtain ⟨hl', hsz⟩ := hl'
        rw [hl'] at hc1 hc2
        rw [hsz] at hc2
        simp only [wsLoc] at hc1 hc2
        omega
    obtain ⟨hpc, hidx⟩ := hw2
    obtain ⟨r, hr, hcnt⟩ := rmax_cnt hp hX hFw h' (fun _ h => by cases h) hat.2 (by omega)
    refine ⟨hat.1, rfl, r, hr, ?_, fun _ => hidx, ?_⟩
    · rw [hcnt]
      rcases hpc with rfl | rfl <;> simp
    · simpa using hpc
  · obtain ⟨-, hl', -⟩ := hlse
    have hcs' : l.space = a.loc.space := hcs
    rw [hl', hls] at hcs'
    cases hcs'
  · have := locIn_eq ((MemRow.wg0Stage_in hat.1 hst).locIn hc0) hl0
    cases this.2

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # What warpgroup 0's rescale stores write

The rescale arm of a block (`Wg0/Control`): chunk `c`'s load of 64 accumulator words, its wait, the
store at pc `814 + 101 c` of the 64 products `x j * s` (the loaded word times the factor `s`, the
number `2 ^ (m - m')` of the block's maxima, or `1`), and its wait. `w0_rescale_step`
(`RescaleStep`): on a valid trace every word a store of the warpgroup wrote is a number if every
register of the load two events before the store read a number. The load, the wait and the store
are consecutive events (`w0_rst_prev`); the products are the facts of the data machine's site
(`rs0_vals` to `rs3_vals`), their factor from the block's values (`blk_alpha`: `1` without a vote,
else the difference of the carried and the new maximum, which are numbers by `w0_block`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- Chunk `c`'s store: 64 source registers, from `1264 + 129 c`. -/
@[expose]
def rstOk (c : Nat) : Bool :=
  match (kernel.code[[814, 915, 1016, 1117].getD c 0]?).map (·.op) with
  | some (PTX.Op.tcSt _ ss TcShape.s32x32b) =>
    ss.length == 64 && (List.range 64).all fun i => ss[i]? == some (.reg (1264 + 129 * c + i))
  | _ => false

/-- **Static check**: the four rescale stores. -/
theorem rstOk_all : (List.range 4).all rstOk = true := by
  decide +kernel

/-- **Static check**: a Tensor Memory store of the kernel is at a rescale store's pc. -/
theorem code_tcSt_pcs : (kernel.code.zip (List.range kernel.code.length)).all (fun q =>
    match q.1.op with
    | PTX.Op.tcSt .. => decide (q.2 ∈ [814, 915, 1016, 1117])
    | _ => true) = true := by
  decide +kernel

/-- Chunk `c`'s load: 64 destination registers, unreduced. -/
@[expose]
def rldOk (c : Nat) : Bool :=
  match (kernel.code[[716, 817, 918, 1019].getD c 0]?).map (·.op) with
  | some (PTX.Op.tcLd ds _ TcShape.s32x32b none) => ds.length == 64
  | _ => false

/-- **Static check**: the four rescale loads. -/
theorem rldOk_all : (List.range 4).all rldOk = true := by
  decide +kernel

/-- A Tensor Memory store of the kernel is chunk `c`'s rescale store. -/
theorem rst_of_code {pc : Nat} {ins : Instr} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hc : kernel.code[pc]? = some ins) (hop : ins.op = .tcSt ta ss sh) :
    ∃ c : Fin 4, pc = [814, 915, 1016, 1117].getD c.val 0 := by
  have hm : (ins, pc) ∈ kernel.code.zip (List.range kernel.code.length) := by
    obtain ⟨hlt, hg⟩ := List.getElem?_eq_some_iff.mp hc
    rw [List.mem_iff_getElem?]
    exact ⟨pc, by simp [hlt, hg]⟩
  have h := List.all_eq_true.mp code_tcSt_pcs _ hm
  simp only [hop] at h
  have h' : pc ∈ [814, 915, 1016, 1117] := by simpa using h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The sources of chunk `c`'s store. -/
theorem rst_srcs {c : Fin 4} {ins : Instr} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hc : kernel.code[[814, 915, 1016, 1117].getD c.val 0]? = some ins)
    (hop : ins.op = .tcSt ta ss sh) :
    sh = .s32x32b ∧ ss.length = 64 ∧ ∀ i < 64, ss[i]? = some (.reg (1264 + 129 * c.val + i)) := by
  have h := List.all_eq_true.mp rstOk_all c.val (List.mem_range.mpr c.isLt)
  simp only [rstOk, hc, hop, Option.map_some] at h
  cases sh <;> simp only [Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨rfl, h.1, fun i hi => by simpa using h.2 i hi⟩

/-- The loads of chunk `c` return 64 words. -/
theorem rld_len {c : Fin 4} {ins : Instr} {ds : List Nat} {ta : Nat} {sh : TcShape}
    {red : Option TcLdRed}
    (hc : kernel.code[[716, 817, 918, 1019].getD c.val 0]? = some ins)
    (hop : ins.op = .tcLd ds ta sh red) : sh = .s32x32b ∧ red = none ∧ ds.length = 64 := by
  have h := List.all_eq_true.mp rldOk_all c.val (List.mem_range.mpr c.isLt)
  simp only [rldOk, hc, hop, Option.map_some] at h
  cases sh <;> cases red <;> simp at h
  exact ⟨rfl, rfl, h⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The state of a lane at its rescale store**: the data machine's state at chunk `c`'s store,
with the block's reads, the loaded words and the statistics, and its facts in the registers. -/
private theorem rst_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hge : 103 ≤ e.pc)
    (hv : W0Valid P.scale ((X.tr g).take k)) {c : Fin 4} (hpc : e.pc = (Site.rst c).pc) :
    ∃ (d : D) (t : TState) (ins : Instr) (o : Option TState), d.c.site = .rst c ∧
      d.ok = true ∧ InvE ((X.tr g).take k) d ∧ InvW ((X.tr g).take k) d ∧
      Rd d.b.m ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 : ℝ) ∧
      Rd d.b.l ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 : ℝ) ∧
      Rd d.b.mx (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1) ∧
      Holds t.regs (dF L d) ∧ kernel.code[(Site.rst c).pc]? = some ins ∧
      Fires (Site.rst c).pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ :=
    followW hp hX hFw hw he hub (w0_scale_rd hp) hv k le_rfl
  have hpcs := valueThread_event_pc hp hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpcs
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  obtain ⟨hIW, hOk, hCar, -, hIE, -⟩ := hI d rfl
  have hsite : d.c.site = .rst c := Wg0.site_pc_inj (hpcs.symm.trans hpc)
  have hok : d.ok = true := hOk (by rw [hsite]; fin_cases c <;> decide)
  obtain ⟨hm, hl, hmx, -⟩ := hCar hok (by rw [hsite]; fin_cases c <;> decide)
  obtain ⟨-, -, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L d) at hF
  have hpd : (threadD P L g).pc (.inr ⟨.inl .wg0, d⟩, n) = (Site.rst c).pc := by
    change d.c.site.pc = _
    rw [hsite]
  rw [hpd] at hcode hf
  exact ⟨d, t, ins, o, hsite, hok, hIE, hIW, hm, hl, hmx, ((holds_append _ _ _).mp hF).2,
    hcode, hf⟩

/-- The last reading of a block at some pcs is of an event of the block at one of them. -/
private theorem w0Last_mem {α : Type} {f : Event → Option α} {pcs : List Nat} {seg : List Event}
    {v : α} (h : w0Last f pcs seg = some v) : ∃ ev ∈ seg, ev.pc ∈ pcs := by
  unfold w0Last at h
  obtain ⟨ev, hev, hv⟩ := List.mem_filterMap.mp (List.mem_of_getLast? h)
  refine ⟨ev, hev, ?_⟩
  by_contra hn
  simp [hn] at hv

/-- The block of a trace ending with a rescale load and its wait reads the load's words. -/
private theorem epiO_load {l : List Event} {f0 f1 : Event} {a : Nat} {vals : List Value}
    {sh : TcShape} (hk : f0.kind = .tc (.ld a vals sh)) (h0 : f0.pc ∈ w0OPcs)
    (h1 : f1.pc ∉ w0OPcs) (n0 : f0.pc ≠ w0ArrSPc) (n1 : f1.pc ≠ w0ArrSPc) :
    w0EpiO (w0Scan (l ++ [f0, f1])).2 = vals := by
  have e : l ++ [f0, f1] = (l ++ [f0]) ++ [f1] := by simp
  rw [e, w0Scan_snoc, w0Scan_snoc]
  simp only [n0, n1, ite_false]
  unfold w0EpiO w0Last
  simp [List.filterMap_append, h0, h1, w0TcVals, hk]

open Wg0 Wg0.Data in
/-- **A rescale store's words** (valid trace): the store of chunk `c` at its pc has the load of the
chunk two events before it (64 words), and if the load's words read as numbers `y i` then the
store's are `y i * s`, `s = 2 ^ (m - m')` the factor of the block in progress: the carried maximum
`m` and the block's new maximum `m'` (`w0Max`, the same without a vote). -/
theorem w0_rst_vals (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat}
    (hv0 : W0Valid P.scale ((X.tr g).take k))
    {e : Event} (he : X.get (g, k) = some e) {c : Fin 4}
    (hpc : e.pc = [814, 915, 1016, 1117].getD c.val 0) {a : Nat} {vals : List Value}
    {sh : TcShape} (hk : e.kind = .tc (.st a vals sh)) :
    ∃ (j : Nat) (f0 : Event) (a0 : Nat) (vals0 : List Value) (sh0 : TcShape), k = j + 2 ∧
      X.get (g, j) = some f0 ∧ f0.kind = .tc (.ld a0 vals0 sh0) ∧ vals0.length = 64 ∧
      ((∀ v ∈ vals0, ∃ r : ℝ, OkF v r) → ∃ (y : Nat → ℝ) (s : ℝ),
        s = (2 : ℝ) ^ ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 -
          w0Max P.scale (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1
            (w0Words (w0Fin ((X.tr g).take k)).2)) ∧
        (∀ i (hi : i < vals0.length), OkF vals0[i] (y i)) ∧ vals.length = 64 ∧
        ∀ i (hi : i < vals.length), vals[i] = .float .f32 (y i * s)) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hrng : ∀ c : Fin 4, 103 ≤ [814, 915, 1016, 1117].getD c.val 0 ∧
      [814, 915, 1016, 1117].getD c.val 0 < 1842 := by decide
  obtain ⟨j, f0, f1, a0, vals0, sh0, rfl, hf0, hpc0, hk0, hf1, hpc1⟩ :=
    w0_rst_prev hp hX hFw hw hv0 he hub hpc
  have hlen : vals0.length = 64 := by
    obtain ⟨ins0, ds, ta, sh', red, hc0, hop0, hl0⟩ :=
      tcLoadSource hX hf0 hk0
    rw [hpc0] at hc0
    obtain ⟨rfl, -, hds⟩ := rld_len hc0 hop0
    rw [hl0 (fun s h => nomatch h), hds]
  refine ⟨j, f0, a0, vals0, sh0, rfl, hf0, hk0, hlen, fun hO => ?_⟩
  obtain ⟨d, t, ins, o, hsite, hok, hIE, hIW, hm, hl, hmx, hF, hcode, hf⟩ :=
    rst_at hp hX hFw hw he hub (by rw [hpc]; exact (hrng c).1) hv0 (c := c) hpc
  -- the block ends with the load and its wait
  have htake : (X.tr g).take (j + 2) = (X.tr g).take j ++ [f0, f1] := by
    have h0 : (X.tr g)[j]? = some f0 := hf0
    have h1 : (X.tr g)[j + 1]? = some f1 := hf1
    rw [show j + 2 = (j + 1) + 1 from rfl, List.take_add_one, List.take_add_one]
    simp [h0, h1]
  have hmem0 : f0.pc ∈ w0OPcs := by
    rw [hpc0]; fin_cases c <;> simp [w0OPcs]
  have hnm1 : f1.pc ∉ w0OPcs := by
    rw [hpc1]; fin_cases c <;> simp [w0OPcs]
  have hn0 : f0.pc ≠ w0ArrSPc := by rw [hpc0]; fin_cases c <;> simp [w0ArrSPc]
  have hn1 : f1.pc ≠ w0ArrSPc := by rw [hpc1]; fin_cases c <;> simp [w0ArrSPc]
  have hoeq : d.b.o = vals0 := by
    rw [hIE.o, htake]
    exact epiO_load hk0 hmem0 hnm1 hn0 hn1
  -- the block is valid when it has voted
  have hvt : d.b.vt = true → W0Ok P.scale (w0Words (w0Scan ((X.tr g).take (j + 2))).2) := by
    intro hvt
    have hw0 := hIW.vt
    rw [hvt] at hw0
    have hs : (w0Last w0VoteOf [578] (w0Scan ((X.tr g).take (j + 2))).2).getD false = true :=
      hw0.symm
    cases hl' : w0Last w0VoteOf [578] (w0Scan ((X.tr g).take (j + 2))).2 with
    | none => rw [hl'] at hs; cases hs
    | some v =>
      obtain ⟨ev, hev, hpcs⟩ := w0Last_mem hl'
      have := hv0.now.2 ⟨ev, by rw [w0Fin_snd]; exact hev, by simpa using hpcs⟩
      rwa [w0Fin_snd] at this
  have hbl : BlkIs d.b (w0Words (w0Scan ((X.tr g).take (j + 2))).2) :=
    ⟨hIW.hi, hIW.mw, hIW.pw, hIW.pm, hIW.vt⟩
  have hdF : dF L d = wF (scX L) (.rst c) d.b := by
    unfold dF; simp only [hok, ↓reduceIte, hsite]
  rw [hdF] at hF
  have hO' : ∀ v ∈ d.b.o, ∃ r : ℝ, OkF v r := by rw [hoeq]; exact hO
  obtain ⟨y, s, hfacts, hyo, hsv⟩ := rst_facts (w0_scale_rd hp) hbl hvt hm hl hmx c
    (by rw [hoeq]; exact hlen) hO'
  rw [hfacts] at hF
  -- the stored words are the products
  have hsh : sh = .s32x32b := by
    have hrow := tmemRow_wg0 hp hX hFw (c := .st a vals sh) (V5.Frame.lt_of_get hX he) he
      ⟨hw, by rw [hpc]; exact (hrng c).1, by rw [hpc]; exact (hrng c).2⟩ hk
    rcases hrow with h | h | h | h | ⟨kk, vs, h⟩ | ⟨cc, vs, h⟩ | ⟨cc, vs, h⟩ | ⟨-, dst, act, h⟩ <;>
      rw [hk] at h <;> simp only [Kind.tc.injEq, reduceCtorEq, TcKind.st.injEq] at h
    exact h.2.2
  subst hsh
  obtain ⟨ta, ss, sh', hop, hreads⟩ := tcStoreReads hcode hf hk
  have hvals := V5.Step.mapM_ok_iff.mp hreads
  have hvl := hvals.length_eq
  obtain ⟨-, hss, hsrc⟩ := rst_srcs hcode hop
  have hl64 : vals.length = 64 := by omega
  refine ⟨y, s, ?_, fun i hi => ?_, hl64, fun i hi => ?_⟩
  · rw [hsv, w0Fin_snd]
  · have := hyo i (by omega)
    rwa [hoeq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  · have hi64 : i < 64 := by omega
    have his : i < ss.length := by omega
    have h1 := hvals.get his hi
    change readValue L g t 32 ss[i] = .ok vals[i] at h1
    have hreg : ss[i] = .reg (1264 + 129 * c.val + i) :=
      Option.some.inj ((List.getElem?_eq_getElem his).symm.trans (hsrc i hi64))
    rw [hreg] at h1
    have h1' : t.regs (1264 + 129 * c.val + i) = some vals[i] := by
      simp only [readValue, readReg] at h1
      split at h1
      · rename_i v hv
        exact hv.trans (congrArg some (Except.ok.inj h1))
      · cases h1
    have h2 := holds_mem ((holds_append _ _ _).mp hF).1 (r := 1264 + 129 * c.val + i)
      (v := .float .f32 (y i * s)) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi64, rfl⟩)
    rw [h1'] at h2
    exact Option.some.inj h2

/-- **A rescale store's words are numbers when the words its lane loaded are** (valid traces): every
word a Tensor Memory store of warpgroup 0 wrote to a cell has, two events before the store, a load
of the lane (chunk `c`'s) whose registers, if numbers, make it one. The only stores of the kernel
are the rescale arm's (`code_tcSt_pcs`). -/
theorem w0_rescale_step_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat}
    (hv : warp L g < 4 → W0Valid P.scale ((X.tr g).take k)) : RescaleStepAt L X (g, k) := by
  rintro cell old ⟨a, vals, sh, jj, ⟨pc, he⟩, hj, -⟩
  have hk : (⟨pc, .tc (.st a vals sh)⟩ : Event).kind = .tc (.st a vals sh) := rfl
  rcases get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  obtain ⟨ta, ss, shape, hop, -⟩ := tcStoreReads hc hf hk
  obtain ⟨c, hpc⟩ := rst_of_code hc hop
  simp only at hpc
  have hub : ∀ f, (⟨pc, .tc (.st a vals sh)⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  have hrng : 103 ≤ pc ∧ pc < 1842 := by
    rw [hpc]; fin_cases c <;> decide
  obtain ⟨-, -, -, hw⟩ := wg0_at hp hX hFw he hub hrng
  obtain ⟨j, f0, a0, vals0, sh0, rfl, hf0, hk0, -, himp⟩ :=
    w0_rst_vals hp hX hFw hw (hv hw) he hpc hk
  obtain ⟨pc0, kd0⟩ := f0
  simp only at hk0
  subst hk0
  refine ⟨(g, j), a0, vals0, sh0, ⟨pc0, hf0⟩, rfl, by simp, fun hO => ?_⟩
  obtain ⟨y, s, -, -, -, hvals⟩ := himp hO
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_getElem? hj)
  rw [hvals i hi]
  exact ⟨_, okF_float _⟩

/-- **The rescale step at every event** from the validity of every warpgroup-0 trace. -/
theorem w0_rescale_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X)
    (hv : ∀ g, warp L g < 4 → W0Trace P X g) : RescaleStep L X :=
  fun ⟨_, _⟩ => w0_rescale_step_at hp hX hFw fun hw => (hv _ hw).take _

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A chunk's rescale load is before its store of the same block

Two events of one lane of warpgroup 0, a chunk-`c` rescale load and a chunk-`c` rescale store with
the same arrivals on `soReady` (one block), are ordered: the machine's place grows along the lane
(`place_lt`) and the load's site is placed before the store's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

private theorem site_rld (s : Wg0.Site) (c : Fin 4)
    (h : s.pc = [716, 817, 918, 1019].getD c.val 0) : s = .rld c := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals fin_cases c
  all_goals first | (intro; rfl) | (intro h; exfalso; revert h; decide)

private theorem site_rst (s : Wg0.Site) (c : Fin 4)
    (h : s.pc = [814, 915, 1016, 1117].getD c.val 0) : s = .rst c := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals fin_cases c
  all_goals first | (intro; rfl) | (intro h; exfalso; revert h; decide)


private theorem site_rldw (s : Wg0.Site) (c : Fin 4)
    (h : s.pc = [717, 818, 919, 1020].getD c.val 0) : s = .rldw c := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals fin_cases c
  all_goals first | (intro; rfl) | (intro h; exfalso; revert h; decide)

/-- The state of a rescale site: its block `r` (the lane's arrivals on `soReady` are the uses
before `r`), the block index word and the place. -/
private theorem rs_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i pc : Nat} {kd : Kind}
    (hub : ∀ f, kd ≠ .ub f) {s : Wg0.Site} (he : X.get (y, i) = some ⟨pc, kd⟩)
    (hs : ∀ d : Wg0.Control.D, d.site.pc = pc → d.site = s)
    (hrng : 103 ≤ pc ∧ pc < 1842) (hloop : s.reg = .loop) (hidx : s.idx = 3) :
    ∃ (d : Wg0.Control.D) (n : Cls → Nat) (r : Nat),
      threadStateAt P L X y i = some (some (.inr ⟨.inl .wg0, d⟩, n)) ∧ d.site = s ∧
      (∀ j : Fin 2, arrivals (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take i) =
        ringUses 2 j r) ∧ d.bi.toNat = r + 1 ∧
      Wg0.EvK P L y (warpW L y) d ⟨pc, kd⟩ := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hRn, hEv, -⟩ := wg0_state hJ hi hev hpc' hrng
  have hsd : d.site = s := hs d hpc'.symm
  have hR := hRn (state_ub hX hσ he)
  rw [show (fun c => n (.wg0 c)) = fun c => ((X.tr y).take i).countP (Wg0.cls c) from
    funext fun c => state_count hσ (.wg0 c)] at hR
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  simp only [Wg0.RefCore, hsd, hloop, hidx, Wg0.RefAt] at hc
  obtain ⟨r, ⟨-, hRo, hrR, hbi, -⟩, hq, ha⟩ := hc
  simp only [Wg0.Control.D.words] at hbi hRo hrR
  exact ⟨d, n, r, hσ, hsd, fun j =>
    (wg0_arrivals hp hX hFw hw _ _).trans ((ha _).trans (Wg0.arr_so hp _ _ _ _)),
    by rw [hbi]; exact toNat_W (by omega), hEv.2⟩


private theorem ru_inj {r r' : Nat} (h0 : ringUses 2 0 r = ringUses 2 0 r')
    (h1 : ringUses 2 1 r = ringUses 2 1 r') : r = r' := by
  unfold ringUses at h0 h1
  omega

/-- **A chunk's rescale load is before its store of the same block**: the load and the store of
chunk `c` of one lane with the same arrivals on `soReady`. -/
theorem wg0_rld_before_rst (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i i' a a' : Nat}
    {vals vals' : List Value} {sh sh' : TcShape} {c : Fin 4}
    (hi : X.get (y, i) = some ⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩)
    (hi' : X.get (y, i') = some ⟨[814, 915, 1016, 1117].getD c.val 0, .tc (.st a' vals' sh')⟩)
    (harr : ∀ j : Fin 2, arrivals (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take i) =
      arrivals (mbarLoc L (y / L.block) (.soReady j)) ((X.tr y).take i')) : i < i' := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX hi
  have hrng : ∀ c : Fin 4, 103 ≤ [716, 817, 918, 1019].getD c.val 0 ∧
      [716, 817, 918, 1019].getD c.val 0 < 1842 ∧ 103 ≤ [814, 915, 1016, 1117].getD c.val 0 ∧
      [814, 915, 1016, 1117].getD c.val 0 < 1842 := by decide
  obtain ⟨hr1, hr1', hr2, hr2'⟩ := hrng c
  obtain ⟨d, n, r, hσ, hs, hr, hbi, -⟩ := rs_state hp hX hFw hw (fun _ h => by cases h) hi
    (fun d h => site_rld d.site c h) ⟨hr1, hr1'⟩ rfl rfl
  obtain ⟨d', n', r', hσ', hs', hr', hbi', -⟩ := rs_state hp hX hFw hw (fun _ h => by cases h) hi'
    (fun d h => site_rst d.site c h) ⟨hr2, hr2'⟩ rfl rfl
  have hrr : r = r' := ru_inj ((hr 0).symm.trans ((harr 0).trans (hr' 0)))
    ((hr 1).symm.trans ((harr 1).trans (hr' 1)))
  subst hrr
  have hpl : Wg0.place d < Wg0.place d' := by
    simp only [Wg0.place, hs, hs', Wg0.regPlace, Wg0.Site.reg, Wg0.elOff, hbi, hbi',
      Wg0.Site.ord]
    omega
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact hlt
  · subst heq
    rw [hi] at hi'
    simp only [Option.some.injEq, Event.mk.injEq] at hi'
    have := hi'.1
    fin_cases c <;> simp at this
  · have := place_lt hFw hw hy (noUbBefore_of_get hX hi) hi' (by simp [Event.counts]) hgt hσ' hσ
    omega


/-- **A rescale load's address**: the load of chunk `c` reads from column `64 c`, `32x32b`. -/
theorem wg0_rld_addr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i a : Nat} {vals : List Value}
    {sh : TcShape} {c : Fin 4}
    (hi : X.get (y, i) = some ⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩) :
    a = 64 * c.val ∧ sh = .s32x32b := by
  have hrng : ∀ c : Fin 4, 103 ≤ [716, 817, 918, 1019].getD c.val 0 ∧
      [716, 817, 918, 1019].getD c.val 0 < 1842 := by decide
  obtain ⟨d, n, r, hσ, hs, hr, hbi, hE⟩ := rs_state hp hX hFw hw (fun _ h => by cases h) hi
    (fun d h => site_rld d.site c h) (hrng c) rfl rfl
  have hub : ∀ f, Kind.tc (.ld a vals sh) ≠ .ub f := fun _ h => by cases h
  simp only [Wg0.EvK, hs, Wg0.TcLdEv] at hE
  rcases hE with ⟨vs, hv⟩ | ⟨f, hf⟩
  · simp only [Kind.tc.injEq, TcKind.ld.injEq] at hv
    obtain ⟨h1, -, h3⟩ := hv
    exact ⟨h1, h3⟩
  · exact absurd hf (hub f)

/-- **A rescale store's address and length**: a Tensor Memory store of warpgroup 0 is the store of
some chunk `c`, at column `64 c`, `32x32b`, of 64 words. -/
theorem wg0_rst_addr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i pc a : Nat}
    {vals : List Value} {sh : TcShape}
    (hi : X.get (y, i) = some ⟨pc, .tc (.st a vals sh)⟩) :
    ∃ c : Fin 4, pc = [814, 915, 1016, 1117].getD c.val 0 ∧ a = 64 * c.val ∧
      sh = .s32x32b ∧ vals.length = 64 := by
  have hrng : ∀ c : Fin 4, 103 ≤ [814, 915, 1016, 1117].getD c.val 0 ∧
      [814, 915, 1016, 1117].getD c.val 0 < 1842 := by decide
  have hub : ∀ f, Kind.tc (.st a vals sh) ≠ .ub f := fun _ h => by cases h
  rcases get_source hX hi with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · cases hf
  have hk : (⟨pc, .tc (.st a vals sh)⟩ : Event).kind = .tc (.st a vals sh) := rfl
  obtain ⟨ta, ss, shape, hop, hreads⟩ := tcStoreReads hc hf hk
  obtain ⟨c, hpc⟩ := rst_of_code hc hop
  simp only at hpc
  obtain ⟨d, n, r, hσ, hs, hr, hbi, hE⟩ := rs_state hp hX hFw hw (fun _ h => by cases h) hi
    (fun d h => site_rst d.site c (by rw [h, hpc])) (by rw [hpc]; exact hrng c) rfl rfl
  simp only [Wg0.EvK, hs, Wg0.TcStEv] at hE
  rcases hE with ⟨vs, hv⟩ | ⟨f', hf'⟩
  · simp only [Kind.tc.injEq, TcKind.st.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    have hl := (V5.Step.mapM_ok_iff.mp hreads).length_eq
    exact ⟨c, hpc, rfl, rfl, hl.symm.trans (stLen_of_code hc hop)⟩
  · exact absurd hf' (hub f')

/-- **The event after a rescale load is its wait**: at the pc of chunk `c`'s `rldw`. -/
theorem wg0_rldw_kind (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i : Nat} {kd : Kind} {c : Fin 4}
    (hi : X.get (y, i) = some ⟨[717, 818, 919, 1020].getD c.val 0, kd⟩)
    (hub : ∀ f, kd ≠ .ub f) : kd = .tc .waitLd := by
  have hrng : ∀ c : Fin 4, 103 ≤ [717, 818, 919, 1020].getD c.val 0 ∧
      [717, 818, 919, 1020].getD c.val 0 < 1842 := by decide
  obtain ⟨d, n, r, hσ, hs, hr, hbi, hE⟩ := rs_state hp hX hFw hw hub hi
    (fun d h => site_rldw d.site c h) (hrng c) (by fin_cases c <;> rfl) (by fin_cases c <;> rfl)
  simp only [Wg0.EvK, hs] at hE
  exact hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Two elements of one vector access of warpgroup 0 are at one pc

The machine's successor keeps the site while the element is nonzero (`succ_el_pos`), so two
consecutive events of one vector access (`SameAccess`) have one pc (`w0_sameAccess_pc`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

/-- The element index of an access is `0` or the thread's sub-step. -/
private def ElemOk (n : Nat) : Tmpl → Prop
  | .read a _ | .readNC a _ | .write a _ _ | .rmw a _ _ => a.elem = 0 ∨ a.elem = n
  | _ => True

private theorem elemAcc_elem {b : Loc} {n c j : Nat} {a : Acc} (h : elemAcc b n c j = .ok a) :
    a.elem = j := by
  unfold elemAcc at h
  split at h
  · cases h
  · cases h; rfl

private theorem semAcc_elem (m : MemAccess) (a : Acc) : (m.semAcc a).elem = a.elem := by
  unfold MemAccess.semAcc; split <;> rfl

private theorem elemSub_bind_ok {α β : Type} {r : Exec α} {f : α → Exec β} {b : β}
    (h : (r >>= f) = .ok b) : ∃ x, r = .ok x ∧ f x = .ok b := by
  cases r with
  | error => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem loadTmpl_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {sp nc w ds base off} :
    ElemOk t.sub (loadTmpl A L g t sp nc w ds base off) := by
  unfold loadTmpl
  split
  · trivial
  · rename_i a h
    obtain ⟨x, -, h⟩ := elemSub_bind_ok h
    have := elemAcc_elem h
    split
    · split <;> first | trivial | exact .inr this
    · exact .inr this

private theorem storeTmpl_elem {L : Launch} {g : Nat} {t : TState} {sp w base off srcs} :
    ElemOk t.sub (storeTmpl L g t sp w base off srcs) := by
  unfold storeTmpl
  split
  · trivial
  · rename_i a h
    obtain ⟨x, -, h⟩ := elemSub_bind_ok h
    have := elemAcc_elem h
    split
    · trivial
    · split
      · trivial
      · exact .inr this

private theorem acquireLoadTmpl_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {sc sp w d base off} :
    ElemOk t.sub (acquireLoadTmpl A L g t sc sp w d base off) := by
  unfold acquireLoadTmpl
  have h := loadTmpl_elem (A := A) (L := L) (g := g) (t := t) (sp := sp) (nc := false) (w := w)
    (ds := [d]) (base := base) (off := off)
  split
  · rename_i a k hk
    rw [hk] at h
    exact h
  · rename_i hk
    exact h

private theorem releaseStoreTmpl_elem {L : Launch} {g : Nat} {t : TState} {sc sp w base off v} :
    ElemOk t.sub (releaseStoreTmpl L g t sc sp w base off v) := by
  unfold releaseStoreTmpl
  have h := storeTmpl_elem (L := L) (g := g) (t := t) (sp := sp) (w := w) (base := base)
    (off := off) (srcs := [v])
  split
  · rename_i a k hk
    rw [hk] at h
    exact h
  · exact h

private theorem accessAcc_elem {L : Launch} {g : Nat} {t : TState} {a : MemAccess} {acc : Acc}
    (h : accessAcc L g t a = .ok acc) : acc.elem = t.sub := by
  unfold accessAcc at h
  obtain ⟨x, -, h⟩ := elemSub_bind_ok h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    Functor.map, Except.map] at h
  split at h <;> try (cases h)
  split at h <;> try (cases h)
  rename_i hh
  split at h
  · cases h
  · cases h
    rw [semAcc_elem]; exact elemAcc_elem (by assumption)

private theorem bulkInitTmpl_elem {L : Launch} {g : Nat} {t : TState} {a : MemAccess} :
    ElemOk t.sub (bulkInitTmpl L g t a) := by
  unfold bulkInitTmpl
  extract_lets r
  cases r with
  | error f => exact trivial
  | ok p => exact Or.inl rfl

private theorem accessTmpl_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} : ElemOk t.sub (accessTmpl A L g t a) := by
  unfold accessTmpl
  dsimp only
  split
  · exact bulkInitTmpl_elem
  · split
    · trivial
    · rename_i acc h
      have := accessAcc_elem h
      split
      · split <;> first | trivial | exact .inr this
      · exact .inr this
  · split
    · trivial
    · rename_i acc h
      have := accessAcc_elem h
      split
      · trivial
      · split
        · trivial
        · exact .inr this
  · trivial

private theorem atomTmpl_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} : ElemOk t.sub (atomTmpl A L g t a) := by
  unfold atomTmpl
  split
  extract_lets n elemOf r
  rcases hh : r with f | ⟨op, acc, vs⟩
  · exact trivial
  · refine Or.inr ?_
    show acc.elem = t.sub
    simp only [r] at hh
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hh
    repeat' split at hh
    all_goals try (cases hh; done)
    all_goals (cases hh; exact elemAcc_elem (by assumption))

private theorem memTmpl_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {a : MemAccess} : ElemOk t.sub (memTmpl A L g t a) := by
  unfold memTmpl
  repeat' split
  all_goals first
    | trivial
    | exact loadTmpl_elem
    | exact storeTmpl_elem
    | exact acquireLoadTmpl_elem
    | exact releaseStoreTmpl_elem
    | exact accessTmpl_elem
    | exact atomTmpl_elem

private theorem widen_elemOk {n : Nat} {A : List Assumption} {site : Nat} {m : Tmpl}
    (h : ElemOk n m) : ElemOk n (widenMbarScope A site m) := by
  unfold widenMbarScope
  split
  · cases m <;> first
      | exact h
      | (split <;> trivial)
  · exact h

private theorem ofExec_elemOk {n : Nat} {r : Exec Tmpl} (h : PTX.EventFrame.AllOk (ElemOk n) r) :
    ElemOk n (ofExec r) := by
  cases r with
  | error => trivial
  | ok m => exact h

/-- A property of templates that a load continued at sub-step 1 and the implicit wait keep holds
of a load's template whenever it holds of THREAD-TC's. -/
private theorem tcLdTmpl_pres {P : Tmpl → Prop} (hw : ∀ m pc, P m → P (m.thenWaitLd pc))
    (hwait : ∀ t, P (.tc .waitLd t)) {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} (h : P (tcTmpl L g t op)) : P (tcLdTmpl A L g t op) := by
  unfold tcLdTmpl
  split
  · split
    · exact hw _ _ h
    · exact hwait _
  · exact h

/-- A property true of both the implicit wait and ordinary stores is true of the store template. -/
private theorem tcStTmpl_pres {P : Tmpl → Prop} (hwait : ∀ t, P (.tc .waitLd t))
    (hub : P (.ub .noRule)) {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (h : ∀ u, P (tcTmpl L g u (.tcSt ta ss sh))) : P (tcStTmpl A L g t ta ss sh) := by
  unfold tcStTmpl
  split
  · split
    · split
      · exact hwait _
      · exact hub
    · exact h _
  · exact h _

/-- A property of templates that does not look at a load's continuation is kept by continuing a
load at sub-step 1. -/
private theorem thenWaitLd_of {P : Tmpl → Prop}
    (htc : ∀ a n sh k k', P (.tcLd a n sh k) → P (.tcLd a n sh k')) :
    ∀ m pc, P m → P (m.thenWaitLd pc) := by
  intro m pc h
  cases m with
  | tcLd a n sh k => exact htc a n sh k _ h
  | _ => exact h

private theorem eventTmpl_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState} (op : Op) :
    ElemOk t.sub (eventTmpl A L g t op) := by
  cases op
  case mem a =>
    simp only [eventTmpl]
    exact memTmpl_elem
  all_goals simp only [eventTmpl]
  all_goals try (apply tcLdTmpl_pres (thenWaitLd_of fun _ _ _ _ _ h => h) fun _ => trivial)
  all_goals try (refine tcStTmpl_pres (fun _ => trivial) trivial ?_; intro)
  all_goals first
    | (apply widen_elemOk
       simp only [tmaTmpl]
       repeat' first
         | trivial
         | (apply ofExec_elemOk)
         | (apply PTX.EventFrame.allOk_bind; intro _)
         | (apply PTX.EventFrame.allOk_ite)
         | split
         | dsimp only)
    | (simp only [warpTmpl, barTmpl, SetMaxNReg.tmpl, fenceTmpl, cpAsyncTmpl, asyncStoreTmpl,
        matrixTmpl, matrixMoveTmpl,
        warpBarTmpl, electTmpl, shflTmpl, voteTmpl, voteModeTmpl, reduxTmpl, matchTmpl,
        activemaskTmpl, tensorTmpl, tensorStoreTmpl,
        tensorPrefetchTmpl, clcTmpl, tcCommitTmpl,
        tcTmpl, mmaTmpl, localSregTmpl, sregTmpl]
       repeat' first
         | trivial
         | exact Or.inl rfl
         | (apply ofExec_elemOk)
         | (apply PTX.EventFrame.allOk_bind; intro _)
         | (apply PTX.EventFrame.allOk_ite)
         | split
         | (dsimp only; done)
         | dsimp only)
    | trivial

/-- An access event of an instruction fired from state `t` has element index `0` or `t.sub`. -/
private theorem fires_access_elem {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {op : Op} {pc : Nat} {e : Event} {o : Option TState} {a : Acc}
    (hf : Fires pc (eventTmpl A L g t op) e o) (ha : e.acc = some a) :
    a.elem = 0 ∨ a.elem = t.sub := by
  have h := eventTmpl_elem (A := A) (L := L) (g := g) (t := t) op
  generalize eventTmpl A L g t op = m at h hf
  obtain ⟨epc, ek⟩ := e
  cases m <;> simp only [Fires, Event.mk.injEq] at hf <;> simp only [ElemOk] at h <;>
    aesop (add norm simp [Event.acc])

section
variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat}

/-- The second event of an access is at the next element of its footprint. -/
private theorem sameAccess_elem {e e' : Event} (he : X.get (g, j) = some e)
    (he' : X.get (g, j + 1) = some e') (hs : SameAccess X (g, j) (g, j + 1)) :
    ∃ a a', e.acc = some a ∧ e'.acc = some a' ∧ a'.elem = a.elem + 1 := by
  obtain ⟨h1, h2⟩ := hs
  have h := h2 1 (by simp)
  simp only [he, he', Option.bind_some] at h1 h
  cases hA : e.acc with
  | none => rw [hA] at h; rw [h] at h1; simp at h1
  | some a =>
    rw [hA] at h
    simp only [Option.map_some] at h
    exact ⟨a, _, rfl, h, by simp [Acc.shift]⟩

private theorem acc_kind_ne_ub {e : Event} {a : Acc} (h : e.acc = some a) :
    ∀ f, e.kind ≠ .ub f := by
  intro f hk
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  simp [Event.acc] at h

/-- The native thread's site predicate fixes the concrete sub-step. -/
private theorem threadAt_sub {d : (thread P L g).D} {t : TState}
    (h : (threadSite P L g).AtD d t) : t.sub = (thread P L g).sub d := by
  obtain ⟨s | ⟨i, s⟩, n⟩ := d
  · exact (Startup.siteAt_iff_facts.mp h).2.1
  · rcases i with i | i
    · cases i with
      | wg0 => exact h.2.1
      | dequant => exact h.2.1
      | wg1 =>
        have hh := (wg1At_iff s t).mp h
        rcases s with s | ⟨j, s⟩
        · exact hh.2.1
        · rcases j with j | j
          · cases j <;> exact hh.2.1
          · exact hh.2.1
    · exact h.2.1

/-- A continuing vector access has a nonzero sub-step at its second event. -/
private theorem sameAccess_sub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {e e' : Event} (he : X.get (g, j) = some e) (he' : X.get (g, j + 1) = some e')
    (hs : SameAccess X (g, j) (g, j + 1)) {d' : (thread P L g).D}
    (hd' : threadStateAt P L X g (j + 1) = some (some d')) :
    (thread P L g).sub d' ≠ 0 := by
  obtain ⟨a, a', _, hA', hel⟩ := sameAccess_elem he he' hs
  obtain ⟨t, ins, o, hat, -, -, hf⟩ := V5.Frame.fired_site (C := threadSite P L)
    (fun _ _ => threadSite_sound hp) hX he' (hd')
    (.inr fun _ f h => acc_kind_ne_ub hA' f (congrArg Event.kind h))
  have hel' := fires_access_elem hf hA'
  have hsub := threadAt_sub hat
  rw [← hsub]
  omega

/-- Two elements reached at the same machine pc have the same event pc. -/
private theorem sameAccess_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {e e' : Event} (he : X.get (g, j) = some e) (he' : X.get (g, j + 1) = some e')
    (hs : SameAccess X (g, j) (g, j + 1)) {d d' : (thread P L g).D}
    (hd : threadStateAt P L X g j = some (some d))
    (hd' : threadStateAt P L X g (j + 1) = some (some d'))
    (hstable : (thread P L g).sub d' ≠ 0 → (thread P L g).pc d' = (thread P L g).pc d) :
    e.pc = e'.pc := by
  obtain ⟨a, a', hA, hA', _⟩ := sameAccess_elem he he' hs
  have hC : ∀ g < L.threads, (threadSite P L g).Sound := fun _ _ => threadSite_sound hp
  have hpc := V5.Frame.event_pc hC hX he hd
    (.inr fun _ f h => acc_kind_ne_ub hA f (congrArg Event.kind h))
  have hpc' := V5.Frame.event_pc hC hX he' (hd')
    (.inr fun _ f h => acc_kind_ne_ub hA' f (congrArg Event.kind h))
  rw [threadSite_pc d] at hpc
  rw [threadSite_pc d'] at hpc'
  exact hpc.trans ((hstable (sameAccess_sub hp hX he he' hs hd')).symm.trans hpc'.symm)

end

namespace Wg0.Control

private theorem succ_el_zero {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {d d' : D}
    {e : Event} (h0 : d.el = 0) (hnv : (∀ k, d.site ≠ .pld k) ∧ (∀ k, d.site ≠ .ost k) ∧
      ∀ c k, d.site ≠ .ost2 c k)
    (h : succ P L g w d e = some (some d')) : d'.el = 0 := by
  obtain ⟨hp, ho, ho2⟩ := hnv
  unfold succ at h
  split at h <;> try first
    | (exfalso; apply hp; assumption)
    | (exfalso; apply ho; assumption)
    | (exfalso; apply ho2; assumption)
  all_goals
    try simp only [afterSmr, afterSink, afterA, finish, loopEntry, advance, afterObar, nextChunk,
      afterEld, ncWord, dataRd, poll, tcLoad] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h; simp [h0])

/-- **A successor with a nonzero element is at the site of its predecessor.** -/
private theorem succ_el_pos {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {d d' : D}
    {e : Event} (hi : d.el < elems d.site) (h : succ P L g w d e = some (some d'))
    (hne : d'.el ≠ 0) : d'.site = d.site := by
  by_cases hv : (∀ k, d.site ≠ .pld k) ∧ (∀ k, d.site ≠ .ost k) ∧ ∀ c k, d.site ≠ .ost2 c k
  · exfalso
    obtain ⟨hp, ho, ho2⟩ := hv
    have h0 : d.el = 0 := by
      have : elems d.site = 1 := by
        cases hs : d.site <;> simp_all [elems]
      omega
    exact hne (succ_el_zero h0 ⟨hp, ho, ho2⟩ h)
  · have hs : (∃ k, d.site = .pld k) ∨ (∃ k, d.site = .ost k) ∨ ∃ c k, d.site = .ost2 c k := by
      by_contra hc
      apply hv
      refine ⟨fun k hk => hc (.inl ⟨k, hk⟩), fun k hk => hc (.inr (.inl ⟨k, hk⟩)),
        fun c k hk => hc (.inr (.inr ⟨c, k, hk⟩))⟩
    unfold succ at h
    rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨c, k, hk⟩
    · rw [hk] at h
      dsimp only at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact hk.symm
        · simp only [Option.some.injEq] at h
          subst h
          exact absurd rfl hne
      · cases h
    · rw [hk] at h
      dsimp only at h
      simp only [Option.some.injEq, elemNext] at h
      split at h
      · subst h
        rfl
      · subst h
        exact absurd rfl hne
    · rw [hk] at h
      dsimp only at h
      simp only [Option.some.injEq, elemNext] at h
      split at h
      · subst h
        rfl
      · subst h
        exact absurd rfl hne


variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Two consecutive events of one vector access of warpgroup 0 are at one pc**: the second is
at a pc of the role's code, and the lane has no undefined behaviour before it. -/
theorem w0_sameAccess_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g j : Nat} (hal : LaneUbFree X g (j + 1)) (hw : warp L g < 4)
    {e e' : Event} (he : X.get (g, j) = some e) (he' : X.get (g, j + 1) = some e')
    (hs : SameAccess X (g, j) (g, j + 1)) (hr : 103 ≤ e'.pc ∧ e'.pc < 1842) :
    e.pc = e'.pc := by
  obtain ⟨a, a', hA, hA', -⟩ := sameAccess_elem he he' hs
  obtain ⟨σ0, hσ0, -, hi0, -, -⟩ := ev_at hp hX hFw he (acc_kind_ne_ub hA)
  obtain ⟨σ', hσ', hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he' (acc_kind_ne_ub hA')
  obtain ⟨d', n', rfl, -, -, -⟩ := wg0_state hJ hi hev hpc hr
  have hg := V5.Frame.lt_of_get hX he'
  have hlen : j + 1 ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he').1.le
  refine sameAccess_pc hp hX he he' hs hσ0 hσ' ?_
  intro hne
  rcases wg0_pred_pre hFw hal hw hg hlen hσ' with ⟨t', ht', d, n, e0, he0, hσ, hS⟩ | hsmr
  · obtain rfl : t' = j := by omega
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    exact (congrArg Site.pc (succ_el_pos hi0 hS hne)).symm.symm
  · exfalso
    have h1 : d'.el < elems d'.site := hi
    rw [hsmr] at h1
    exact hne (by simp [elems] at h1; exact h1)


/-- The pcs of the P tile's stores and of the output staging's stores are quiet. -/
theorem w0Quiet_of_range {f : Event}
    (h : (704 ≤ f.pc ∧ f.pc ≤ 707) ∨ (1331 ≤ f.pc ∧ f.pc ≤ 1338) ∨ (1491 ≤ f.pc ∧ f.pc ≤ 1498) ∨
      (1649 ≤ f.pc ∧ f.pc ≤ 1656) ∨ (1806 ≤ f.pc ∧ f.pc ≤ 1813)) : W0Quiet f := by
  have ho : f.pc ∉ w0OPcs := by
    simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ho⟩, ?_⟩
  all_goals first
    | (intro k hk; omega)
    | (refine ⟨?_, ?_⟩ <;> simp only [w0ArrSPc, w0ArrLPc] <;> omega)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | omega

/-- A site with two or more elements is a peer read's or a quiet one's. -/
private theorem pc_class {f : Event} {s : Site} (h2 : 2 ≤ elems s) (hpc : f.pc = s.pc) :
    (∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0) ∨ W0Quiet f := by
  cases s <;> simp only [elems] at h2 <;> try omega
  · rename_i k
    exact Or.inl ⟨k.val, k.2, by rw [hpc]; rfl⟩
  · rename_i k
    refine Or.inr (w0Quiet_of_range (Or.inl ?_))
    simp only [Site.pc] at hpc
    have := k.2
    omega
  · rename_i c k
    have hc : ost2Base c = 1331 ∨ ost2Base c = 1491 ∨ ost2Base c = 1649 ∨ ost2Base c = 1806 := by
      fin_cases c <;> simp [ost2Base]
    have := k.2
    simp only [Site.pc] at hpc
    exact Or.inr (w0Quiet_of_range (by omega))

/-- Quietness depends on the pc only. -/
private theorem quiet_congr {f f' : Event} (h : f.pc = f'.pc) (q : W0Quiet f') : W0Quiet f := by
  obtain ⟨pc, k⟩ := f
  obtain ⟨pc', k'⟩ := f'
  simp only at h
  subst h
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, ⟨c8, c9⟩, c10⟩ := q
  exact ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, ⟨c8, c9⟩, c10⟩

/-- An event outside the role's pcs is quiet. -/
private theorem quiet_of_out {f : Event} (h : ¬ (103 ≤ f.pc ∧ f.pc < 1842)) : W0Quiet f := by
  have ho : f.pc ∉ w0OPcs := by
    simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ho⟩, ?_⟩
  all_goals first
    | (intro k hk; omega)
    | (refine ⟨?_, ?_⟩ <;> simp only [w0ArrSPc, w0ArrLPc] <;> omega)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | omega

/-- **The events of a vector access of warpgroup 0**: two consecutive elements are at one pc,
which is a peer read's or a quiet one (the P tile's and the staging's stores). -/
theorem w0_sameAccess_vec (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g j : Nat} (hal : LaneUbFree X g (j + 1)) (hw : warp L g < 4)
    {e e' : Event} (he : X.get (g, j) = some e) (he' : X.get (g, j + 1) = some e')
    (hs : SameAccess X (g, j) (g, j + 1)) (hr : 103 ≤ e'.pc ∧ e'.pc < 1842) :
    e.pc = e'.pc ∧ ((∃ k0, k0 < 8 ∧ e'.pc = 477 + 5 * k0) ∨ (W0Quiet e ∧ W0Quiet e')) := by
  have hpc := w0_sameAccess_pc hp hX hFw hal hw he he' hs hr
  refine ⟨hpc, ?_⟩
  obtain ⟨a, a', hA, hA', -⟩ := sameAccess_elem he he' hs
  obtain ⟨σ', hσ', hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he' (acc_kind_ne_ub hA')
  obtain ⟨d', n', rfl, -, -, -⟩ := wg0_state hJ hi hev hpc' hr
  have hne : d'.el ≠ 0 :=
    sameAccess_sub hp hX he he' hs hσ'
  have h1 : d'.el < elems d'.site := hi
  have h2 : 2 ≤ elems d'.site := by omega
  rcases pc_class h2 (hpc' : e'.pc = Site.pc d'.site) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨quiet_congr hpc h, h⟩

/-- **Two consecutive events of one vector access of warpgroup 0**: the first is at a pc of the
role's code. -/
theorem w0_sameAccess_first (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g j : Nat} {e e' : Event} (he : X.get (g, j) = some e)
    (he' : X.get (g, j + 1) = some e') (hs : SameAccess X (g, j) (g, j + 1))
    (hr : 103 ≤ e.pc ∧ e.pc < 1842) :
    e.pc = e'.pc ∧ ((∃ k0, k0 < 8 ∧ e.pc = 477 + 5 * k0) ∨ W0Quiet e) := by
  obtain ⟨a, a', hA, hA', -⟩ := sameAccess_elem he he' hs
  obtain ⟨σ0, hσ0, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (acc_kind_ne_ub hA)
  obtain ⟨σ', hσ', -, hi', -, hpc'⟩ := ev_at hp hX hFw he' (acc_kind_ne_ub hA')
  obtain ⟨d, n, rfl, -, -, -⟩ := wg0_state hJ hi hev hpc hr
  have hne := sameAccess_sub hp hX he he' hs hσ'
  have hstep := threadState_succ (P := P) (L := L) (X := X) (g := g) (k := j) he
  rw [hσ0, hσ'] at hstep
  have hnx : (thread P L g).next (.inr ⟨.inl .wg0, d⟩, n) e = some (some σ') := hstep.symm
  rw [next_frag] at hnx
  rcases hq : (frag P L g .wg0).next d e with _ | _ | d1 <;> rw [hq] at hnx <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hnx
  subst hnx
  have hq' : succ P L g (warpW L g) d e = some (some d1) := hq
  have hne' : d1.el ≠ 0 := hne
  have hsite := succ_el_pos (d := d) hi hq' hne'
  have h1 : d1.el < elems d1.site := hi'
  have h2 : 2 ≤ elems d.site := by rw [← hsite]; omega
  have hpe : e.pc = Site.pc d.site := hpc
  refine ⟨?_, pc_class h2 hpe⟩
  have : e'.pc = Site.pc d1.site := hpc'
  rw [this, hsite]; exact hpe

/-- **Two consecutive events of one vector access of warpgroup 0** are at one pc, a peer read's
or a quiet one, or both are at pcs outside the role's code. -/
theorem w0_vec_pair (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g j : Nat} (hal : LaneUbFree X g (j + 1)) (hw : warp L g < 4)
    {e e' : Event} (he : X.get (g, j) = some e) (he' : X.get (g, j + 1) = some e')
    (hs : SameAccess X (g, j) (g, j + 1)) :
    ((∃ k0, k0 < 8 ∧ e.pc = 477 + 5 * k0 ∧ e'.pc = e.pc) ∨ (W0Quiet e ∧ W0Quiet e')) := by
  by_cases h' : 103 ≤ e'.pc ∧ e'.pc < 1842
  · obtain ⟨hpc, hc⟩ := w0_sameAccess_vec hp hX hFw hal hw he he' hs h'
    rcases hc with ⟨k0, hk0, hk⟩ | ⟨hq, hq'⟩
    · exact Or.inl ⟨k0, hk0, hpc.trans hk, hpc.symm⟩
    · exact Or.inr ⟨hq, hq'⟩
  · by_cases h : 103 ≤ e.pc ∧ e.pc < 1842
    · obtain ⟨hpc, hc⟩ := w0_sameAccess_first hp hX hFw he he' hs h
      rcases hc with ⟨k0, hk0, hk⟩ | hq
      · exact Or.inl ⟨k0, hk0, hk, hpc.symm⟩
      · exact Or.inr ⟨hq, quiet_of_out h'⟩
    · exact Or.inr ⟨quiet_of_out h, quiet_of_out h'⟩

end Wg0.Control

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # One staging store per site

A lane of warpgroup 0 makes each staging store (chunk `c`, store `k`, element `el`) once: the
machine's place grows along the lane's trace, strictly at an event that counts, so two events at
one site (the same place) are one event (`wg0_stage_once`). With `MemRow.wg0Ost2_inj` two staging
stores of the warpgroup writing one byte are the same event of the same lane. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- A site at the pc of a staging store is that store's site. -/
private theorem site_eq_ost2 (s : Wg0.Site)
    (h : ∃ c : Fin 4, ∃ k : Fin 8, s.pc = Wg0.ost2Base c + k.val) :
    ∃ c k, s = .ost2 c k := by
  cases s with
  | ost2 c k => exact ⟨c, k, rfl⟩
  | sld a k => exfalso; revert a k; decide
  | pst k | pld k => exfalso; revert k; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c
    | otma c => exfalso; revert c; decide
  | _ => exfalso; obtain ⟨c, k, h⟩ := h; revert c k; decide

/-- **The state at a staging store**: site `ost2 c k`, element `el`, its address, and the launch's
length words. -/
private theorem stage_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i pc : Nat} {a : Acc}
    {bs : List Byte} (h : X.get (y, i) = some ⟨pc, .wr a bs⟩) (hs : MemRow.Wg0Stage L y pc a) :
    ∃ (c : Fin 4) (k : Fin 8) (d : Wg0.Control.D) (n : Cls → Nat),
      threadStateAt P L X y i = some (some (.inr ⟨.inl .wg0, d⟩, n)) ∧
      d.site = .ost2 c k ∧ d.el < 4 ∧
      a.loc = wsLoc L (y / L.block) (65536 + 16384 * (tidOf L y / 64) + 128 * (tidOf L y % 64) +
        16 * (k.val ^^^ tidOf L y % 8) + MemRow.wg0OutOff c.val + 4 * d.el) ∧
      d.l0 = lenWA P L (y / L.block) ∧ d.l1 = lenWB P L (y / L.block) := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX h
  have hub : ∀ f, (⟨pc, .wr a bs⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw h hub
  obtain ⟨c0, hc0, k0, hk0, el0, -, hpc0, -⟩ := hs
  have hr : 103 ≤ pc ∧ pc < 1842 := by
    rcases (by omega : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3) with rfl | rfl | rfl | rfl <;>
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hpc0 <;> omega
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc hr
  have hpc' : pc = d.site.pc := hpc
  obtain ⟨c, k, hsite⟩ := site_eq_ost2 d.site ⟨⟨c0, hc0⟩, ⟨k0, hk0⟩, by
    rw [← hpc']
    simpa [Wg0.ost2Base] using hpc0⟩
  have ht : tidOf L y < 128 := MemRow.wg0_tid hw
  obtain ⟨hel, ⟨a', bs', hk', ha, hl⟩ | ⟨f, hf⟩⟩ := Wg0.ost2_acc hp ht hsite hE.2
  · simp only [Kind.wr.injEq] at hk'
    obtain ⟨rfl, -⟩ := hk'
    have hL := w0_bst_pre hFw (noUbBefore_of_get hX h) hw hy hσ
    rcases hL with ⟨d0, n0, h0, -⟩ | ⟨d0, n0, h0, -, hL, -⟩
    · simp at h0
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h0
      obtain ⟨rfl, -⟩ := h0
      obtain ⟨-, -, h1, h2⟩ := hL
      have hn : 2 ≤ d.site.lens := by rw [hsite]; simp [Wg0.Site.lens]
      exact ⟨c, k, d, n, hσ, hsite, hel, hl, h1 (by omega), h2 hn⟩
  · exact absurd hf (hub f)

/-- **Two staging stores of warpgroup 0 covering one byte are one event**: the same lane (the
address determines the thread) and, its states being at one site and element, hence at one
place, the same event of it (the place grows strictly along the lane). -/
theorem wg0_stage_once (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y y' i i' pc pc' : Nat} (hw : warp L y < 4)
    (hw' : warp L y' < 4) {a a' : Acc} {bs bs' : List Byte} {l : Loc}
    (h : X.get (y, i) = some ⟨pc, .wr a bs⟩) (h' : X.get (y', i') = some ⟨pc', .wr a' bs'⟩)
    (hs : MemRow.Wg0Stage L y pc a) (hs' : MemRow.Wg0Stage L y' pc' a')
    (hc : a.Covers l) (hc' : a'.Covers l) : y = y' ∧ i = i' := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX h
  have hy' : y' < L.threads := V5.Frame.lt_of_get hX h'
  obtain ⟨c, k, d, n, hσ, hsite, hel, hloc, hl0, hl1⟩ := stage_state hp hX hFw hw h hs
  obtain ⟨c', k', d', n', hσ', hsite', hel', hloc', hl0', hl1'⟩ :=
    stage_state hp hX hFw hw' h' hs'
  obtain ⟨-, -, -, -, -, -, -, -, hsz⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, hsz'⟩ := hs'
  have ht : tidOf L y < 128 := MemRow.wg0_tid hw
  have ht' : tidOf L y' < 128 := MemRow.wg0_tid hw'
  obtain ⟨hsp, hcta, hlo, hhi⟩ := hc
  obtain ⟨-, hcta', hlo', hhi'⟩ := hc'
  rw [hloc] at hcta hlo hhi
  rw [hloc'] at hcta' hlo' hhi'
  rw [hsz] at hhi
  rw [hsz'] at hhi'
  simp only [wsLoc] at hcta hcta' hlo hhi hlo' hhi'
  have hc4 := c.isLt
  have hc4' := c'.isLt
  have hal : ∀ c : Fin 4, MemRow.wg0OutOff c.val % 4 = 0 := by decide
  have h1 := hal c
  have h2 := hal c'
  have hoff : 16384 * (tidOf L y / 64) + 128 * (tidOf L y % 64) +
      16 * (k.val ^^^ tidOf L y % 8) + MemRow.wg0OutOff c.val + 4 * d.el =
      16384 * (tidOf L y' / 64) + 128 * (tidOf L y' % 64) +
      16 * (k'.val ^^^ tidOf L y' % 8) + MemRow.wg0OutOff c'.val + 4 * d'.el := by
    omega
  obtain ⟨htt, hcc, hkk, hee⟩ := MemRow.wg0Ost2_inj ht ht' hc4 hc4' k.isLt k'.isLt hel hel' hoff
  have hyy : y = y' := by
    have hb := hp.block
    have hx := tidOf_x_eq hp y
    have hx' := tidOf_x_eq hp y'
    rw [hb] at hcta hcta'
    simp only [tidOf] at htt
    rw [hx, hx'] at htt
    have e1 := Nat.div_add_mod y 384
    have e2 := Nat.div_add_mod y' 384
    omega
  subst hyy
  have hcc' : c = c' := Fin.ext hcc
  have hkk' : k = k' := Fin.ext hkk
  subst hcc' hkk'
  have hpl : Wg0.place d = Wg0.place d' := by
    simp only [Wg0.place, hsite, hsite', Wg0.regPlace, Wg0.Site.reg, Wg0.elOff, hee, hl0, hl0',
      hl1, hl1']
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · have := place_lt hFw hw hy (noUbBefore_of_get hX h') h (by simp [Event.counts]) hlt hσ hσ'
    omega
  · exact heq
  · have := place_lt hFw hw hy (noUbBefore_of_get hX h) h' (by simp [Event.counts]) hgt hσ' hσ
    omega

/-! ### The poll of `svDone` before the epilogue's stores -/

/-- The sites of the staging stores and of the output tensor stores are the epilogue's, after
the SV poll. -/
private theorem site_epi1 (s : Wg0.Site)
    (h : (∃ c : Fin 4, ∃ k : Fin 8, s.pc = Wg0.ost2Base c + k.val) ∨
      ∃ c : Fin 4, s.pc = [1358, 1516, 1673, 1831].getD c.val 0) :
    s.reg = .epi ∧ s.idx = 1 ∧ 2 ≤ s.lens := by
  cases s with
  | ost2 c k => exact ⟨rfl, rfl, by simp [Wg0.Site.lens]⟩
  | otma c => exact ⟨rfl, rfl, by simp [Wg0.Site.lens]⟩
  | sld a k => exfalso; revert a k; decide
  | pst k | pld k => exfalso; revert k; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c
    | oel c => exfalso; revert c; decide
  | _ => exfalso; revert h; decide

/-- A successful poll of `svDone` of a lane of warpgroup 0 is at pc 1184, an acquire of CTA
scope (the other polls are on other objects). -/
private theorem svPoll_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {jw pc p : Nat} {j : Fin 2} {acq : Bool}
    {sc : MbarScope}
    (he : X.get (y, jw) = some ⟨pc, .wait (loc L y (.svDone j)) p true acq sc⟩) :
    pc = 1184 ∧ acq = true ∧ sc = .cta := by
  have hin := wg0_inRole hp hX hFw hw he (.inl ⟨_, _, _, _, rfl⟩)
  simp only [Wg0.inRole, decide_eq_true_eq] at hin
  have hub : ∀ f, Kind.wait (loc L y (.svDone j)) p true acq sc ≠ .ub f := fun _ h => by
    cases h
  obtain ⟨d, hR, hE, -⟩ := wg0_at hp hX hFw he hub (by simp only; omega)
  have hcls := Wg0.ev_class hp hR (wg0_take_noUb hX he)
    (fun l => wg0_okPolls hp hX hFw hw jw l) hE hub (by simp only; omega)
  simp only [Wg0.PcClass, Wait, Kind.wait.injEq] at hcls
  rcases hcls with ⟨-, ok, hl, -⟩ | ⟨-, ok, hl, -⟩ | ⟨h1, ok, -, -, -, ha, hs⟩ | ⟨hno, -⟩
  · exact absurd (Wg0.loc_inj.mp hl) (fun h => by cases h)
  · exact absurd (Wg0.loc_inj.mp hl) (fun h => by cases h)
  · exact ⟨h1, ha, hs⟩
  · exact (hno _ _ _ _ _ rfl).elim

/-- **Before an epilogue store, the lane's poll of `svDone`**: a lane of warpgroup 0 at an event
of the epilogue after the SV poll made a successful poll of `svDone` of the CTA's last block's
slot, at pc 1184. -/
private theorem epi_poll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {i pc : Nat} {k : Kind}
    (h : X.get (y, i) = some ⟨pc, k⟩) (hub : ∀ f, k ≠ .ub f) (hr : 103 ≤ pc ∧ pc < 1842)
    (hsite : ∀ s : Wg0.Site, s.pc = pc → s.reg = .epi ∧ s.idx = 1 ∧ 2 ≤ s.lens) :
    ∃ jw p, jw < i ∧ X.get (y, jw) = some ⟨1184, .wait (mbarLoc L (y / L.block)
      (.svDone (slot2 (blocksOf P L (y / L.block) - 1)))) p true true .cta⟩ := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw h hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc hr
  have hpc' : pc = d.site.pc := hpc
  obtain ⟨hreg, hidx, hlens⟩ := hsite d.site hpc'.symm
  rcases w0_bst_pre hFw (noUbBefore_of_get hX h) hw hy hσ with
    ⟨d0, n0, h0, -⟩ | ⟨d0, n0, h0, hC, hL, -⟩
  · simp at h0
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h0
  obtain ⟨rfl, -⟩ := h0
  have hb := Wg0.rounds_blocks hL hlens
  unfold Wg0.RefCore Wg0.RefAt at hC
  rw [hreg] at hC
  simp only [hidx, ↓reduceIte] at hC
  obtain ⟨-, hn, -⟩ := hC
  have hsv : (Wg0.objs L y).sv ((blocksOf P L (y / L.block) - 1) % 2) =
      loc L y (.svDone (slot2 (blocksOf P L (y / L.block) - 1))) :=
    Wg0.o_sv hp (Nat.mod_lt _ (by decide))
  have hc1 : 0 + 1 ≤ okPolls (loc L y (.svDone (slot2 (blocksOf P L (y / L.block) - 1))))
      ((X.tr y).take i) := by
    have h2 := hn (loc L y (.svDone (slot2 (blocksOf P L (y / L.block) - 1))))
    simp only at h2
    rw [wg0_okPolls hp hX hFw hw i, h2, Wg0.acq_sv]
    have hb' : Wg0.rounds (Wg0.Control.D.words d).l0 (Wg0.Control.D.words d).l1 =
        blocksOf P L (y / L.block) := hb
    simp only [Wg0.svSlot, hb', hsv, Wg0.ind, ite_true]
    omega
  obtain ⟨jw, pcp, p, acq, sc, hjw, hget, -⟩ := UnitHandoff.exists_poll hc1
  obtain ⟨rfl, rfl, rfl⟩ := svPoll_pc hp hX hFw hw hget
  exact ⟨jw, p, hjw, hget⟩

/-- **A staging store follows the lane's poll of `svDone`** (pc 1184, the CTA's last block's
slot): the epilogue's stores are made after the SV poll. -/
theorem wg0_stage_poll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc : Nat} (hw : warp L y < 4) {a : Acc}
    {bs : List Byte} (h : X.get (y, i) = some ⟨pc, .wr a bs⟩) (hs : MemRow.Wg0Stage L y pc a) :
    ∃ jw p, jw < i ∧ X.get (y, jw) = some ⟨1184, .wait (mbarLoc L (y / L.block)
      (.svDone (slot2 (blocksOf P L (y / L.block) - 1)))) p true true .cta⟩ := by
  obtain ⟨c0, hc0, k0, hk0, el0, -, hpc0, -⟩ := hs
  have hr : 103 ≤ pc ∧ pc < 1842 := by
    rcases (by omega : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3) with rfl | rfl | rfl | rfl <;>
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hpc0 <;> omega
  exact epi_poll hp hX hFw hw h (fun _ h => by cases h) hr fun s hs' =>
    site_epi1 s (.inl ⟨⟨c0, hc0⟩, ⟨k0, hk0⟩, by
      rw [hs']; simpa [Wg0.ost2Base] using hpc0⟩)

/-- **An output tensor store follows the lane's poll of `svDone`.** -/
theorem wg0_store_poll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc a : Nat} (hw : warp L y < 4)
    {s : TensorStore.Spec} (h : X.get (y, i) = some ⟨pc, .tensorStore a s⟩)
    (hpc : ∃ c < 4, pc = [1358, 1516, 1673, 1831].getD c 0) :
    ∃ jw p, jw < i ∧ X.get (y, jw) = some ⟨1184, .wait (mbarLoc L (y / L.block)
      (.svDone (slot2 (blocksOf P L (y / L.block) - 1)))) p true true .cta⟩ := by
  obtain ⟨c, hc, rfl⟩ := hpc
  have hr : 103 ≤ [1358, 1516, 1673, 1831].getD c 0 ∧ [1358, 1516, 1673, 1831].getD c 0 < 1842 := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide
  exact epi_poll hp hX hFw hw h (fun _ h => by cases h) hr fun s hs' =>
    site_epi1 s (.inr ⟨⟨c, hc⟩, hs'⟩)

/-- The site of an output load's pc is of the epilogue, after the SV poll. -/
private theorem site_old (s : Wg0.Site) (c : Fin 4) (h : s.pc = (Wg0.Site.old c).pc) :
    s.reg = .epi ∧ s.idx = 1 ∧ 2 ≤ s.lens := by
  revert h
  fin_cases c <;> (cases s <;> (try (rename_i x; fin_cases x)) <;>
    (try (rename_i y; fin_cases y)) <;> decide)

/-- **An output load follows the lane's poll of `svDone`** (pc 1184, the CTA's last block's
slot). -/
theorem wg0_old_poll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc a : Nat} {vals : List Value} {sh : TcShape}
    (hw : warp L y < 4) (h : X.get (y, i) = some ⟨pc, .tc (.ld a vals sh)⟩)
    (hpc : ∃ c < 4, pc = [1201, 1361, 1519, 1676].getD c 0) (hr : 103 ≤ pc ∧ pc < 1842) :
    ∃ jw p, jw < i ∧ X.get (y, jw) = some ⟨1184, .wait (mbarLoc L (y / L.block)
      (.svDone (slot2 (blocksOf P L (y / L.block) - 1)))) p true true .cta⟩ := by
  obtain ⟨c, hc, rfl⟩ := hpc
  exact epi_poll hp hX hFw hw h (fun _ h => by cases h) hr fun s hs' =>
    site_old s ⟨c, hc⟩ hs'

/-- The site of the closing barrier's pc is `ebar`. -/
private theorem site_ebar (s : Wg0.Site) (h : s.pc = 1835) : s = .ebar := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The closing barrier of warpgroup 0 follows the lane's poll of `svDone`** (pc 1184, the CTA's
last block's slot). -/
theorem wg0_bar12_poll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : Nat} (hw : warp L y < 4)
    (h : X.get (y, i) = some ⟨1835, .bar 12 none .sync⟩) :
    ∃ jw p, jw < i ∧ X.get (y, jw) = some ⟨1184, .wait (mbarLoc L (y / L.block)
      (.svDone (slot2 (blocksOf P L (y / L.block) - 1)))) p true true .cta⟩ :=
  epi_poll hp hX hFw hw h (fun _ h => by cases h) ⟨by omega, by omega⟩ fun s hs' => by
    rw [site_ebar s hs']
    exact ⟨rfl, rfl, by simp [Wg0.Site.lens]⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The words a staging store reads are its chunk's load

At a staging store `ost2 c j` the block in progress's last output load (`w0EpiO`) is the chunk's
load `old c`, at column `64 c`, after the lane's poll of `svDone` (`w0_epiO_old`): the events from
the load to the store are its wait and staging stores, none of them a load at a pc of `w0OPcs`. -/

/-! # The staging stores of a chunk follow the chunk's load and its wait

The events before the staging store `ost2 c j` of warpgroup 0 are, back to the chunk's output load
(`old c`, a `tcgen05.ld`) and its wait, staging stores of the chunk (`w0_ost2_prev`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

private theorem arrS_not_ost2 {c c' : Control.D} {f : Event} {k : Fin 4} {j : Fin 8}
    (h : Control.succ P L g (warpW L g) c f = some (some c')) (hc : c.site = .arrS)
    (hs : c'.site = .ost2 k j) : False := by
  simp only [Control.succ, hc] at h
  split at h <;> cases h <;> simp_all

private theorem arrS_not_oldw {c c' : Control.D} {f : Event} {k : Fin 4}
    (h : Control.succ P L g (warpW L g) c f = some (some c')) (hc : c.site = .arrS)
    (hs : c'.site = .oldw k) : False := by
  simp only [Control.succ, hc] at h
  split at h <;> cases h <;> simp_all

/-- **The staging stores of chunk `c` follow its load and the load's wait** (valid trace). -/
theorem w0_ost2_prev_hub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {c : Fin 4} :
    ∀ (k : Nat), LaneAlive X g k → W0Valid P.scale ((X.tr g).take k) →
    ∀ (j : Fin 8) {e : Event}, X.get (g, k) = some e → e.pc = ost2Base c + j.val →
      ∃ (kl : Nat) (f0 f1 : Event) (a : Nat) (vals : List Value) (sh : TcShape), kl + 2 ≤ k ∧
        X.get (g, kl) = some f0 ∧ f0.pc = [1201, 1361, 1519, 1676].getD c.val 0 ∧
        f0.kind = .tc (.ld a vals sh) ∧ X.get (g, kl + 1) = some f1 ∧
        f1.pc = [1202, 1362, 1520, 1677].getD c.val 0 ∧
        ∀ q, kl + 2 ≤ q → q ≤ k → ∀ ev, X.get (g, q) = some ev →
          ∃ j' : Fin 8, ev.pc = ost2Base c + j'.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hal hv0 j e he hpc
    have hrg : 103 ≤ e.pc ∧ e.pc < 1842 := by
      rw [hpc]; fin_cases c <;> simp [ost2Base] <;> omega
    have hge := hrg.1
    obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := by
      cases k with
      | zero => exact (w0_not_first hp hX hFw he (hal _ e he le_rfl) hrg).elim
      | succ j => exact ⟨j, rfl⟩
    obtain ⟨f, c1, d1, hf, hpcf, hs1, hsucc1, hc1⟩ := w0_step_into_hub hp hX hFw hw he
      (hal _ e he le_rfl) hge hv0 (s := .ost2 c j) (fun s' h => site_pc_ost2 (h.trans hpc))
      (by simp [innerSite, onChain, isStart])
    have hok : succOk c1 d1.c = true := by
      rcases hc1 with h | h
      · exact (arrS_not_ost2 hsucc1 h hs1).elim
      · exact h
    have hstay : ∀ {j' : Fin 8}, c1.site = .ost2 c j' → ∃ (kl : Nat) (f0 f1 : Event) (a : Nat)
        (vals : List Value) (sh : TcShape), kl + 2 ≤ k1 + 1 ∧
        X.get (g, kl) = some f0 ∧ f0.pc = [1201, 1361, 1519, 1676].getD c.val 0 ∧
        f0.kind = .tc (.ld a vals sh) ∧ X.get (g, kl + 1) = some f1 ∧
        f1.pc = [1202, 1362, 1520, 1677].getD c.val 0 ∧
        ∀ q, kl + 2 ≤ q → q ≤ k1 + 1 → ∀ ev, X.get (g, q) = some ev →
          ∃ j'' : Fin 8, ev.pc = ost2Base c + j''.val := by
      intro j' hj'
      have hpcf' : f.pc = ost2Base c + j'.val := by rw [← hpcf, hj']; rfl
      obtain ⟨kl, f0, f1, a, vals, sh, hkl, h0, hp0, hk0, h1, hp1, hq⟩ :=
        ih k1 (by omega) (fun i f' hi hk => hal i f' hi (by omega))
          (Wg0.W0Valid.take_le hv0 (by omega)) j' hf hpcf'
      refine ⟨kl, f0, f1, a, vals, sh, by omega, h0, hp0, hk0, h1, hp1, fun q hq1 hq2 ev hev => ?_⟩
      by_cases hqk : q = k1 + 1
      · subst hqk
        rw [he] at hev
        cases hev
        exact ⟨j, hpc⟩
      · exact hq q hq1 (by omega) ev hev
    rcases succOk_ost2 hok hs1 with h | ⟨j', -, h⟩ | ⟨hj0, h⟩
    · exact hstay h
    · exact hstay h
    · -- the wait of the chunk's load
      have hpcf' : f.pc = [1202, 1362, 1520, 1677].getD c.val 0 := by
        rw [← hpcf, h]; rfl
      obtain ⟨k0, rfl⟩ : ∃ k0, k1 = k0 + 1 := by
        cases k1 with
        | zero =>
          refine (w0_not_first hp hX hFw hf (hal _ _ hf (by omega)) ?_).elim
          rw [hpcf']
          fin_cases c <;> decide
        | succ j => exact ⟨j, rfl⟩
      obtain ⟨f0, c0, d0, hf0, hpcf0, hs0, hsucc0, hc0⟩ := w0_step_into_hub hp hX hFw hw hf
        (hal _ _ hf (by omega)) (by rw [hpcf']; fin_cases c <;> decide)
        (Wg0.W0Valid.take_le hv0 (by omega)) (s := .oldw c)
        (fun s' h => site_pc_inj (h.trans hpcf')) (by fin_cases c <;> decide)
      have hok0 : succOk c0 d0.c = true := by
        rcases hc0 with h | h
        · exact (arrS_not_oldw hsucc0 h hs0).elim
        · exact h
      have hold : c0.site = .old c := succOk_oldw hok0 hs0
      have hsl : Control.succ P L g (warpW L g) c0 f0 = some (some d0.c) := hsucc0
      have hkind : ∃ a vals sh, f0.kind = .tc (.ld a vals sh) := by
        simp only [Control.succ, hold, Control.tcLoad] at hsl
        split at hsl
        · rename_i a vals sh hk
          exact ⟨a, vals, sh, hk⟩
        · cases hsl
      obtain ⟨a, vals, sh, hk⟩ := hkind
      refine ⟨k0, f0, f, a, vals, sh, by omega, hf0, ?_, hk, hf, hpcf', fun q hq1 hq2 ev hev => ?_⟩
      · rw [← hpcf0, hold]; rfl
      · by_cases hqk : q = k0 + 1 + 1
        · subst hqk
          rw [he] at hev
          cases hev
          exact ⟨j, hpc⟩
        · omega

/-- **The staging stores of chunk `c` follow its load and the load's wait** (from `¬ HasUb`). -/
theorem w0_ost2_prev (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv0 : W0Trace P X g)
    {c : Fin 4} :
    ∀ (k : Nat) (j : Fin 8) {e : Event}, X.get (g, k) = some e → e.pc = ost2Base c + j.val →
      ∃ (kl : Nat) (f0 f1 : Event) (a : Nat) (vals : List Value) (sh : TcShape), kl + 2 ≤ k ∧
        X.get (g, kl) = some f0 ∧ f0.pc = [1201, 1361, 1519, 1676].getD c.val 0 ∧
        f0.kind = .tc (.ld a vals sh) ∧ X.get (g, kl + 1) = some f1 ∧
        f1.pc = [1202, 1362, 1520, 1677].getD c.val 0 ∧
        ∀ q, kl + 2 ≤ q → q ≤ k → ∀ ev, X.get (g, q) = some ev →
          ∃ j' : Fin 8, ev.pc = ost2Base c + j'.val :=
  fun k j _ he hpc => w0_ost2_prev_hub hp hX hFw hw k (LaneAlive.of_noUb hnu g k)
    (hv0.take k) j he hpc

end Wg0
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The staging store's words** (valid trace): the chunk's load, its address, the poll before
it, and the words the block in progress reads from its last output load. -/
theorem w0_epiO_old (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv0 : W0Trace P X g)
    {c : Fin 4} {j : Fin 8} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hpc : e.pc = Wg0.ost2Base c + j.val) :
    ∃ (kl jw p a : Nat) (vals : List Value), kl + 2 ≤ k ∧
      X.get (g, kl) = some ⟨[1201, 1361, 1519, 1676].getD c.val 0, .tc (.ld a vals .s32x32b)⟩ ∧
      a = 64 * c.val ∧ jw < kl ∧ X.get (g, jw) = some ⟨1184, .wait (mbarLoc L (g / L.block)
        (.svDone (slot2 (blocksOf P L (g / L.block) - 1)))) p true true .cta⟩ ∧
      w0EpiO (w0Scan ((X.tr g).take k)).2 = vals := by
  obtain ⟨kl, f0, f1, a, vals, sh, hkl, h0, hp0, hk0, h1, hp1, hq⟩ :=
    Wg0.w0_ost2_prev hp hX hFw hnu hw hv0 k j he hpc
  have hrng : ∀ c : Fin 4, 103 ≤ [1201, 1361, 1519, 1676].getD c.val 0 ∧
      [1201, 1361, 1519, 1676].getD c.val 0 < 1842 := by decide
  have hf0 : X.get (g, kl) = some ⟨[1201, 1361, 1519, 1676].getD c.val 0, .tc (.ld a vals sh)⟩ := by
    obtain ⟨pc0, kd0⟩ := f0
    simp only at hp0 hk0
    subst hp0 hk0
    exact h0
  have hub := noUb_kind hnu hf0
  obtain ⟨σ, hσ, hJ, hi, hev, hpc0⟩ := ev_at hp hX hFw hf0 hub
  obtain ⟨d, n, rfl, -, ⟨-, hE⟩, -⟩ := wg0_state hJ hi hev hpc0 (hrng c)
  have hs : d.site = .old c := PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.site_pc_inj (by
    have : [1201, 1361, 1519, 1676].getD c.val 0 = d.site.pc := hpc0
    rw [← this]; rfl)
  simp only [Wg0.EvK, hs, Wg0.TcLdEv] at hE
  obtain ⟨ha, hsh⟩ : a = 64 * c.val ∧ sh = .s32x32b := by
    rcases hE with ⟨vs, hv⟩ | ⟨f, hf⟩
    · simp only [Kind.tc.injEq, TcKind.ld.injEq] at hv
      obtain ⟨h1, -, h3⟩ := hv
      exact ⟨h1, h3⟩
    · exact absurd hf (hub f)
  subst hsh
  obtain ⟨jw, p, hjw, hpoll⟩ := wg0_old_poll hp hX hFw hw hf0
    ⟨c.val, c.isLt, rfl⟩ (hrng c)
  refine ⟨kl, jw, p, a, vals, hkl, hf0, ha, hjw, hpoll, ?_⟩
  have hf1pc : f1.pc ∉ w0OPcs ∧ f1.pc ≠ w0ArrSPc ∧ f1.pc ≠ w0ArrLPc := by
    rw [hp1]; fin_cases c <;> simp [w0OPcs, w0ArrSPc, w0ArrLPc]
  have hf0pc : f0.pc ∈ w0OPcs ∧ f0.pc ≠ w0ArrSPc ∧ f0.pc ≠ w0ArrLPc := by
    rw [hp0]; fin_cases c <;> simp [w0OPcs, w0ArrSPc, w0ArrLPc]
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have h0' : (X.tr g)[kl]? = some f0 := h0
  have h1' : (X.tr g)[kl + 1]? = some f1 := h1
  have hbase : w0EpiO (w0Scan ((X.tr g).take (kl + 2))).2 = vals := by
    have htake : (X.tr g).take (kl + 2) = (X.tr g).take kl ++ [f0, f1] := by
      rw [show kl + 2 = (kl + 1) + 1 from rfl, List.take_add_one, List.take_add_one]
      simp [h0', h1']
    have e : (X.tr g).take kl ++ [f0, f1] = ((X.tr g).take kl ++ [f0]) ++ [f1] := by simp
    rw [htake, e, w0Scan_snoc, w0Scan_snoc]
    simp only [hf0pc.2.1, hf1pc.2.1, ite_false]
    unfold w0EpiO w0Last
    simp [List.filterMap_append, hf0pc.1, hf1pc.1, w0TcVals, hk0]
  have key : ∀ d, kl + 2 + d ≤ k →
      w0EpiO (w0Scan ((X.tr g).take (kl + 2 + d))).2 = vals := by
    intro d
    induction d with
    | zero => intro _; exact hbase
    | succ d ih =>
      intro hd
      obtain ⟨ev, hev⟩ : ∃ ev, X.get (g, kl + 2 + d) = some ev :=
        ⟨_, List.getElem?_eq_getElem (l := X.tr g) (i := kl + 2 + d) (by omega)⟩
      obtain ⟨j', hj'⟩ := hq (kl + 2 + d) (by omega) (by omega) ev hev
      have hnp : ev.pc ∉ w0OPcs ∧ ev.pc ≠ w0ArrSPc := by
        rw [hj']
        fin_cases c <;> fin_cases j' <;> simp [Wg0.ost2Base, w0OPcs, w0ArrSPc]
      have htk : (X.tr g).take (kl + 2 + (d + 1)) = (X.tr g).take (kl + 2 + d) ++ [ev] := by
        rw [show kl + 2 + (d + 1) = (kl + 2 + d) + 1 from rfl, List.take_add_one]
        have h' : (X.tr g)[kl + 2 + d]? = some ev := hev
        simp [h']
      rw [htk, w0Scan_snoc]
      simp only [hnp.2, ite_false]
      unfold w0EpiO at ih ⊢
      rw [Wg0.Data.w0Last_snoc]
      simp only [hnp.1, ite_false]
      exact ih (by omega)
  have := key (k - (kl + 2)) (by omega)
  rwa [show kl + 2 + (k - (kl + 2)) = k by omega] at this

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's accesses of the P exchange between the barriers' events

The bytes of `pExchange` (204800 + `o`) are accessed by warpgroup 0's threads at three families of
sites (`pst`, `pld`, `ost`; the other warpgroup-0 accesses lie in other regions). Block `r` of the
lane (`r` below the CTA's block count) has them between its barriers (ordinals `3 r`: barrier 9,
`3 r + 1`: the warp pair's barrier `10 + p`, `3 r + 2`: barrier 9):

* `pst k` (403 + 10 k): after `2 r + 1` barrier-9 events and `r` of the pair's, writing the 16
  bytes `4096 (w ^^^ 2) + 16 l + 512 k` (`w` the warp, `l` the lane);
* `pld k` (477 + 5 k): after `2 r + 1` and `r + 1`, reading 8 bytes `4096 w + 16 l + 512 k + 8 el`;
* `ost k` (704 + k): after `2 r + 2` and `r + 1`, writing 4 bytes
  `4096 (w / 2) + 512 (w % 2) + 16 l + 1024 k + 4 el`.

`PexUse` states the place and the counts of one access; `wg0_pexUse` proves it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **One access of the P exchange**: the lane `t` of the CTA (its thread index), a write or a
read of the byte at offset `o` of the region, after `n9` barrier-9 events and `np` of its pair's. -/
@[expose]
def PexUse (t : Nat) (w : Bool) (o r n9 np : Nat) : Prop :=
  (w = true ∧ n9 = 2 * r + 1 ∧ np = r ∧ ∃ j < 8,
    4096 * (t / 32 ^^^ 2) + 16 * (t % 32) + 512 * j ≤ o ∧
    o < 4096 * (t / 32 ^^^ 2) + 16 * (t % 32) + 512 * j + 16) ∨
  (w = false ∧ n9 = 2 * r + 1 ∧ np = r + 1 ∧ ∃ j < 8, ∃ el < 2,
    4096 * (t / 32) + 16 * (t % 32) + 512 * j + 8 * el ≤ o ∧
    o < 4096 * (t / 32) + 16 * (t % 32) + 512 * j + 8 * el + 8) ∨
  (w = true ∧ n9 = 2 * r + 2 ∧ np = r + 1 ∧ ∃ j < 4, ∃ el < 4,
    4096 * (t / 32 / 2) + 512 * (t / 32 % 2) + 16 * (t % 32) + 1024 * j + 4 * el ≤ o ∧
    o < 4096 * (t / 32 / 2) + 512 * (t / 32 % 2) + 16 * (t % 32) + 1024 * j + 4 * el + 4)

/-- **The score ring's uses at block `r`'s exchange sites**: the lane's successful polls of
`qkDone j` are the uses of slot `j` among blocks `0 … r`, its arrivals on `soReady j` those
among blocks `0 … r - 1`. -/
@[expose]
def PexBlk (L : Launch) (X : Execution) (g k r : Nat) : Prop :=
  ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.qkDone j)) ((X.tr g).take k) =
      ringUses 2 j (r + 1) ∧
    arrivals (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take k) = ringUses 2 j r

/-- The pcs of the exchange sites. -/
@[expose]
def PexPc (pc : Nat) : Prop :=
  (∃ j < 8, pc = 403 + 10 * j ∨ pc = 477 + 5 * j) ∨ ∃ j < 4, pc = 704 + j

private theorem pex_site {s : Wg0.Site} (h : PexPc s.pc) :
    (∃ j, s = .pst j) ∨ (∃ j, s = .pld j) ∨ ∃ j, s = .ost j := by
  revert h
  cases s
  case pst k => exact fun _ => .inl ⟨k, rfl⟩
  case pld k => exact fun _ => .inr (.inl ⟨k, rfl⟩)
  case ost k => exact fun _ => .inr (.inr ⟨k, rfl⟩)
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals (intro h; exfalso; revert h; unfold PexPc; decide)

/-- **The counts before an exchange site**: block `r`'s (`r` below the block count). -/
theorem pex_cnt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {kd : Kind} (hub : ∀ f, kd ≠ .ub f)
    (he : X.get (g, k) = some ⟨pc, kd⟩) (hr : 103 ≤ pc ∧ pc < 1842) (hw : warp L g < 4)
    (hs : PexPc pc) :
    ∃ r < blocksOf P L (g / L.block),
      (pc < 477 → ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 1 ∧
        ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) = r) ∧
      (477 ≤ pc → pc < 704 → ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 1 ∧
        ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1) ∧
      (704 ≤ pc → ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 2 ∧
        ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1) ∧
      PexBlk L X g k r := by
  obtain ⟨d, hRf, ⟨hpc, -⟩, hw'⟩ := wg0_at hp hX hFw he hub hr
  obtain ⟨hC, hL, -, ht⟩ := hRf (wg0_take_noUb hX he)
  have hB : w0BarCnt X g k = Wg0.barOrd d := ht
  have hp2 : warp L g % 2 < 2 := Nat.mod_lt _ (by omega)
  have h9 := w0_idCnt hp hX hFw hw (le_refl 9) (by omega) k
    (noUbBefore_of_get hX he)
  have h10 := w0_idCnt hp hX hFw hw (id := 10 + warp L g % 2) (by omega) (by omega) k
    (noUbBefore_of_get hX he)
  rw [hB] at h9 h10
  simp only at hpc
  have hsite := pex_site (s := d.site) (by rw [← hpc]; exact hs)
  have hl2 : 2 ≤ d.site.lens := by
    rcases hsite with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ <;> rw [h] <;> exact le_rfl
  have hk : d.site.reg = Wg0.Reg.loop := by
    rcases hsite with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ <;> rw [h] <;> rfl
  obtain ⟨r, hrR, ho, hq, ha⟩ := barOrd_loop hC hL hk hl2
  dsimp only at hq ha
  have hidx : 2 ≤ d.site.idx := by
    rcases hsite with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ <;> rw [h] <;> simp [Wg0.Site.idx]
  have hblk : PexBlk L X g k r := fun j => by
    constructor
    · rw [show mbarLoc L (g / L.block) (.qkDone j) = loc L g (.qkDone j) from rfl,
        wg0_okPolls hp hX hFw hw, hq (loc L g (.qkDone j)), Wg0.acq_qk hp]
      unfold Wg0.use Wg0.ind ringUses
      have := j.isLt
      split_ifs <;> omega
    · rw [show mbarLoc L (g / L.block) (.soReady j) = loc L g (.soReady j) from rfl,
        wg0_arrivals hp hX hFw hw, ha (loc L g (.soReady j)), Wg0.arr_so hp]
  refine ⟨r, hrR, ?_⟩
  rcases hsite with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ <;> rw [h] at ho hpc <;>
    simp only [Wg0.Site.bidx] at ho <;> simp only [Wg0.Site.pc] at hpc <;>
    rw [ho] at h9 h10 <;> have hj := j.isLt
  · rw [w0Cnt9_pst _ _ hrR] at h9
    rw [(w0CntP_site _ _ hrR).1] at h10
    exact ⟨fun _ => ⟨h9, h10⟩, fun h1 _ => by omega, fun h1 => by omega, hblk⟩
  · rw [(w0Cnt9_site _ _ hrR).1] at h9
    rw [(w0CntP_site _ _ hrR).2.1] at h10
    exact ⟨fun h1 => by omega, fun _ _ => ⟨h9, h10⟩, fun h1 => by omega, hblk⟩
  · rw [(w0Cnt9_site _ _ hrR).2] at h9
    rw [(w0CntP_site _ _ hrR).2.2] at h10
    exact ⟨fun h1 => by omega, fun h1 h2 => by omega, fun _ => ⟨h9, h10⟩, hblk⟩

/-- **A warpgroup-0 access of a `pExchange` byte** is a peer store, a peer load or a P store of a
block `r` of the CTA (`PexUse`), not a barrier event, of a lane of the first four warps. -/
theorem wg0_pexUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} {a : Acc} {w : Bool} {l : Loc}
    (he : X.get (g, k) = some e) (hat : Wg0At L g e.pc) (hi : X.Access (g, k) a w)
    (hc : a.Covers l) (hl : MemRow.LocIn L (g / L.block) .pExchange l) :
    warp L g < 4 ∧ Execution.isBarId 9 e = false ∧
      Execution.isBarId (10 + warp L g % 2) e = false ∧ l.cta = g / L.block ∧
      (w = true → ∃ bs, X.Writes (g, k) a bs) ∧
      (∃ r < blocksOf P L (g / L.block), PexUse (g % L.block) w (l.addr - L.sharedBase - 204800) r
        (((X.tr g).take k).countP (Execution.isBarId 9))
        (((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2))) ∧
        PexBlk L X g k r) ∧
      (w = true → (((X.tr g).take k).countP (Execution.isBarId 9) % 2 = 0 ↔
        ∃ j < 4, e.pc = 704 + j)) := by
  have hg := V5.Frame.lt_of_get hX he
  have ht := MemRow.wg0_tid hat.1
  have htx : (L.tidOf g).x = g % L.block := by rw [tidOf_x_eq hp, hp.block]
  obtain ⟨ev, hev, -, hm⟩ := access_event hi
  rw [he] at hev
  cases hev
  have hl0 := hl
  have hc0 := hc
  obtain ⟨hls, hlc, hl1, hl2⟩ := hl
  obtain ⟨hcs, -, hc1, hc2⟩ := hc
  simp only [Region.lo, Region.size] at hl1 hl2
  rw [htx] at ht
  rcases hi with ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨bs, ⟨pc, h'⟩, rfl⟩ | ⟨o, n, pc, h'⟩ <;>
    rw [h'] at he <;> cases he <;>
    rcases memRow_wg0 hp hX hFw hg h' hat hm with ⟨_, _, hk⟩ | ⟨_, _, hk, hrd⟩ |
      ⟨_, _, hk, hwr⟩ | ⟨_, _, hk, hlse | hst⟩ <;> cases hk
  · have hnb9 : Execution.isBarId 9 ⟨pc, .rd a bs⟩ = false := by simp [Execution.isBarId]
    have hnbp : Execution.isBarId (10 + warp L g % 2) ⟨pc, .rd a bs⟩ = false := by
      simp [Execution.isBarId]
    rcases hrd with ⟨-, v, hv, hl'⟩ | ⟨j, hj, el, hel, hpc, hl'⟩ | ⟨-, hl'⟩
    · obtain ⟨hl', hsz⟩ := hl'
      rw [hl', htx] at hc1 hc2
      rw [hsz] at hc2
      simp only [wsLoc] at hc1 hc2
      omega
    · simp only at hpc
      obtain ⟨r, hr, -, h2, -, hb⟩ := pex_cnt hp hX hFw (fun _ h => by cases h) h' hat.2 hat.1
        (.inl ⟨j, hj, .inr hpc⟩)
      obtain ⟨hl', hsz⟩ := hl'
      rw [hl', htx] at hc1 hc2
      rw [hsz] at hc2
      simp only [wsLoc] at hc1 hc2
      obtain ⟨h9, hP⟩ := h2 (by omega) (by omega)
      exact ⟨hat.1, hnb9, hnbp, hlc, (fun h => by cases h),
        ⟨r, hr, .inr (.inl ⟨rfl, h9, hP, j, hj, el, hel, by omega, by omega⟩), hb⟩,
        fun h => by cases h⟩
    · obtain ⟨hl', hsz⟩ := hl'
      rw [hl', htx] at hc1 hc2
      rw [hsz] at hc2
      simp only [wsLoc] at hc1 hc2
      omega
  · have hnb9 : Execution.isBarId 9 ⟨pc, .wr a bs⟩ = false := by simp [Execution.isBarId]
    have hnbp : Execution.isBarId (10 + warp L g % 2) ⟨pc, .wr a bs⟩ = false := by
      simp [Execution.isBarId]
    rcases hwr with ⟨j, hj, hpc, hl'⟩ | ⟨-, hl'⟩ | ⟨j, hj, el, hel, hpc, hl'⟩
    · simp only at hpc
      obtain ⟨r, hr, h1, -, -, hb⟩ := pex_cnt hp hX hFw (fun _ h => by cases h) h' hat.2 hat.1
        (.inl ⟨j, hj, .inl hpc⟩)
      obtain ⟨hl', hsz⟩ := hl'
      rw [hl', htx] at hc1 hc2
      rw [hsz] at hc2
      simp only [wsLoc] at hc1 hc2
      obtain ⟨h9, hP⟩ := h1 (by omega)
      exact ⟨hat.1, hnb9, hnbp, hlc, fun _ => ⟨bs, pc, h'⟩,
        ⟨r, hr, .inl ⟨rfl, h9, hP, j, hj, by omega, by omega⟩, hb⟩,
        fun _ => ⟨fun h => by omega, fun ⟨j', hj', h⟩ => by simp only at h; omega⟩⟩
    · obtain ⟨hl', hsz⟩ := hl'
      rw [hl', htx] at hc1 hc2
      rw [hsz] at hc2
      simp only [wsLoc] at hc1 hc2
      omega
    · simp only at hpc
      obtain ⟨r, hr, -, -, h3, hb⟩ := pex_cnt hp hX hFw (fun _ h => by cases h) h' hat.2 hat.1
        (.inr ⟨j, hj, hpc⟩)
      obtain ⟨hl', hsz⟩ := hl'
      rw [hl', htx] at hc1 hc2
      rw [hsz] at hc2
      simp only [wsLoc] at hc1 hc2
      obtain ⟨h9, hP⟩ := h3 (by omega)
      exact ⟨hat.1, hnb9, hnbp, hlc, fun _ => ⟨bs, pc, h'⟩,
        ⟨r, hr, .inr (.inr ⟨rfl, h9, hP, j, hj, el, hel, by omega, by omega⟩), hb⟩,
        fun _ => ⟨fun _ => ⟨j, hj, hpc⟩, fun _ => by omega⟩⟩
  · obtain ⟨-, hl', -⟩ := hlse
    have hcs' : l.space = a.loc.space := hcs
    rw [hl', hls] at hcs'
    cases hcs'
  · have := locIn_eq ((MemRow.wg0Stage_in hat.1 hst).locIn hc0) hl0
    cases this.2

/-- **An exiting lane of warpgroup 0 made all its pair barrier's events** (one per block; it
passed all `3 R + 7` role barriers, `w0_lagB`). -/
theorem wg0_pairExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {y j pcx : Nat} (hw : warp L y < 4)
    (he : X.get (y, j) = some ⟨pcx, .exit⟩) :
    blocksOf P L (y / L.block) ≤ (X.tr y).countP (Execution.isBarId (10 + warp L y % 2)) := by
  have hy := V5.Frame.lt_of_get hX he
  have hB : 3 * blocksOf P L (y / L.block) + 7 ≤ w0BarCnt X y (X.tr y).length := by
    by_contra hlt
    exact (w0_lagB hp hX hFw hw hy (B := 3 * blocksOf P L (y / L.block) + 6) le_rfl
      (by omega) (LaneUbFree.of_exit hX hy he)).1 j pcx he
  have hp2 : warp L y % 2 < 2 := Nat.mod_lt _ (by omega)
  have hc := w0_idCnt hp hX hFw hw (id := 10 + warp L y % 2) (by omega) (by omega)
    (X.tr y).length (LaneUbFree.of_exit hX hy he)
  rw [List.take_length] at hc
  rw [hc]
  have h1 := w0IdCnt_mono (R := blocksOf P L (y / L.block)) (p := warp L y % 2)
    (id := 10 + warp L y % 2) hB
  rw [w0CntP_epi _ hp2 7 (le_refl 7)] at h1
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's time at its waits and before its arrivals

A lane of warpgroup 0 whose next event is a wait is at that wait's slot (`Lib/Slots.lean`), the
block read off the lane's successful polls: at pc 264 on `valid_coord_ready` at
`crWaitW0 (polls4 … coordReady es)` (`wg0_slot_ready`, `wg0_crWait`), at pc 272 on `qk_done` at
`qkWait (polls2 … qkDone es)` (`wg0_slot_qk`; per slot `wg0_qkWait`: the use of slot `j` is the
lane's successful polls of it), at pc 1184 on `sv_done` at `svWaitW0 (polls2 … qkDone es)`
(`wg0_slot_sv`; `wg0_svWait`: the slot and parity of the CTA's last block). A lane whose next
event is warpgroup 0's is no later than the slot of its next arrival on each channel, read off its
arrivals (`wg0_slot_last`, `wg0_slot_free`, `wg0_slot_so`). The state behind the next event is
taken privately (`next_state`, `end_state`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat} {e : Event}


private theorem end_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hn : VProgress.NextEv L kernel Assumptions.all m X y e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : 103 ≤ e.pc ∧ e.pc < 1842) :
    ∃ d : Wg0.Control.D, Wg0.RefCore L y d (fun c => (X.tr y).countP (Wg0.cls c)) ∧
      Wg0.Ev P L y (warpW L y) d e ∧
      V5.Progress.threadTime (timed P L) X y = roleBase + Wg0.place d ∧
      (∀ l, okPolls l (X.tr y) = (X.tr y).countP (Wg0.cls (.acq l))) ∧
      (∀ l, arrivals l (X.tr y) = (X.tr y).countP (Wg0.cls (.arrive l))) ∧
      Wg0.LaunchOk P L y d := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := wg0_state hJ hi hev hpc' hpc
  obtain ⟨Y, hY, hpre, he⟩ := hn
  have hσY : threadStateAt P L Y y (X.tr y).length = some (some (_, n)) :=
    (trace_state_congr (by rw [hpre, List.take_length])).trans hσ
  have hc : (fun c => n (.wg0 c)) = fun c => (X.tr y).countP (Wg0.cls c) :=
    funext fun c => (state_count hσ (.wg0 c)).trans (by rw [List.take_length]; rfl)
  have hu : (X.tr y).countP (Wg0.cls .ub) = 0 := by
    rw [← hpre]
    exact wg0_take_noUb hY he
  have hR' := hR (state_ub hY hσY he)
  rw [hc] at hR'
  obtain ⟨hR'', hL, -⟩ := hR' hu
  refine ⟨d, hR'', hE, ?_, fun l => ?_, fun l => ?_, hL⟩
  · rw [threadTime_of_state hσ]
    rfl
  · simpa only [List.take_length] using wg0_okPolls hp hX hFw hw (X.tr y).length l
  · simpa only [List.take_length] using wg0_arrivals hp hX hFw hw (X.tr y).length l

private theorem glue : roleBase = wg0Org := rfl

/-- **At its poll of `valid_coord_ready`, a lane is at the slot of its block.** -/
theorem wg0_slot_ready (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {l : Loc} {q : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨264, .wait l q ok acq sc⟩) :
    V5.Progress.threadTime (timed P L) X y = crWaitW0 (polls4 L y .coordReady (X.tr y)) := by
  obtain ⟨d, hc, ⟨hpc, hk⟩, ht, hP, -⟩ := end_state hp hX hFw hn (fun _ h => by cases h)
    ⟨by simp, by simp⟩
  rw [ht]
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  unfold Wg0.RefCore Wg0.RefAt at hc
  rw [hs] at hc
  obtain ⟨r, ⟨-, hR, hr, hbi, -⟩, hn', -⟩ := hc
  obtain ⟨h4, -⟩ := Wg0.ready_cnt hp fun l => (hP l).trans (hn' l)
  rw [h4, Wg0.place_reg (by simp [hs]), hs]
  simp only [Wg0.Site.reg, Wg0.regPlace, Wg0.Site.ord, Wg0.elOff, hs, Wg0.Control.D.words] at hbi ⊢
  rw [hbi, toNat_W (by omega)]
  simp only [crWaitW0, frame, stride, Nat.add_sub_cancel, glue, wg0Blk0, wg0Off, wg0Org, loopBase,
    w0Wv]
  omega

/-- **At its poll of `valid_coord_ready j` of CTA `c`, a lane of CTA `c` past barrier 0 polls a
use below the CTA's uses of the slot, no earlier than the wait's slot of that use's block.** -/
theorem wg0_crWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c p : Nat} {j : Fin 4} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y
      ⟨264, .wait (mbarLoc L c (.coordReady j)) p ok acq sc⟩) :
    y / L.block = c ∧
    okPolls (mbarLoc L c (.coordReady j)) (X.tr y) < ringUses 4 j.val (blocksOf P L c) ∧
    crWaitW0 (4 * okPolls (mbarLoc L c (.coordReady j)) (X.tr y) + j.val) ≤
      V5.Progress.threadTime (timed P L) X y ∧ 0 < (X.tr y).countP isBar0 := by
  have hb0 : 0 < (X.tr y).countP isBar0 := by
    obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := next_state hp hFw hn (fun _ h => by cases h)
    obtain ⟨d, n, rfl, -⟩ := wg0_state hJ hi hev hpc' ⟨by simp, by simp⟩
    have hb : n .bar0 = ((X.tr y).take (X.tr y).length).countP isBar0 := state_count hσ .bar0
    have h1 : 1 ≤ n .bar0 := hJ.1
    rw [List.take_length] at hb; omega
  have ht := wg0_slot_ready hp hX hFw hn
  obtain ⟨d, hc, ⟨hpc, hk⟩, -, hP, -, hL⟩ := end_state hp hX hFw hn (fun _ h => by cases h)
    ⟨by simp, by simp⟩
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  have hb := Wg0.rounds_blocks hL (by rw [hs]; decide)
  unfold Wg0.EvK at hk; unfold Wg0.RefCore Wg0.RefAt at hc; rw [hs] at hk hc
  obtain ⟨r, ⟨-, -, hr, -, -, hvs, -⟩, hn', -⟩ := hc
  obtain ⟨h4, h1⟩ := Wg0.ready_cnt hp fun l => (hP l).trans (hn' l)
  rcases hk with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk; obtain ⟨hl, -⟩ := hk
    obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
    simp only [Wg0.Control.D.words] at hvs hr hb; subst hvs
    obtain ⟨hcy, hf⟩ := by simpa only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff,
      true_and] using hl.trans (Wg0.vReady_loc hp (slot4 r))
    have hj : j = slot4 r := MbarFam.coordReady.inj (MbarFam.off_inj hf)
    subst hcy hj; rw [h1, ← hb, ht, h4]
    refine ⟨rfl, ?_, ?_, hb0⟩
    · simp only [ringUses, slot4]; omega
    · simp only [slot4]; rw [show 4 * (r / 4) + r % 4 = r by omega]
  · cases hk

/-- **At its poll of `qk_done`, a lane is at the slot of its block.** -/
theorem wg0_slot_qk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {l : Loc} {q : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨272, .wait l q ok acq sc⟩) :
    V5.Progress.threadTime (timed P L) X y = qkWait (polls2 L y .qkDone (X.tr y)) := by
  obtain ⟨d, hc, ⟨hpc, hk⟩, ht, hP, -⟩ := end_state hp hX hFw hn (fun _ h => by cases h)
    ⟨by simp, by simp⟩
  rw [ht]
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  unfold Wg0.RefCore Wg0.RefAt at hc
  rw [hs] at hc
  obtain ⟨r, ⟨-, hR, hr, hbi, -⟩, hn', -⟩ := hc
  obtain ⟨h2, -⟩ := Wg0.qk_cnt hp (by decide) fun l => (hP l).trans (hn' l)
  rw [h2, Wg0.place_reg (by simp [hs]), hs]
  simp only [Wg0.Site.reg, Wg0.regPlace, Wg0.Site.ord, Wg0.elOff, hs, Wg0.Control.D.words] at hbi ⊢
  rw [hbi, toNat_W (by omega)]
  simp only [qkWait, frame, stride, Nat.add_sub_cancel, glue, wg0Blk0, wg0Off, wg0Org, loopBase,
    w0Wq]
  omega

/-- **At its poll of `sv_done`, a lane is at the slot after its blocks.** -/
theorem wg0_slot_sv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {l : Loc} {q : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨1184, .wait l q ok acq sc⟩) :
    V5.Progress.threadTime (timed P L) X y = svWaitW0 (polls2 L y .qkDone (X.tr y)) := by
  obtain ⟨d, hc, ⟨hpc, hk⟩, ht, hP, -⟩ := end_state hp hX hFw hn (fun _ h => by cases h)
    ⟨by simp, by simp⟩
  rw [ht]
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  unfold Wg0.RefCore Wg0.RefAt at hc
  rw [hs] at hc
  simp only [Wg0.Site.reg, Wg0.Site.idx, Nat.reduceEqDiff, ↓reduceIte] at hc
  obtain ⟨-, hn', -⟩ := hc
  obtain ⟨h2, -⟩ := Wg0.qk_cnt hp (by decide) fun l => (hP l).trans (hn' l)
  rw [h2, Wg0.place_reg (by simp [hs]), hs]
  simp only [Wg0.Site.reg, Wg0.regPlace, Wg0.Site.ord, Wg0.elOff, hs, Wg0.Control.D.words]
  simp only [svWaitW0, epi, frame, stride, glue, wg0EpiBlk0, w0Epi, wg0Org, loopBase, w0Wsv]
  omega

/-! ### Before an arrival -/

private theorem early_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hn : VProgress.NextEv L kernel Assumptions.all m X y e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : 103 ≤ e.pc ∧ e.pc < 1842) :
    (∃ a r i, (∀ l, arrivals l (X.tr y) = Wg0.arrCnt (Wg0.objs L y) a r i l) ∧
      (a = false → V5.Progress.threadTime (timed P L) X y ≤ lastArr) ∧
      V5.Progress.threadTime (timed P L) X y ≤ wg0Org + wg0Blk0 + stride * r + w0ArrS ∧
      (i ≤ 2 → V5.Progress.threadTime (timed P L) X y ≤ wg0Org + wg0Blk0 + stride * r + w0ArrV)) ∨
    (∀ l, arrivals l (X.tr y) =
      Wg0.arrCnt (Wg0.objs L y) true (blocksOf P L (y / L.block)) 0 l) := by
  obtain ⟨d, hc, -, ht, -, hA, hL⟩ := end_state hp hX hFw hn hub hpc
  rcases Wg0.early_core hc hL with ⟨a, r, i, hC, h5, hS, hV⟩ | hC
  · rw [ht, glue]
    exact .inl ⟨a, r, i, fun l => (hA l).trans (hC l),
      fun h => by have := h5 h; simp only [lastArr, w0ArrL]; omega,
      by omega, fun h => by have := hV h; omega⟩
  · exact .inr fun l => (hA l).trans (hC l)


/-! ### The score ring's waits, per slot -/

/-- **At its poll of `qk_done j` of CTA `c`, a lane of CTA `c` past barrier 0 polls a use below
the CTA's uses of the slot, no earlier than the wait's slot of that use's block** (block
`2 u + j`, `u` its successful polls of the slot). -/
theorem wg0_qkWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y
      ⟨272, .wait (mbarLoc L c (.qkDone j)) p ok acq sc⟩) :
    y / L.block = c ∧
    okPolls (mbarLoc L c (.qkDone j)) (X.tr y) < ringUses 2 j.val (blocksOf P L c) ∧
    qkWait (2 * okPolls (mbarLoc L c (.qkDone j)) (X.tr y) + j.val) ≤
      V5.Progress.threadTime (timed P L) X y ∧ 0 < (X.tr y).countP isBar0 := by
  have hb0 : 0 < (X.tr y).countP isBar0 := by
    obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := next_state hp hFw hn (fun _ h => by cases h)
    obtain ⟨d, n, rfl, -⟩ := wg0_state hJ hi hev hpc' ⟨by simp, by simp⟩
    have hb : n .bar0 = ((X.tr y).take (X.tr y).length).countP isBar0 := state_count hσ .bar0
    have h1 : 1 ≤ n .bar0 := hJ.1
    rw [List.take_length] at hb; omega
  have ht := wg0_slot_qk hp hX hFw hn
  obtain ⟨d, hc, ⟨hpc, hk⟩, -, hP, -, hL⟩ := end_state hp hX hFw hn (fun _ h => by cases h)
    ⟨by simp, by simp⟩
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  have hb := Wg0.rounds_blocks hL (by rw [hs]; decide)
  unfold Wg0.EvK at hk; unfold Wg0.RefCore Wg0.RefAt at hc; rw [hs] at hk hc
  obtain ⟨r, ⟨-, -, hr, -, -, -, -, hsl, -⟩, hn', -⟩ := hc
  obtain ⟨h2, h1⟩ := Wg0.qk_cnt hp (by decide) fun l => (hP l).trans (hn' l)
  rcases hk with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk; obtain ⟨hl, -⟩ := hk
    obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
    simp only [Wg0.Control.D.words] at hsl hr hb; subst hsl
    obtain ⟨hcy, hf⟩ := by simpa only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff,
      true_and] using hl.trans (Wg0.qk_loc hp (slot2 r))
    have hj : j = slot2 r := MbarFam.qkDone.inj (MbarFam.off_inj hf)
    subst hcy hj; rw [h1, ← hb, ht, h2]
    refine ⟨rfl, ?_, ?_, hb0⟩
    · simp only [ringUses, slot2]; omega
    · simp only [slot2]; rw [show 2 * (r / 2) + r % 2 = r by omega]
  · cases hk

/-- **At its poll of `sv_done j` of CTA `c` (pc 1184), a lane of CTA `c` past barrier 0 polls
the slot of the CTA's last block with that block's parity, no earlier than the wait's slot.** -/
theorem wg0_svWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y
      ⟨1184, .wait (mbarLoc L c (.svDone j)) p ok acq sc⟩) :
    y / L.block = c ∧ j = slot2 (blocksOf P L c - 1) ∧
    p % 2 = (blocksOf P L c - 1) / 2 % 2 ∧
    svWaitW0 (blocksOf P L c) ≤ V5.Progress.threadTime (timed P L) X y ∧
    0 < (X.tr y).countP isBar0 := by
  have hb0 : 0 < (X.tr y).countP isBar0 := by
    obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := next_state hp hFw hn (fun _ h => by cases h)
    obtain ⟨d, n, rfl, -⟩ := wg0_state hJ hi hev hpc' ⟨by simp, by simp⟩
    have hb : n .bar0 = ((X.tr y).take (X.tr y).length).countP isBar0 := state_count hσ .bar0
    have h1 : 1 ≤ n .bar0 := hJ.1
    rw [List.take_length] at hb; omega
  have ht := wg0_slot_sv hp hX hFw hn
  obtain ⟨d, hc, ⟨hpc, hk⟩, -, hP, -, hL⟩ := end_state hp hX hFw hn (fun _ h => by cases h)
    ⟨by simp, by simp⟩
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  have hb := Wg0.rounds_blocks hL (by rw [hs]; decide)
  unfold Wg0.EvK at hk; unfold Wg0.RefCore Wg0.RefAt at hc; rw [hs] at hk hc
  simp only [Wg0.Site.reg, Wg0.Site.idx, Nat.reduceEqDiff, ↓reduceIte] at hc
  obtain ⟨⟨hsl, hps⟩, hn', -⟩ := hc
  obtain ⟨h2, -⟩ := Wg0.qk_cnt hp (by decide) fun l => (hP l).trans (hn' l)
  rcases hk with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk; obtain ⟨hl, hq, -⟩ := hk
    obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
    simp only [Wg0.Control.D.words] at hsl hps hb h2; subst hsl hps
    obtain ⟨hcy, hf⟩ := by simpa only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff,
      true_and] using hl.trans (Wg0.sv_loc hp (slot2 (Wg0.rounds l0 l1 - 1)))
    have hj : j = slot2 (Wg0.rounds l0 l1 - 1) := MbarFam.svDone.inj (MbarFam.off_inj hf)
    subst hcy hj
    rw [ht, h2, hq, Wg0.parW_W (Nat.mod_lt _ (by decide)), hb]
    exact ⟨rfl, rfl, Nat.mod_mod _ _, le_rfl, hb0⟩
  · cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's time without a next event

The facts of a lane read off its last state (`w0_end`), for producers that may have no next event:
`wg0_lastEarly`, `wg0_lastExit`, `wg0_soEarly`, `wg0_soExit`, `wg0_cfEarly`, `wg0_cfExit`. The
facts at a next event are in `Wg0/Export/Wait.lean` (imported publicly). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat} {e : Event}

/-! ### Without a next event: the lane's last state -/

/-- No undefined behaviour in a prefix of the lane. -/
private theorem w0_noUb {c : Event → Bool} (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl)
    (hub : ¬ HasUb X) (i : Nat) : ((X.tr y).take i).countP c = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => hub (by
    obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
    obtain ⟨fl, hk⟩ := hc f hcl
    obtain ⟨pc, kd⟩ := f
    simp only at hk
    subst hk
    exact ⟨(y, j), pc, fl, hj⟩)

/-- **A state of a lane of warps 0–3**: a startup state before time `100`, or a warpgroup-0 state
with the reference invariant at the prefix counts and the launch facts. -/
private theorem w0_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hw : warp L y < 4) (hg : y < L.threads) {i : Nat}
    {σ : (thread P L y).D} (hσ : threadStateAt P L X y i = some (some σ)) :
    time P L y σ < 100 ∨ ∃ d n, σ = (.inr ⟨.inl .wg0, d⟩, n) ∧
      time P L y σ = wg0Org + Wg0.place d ∧
      Wg0.RefCore L y d (fun c => ((X.tr y).take i).countP (Wg0.cls c)) ∧
      Wg0.LaunchOk P L y d ∧
      ∀ l, arrivals l ((X.tr y).take i) = ((X.tr y).take i).countP (Wg0.cls (.arrive l)) := by
  have hJ := (follow_iff.mp hFw y hg i).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · left
    have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
    exact Startup.time_lt hx
  · cases e with
    | wg0 =>
      obtain ⟨-, ⟨hR, -⟩, -, -⟩ := hJ
      have hc : (fun c => n (.wg0 c)) = fun c => ((X.tr y).take i).countP (Wg0.cls c) :=
        funext fun c => state_count hσ (.wg0 c)
      have hu : n .ub = 0 := (state_count hσ .ub).trans
        (w0_noUb (fun f h => by obtain ⟨pc, kd⟩ := f; cases kd <;> simp [cls] at h ⊢) hub i)
      have hR' := hR hu
      rw [hc] at hR'
      obtain ⟨hC, hL, -⟩ := hR' (w0_noUb (fun f h => by
        obtain ⟨pc, kd⟩ := f
        cases kd with
        | ub fl => exact ⟨fl, rfl⟩
        | wait l q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf] at h
        | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf] at h
        | _ => simp [Wg0.cls, Wg0.kindOf] at h) hub i)
      exact .inr ⟨d, n, rfl, rfl, hC, hL, fun l => wg0_arrivals hp hX hFw hw i l⟩
    | dequant | wg1 =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warp] at hw
      omega
  · exact hJ.elim

/-- **The lane's last state**: the principle behind the facts without a next event. A property
of every time `t ≤ 100`, and of `wg0Org + place d + δ` (`δ ≤ 1`) for every warpgroup-0 state `d`
of a prefix with its reference invariant, holds of the lane's time. -/
private theorem w0_end (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hw : warp L y < 4) (hg : y < L.threads)
    {Q : Nat → Prop} (hpro : ∀ t, t ≤ 100 → Q t)
    (hst : ∀ i δ (d : Wg0.Control.D), i ≤ (X.tr y).length → δ ≤ 1 →
      Wg0.RefCore L y d (fun c => ((X.tr y).take i).countP (Wg0.cls c)) →
      Wg0.LaunchOk P L y d →
      (∀ l, arrivals l ((X.tr y).take i) = ((X.tr y).take i).countP (Wg0.cls (.arrive l))) →
      Q (wg0Org + Wg0.place d + δ)) :
    Q (V5.Progress.threadTime (timed P L) X y) := by
  have step : ∀ i δ σ, i ≤ (X.tr y).length → δ ≤ 1 →
      threadStateAt P L X y i = some (some σ) → Q (time P L y σ + δ) := by
    intro i δ σ hi hδ hσ
    rcases w0_state hp hX hFw hub hw hg hσ with ht | ⟨d, n, rfl, ht, hC, hL, hA⟩
    · exact hpro _ (by omega)
    · rw [ht]
      exact hst i δ d hi hδ hC hL hA
  refine time_last (hpro 0 (by omega)) (fun σ hs => ?_) (fun σ _ hs _ _ => ?_)
  · simpa using step _ 0 σ (Nat.le_refl _) (Nat.zero_le 1) hs
  · exact step _ 1 σ (by omega) (Nat.le_refl 1) hs

/-- **A lane of warpgroup 0 not arrived on `last_store_done` is at most one past the arrival's
slot**, in an execution without undefined behaviour (no next event needed). -/
theorem wg0_lastEarly (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hw : warp L y < 4) (hg : y < L.threads)
    (h0 : arrivals (loc L y .lastStoreDone) (X.tr y) = 0) :
    V5.Progress.threadTime (timed P L) X y ≤ lastArr + 1 := by
  refine w0_end hp hX hFw hub hw hg (Q := fun t => t ≤ lastArr + 1)
    (fun t ht => by simp only [lastArr, wg0Org, w0ArrL]; omega)
    (fun i δ d _ hδ hC hL hA => ?_)
  have hle : arrivals (loc L y .lastStoreDone) ((X.tr y).take i) ≤
      arrivals (loc L y .lastStoreDone) (X.tr y) := (List.take_sublist i _).countP_le
  rcases Wg0.early_core hC hL with ⟨a, r, i', hC', h5, -⟩ | hC'
  · have h := (hA _).trans (hC' (loc L y .lastStoreDone))
    cases a
    · have := h5 rfl
      simp only [lastArr, wg0Org, w0ArrL]
      omega
    · rw [show arrivals (loc L y .lastStoreDone) ((X.tr y).take i) = 0 by omega] at h
      simp [Wg0.arrCnt, Wg0.o_last hp, Wg0.o_vFree hp, Wg0.o_so hp, Wg0.loc_inj, Wg0.ind] at h
  · have h := (hA _).trans (hC' (loc L y .lastStoreDone))
    rw [show arrivals (loc L y .lastStoreDone) ((X.tr y).take i) = 0 by omega] at h
    simp [Wg0.arrCnt, Wg0.o_last hp, Wg0.o_vFree hp, Wg0.o_so hp, Wg0.loc_inj, Wg0.ind] at h

/-- **The state behind a lane's `exit`** has made every arrival of the CTA's blocks. -/
private theorem w0_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {k pc : Nat}
    (hx : X.get (y, k) = some ⟨pc, .exit⟩) (h103 : 103 ≤ pc) :
    ∀ l, arrivals l ((X.tr y).take k) =
      Wg0.arrCnt (Wg0.objs L y) true (blocksOf P L (y / L.block)) 0 l := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hx (fun _ h => by cases h)
  have h := state_role hJ hi
  rw [← hpc] at h
  simp only at h
  cases h with
  | wg0 d n hR _ _ _ =>
    have hc : (fun c => n (.wg0 c)) = fun c => ((X.tr y).take k).countP (Wg0.cls c) :=
      funext fun c => state_count hσ (.wg0 c)
    have hR' := hR (state_ub hX hσ hx)
    rw [hc] at hR'
    obtain ⟨hC, hL, -⟩ := hR' (wg0_take_noUb hX hx)
    obtain ⟨-, hK⟩ : Wg0.Ev P L y (warpW L y) d ⟨pc, .exit⟩ := hev
    have hs := Wg0.evK_exit hK rfl
    have hk : (d : Wg0.Control.D).site.reg = .fin := by rw [hs]; rfl
    exact fun l => (wg0_arrivals hp hX hFw hw k l).trans (Wg0.fin_core hC hL hk l)
  | startup _ _ _ _ _ _ hr => omega
  | head _ _ _ _ _ _ hw' => simp only [warp] at hw hw'; omega
  | idle _ _ _ hw' => simp only [warp] at hw; simp only [warpOf, tidOf] at hw'; omega
  | index _ _ _ hw' => simp only [warp] at hw hw'; omega
  | mma _ _ _ _ _ hw' => simp only [warp] at hw hw'; omega
  | tma _ _ _ _ _ hw' => simp only [warp] at hw hw'; omega
  | dequant _ _ _ hw' => simp only [warp] at hw hw'; omega

/-- **A lane of warpgroup 0 that exited has arrived on `last_store_done`** (an exit is past the
startup: `startup_exit`). -/
theorem wg0_lastExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {k pc : Nat}
    (hx : X.get (y, k) = some ⟨pc, .exit⟩) (h103 : 103 ≤ pc) :
    1 ≤ arrivals (loc L y .lastStoreDone) (X.tr y) := by
  have h := w0_exit hp hX hFw hw hx h103 (loc L y .lastStoreDone)
  have hle : arrivals (loc L y .lastStoreDone) ((X.tr y).take k) ≤
      arrivals (loc L y .lastStoreDone) (X.tr y) := (List.take_sublist k _).countP_le
  simp [Wg0.arrCnt, Wg0.o_last hp, Wg0.o_vFree hp, Wg0.o_so hp, Wg0.loc_inj, Wg0.ind] at h
  omega

/-- **A lane of warpgroup 0 short of the CTA's uses of `so_ready` slot `b` is at most one past
the arrival slot of its next use** (block `2 A + b`, `A` its arrivals on the slot), in an
execution without undefined behaviour (no next event needed). -/
theorem wg0_soEarly (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hw : warp L y < 4) (hg : y < L.threads) (b : Fin 2)
    (hlt : arrivals (loc L y (.soReady b)) (X.tr y) <
      ringUses 2 b.val (blocksOf P L (y / L.block))) :
    V5.Progress.threadTime (timed P L) X y ≤
      soArr (2 * arrivals (loc L y (.soReady b)) (X.tr y) + b) + 1 := by
  have hb := b.isLt
  refine w0_end hp hX hFw hub hw hg
    (Q := fun t => t ≤ soArr (2 * arrivals (loc L y (.soReady b)) (X.tr y) + b) + 1)
    (fun t ht => by simp only [soArr, frame, stride, loopBase, wg0Off, w0ArrS]; omega)
    (fun i δ d _ hδ hC hL hA => ?_)
  have hle : arrivals (loc L y (.soReady b)) ((X.tr y).take i) ≤
      arrivals (loc L y (.soReady b)) (X.tr y) := (List.take_sublist i _).countP_le
  rcases Wg0.early_core hC hL with ⟨a, r, i', hC', -, hS, -⟩ | hC'
  · have h := (hA _).trans (hC' (loc L y (.soReady b)))
    rw [Wg0.arr_so hp] at h
    simp only [soArr, frame, stride, wg0Org, wg0Blk0, wg0Off, loopBase, w0ArrS, ringUses] at *
    omega
  · have h := (hA _).trans (hC' (loc L y (.soReady b)))
    rw [Wg0.arr_so hp] at h; omega

/-- **A lane of warpgroup 0 that exited has made the CTA's uses of `so_ready` slot `b`.** -/
theorem wg0_soExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {k pc : Nat} (b : Fin 2)
    (hx : X.get (y, k) = some ⟨pc, .exit⟩) (h103 : 103 ≤ pc) :
    ringUses 2 b.val (blocksOf P L (y / L.block)) ≤ arrivals (loc L y (.soReady b)) (X.tr y) := by
  have h := w0_exit hp hX hFw hw hx h103 (loc L y (.soReady b))
  rw [Wg0.arr_so hp] at h
  exact h ▸ (List.take_sublist k _).countP_le


/-- **A lane of warpgroup 0 short of the CTA's uses of `valid_coord_free` slot `j` is at most one
past the arrival slot of its next use** (block `4 A + j`, `A` its arrivals on the slot), in an
execution without undefined behaviour (no next event needed). -/
theorem wg0_cfEarly (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hw : warp L y < 4) (hg : y < L.threads) (j : Fin 4)
    (hlt : arrivals (loc L y (.coordFree j)) (X.tr y) <
      ringUses 4 j.val (blocksOf P L (y / L.block))) :
    V5.Progress.threadTime (timed P L) X y ≤
      cfArrW0 (4 * arrivals (loc L y (.coordFree j)) (X.tr y) + j) + 1 := by
  have hj := j.isLt
  refine w0_end hp hX hFw hub hw hg
    (Q := fun t => t ≤ cfArrW0 (4 * arrivals (loc L y (.coordFree j)) (X.tr y) + j) + 1)
    (fun t ht => by simp only [cfArrW0, frame, stride, loopBase, wg0Off, w0ArrV]; omega)
    (fun i δ d _ hδ hC hL hA => ?_)
  have hle : arrivals (loc L y (.coordFree j)) ((X.tr y).take i) ≤
      arrivals (loc L y (.coordFree j)) (X.tr y) := (List.take_sublist i _).countP_le
  rcases Wg0.early_core hC hL with ⟨a, r, i', hC', -, hS, hV⟩ | hC'
  · have h := (hA _).trans (hC' (loc L y (.coordFree j)))
    rw [Wg0.arr_free hp] at h
    simp only [cfArrW0, frame, stride, wg0Org, wg0Blk0, wg0Off, loopBase, w0ArrV, w0ArrS] at *
    by_cases hc : r % 4 = j.val ∧ 3 ≤ i'
    · simp only [Wg0.use, Wg0.ind, hc, and_self, ↓reduceIte, ringUses] at h
      omega
    · simp only [Wg0.use, Wg0.ind, hc, ↓reduceIte, ringUses] at h
      by_cases hi : i' ≤ 2
      · have := hV hi
        omega
      · omega
  · have h := (hA _).trans (hC' (loc L y (.coordFree j)))
    rw [Wg0.arr_free hp] at h
    simp only [Wg0.use, Wg0.ind, ringUses] at h hlt
    omega

/-- **A lane of warpgroup 0 that exited has made the CTA's uses of `valid_coord_free` slot
`j`.** -/
theorem wg0_cfExit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {k pc : Nat} (j : Fin 4)
    (hx : X.get (y, k) = some ⟨pc, .exit⟩) (h103 : 103 ≤ pc) :
    ringUses 4 j.val (blocksOf P L (y / L.block)) ≤
      arrivals (loc L y (.coordFree j)) (X.tr y) := by
  have h := w0_exit hp hX hFw hw hx h103 (loc L y (.coordFree j))
  rw [Wg0.arr_free hp] at h
  simp only [Wg0.use, Wg0.ind] at h
  have hle : arrivals (loc L y (.coordFree j)) ((X.tr y).take k) ≤
      arrivals (loc L y (.coordFree j)) (X.tr y) := (List.take_sublist k _).countP_le
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

-- domain: valid-rows
public section

/-! # The step of the valid trace over the lane's events

`w0_valid_snoc`: the event `e` at index `n` of a lane of warps 0 to 3 (no undefined behaviour at
it or before it) keeps the prefix valid, from the typing of its word (`W0EvPayload`), the block's
pc bound (`W0Bound`) and the words the block has loaded (`W0Loaded`) at its pc; the kind of the
event at the pcs of the loads is a hypothesis (it is the data machine's, `EvK`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The peer element's pair is unchanged or valid**: the first element of a pair leaves it, the
second finishes a valid pair (the first element's typing is its own payload). -/
theorem w0_peer_hnew (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hP : W0Payloads P L X) (hg : g < L.threads)
    {n k0 : Nat} {e : Event} (he : X.get (g, n) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk0 : k0 < 8) (hpc : e.pc = 477 + 5 * k0) (hv : W0Valid P.scale ((X.tr g).take n)) :
    w0Peer ((w0Fin ((X.tr g).take n)).2 ++ [e]) k0 = w0Peer (w0Fin ((X.tr g).take n)).2 k0 ∨
      W0PeerOk (w0Peer ((w0Fin ((X.tr g).take n)).2 ++ [e]) k0) := by
  obtain ⟨a1, b1, el, hk, hel, -, hpar⟩ := w0_peer_el hp hX hFw hw hv hk0 he hub hpc
  rw [w0Fin_snd]
  have hr : (w0RdVal e).isSome := by simp [w0RdVal, hk]
  have hpf := (hP g n e hg hw he).peer a1 b1 hk ⟨k0, hk0, hpc⟩
  interval_cases el
  · exact Or.inl (w0Peer_snoc_first hpc hr hpar)
  · right
    obtain ⟨x, hx⟩ : ∃ x, ((w0Scan ((X.tr g).take n)).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).getLast? = some x := by
      cases h : ((w0Scan ((X.tr g).take n)).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at h
        rw [h] at hpar
        simp at hpar
      | some x => exact ⟨x, rfl⟩
    have hxm : x ∈ ((w0Scan ((X.tr g).take n)).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome) := by
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hx
      rw [hys]
      simp
    rw [List.mem_filter] at hxm
    obtain ⟨hxs, hxc⟩ := hxm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxc
    obtain ⟨hxpc, hxr⟩ := hxc
    obtain ⟨a0, b0, hxk⟩ : ∃ a0 b0, x.kind = .rd a0 b0 := by
      unfold w0RdVal at hxr
      cases hh : x.kind <;> simp [hh] at hxr
      exact ⟨_, _, rfl⟩
    obtain ⟨i, hi, hget⟩ := w0_block_events X g n x (by rw [w0Fin_snd]; exact hxs)
    have px := (hP g i x hg hw hget).peer a0 b0 hxk ⟨k0, hk0, hxpc⟩
    exact w0Peer_second_ok hpc hk hxk hpar hx px hpf

/-- **An event of a lane keeps the prefix valid** (see the file header). -/
theorem w0_valid_snoc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hP : W0Payloads P L X) (hg : g < L.threads)
    {n : Nat} {e : Event} (he : X.get (g, n) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hbef : NoUbBefore X g n) (hv : W0Valid P.scale ((X.tr g).take n))
    (hb : W0Bound ((X.tr g).take n) e.pc) (hld : W0Loaded ((X.tr g).take n) e.pc)
    (kT : (e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285 ∨ e.pc ∈ w0OPcs) →
      ∃ x vals sh, e.kind = .tc (.ld x vals sh))
    (kR : (e.pc = 289 ∨ e.pc = 572 ∨ e.pc = 1157) → ∃ x bs, e.kind = .rd x bs) :
    W0Valid P.scale ((X.tr g).take (n + 1)) := by
  have hsc := hp.scalePos
  have hpay := hP g n e hg hw he
  have htk := trace_take_succ he
  by_cases h1 : e.pc = 103 ∨ e.pc = 156
  · rw [htk]
    exact w0Core_sink hsc h1 (fun h156 a bs hk => hpay.sink a bs hk h156) hv
  by_cases h2 : e.pc = 200
  · exact w0Valid_snoc_restart_hub hp hX hFw he hub hw h2 hv
  by_cases h3 : e.pc = 1122
  · exact w0Valid_snoc_cut_alive hp hX hFw (fun j f hf hj x => by
      rcases Nat.lt_or_ge j n with h | h
      · exact hbef.ne h hf x
      · obtain rfl : j = n := by omega
        rw [he] at hf
        cases hf
        exact hub x) hw he h3 hv
  rw [htk]
  by_cases h4 : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285
  · obtain ⟨x, vals, sh, hk⟩ := kT (by rcases h4 with h | h | h | h <;> simp [h])
    have hvv : w0TcVals e = some vals := by simp [w0TcVals, hk]
    exact w0Core_score hsc (by omega) hvv hb (fun h => hpay.scoreHi vals hvv h)
      (fun h => hpay.scoreLo vals hvv h) hv
  by_cases h5 : e.pc = 289
  · obtain ⟨x, bs, hk⟩ := kR (Or.inl h5)
    exact w0Core_mask hsc h5 hk hb (hpay.mask x bs hk h5) hv
  by_cases h6 : ∃ k0 < 8, e.pc = 477 + 5 * k0
  · obtain ⟨k0, hk0, hpc⟩ := h6
    exact w0Core_peer hsc hk0 hpc hb (w0_peer_hnew hp hX hFw hw hP hg he hub hk0 hpc hv) hv
  by_cases h7 : e.pc = 572
  · obtain ⟨x, bs, hk⟩ := kR (Or.inr (Or.inl h7))
    exact (w0Core_pm hsc h7 hk hb (hpay.peerMax x bs hk h7) hv).1
  by_cases h8 : e.pc = 578
  · exact w0Core_vote h8 (hld.score (by omega) (by omega)).1 (hld.score (by omega) (by omega)).2
      (hld.mask (by omega) (by omega)) (fun k0 hk0 => hld.pair k0 hk0 (by omega) (by omega))
      (hld.peerMax (by omega) (by omega)) hv
  by_cases h9 : e.pc ∈ w0OPcs
  · obtain ⟨x, vals, sh, hk⟩ := kT (Or.inr (Or.inr (Or.inr (Or.inr h9))))
    have hvv : w0TcVals e = some vals := by simp [w0TcVals, hk]
    exact w0Core_opc hsc h9 hvv (hpay.acc vals hvv h9) hv
  by_cases h10 : e.pc = 1157
  · obtain ⟨x, bs, hk⟩ := kR (Or.inr (Or.inr h10))
    exact w0Core_pe hsc h10 hk (hpay.rowSum x bs hk h10) hv
  exact W0Valid.snoc_quiet hsc ⟨⟨⟨by unfold w0ArrSPc; omega, by unfold w0ArrLPc; omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega,
    fun k hk hc => h6 ⟨k, hk, hc⟩⟩, ⟨by omega, h9⟩, ⟨by omega, by omega⟩⟩ hv

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Mathlib.Tactic.IntervalCases
import Lemmas.V5.Step.Matrix
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent

/-! ## Lib.LeafMiscB -/

section

public section

/-! # Equal counts before two collective events fix the position, up to one decision

Two lanes of a warp at their `k`-th collective `tcgen05` event have made the same events before:
the counts of the data positions agree (`tcVec`), and so do the paired Tensor Memory operations.
`TcFacts` collects what is known of one lane's event. The counts fix the position, but for the
Softmax loop's rescale decision: the O load (pc 2260) and the P store (pc 1009) of one round
follow the same events. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)

/-- What is known of a lane's collective event at `pc`: its round `i`, the visits `R`, the number
`e` of the epilogue's loads, the launch's loop count `lm`, whether it is in warp zero (`w0`) and
the number `tm` of earlier paired Tensor Memory operations. -/
structure TcFacts (pc i R e lm tm : Nat) (w0 : Bool) : Prop where
  mem : pc = 11 ∨ pc = 15 ∨ pc ∈ tcVecPcs
  loop : pc ∈ loopTcPcs → i < lm
  prev : pc = 2260 ∨ pc = 2261 ∨ pc = 2328 ∨ pc = 2329 → 1 ≤ i
  visit : pc = 2328 ∨ pc = 2329 → 1 ≤ R
  epi : pc = 2607 ∨ pc = 2608 ∨ pc = 2851 → i = lm
  load : pc = 2607 ∨ pc = 2608 → lm ≠ 0
  dealloc : pc = 2851 → e = if lm = 0 then 0 else 1
  warp : pc = 11 ∨ pc = 15 ∨ pc = 2851 → w0 = true
  alloc : pc = 11 → tm = 0
  relinq : pc = 15 → tm = 1
  other : pc ≠ 11 → pc ≠ 15 → tm = if w0 then 2 else 0

/-- **No collective event follows a lane's exit**: the lane's whole run is counted before its exit.
A lane that exits after the counts `tmf` and `lm` and a later event of its warp are at once
impossible when the later event's counts cover the exit's. -/
theorem tcExit_clash {pe ie Re ee lm tm Rf ef tmf : Nat} {w0 : Bool}
    (hx : TcFacts pe ie Re ee lm tm w0)
    (hle : List.Forall₂ (· ≤ ·) (tcVec 2851 lm Rf ef) (tcVec pe ie Re ee))
    (hef : ef = if lm = 0 then 0 else 1) (hw : tmf = if w0 then 3 else 0) (htm : tmf ≤ tm) :
    False := by
  have mx := hx.mem
  obtain ⟨-,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩ := hx
  simp only [tcVecPcs,dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mx
  rcases mx with rfl|rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
  first
    | (simp (config := {decide := true}) [tcVec] at *
       all_goals (try split_ifs at *)
       all_goals omega)

theorem tcVec_cases {px py ix iy Rx Ry ex ey lm tm : Nat} {w0 : Bool}
    (hx : TcFacts px ix Rx ex lm tm w0) (hy : TcFacts py iy Ry ey lm tm w0)
    (hvec : tcVec px ix Rx ex = tcVec py iy Ry ey) :
    px = py ∨ (px = 2260 ∧ py = 1009 ∧ ix = iy ∧ Rx = Ry) ∨
      (px = 1009 ∧ py = 2260 ∧ ix = iy ∧ Rx = Ry) := by
  have mx := hx.mem
  have my := hy.mem
  obtain ⟨-,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩ := hx
  obtain ⟨-,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := hy
  simp only [tcVecPcs,dataPcs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mx my
  rcases mx with rfl|rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
  rcases my with rfl|rfl|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
  first
    | (left; rfl)
    | (simp (config := {decide := true}) [tcVec] at *
       all_goals (try split_ifs at *)
       all_goals omega)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The maximum and the sum of a row's fold do not depend on the output dimension

The fold's maximum and sum read the scores only; the values (the second components of the pairs)
enter the numerator alone. The sum is nonnegative, and a positive sum has a finite maximum. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open SoftFold

theorem step_vals {α : Type} (sl : ℝ) (K : List α) (a b b' : α → ℝ) (st : St) :
    (step sl (K.map fun k => (a k, b k)) st).m = (step sl (K.map fun k => (a k, b' k)) st).m ∧
    (step sl (K.map fun k => (a k, b k)) st).l = (step sl (K.map fun k => (a k, b' k)) st).l := by
  have e : ∀ c : α → ℝ, blockMax (K.map fun k => (a k, c k)) =
      K.foldr (fun x y => max (a x : EReal) y) ⊥ := fun c => by
    unfold blockMax; rw [List.foldr_map]
  simp only [step]
  rw [e b, e b']
  simp [List.map_map, Function.comp_def]

theorem step_ml (sl : ℝ) (blk : List (ℝ × ℝ)) {st st' : St} (hm : st.m = st'.m)
    (hl : st.l = st'.l) : (step sl blk st).m = (step sl blk st').m ∧
      (step sl blk st).l = (step sl blk st').l := by
  obtain ⟨m, l, o⟩ := st
  obtain ⟨m', l', o'⟩ := st'
  dsimp only at hm hl
  subst hm hl
  exact ⟨rfl, rfl⟩

theorem kBlk_vals (P : Params) (r s tok h d i : Nat) :
    ∃ (K : List Nat) (a : Nat → ℝ) (b : Nat → ℝ),
      kBlk P r s tok h d i = K.map (fun k => (a k, b k)) ∧
      ∀ d', ∃ b' : Nat → ℝ, kBlk P r s tok h d' i = K.map (fun k => (a k, b' k)) :=
  ⟨_, fun k => (pair P r tok h d k).1 / P.scale, fun k => (pair P r tok h d k).2,
    by simp only [kBlk, blockList, List.map_map]; rfl,
    fun d' => ⟨fun k => (pair P r tok h d' k).2, by simp only [kBlk, blockList, List.map_map]; rfl⟩⟩

/-- **The maximum and the sum of the fold are the same for every output dimension.** -/
theorem kSt_ml_d (P : Params) (r s tok h d d' : Nat) (n : Nat) :
    (kSt P r s tok h d n).m = (kSt P r s tok h d' n).m ∧
      (kSt P r s tok h d n).l = (kSt P r s tok h d' n).l := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [kSt_succ, kSt_succ]
    obtain ⟨K, a, b, h1, h2⟩ := kBlk_vals P r s tok h d n
    obtain ⟨b', h3⟩ := h2 d'
    have e := step_vals (P.scale * log2eF32) K a b b' (kSt P r s tok h d n)
    rw [h1, h3]
    have f := step_ml (P.scale * log2eF32) (K.map fun k => (a k, b' k)) ih.1 ih.2
    exact ⟨e.1.trans f.1, e.2.trans f.2⟩

/-- **The sum of the fold is nonnegative, and a positive sum has a finite maximum.** -/
theorem kSt_l_pos (P : Params) (hs : 0 < P.scale * log2eF32) (r s tok h d n : Nat) :
    0 ≤ (kSt P r s tok h d n).l ∧
      (0 < (kSt P r s tok h d n).l → ∃ M : ℝ, (kSt P r s tok h d n).m = (M : EReal)) := by
  have I := run_inv (P.scale * log2eF32) hs ((List.range n).map (kBlk P r s tok h d))
  change Inv _ _ (kSt P r s tok h d n) at I
  by_cases hA : ((List.range n).map (kBlk P r s tok h d)).flatten = []
  · rw [I.1 hA]
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨M, hm, hl, -, -⟩ := I.2 hA
    refine ⟨?_, fun _ => ⟨M, hm⟩⟩
    rw [hl]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      positivity

end PTX.Kernels.InklingRelDecode.Proof.Lib.SoftRow
end

public section

/-! # The cell of a QK result element

Element `(row, col)` of the `64 × 128` result of a QK MMA is written to the lane
`32 (row / 16) + row % 16` of the Tensor Memory of its CTA, at the column `dst + col`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX

theorem desc_cell {D : TcMma.Descriptor} {s : TcMma.OperandSpec} {dst row col : Nat}
    {mask : List Nat} {cell : TcMma.Cell} (hv : TcMma.Valid D) (hn : D.n = 128) (hM : D.m = 64)
    (rc : TcMma.resultColumns D = 128) (hd128 : TcMma.halfDatapath D = true)
    (gs : D.group.size = 1) (hmv : TcMma.OutputMaskValid D.group [0, 0, 0, 0])
    (hD : s.descriptor = D) (hb : dst ≤ 384) (hm : mask = [0, 0, 0, 0])
    (h : TcMma.writeCell s dst mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨s.lowCta, 32 * (row / 16) + row % 16, dst + col⟩ := by
  unfold TcMma.writeCell TcMma.resultCell at h
  simp only [hD, hm] at h
  have e0 : dst / 2 ^ 16 = 0 := by omega
  have e1 : dst % 2 ^ 16 = dst := by omega
  by_cases hr : row < 64
  · by_cases hc : col < 128
    · have hcond : TcMma.Valid D ∧ TcMma.LaneAligned D (dst / 2 ^ 16) ∧
          row < D.m ∧ col < D.n ∧ dst % 2 ^ 16 + TcMma.resultColumns D ≤ 512 :=
        ⟨hv, Or.inl e0, by omega, by omega, by rw [rc]; omega⟩
      have gm2 : ¬ D.m = 128 * D.group.size := by omega
      simp only [hmv, not_true_eq_false, hcond, ↓reduceIte, hd128, gs, hM, e0, e1] at h
      have hc2 : True ∧ TcMma.LaneAligned D 0 ∧ row < 64 ∧ True ∧
          dst + TcMma.resultColumns D ≤ 512 :=
        ⟨trivial, Or.inl rfl, hr, trivial, by rw [rc]; omega⟩
      have rd : row / 64 = 0 := by omega
      have idx : ((row % 16 + 32 * (row / 16)) / 32) < 4 := by omega
      simp only [hc2, ↓reduceIte, rd, show ¬ (64 = 128 * 1) by decide, Nat.zero_mul,
        Nat.zero_add, Nat.div_one, Nat.mod_eq_of_lt hr] at h
      have gi : ([0, 0, 0, 0] : List ℕ)[(row % 16 + 32 * (row / 16)) / 32]? = some 0 := by
        generalize (row % 16 + 32 * (row / 16)) / 32 = n at idx
        interval_cases n <;> rfl
      simp only [and_self, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, gi] at h
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte] at h
      obtain rfl := Option.some.inj h
      exact ⟨hr, hc, by simp [Nat.add_comm]⟩
    · simp [hn, hc] at h
  · simp [hM, hr] at h

theorem qk_cell {s : TcMma.OperandSpec} {dst b row col : Nat} {mask : List Nat} {cell : TcMma.Cell}
    (hD : s.descriptor = qkDesc) (hd : dst = 128 * (b % 2)) (hm : mask = [0, 0, 0, 0])
    (h : TcMma.writeCell s dst mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨s.lowCta, 32 * (row / 16) + row % 16, dst + col⟩ :=
  desc_cell qkDesc_valid rfl rfl (by decide) (by decide) rfl (by decide) hD (by omega) hm h

theorem pv_cell {s : TcMma.OperandSpec} {row col : Nat} {mask : List Nat} {cell : TcMma.Cell}
    (hD : s.descriptor = pvDesc) (hm : mask = [0, 0, 0, 0])
    (h : TcMma.writeCell s 256 mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨s.lowCta, 32 * (row / 16) + row % 16, 256 + col⟩ :=
  desc_cell pvDesc_valid rfl rfl (by decide) (by decide) rfl (by decide) hD (by omega) hm h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The 128-byte swizzle of a tile

The swizzled offset moves with the tile by whole 1024-byte units (eight 128-byte rows keep the
XOR mask), and on a fixed tile it is one to one. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX

/-- **Shifting a tile by `1024 t` bytes shifts the offset by `1024 t`**. -/
theorem b128_shift (base v t : Nat) :
    TensorSwizzle.offset .b128 base (v + 1024 * t) =
      TensorSwizzle.offset .b128 (base + 1024 * t) v + 1024 * t := by
  have e1 : BitVec.ofNat 3 ((v + 1024 * t) / 16) = BitVec.ofNat 3 (v / 16) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  have e2 : BitVec.ofNat 3 ((base / 128 + (v + 1024 * t) / 128) % 8) =
      BitVec.ofNat 3 (((base + 1024 * t) / 128 + v / 128) % 8) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors, e1, e2]
  omega

/-- **The offset of a fixed tile is one to one.** -/
theorem b128_inj (base : Nat) {v w : Nat}
    (h : TensorSwizzle.offset .b128 base v = TensorSwizzle.offset .b128 base w) : v = w := by
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors] at h
  have bv := BitVec.isLt (BitVec.ofNat 3 (v / 16) ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8))
  have bw := BitVec.isLt (BitVec.ofNat 3 (w / 16) ^^^ BitVec.ofNat 3 ((base / 128 + w / 128) % 8))
  have q : v / 128 = w / 128 := by omega
  rw [← q] at h
  have c : (BitVec.ofNat 3 (v / 16) ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8)) =
      (BitVec.ofNat 3 (w / 16) ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8)) :=
    BitVec.eq_of_toNat_eq (by omega)
  have c2 : BitVec.ofNat 3 (v / 16) = BitVec.ofNat 3 (w / 16) := by
    simpa [BitVec.xor_assoc] using congrArg (· ^^^ BitVec.ofNat 3 ((base / 128 + v / 128) % 8)) c
  have c3 := congrArg BitVec.toNat c2
  simp only [BitVec.toNat_ofNat] at c3
  omega

/-- **The offset stays in the 128-byte row of its byte.** -/
theorem b128_range (base v : Nat) :
    128 * (v / 128) ≤ TensorSwizzle.offset .b128 base v ∧
      TensorSwizzle.offset .b128 base v < 128 * (v / 128) + 128 := by
  have b := BitVec.isLt (BitVec.ofNat 3 (v / 16) ^^^
    BitVec.ofNat 3 ((base / 128 + v / 128) % 8))
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The sum of a round's block, by halves

The sum of the exponentials of a round's block of the lane's row (relative to the maximum the
round uses) is the sum of the two halves' words: the lane's 64 columns and the other half's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX Finset SoftRow SoftFold Classical

/-- The sum of the round `i`'s block of the lane's row relative to the maximum the round uses. -/
@[expose] noncomputable def laneSum (Q : Params) (L : Launch) (g i : Nat) : ℝ :=
  ((laneBlk Q L g i).map (pExp (Q.scale * log2eF32)
    (mUseOf (Q.scale * log2eF32) (laneBlk Q L g i) (laneSt Q L g i)))).sum

theorem laneSum_fold (Q : Params) (L : Launch) (g i : Nat) :
    laneSum Q L g i = ∑ κ ∈ range 128, foldPw Q L (g / L.block) i (softRow (g % L.block)) κ := by
  unfold laneSum laneBlk
  rw [kBlk_sum]
  rw [← sum_block Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
    (softRow (g % L.block) / 6) i]
  refine sum_congr rfl fun κ _ => ?_
  unfold foldPw laneHead laneSt
  rfl

/-- **The two halves' sums add up to the block's.** The partner `gp` is in the same CTA and row,
on the other half. -/
theorem laneSum_halves (Q : Params) (L : Launch) {g gp : Nat} (i : Nat) (hs : 0 < Q.splits)
    (hsc : 0 < Q.scale)
    (hi : i < Q.numIters ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x))
    (hc : gp / L.block = g / L.block) (hr : softRow (gp % L.block) = softRow (g % L.block))
    (hh : gp % L.block / 16 % 2 = 1 - g % L.block / 16 % 2) :
    (∑ c ∈ range 64, lanePw Q L g i c) + ∑ c ∈ range 64, lanePw Q L gp i c =
      laneSum Q L g i := by
  have hi' : i < Q.numIters ((L.ctaidOf (gp / L.block)).get .z)
      ((L.ctaidOf (gp / L.block)).get .x) := by rw [hc]; exact hi
  have e1 : ∑ c ∈ range 64, lanePw Q L g i c = ∑ c ∈ range 64,
      foldPw Q L (g / L.block) i (softRow (g % L.block)) (64 * (g % L.block / 16 % 2) + c) :=
    sum_congr rfl fun c hc' => lanePw_eq Q L g i c hs hsc hi (mem_range.mp hc')
  have e2 : ∑ c ∈ range 64, lanePw Q L gp i c = ∑ c ∈ range 64,
      foldPw Q L (g / L.block) i (softRow (g % L.block))
        (64 * (1 - g % L.block / 16 % 2) + c) := by
    refine sum_congr rfl fun c hc' => ?_
    rw [lanePw_eq Q L gp i c hs hsc hi' (mem_range.mp hc'), hc, hr, hh]
  rw [e1, e2, laneSum_fold, show (128 : Nat) = 64 + 64 from rfl, sum_range_add]
  rcases Nat.mod_two_eq_zero_or_one (g % L.block / 16) with h | h <;> rw [h]
  · simp
  · simp [add_comm]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.V5.Progress

theorem count_of_occurrences {X : Execution} {g n : Nat} {f : Event → Bool}
    (label : Nat → Event → Nat)
    (hits : ∀ i : Fin n, ∃ k e, X.get (g,k)=some e ∧ f e ∧ label k e=i.val) :
    n≤(X.tr g).countP f := by
  classical
  choose idx ev get use tag using hits
  have bound : (Finset.univ (α := Fin n)).card ≤ ((Finset.range (X.tr g).length).filter
      fun k => ((X.tr g)[k]?).any f).card := by
    apply Finset.card_le_card_of_injOn idx
    · intro i _
      have atIdx : (X.tr g)[idx i]?=some (ev i) := get i
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp atIdx).1,
        by simpa only [atIdx,Option.any_some] using use i⟩
    · intro i _ j _ equal
      have a := get i
      rw [equal,get j] at a
      apply Fin.ext
      rw [←tag i,←tag j,equal,Option.some.inj a]
  rw [←MbarRing.Slot.countP_take_card,List.take_length] at bound
  simpa using bound

/-- After the last real slot there are no waiters. Assign this suffix a
time beyond the producer clock so the unconditional early row still holds. -/
theorem producer_lag {mode K A L} (M : Timed mode K A L) (X : Execution) (m : Loc)
    (y δ U : Nat) (slot : Nat → Nat) (cons : Nat → Prop) (cnt : Event → Bool)
    (mono : Monotone slot) (wait : ∀ g, cons g →
      let j := V5.okPolls m (X.tr g)
      j<U+δ ∧ slot j≤threadTime M X g)
    (due : ∀ j<U, (∃ k pc, X.get (y,k)=some ⟨pc,.exit⟩) ∨
      slot (j+δ)≤threadTime M X y → j+1≤(X.tr y).countP cnt) :
    ∃ τ, LagN M X m δ (·=y) cons τ U cnt := by
  let late := max (slot (U+δ)) (threadTime M X y)+1
  refine ⟨fun j => if j<U+δ then slot j else late,?_,?_,?_,?_,fun g h => (wait g h).1⟩
  · intro a b ab
    split_ifs <;> first | exact mono ab | omega |
      (apply Nat.le_trans (mono (show a≤U+δ by omega)); dsimp [late]; omega)
  · intro g h
    rw [ite_eq_left (wait g h).1]
    exact (wait g h).2
  · rintro _ rfl _
    split
    · rename_i short
      by_contra! behind
      have := due _ (by omega) (.inr behind)
      omega
    · dsimp [late]; omega
  · rintro _ k pc rfl ex
    by_contra! short
    have := due _ short (.inl ⟨k,pc,ex⟩)
    omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The assumptions at pc 2602 read the reciprocal as its exact function

`rcp.approx.f32` at pc 2602 is read by the approximation assumption; no other assumption of the
kernel applies at that pc. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- At pc 2602 the kernel's assumptions read `rcp.approx.f32` as its exact function, or leave it
to the Core rule. -/
theorem approx_2602 {L : Launch} {g : Nat} {t : TState} (h : t.pc = 2602) :
    ApproxAt Assumptions.all (.rcp .f32) L g t ∧ ApproxDeclineAt Assumptions.all (.rcp .f32) L g t
    := by
  have key : ∀ op, ApproxForm.ofOp op = some (.rcp .f32) →
      execLocalA Assumptions.all L g t op = match execApproxExact t op with
        | some r => r
        | none => execLocal L g t op := by
    intro op hf
    have hseg : SegFreePc Assumptions.all t.pc :=
      Kernels.InklingRelDecode.Proof.segFree (by rw [h]; decide +kernel)
    have h1 : Assumptions.idealArith.localRule L g t op = none :=
      idealReal_localRule_none fun f' h' => by
        rw [Lib.floatForm_none_of_approx hf] at h'; cases h'
    have h3 : Assumptions.approx.localRule L g t op = execApproxExact t op :=
      approxExact_localRule_of hf (by simp)
    have h4 : (Assumptions.swExp2 kernel).localRule L g t op = none := rfl
    have h5 : Assumptions.lg2Exact.localRule L g t op = none := by
      simp [Assumptions.lg2Exact, Assumptions.lg2Sites, h]
    have h6 : Assumptions.divFullExact.localRule L g t op = none := by
      simp [Assumptions.divFullExact, Assumptions.divFullSites, h]
    have h7 : Assumptions.negExact.localRule L g t op = none := by
      simp [Assumptions.negExact, Assumptions.negSites, h]
    have h8 : Assumptions.bf16Exact.localRule L g t op = none := by
      simp only [Assumptions.bf16Exact]
      cases op <;> simp_all [ApproxForm.ofOp]
    rw [hseg.exec rfl]
    simp only [execLocalRule, Assumptions.all, List.findSome?, h1, h3, h4, h5, h6, h7, h8]
    rcases hE : execApproxExact t op with _ | r <;> rfl
  exact ⟨fun op hf e he => by rw [key op hf, he], fun op hf he => by rw [key op hf, he]⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX

public theorem assumptions_step {L : Launch} {m : Mem0} :
    Assumption.WfStep (fun _ => true) L kernel m Assumptions.all := by
  intro X Y hX hle hord hr a ha
  have hw := hX.asm a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  repeat' rcases ha with rfl | ha
  all_goals first
    | trivial
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hw hX.tcCommit hle hord
    | exact fun e pc a bs he hs => hw e pc a bs (hr e _ he rfl) hs

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof

section
variable {A : List Assumption} {L : Launch} {g : Nat} {t u : TState} {pc : Nat} {e : Event}

private theorem memTmpl_sharedSym {a : MemAccess} {o : Nat}
    (hr : a.rule = some .threadAccess) (hb : a.addr.base = .sharedSym o) :
    memTmpl A L g t a = accessTmpl A L g t a := by
  unfold memTmpl
  rw [hr, hb]
  split <;> simp_all

/-- **A vector load from a shared symbol.** Element `t.sub` of a 32-bit weak load from
`global_smem + o + off` reads four bytes at that address plus `4 t.sub`, as element `t.sub` of
the vector. -/
private theorem fires_ldv_sharedSym {a : MemAccess} {o off : Nat}
    (hr : a.rule = some .threadAccess) (hb : a.addr.base = .sharedSym o)
    (ho : a.addr.off = (off : Int)) (hk : a.kind = .load) (hnc : a.nc = false)
    (hsp : a.space = some (.shared .cta)) (hsem : a.sem = .weak)
    (hglob : (a.nc || a.hints.globalOnly || a.vec == 8 ||
      (a.vec == 4 && a.elem.width == 64)) = false)
    (hw : a.elem.width = 32) (hb32 : L.sharedBase + o + off < 2 ^ 32)
    (hf : Fires pc (eventTmpl A L g t (.mem a)) e (some u)) :
    ∃ ac bs, e = ⟨pc, .rd ac bs⟩ ∧
      ac.loc = ⟨.shared, g / L.block, L.sharedBase + o + off + 4 * t.sub⟩ ∧
      ac.size = 4 ∧ ac.elem = t.sub := by
  simp only [eventTmpl, memTmpl_sharedSym hr hb, accessTmpl, hk, hnc] at hf
  rw [accessAcc_of_weak hsem] at hf
  simp only [accessLoc, hsp, hb, pure, Except.pure, bind, Except.bind, hglob, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · simp [Fires] at hf
  · rename_i ac hE
    simp only [Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    refine ⟨ac, bs, he, ?_⟩
    unfold elemAcc at hE
    split_ifs at hE
    cases hE
    refine ⟨?_, by simp [hw], rfl⟩
    simp only [Loc.at, wrapAddr, ho, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt]
    have ho' : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
    simp only [ho', hw]
    simp only [Nat.mod_eq_of_lt (show L.sharedBase + o < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (show L.sharedBase + o + off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (show L.sharedBase + o + off < 2 ^ 64 by omega)]


end

@[expose] def countLoad (p : Nat) : MemAccess :=
  { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int .b 32,
    addr := ⟨.sharedSym 0, if p=2345 then 212992 else 212996⟩,
    vec := if p=2345 then 2 else 1, dsts := if p=2345 then [some 1905,some 467] else [some 471],
    srcs := [] }

theorem count_load_shape {A L g t p a bs o Q m} (hp : Pre Q L m)
    (site : p=2345 ∨ p=2423)
    (fire : Fires p (eventTmpl A L g t (.mem (countLoad p))) ⟨p,.rd a bs⟩ o) :
    a.loc=⟨.shared,g/L.block,L.sharedBase+(if p=2345 then 212992 else 212996)+4*t.sub⟩ ∧
    a.size=4 := by
  cases o with
  | none => rcases V5.fires_none_ends fire with ⟨_,bad⟩|bad <;> cases bad
  | some u =>
    have lim := hp.sharedRange
    change L.sharedBase+213340≤2^18 at lim
    let off := if p=2345 then 212992 else 212996
    have small : L.sharedBase+0+off < 2^32 := by dsimp [off]; split <;> omega
    have shape := fires_ldv_sharedSym (a := countLoad p) (L := L) (g := g) (A := A) (t := t)
      (pc := p) (e := ⟨p,.rd a bs⟩) (u := u) (o := 0) (off := off)
    obtain ⟨_,_,eq,addr,size,_⟩ := shape (by rcases site with rfl|rfl <;> rfl)
      rfl (by rcases site with rfl|rfl <;> rfl) rfl rfl rfl rfl
      (by rcases site with rfl|rfl <;> rfl) rfl small fire
    cases eq
    exact ⟨addr,size⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! Every election uses a full warp mask. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}

/-- Every `elect.sync` of the code has the immediate `-1` as its mask operand. -/
@[expose] def electMaskOk (code : List Instr) : Bool :=
  code.all fun ins =>
    match ins.op with
    | .warp ⟨.elect, _, _, _, some (.imm v)⟩ => v == -1
    | .warp ⟨.elect, _, _, _, _⟩ => false
    | _ => true

theorem kernel_electMaskOk : electMaskOk kernel.code = true := by
  decide +kernel

/-- **Every election event of a consistent execution has the full mask** (`4294967295`). -/
theorem elect_full {A : List Assumption} (hX : Consistent L kernel A mem0 X) {e : EvId}
    {pc mask inst l : Nat} (he : X.Elect e pc mask inst l) : mask = 4294967295 := by
  obtain ⟨g, j⟩ := e
  have hget : (X.tr g)[j]? = some ⟨pc, .elect mask inst l⟩ := he
  have hg : g < L.threads := by
    by_contra h
    rw [hX.outside g (by omega)] at hget
    simp at hget
  have hmem : (⟨pc, .elect mask inst l⟩ : Event) ∈ X.tr g := List.mem_of_getElem? hget
  obtain ⟨ins, ty, d, p, mk, hc, hop, t, bits, hb, hbm⟩ :=
    V5.Domain.elect_mask (hX.thr g hg) hmem (e := ⟨pc, .elect mask inst l⟩) rfl
  have hins : ins ∈ kernel.code := List.mem_of_getElem? hc
  have hall := List.all_eq_true.mp kernel_electMaskOk ins hins
  rw [hop] at hall
  cases mk <;> simp at hall
  rename_i v
  have hv : v = -1 := by simpa using hall
  subst hv
  simp only [readBits, truncBits, pure, Except.pure] at hb
  cases hb
  rw [← hbm]
  rfl

/-- **A thread with an election returning its lane led every election.** -/
theorem electLead_of_elected {A : List Assumption} (hX : Consistent L kernel A mem0 X)
    (hel : Elected (X.tr g) (laneOf L g)) : ElectLead L g (X.tr g) := by
  intro e he mask inst ld hk
  obtain ⟨j, hj⟩ := elect_of_mem he hk
  obtain ⟨e', he', mask', inst', hk'⟩ := hel
  obtain ⟨j', hj'⟩ := elect_of_mem he' hk'
  have hg := (hX.elect.1 _ _ _ _ _ hj).1
  have hm := elect_full hX hj
  have hm' := elect_full hX hj'
  subst mask mask'
  exact hX.elect.2.2 _ _ _ _ _ _ _ _ _ hj hj' ⟨⟨hg, hg, rfl⟩, rfl⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # A strict `add.s32` of a word with a small constant register

`raw_add` (`AddBase.lean`) says what a successful evaluation writes; here the evaluation succeeds
when the base is a value with integer bits (not a pointer), and the piece is an exact segment. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (ApproxAt ApproxDeclineAt)
open PTX.V5.Cert (At Holds)
open PTX.V5.Core (SegFreePc b32 run)
open LocalFacts (Seg run_local)
open PTX PTX.Proof Loader.Word32

variable {L : Launch} {g r dst δ : Nat} {t : TState} {w : Value} {op : Opnd}

theorem add_exec (flip : Bool) (hr : t.regs r = some w) (hw : (Ref.Mma.wordBits w).isSome)
    (hv : readValue L g t 32 op = .ok (b32 δ))
    (hb : readBits L g t 32 op = .ok (BitVec.ofNat 64 δ)) :
    ∃ u, execInt L g t ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩ = .ok u := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hw
  have hv' : readValue L g t 32 (.reg r) = .ok w := by simp [readValue,readReg,hr]; rfl
  have hrx := Ref.Mma.readBits_word (w := 32) (L := L) (g := g) hr hx
  cases w <;> first
    | (simp [Ref.Mma.wordBits] at hx; done)
    | (cases flip <;>
        simp [execInt, DType.width, hv', hv, hrx, hb, b32, bind, Except.bind, pure, Except.pure])

/-- **The strict `add.s32`**: an exact segment of one instruction. -/
theorem add_seg {K : Kernel} {A : List Assumption} {pc : Nat} {F G : List (Nat × Value)}
    (flip : Bool) (hδ : δ < 2 ^ 31)
    (hc : K.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩⟩)
    (hx : ∀ t, t.pc = pc → execLocalA A L g t (.int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩) = execInt L g t ⟨.add, .int .s 32, false,
      [some dst], if flip then [op,.reg r] else [.reg r,op]⟩)
    (hl : (Op.int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩).isLocal = true)
    (hw : (Ref.Mma.wordBits w).isSome) (hr : ∀ R, Holds R F → R r = some w)
    (hOp : ∀ t, Holds t.regs F → readValue L g t 32 op = .ok (b32 δ) ∧
      readBits L g t 32 op = .ok (BitVec.ofNat 64 δ))
    (hG : ∀ R, Holds R F → Holds (Function.update R dst (some (addBase w δ))) G) :
    Seg K A L g 1 pc F (pc + 1) G := by
  intro t ht
  obtain ⟨hp, hsub, hacc, hfl, hF⟩ := ht
  obtain ⟨hv, hb⟩ := hOp t hF
  have hr' := hr _ hF
  obtain ⟨u, he⟩ := add_exec (dst := dst) flip hr' hw hv hb
  have hu := raw_add flip hr' hδ hv hb he
  refine ⟨u, run_local hc hl ⟨hp, hsub, hacc, hfl, hF⟩ ((hx t hp).trans he), ?_⟩
  subst hu
  exact ⟨by simp [PTX.next, setReg, hp], hsub, hacc, hfl, hG _ hF⟩

/-- At a worker `selp` the move evaluator determines the written word. -/
theorem workerSelp {pc : Nat} {ii : IntInstr} (hr : ii.rule = some .threadMove)
    (hp : t.pc = pc) (hs : Assumptions.emuSites.contains pc = false) :
    execLocalA Assumptions.all L g t (.int ii) = execMove L g t (.int ii) := by
  rw [(segFree hs).exec hp, execLocalRule_of_none (fun a ha => intRules a ha), execLocal_selp hr]

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

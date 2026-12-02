-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Proof.Contracts
public import Lemmas.Exec.Execution.NoTma
import Lemmas.Kernel.Memory
import Lemmas.Exec.Execution.NoAsync
import Lemmas.V5.Core.Values

public section

/-! # `row_sum`: memory-value reasoning (state-free upper layer) -/

namespace PTX.Kernels.RowSum.Proof
open PTX PTX.Proof

noncomputable section

local notation "Prod" => [Assumptions.idealAdd]

variable {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0} {X : Execution}

theorem noTma : kernel.NoTma := rfl

theorem row_le {g i : Nat} (hgM : g < M) (hi : i ≤ K) : K * g + i ≤ M * K := by
  have := Nat.mul_le_mul_left K (show g + 1 ≤ M by omega)
  rw [Nat.mul_succ] at this; rw [Nat.mul_comm M]; omega

theorem b32_byte (n : Nat) {k : Nat} (hk : k < 4) :
    (Value.bits 32 (BitVec.ofNat 64 n)).toBytes[k]? =
      some (Value.bits 32 (BitVec.ofNat 64 n), k) := by
  rw [Value.toBytes, show (Value.bits 32 (BitVec.ofNat 64 n)).bytes = 4 from rfl]
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some]; rfl

theorem no_rmw (ht : ThreadFacts L A B M K x X) {e : EvId} {a : Acc}
    {old : List (Option Byte)} {new : Option (List Byte)} : ¬ X.Rmw e a old new := by
  rintro ⟨pc, he⟩
  rcases ht.kinds he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp at h

theorem no_nc (ht : ThreadFacts L A B M K x X) {e : EvId} {a : Acc}
    {bs : List (Option Byte)} : ¬ X.NcReads e a bs := by
  rintro ⟨pc, he⟩
  rcases ht.kinds he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp at h

theorem covers_A_B (hpre : Pre L A B M K x mem0) {g i h : Nat} (hg : g < M) (hi : i < K)
    (hh : h < M) {l : Loc} (h1 : (accA A K g i).Covers l) (h2 : (accB B h).Covers l) : False := by
  have := hpre.disjoint
  have := row_le hg (show i + 1 ≤ K by omega)
  simp only [Acc.Covers, Loc.InRange, accA, accB] at h1 h2; omega

theorem covers_B_B {B g h : Nat} {l : Loc} (h1 : (accB B g).Covers l)
    (h2 : (accB B h).Covers l) : g = h := by
  simp only [Acc.Covers, Loc.InRange, accB] at h1 h2; omega

/-- **What a read returns**: its launch content, since nothing writes `A`. -/
theorem read_bytes (hpre : Pre L A B M K x mem0) (ht : ThreadFacts L A B M K x X)
    (hX : Consistent L kernel Prod mem0 X) {g k pc : Nat} {bs : List (Option Byte)}
    (hget : X.get (g, k) = some ⟨pc, .rd (accA A K g k) bs⟩) : bs = good x K g k := by
  obtain ⟨hgM, hkK, -⟩ := ht.reads hget
  have hr : X.Reads (g, k) (accA A K g k) bs := ⟨pc, hget⟩
  have hlen : bs.length = 4 := hX.read_length (e := .thread (g, k)) (Or.inl hr)
  have hrow := row_le hgM (show k + 1 ≤ K by omega)
  apply List.ext_getElem?; intro j
  by_cases hj : j < 4
  · have hb : (good x K g k)[j]? = some (some (Value.float .f32 (x (K * g + k)), j)) := by
      simp [good, Value.toBytes, Value.bytes, FloatFmt.bytes, Value.byteAt,
        List.getElem?_range hj]
    rw [hb]
    refine hX.launch_byte (e := .thread (g, k)) (Or.inl hr) hj ?_ ?_
    · intro w a' bs' hw hcov
      obtain ⟨w, rfl, ⟨pcw, hwThread⟩ | ⟨old, hrmw⟩⟩ := Execution.NoTma.memWrites_thread
        ((noTma_of_consistent noTma hX).emptyAsync hX) hw
      · obtain ⟨hwM, -, rfl, -⟩ := ht.writes hwThread
        exact covers_A_B hpre hgM hkK hwM (Acc.covers_at hj) hcov
      · exact absurd hrmw (no_rmw ht)
    · simpa [accA, Loc.at, Nat.add_assoc] using hpre.input (K * g + k) (by omega) j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
    simp [good, show (Value.float .f32 (x (K * g + k))).toBytes.length = 4 from rfl]; omega

end

end PTX.Kernels.RowSum.Proof

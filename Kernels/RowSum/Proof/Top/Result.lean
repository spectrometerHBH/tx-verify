-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Proof.Contracts
import Kernels.RowSum.Proof.Top.Values
import Lemmas.Kernel.Memory
import Lemmas.Exec.Execution.NoAsync
import Lemmas.V5.Frame
import Lemmas.V5.Core.Values
import Lemmas.Hw.Tcgen05.MemFloat

public section

/-! # `row_sum`: result goal (state-free upper layer) -/

namespace PTX.Kernels.RowSum.Proof
open PTX PTX.Proof PTX.V5.Core

noncomputable section

local notation "Prod" => [Assumptions.idealAdd]

variable {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0} {X : Execution}

private theorem valFloat_fl (y : ℝ) : valFloat .f32 (fl y) = .ok y := rfl

private theorem valFloat_z0 : valFloat .f32 (b32 0) = .ok 0 := PTX.V5.Core.valFloat_z0

private theorem written (hpre : Pre L A B M K x mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L A B M K x X) (hc : Complete L X) {j : Nat} (hj : j < L.threads)
    (hjM : j < M) : X.MemWrites (.thread (j, K)) (accB B j) (accV x K j K).toBytes := by
  obtain ⟨pc, hlast⟩ :=
    ((noTma_of_consistent noTma hX).complete_iff L hX.clc).mp hc j hj
  have he : X.get (j, (X.tr j).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr j)[(X.tr j).length - 1]? = _
    rw [← List.getLast?_eq_getElem?, hlast]
  obtain ⟨pc', bs, hw⟩ := ht.exit_write hjM he
  obtain ⟨-, -, -, hbs⟩ := ht.writes hw
  rw [hbs fun i _ pc0 bs0 h0 => read_bytes hpre ht hX h0] at hw
  exact Or.inl ⟨pc', hw⟩

/-- **A complete execution leaves the row sums.** -/
theorem result_goal (hpre : Pre L A B M K x mem0)
    (hT : ∀ X, Consistent L kernel Prod mem0 X → ThreadFacts L A B M K x X) :
    ResultGoal kernel Prod L mem0 (Post L B M K x mem0) := by
  intro X m hX hc hfin
  have ht := hT X hX
  let v : Nat → Value := fun j => accV x K j K
  have hbyte : ∀ l, l.space = .global ∧ l.cta = 0 ∧ B ≤ l.addr ∧
      l.addr < B + 4 * min M L.threads →
      m l = some (some (v ((l.addr - B) / 4), (l.addr - B) % 4)) := by
    intro l ⟨h1, h2, h3, h4⟩
    have hjT : (l.addr - B) / 4 < L.threads := by have := Nat.min_le_right M L.threads; omega
    have hjM : (l.addr - B) / 4 < M := by have := Nat.min_le_left M L.threads; omega
    have hcov : (accB B ((l.addr - B) / 4)).Covers l := by
      simp only [Acc.Covers, Loc.InRange, accB]; exact ⟨h1, h2, by omega, by omega⟩
    rw [hfin.unique (written hpre hX ht hc hjT hjM) hcov fun w' a' bs' hw' hc' => by
      obtain ⟨w', rfl, ⟨pcw, hwThread⟩ | ⟨old, hrmw⟩⟩ := Execution.NoTma.memWrites_thread
        ((noTma_of_consistent noTma hX).emptyAsync hX) hw'
      · obtain ⟨-, h2', rfl, -⟩ := ht.writes hwThread
        exact congrArg AsyncCopy.Ref.thread (Prod.ext (covers_B_B hc' hcov) h2')
      · exact absurd hrmw (no_rmw ht)]
    have hk : (l.addr - B) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hidx : l.addr - (B + 4 * ((l.addr - B) / 4)) = (l.addr - B) % 4 := by omega
    by_cases hK : K = 0
    · simp only [v, accV, wbyte, accB, hidx, hK, ↓reduceIte, b32_byte _ hk]
    · simp only [v, accV, wbyte, accB, hidx, hK, ↓reduceIte, Value.toBytes, Value.bytes,
        FloatFmt.bytes, Value.byteAt, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  refine ⟨fun r hr => ?_, fun l hl => ?_⟩
  · have hm : ∀ k < FloatFmt.f32.bytes, m ((⟨.global, 0, B + 4 * r⟩ : Loc).at k) =
        some (some (v r, k)) := by
      intro k hk; change k < 4 at hk
      rw [hbyte _ ⟨rfl, rfl, by simp only [Loc.at]; omega, by simp only [Loc.at]; omega⟩]
      simp only [Loc.at]
      rw [show (B + 4 * r + k - B) / 4 = r by omega, show (B + 4 * r + k - B) % 4 = k by omega]
    rw [memFloat_of_bytes (by intro k; simp only [v, accV]; split_ifs <;> rfl)
      (by simp only [v, accV]; split_ifs <;> rfl) hm]
    by_cases hK : K = 0
    · simp only [v, accV, hK, ↓reduceIte,
        show Value.bits 32 (BitVec.ofNat 64 0) = b32 0 from rfl,
        valFloat_z0, S, Finset.range_zero, Finset.sum_empty]
    · simp only [v, accV, hK, ↓reduceIte,
        show Value.float .f32 (S K x r K) = fl (S K x r K) from rfl, valFloat_fl]
  · apply hfin.unwritten
    intro w a bs hw' hcov
    obtain ⟨w, rfl, ⟨pcw, hwThread⟩ | ⟨old, hrmw⟩⟩ := Execution.NoTma.memWrites_thread
      ((noTma_of_consistent noTma hX).emptyAsync hX) hw'
    · have hwT : w.1 < L.threads := V5.Frame.lt_of_get hX hwThread
      obtain ⟨hwM, -, rfl, -⟩ := ht.writes hwThread
      apply hl; simp only [Acc.Covers, Loc.InRange, accB] at hcov
      obtain ⟨c1, c2, c3, c4⟩ := hcov
      have := Nat.le_min.mpr ⟨Nat.succ_le_of_lt hwM, Nat.succ_le_of_lt hwT⟩
      exact ⟨c1, c2, by omega, by omega⟩
    · exact absurd hrmw (no_rmw ht)

end

end PTX.Kernels.RowSum.Proof

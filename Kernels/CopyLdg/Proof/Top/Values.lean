-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyLdg.Proof.Contracts
public import Lemmas.Exec.Execution.NoTma
import Lemmas.Kernel.Memory
import Lemmas.Exec.Execution.NoAsync
import Lemmas.V5.Core.Values

public section

/-! # `copy_ldg`: memory-value reasoning (state-free upper layer) -/

namespace PTX.Kernels.CopyLdg.Proof
open PTX

local notation "Nc" => [Assumptions.ncInput]

noncomputable section

variable {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0} {X : Execution}

theorem noTma : kernel.NoTma := rfl

theorem no_rd (ht : ThreadFacts L A B N X) {e : EvId} {a : Acc} {bs : List (Option Byte)} :
    ¬ X.Reads e a bs := by
  rintro ⟨pc, hp⟩
  rcases ht.kinds hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp at h

theorem no_rmw (ht : ThreadFacts L A B N X) {e : EvId} {a : Acc} {old : List (Option Byte)}
    {new : Option (List Byte)} : ¬ X.Rmw e a old new := by
  rintro ⟨pc, he⟩
  rcases ht.kinds he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp at h

theorem covers_A_B (hpre : Pre L A B N x mem0) {g h : Nat} (hg : g < N) (hh : h < N) {l : Loc}
    (h1 : (accA A g).Covers l) (h2 : (accB B h).Covers l) : False := by
  have := hpre.disjoint
  simp only [Acc.Covers, Loc.InRange, accA, accB] at h1 h2; omega

theorem covers_B_B {g h : Nat} {l : Loc} (h1 : (accB B g).Covers l)
    (h2 : (accB B h).Covers l) : g = h := by
  simp only [Acc.Covers, Loc.InRange, accB] at h1 h2; omega

theorem write_B (hX : Consistent L kernel Nc mem0 X) (ht : ThreadFacts L A B N X)
    {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} (hw : X.MemWrites w a bs) :
    ∃ g, w = .thread (g, 1) ∧ g < N ∧ a = accB B g ∧
      ∃ pc0 rb v v', X.get (g, 0) = some ⟨pc0, .nc (accA A g) rb⟩ ∧ rebuild 3 rb = .ok v ∧
        storeValue 32 v = .ok v' ∧ bs = v'.toBytes := by
  obtain ⟨⟨g, k⟩, rfl, hw | hrmw⟩ :=
    Execution.NoTma.memWrites_thread ((noTma_of_consistent noTma hX).emptyAsync hX) hw
  · obtain ⟨pc, hw⟩ := hw
    obtain ⟨rfl, hgN, rfl, h⟩ := ht.writes hw
    exact ⟨g, rfl, hgN, rfl, h⟩
  · obtain ⟨old, hrmw⟩ := hrmw
    exact absurd hrmw (no_rmw ht)

theorem read_value (hpre : Pre L A B N x mem0) (hX : Consistent L kernel Nc mem0 X)
    (ht : ThreadFacts L A B N X) {g pc : Nat} {rb : List (Option Byte)}
    (h0 : X.get (g, 0) = some ⟨pc, .nc (accA A g) rb⟩) :
    rebuild 3 rb = .ok (x g) ∧ (x g).bytes = 4 := by
  obtain ⟨hnc, -, hgN, -⟩ := ht.ncreads h0
  obtain ⟨hlen, hsrc⟩ := hX.asm Assumptions.ncInput (by simp) _ _ _ _ h0 hnc
  have hat := hpre.atom g hgN
  have hbs : rb = (x g).toBytes.map some := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < 4
    · have hb : ((x g).toBytes.map some)[k]? = some (some (x g, k)) := by
        simp [Value.toBytes, hat.1, List.getElem?_range hk, hat.2 k hk]
      rw [hb]
      exact hsrc k hk _ (by simpa [accA, Loc.at, Nat.add_assoc] using hpre.input g hgN k hk)
    · rw [List.getElem?_eq_none (by simp [accA] at hlen; omega), List.getElem?_eq_none]
      simp [Value.toBytes, hat.1]; omega
  rw [hbs]
  exact ⟨V5.Core.rebuild_scalar (by omega) (hat.2 0 (by decide)), hat.1⟩

end

end PTX.Kernels.CopyLdg.Proof

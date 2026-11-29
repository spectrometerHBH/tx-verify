-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Contracts
public import Lemmas.Flow.TypedG

public section

/-! # Interface site tables and entry tags

Re-exports the state-free contracts from `Proof/Contracts.lean` alongside the register-tag
entry environment and site-offset tables shared with the protocol and top layers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX PTX.Flow.TyG

/-- The tags at the entry of the softmax (program counter 574). -/
@[expose] def entryEnv : EnvF :=
  [(3, .old .pred), (177, .old .pred), (199, .old (.bits 16)), (462, .old (.bits 32)),
    (463, .dat32), (464, .old (.bits 32)), (478, .old (.bits 32)), (481, .old (.bits 32)),
    (482, .old (.bits 32)), (483, .old (.bits 32)), (484, .old (.bits 32)),
    (485, .old (.bits 32)), (486, .old (.bits 32)), (487, .old (.bits 32)),
    (490, .old (.bits 32)), (525, .old (.bits 32)), (527, .old (.bits 32)),
    (532, .old (.bits 32)), (533, .old (.bits 32)), (610, .old (.bits 32)),
    (1912, .old (.bits 32)), (2019, .old (.bits 64)), (2023, .old (.bits 64)),
    (2024, .old (.bits 64))]

/-- The twelve preload copy sites: four per ring slot, in issue order. -/
abbrev preloadSites : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315]

/-- The byte offset of each preload copy's 8192-byte box from `sharedBase + 16384 * half`: slot
`32768 * b`, the V tile (`98304`) for odd sites, and `8192` for the second pair. -/
@[expose] def preloadOff (pc : Nat) : Nat :=
  [0,98304,8192,106496,32768,131072,40960,139264,65536,163840,73728,172032][preloadSites.idxOf pc]!

/-- Two preload boxes, each of a site and a half tile, that overlap are those of one site and
one half. -/
theorem preloadOff_apart {pc pc' : Nat} {h h' : Nat} (hp : pc ∈ preloadSites)
    (hp' : pc' ∈ preloadSites) (hh : h < 2) (hh' : h' < 2)
    (lo : 16384*h + preloadOff pc < 16384*h' + preloadOff pc' + 8192)
    (hi : 16384*h' + preloadOff pc' < 16384*h + preloadOff pc + 8192) : pc = pc' ∧ h = h' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hp'
  have hh2 : h = 0 ∨ h = 1 := by omega
  have hh2' : h' = 0 ∨ h' = 1 := by omega
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases hh2 with rfl|rfl <;> rcases hh2' with rfl|rfl <;>
  first | exact ⟨rfl,rfl⟩ | (exfalso; revert lo hi; decide)

/-- The eight tensor-load sites of the loader's iteration, in issue order. -/
abbrev copyPcs : List Nat := [2389,2391,2394,2396,2404,2406,2410,2412]

/-- The place of a loader copy site among the eight copies of an iteration. -/
@[expose] def copyIndex (pc : Nat) : Nat := copyPcs.idxOf pc

theorem copyIndex_lt {pc : Nat} (h : pc ∈ copyPcs) : copyIndex pc < 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem copyIndex_inj {pc pc' : Nat} (h : pc ∈ copyPcs) (h' : pc' ∈ copyPcs)
    (eq : copyIndex pc = copyIndex pc') : pc = pc' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact absurd eq (by decide)

/-- The byte offset of each copy's 8192-byte box from `sharedBase + 32768 * slot`. -/
@[expose]
def copyOff (pc : Nat) : Nat := [0,16384,98304,114688,8192,24576,106496,122880][copyIndex pc]!

theorem copyOff_apart {pc pc' : Nat} (h : pc ∈ copyPcs) (h' : pc' ∈ copyPcs) (ne : pc ≠ pc') :
    copyOff pc + 8192 ≤ copyOff pc' ∨ copyOff pc' + 8192 ≤ copyOff pc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact absurd rfl ne | decide

/-- The elected PV issuer reaches its final notification in a complete execution. -/
@[expose] def CommitAfterPV (L : Launch) (X : Execution) : Prop :=
  Complete L X → ∀ {g k pc sp}, X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩ →
    pc = 2546 ∨ pc = 2548 → ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩

end PTX.Kernels.InklingRelDecode.Proof.Iface

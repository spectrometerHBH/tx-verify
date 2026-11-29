-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Spec
public import Lemmas.Flow.TypedG

@[expose] public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- **The form of the tensor loads**: every tensor load of the kernel copies a 64 by 64 box of
the K or V columns of a slab of a block that exists (`kvh`, `isV` and the half `hh` name the 64
columns, the slab's page and head fix the row), into the issuer's CTA. -/
def KvCopyForm (Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc a sp}, X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩ →
    ∃ r sl kvh isV hh dst bar, r < Q.b ∧ sl < 2 * Q.blocks r ∧ kvh < kvHeads ∧ isV ≤ 1 ∧
      hh ≤ 1 ∧ dst % 1024 = 0 ∧ sp = ⟨⟨1, mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass,
        ![(BitVec.ofNat 32 (kvh * Q.headCols + 128 * isV + 64 * hh)).toInt,
          (BitVec.ofNat 32 (Q.page r sl * Q.pageRows + kvh * Q.headRows)).toInt],
        ⟨.shared, g / L.block, dst⟩, none⟩, bar, false, .one⟩

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

@[expose] public section

/-! # The tags of the registers at the entry of the softmax

The registers the softmax's typed windows start from, at program counter 574, with the tag each
holds there. The prologue proves that a lane that fires the barrier before the softmax has them
(`Prologue.Export.entry_tags`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX PTX.Flow.TyG

/-- The tags at the entry of the softmax (program counter 574). -/
def entryEnv : EnvF :=
  [(3, .old .pred), (177, .old .pred), (199, .old (.bits 16)), (462, .old (.bits 32)),
    (463, .dat32), (464, .old (.bits 32)), (478, .old (.bits 32)), (481, .old (.bits 32)),
    (482, .old (.bits 32)), (483, .old (.bits 32)), (484, .old (.bits 32)),
    (485, .old (.bits 32)), (486, .old (.bits 32)), (487, .old (.bits 32)),
    (490, .old (.bits 32)), (525, .old (.bits 32)), (527, .old (.bits 32)),
    (532, .old (.bits 32)), (533, .old (.bits 32)), (610, .old (.bits 32)),
    (1912, .old (.bits 32)), (2019, .old (.bits 64)), (2023, .old (.bits 64)),
    (2024, .old (.bits 64))]

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

@[expose] public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- The twelve preload copy sites: four per ring slot, in issue order. -/
abbrev preloadSites : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315]

/-- The byte offset of each preload copy's 8192-byte box from `sharedBase + 16384 * half`: slot
`32768 * b`, the V tile (`98304`) for odd sites, and `8192` for the second pair. -/
def preloadOff (pc : Nat) : Nat :=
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

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

@[expose] public section

namespace PTX.Kernels.InklingRelDecode.Proof.Iface
open PTX

/-- The eight tensor-load sites of the loader's iteration, in issue order. -/
abbrev copyPcs : List Nat := [2389,2391,2394,2396,2404,2406,2410,2412]

/-- The place of a loader copy site among the eight copies of an iteration. -/
def copyIndex (pc : Nat) : Nat := copyPcs.idxOf pc

theorem copyIndex_lt {pc : Nat} (h : pc ∈ copyPcs) : copyIndex pc < 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem copyIndex_inj {pc pc' : Nat} (h : pc ∈ copyPcs) (h' : pc' ∈ copyPcs)
    (eq : copyIndex pc = copyIndex pc') : pc = pc' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact absurd eq (by decide)

/-- The byte offset of each copy's 8192-byte box from `sharedBase + 32768 * slot`. -/
def copyOff (pc : Nat) : Nat := [0,16384,98304,114688,8192,24576,106496,122880][copyIndex pc]!

theorem copyOff_apart {pc pc' : Nat} (h : pc ∈ copyPcs) (h' : pc' ∈ copyPcs) (ne : pc ≠ pc') :
    copyOff pc + 8192 ≤ copyOff pc' ∨ copyOff pc' + 8192 ≤ copyOff pc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact absurd rfl ne | decide

/-- Visits to ring slot `s` among `n` consecutive iterations starting at iteration `a`. -/
def ringVisits (a n : Nat) (s : Fin 3) : Nat := (a+n+2-s.val)/3 - (a+2-s.val)/3

theorem ringVisits_succ (a n : Nat) (s : Fin 3) :
    ringVisits a (n+1) s = ringVisits a n s + if (a+n)%3 = s.val then 1 else 0 := by
  unfold ringVisits
  have hs := s.isLt
  split <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

@[expose] public section
namespace PTX.Kernels.InklingRelDecode.Proof.Iface

/-- The elected PV issuer reaches its final notification in a complete execution. -/
def CommitAfterPV (L : Launch) (X : Execution) : Prop :=
  Complete L X → ∀ {g k pc sp}, X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩ →
    pc = 2546 ∨ pc = 2548 → ∃ j > k, ∃ sp', X.get (g,j) = some ⟨2553,.tc (.commit sp')⟩

end PTX.Kernels.InklingRelDecode.Proof.Iface
end

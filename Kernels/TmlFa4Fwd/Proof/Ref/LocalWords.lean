-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Lib.Static

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Local
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The scheduler's and the loader's input words -/

/-- **A read of an input word returns its launch word**: a 4-byte global read of a word that
lies in an input region and holds the 32-bit value `x` in the launch memory rebuilds to `x`. -/
theorem inputWord (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {n x : Nat}
    (hin : ∀ k < 4, ∃ r ∈ p.inputRegions, r.Contains ((globalLoc n).at k))
    (hv : HasValue m (globalLoc n) (b32 x)) {g k pc : Nat} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd { loc := globalLoc n, size := 4 } bs⟩) :
    rebuild 3 bs = .ok (b32 x) := by
  have := inputReadValue hp hX (i := (g, k)) ⟨pc, he⟩ rfl hin hv
  rw [this]
  exact rebuild_b32 x

/-- **`TraceScan.InputWords`**: the scan's reads of the cumulative query offsets
(`b ≤ batch`) return their launch words. -/
theorem inputWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    TraceScan.InputWords p X := fun _ _ _ b _ hb he =>
  inputWord hp hX (cuQ_input hb) (hp.cuQ b hb) he

/-- A used-K word of a request of the batch is an input word. -/
theorem usedK_input {b : Nat} (hb : b < p.batch) :
    ∀ k < 4, ∃ r ∈ p.inputRegions, r.Contains ((globalLoc (p.usedKBase + 4 * b)).at k) := by
  intro k hk
  refine ⟨⟨p.usedKBase, 4 * p.batch⟩, by simp [Params.inputRegions], ?_⟩
  simp only [Region.Contains, globalLoc, Loc.at, true_and]
  omega

/-- **The reads of the used-K words return their launch words** (the K lengths). -/
theorem usedKWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g k pc b bs, b < p.batch →
      X.get (g, k) = some ⟨pc, .rd { loc := globalLoc (p.usedKBase + 4 * b), size := 4 } bs⟩ →
      rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.kLength b))) :=
  fun _ _ _ b _ hb he => inputWord hp hX (usedK_input hb) (hp.usedK b hb) he

/-- **`TraceSoftScan.UsedKWords`** (WP4's statement): the used-K word reads return the K
lengths. -/
theorem usedKWords' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    TraceSoft.UsedKWords p X :=
  fun g k pc b bs hb he => usedKWords hp hX g k pc b bs hb he

/-- A page-table word of a request's used pages is an input word. -/
theorem page_input {b i : Nat} (hb : b < p.batch) (hi : i < (p.kLength b + 15) / 16)
    (hs : (p.kLength b + 15) / 16 ≤ p.pageTableStride) :
    ∀ k < 4, ∃ r ∈ p.inputRegions,
      r.Contains ((globalLoc (p.pageTableBase + 4 * (b * p.pageTableStride + i))).at k) := by
  intro k hk
  refine ⟨⟨p.pageTableBase, 4 * p.batch * p.pageTableStride⟩, by simp [Params.inputRegions], ?_⟩
  simp only [Region.Contains, globalLoc, Loc.at, true_and]
  have h1 : b * p.pageTableStride + i < p.batch * p.pageTableStride := by
    have : b * p.pageTableStride + p.pageTableStride ≤ p.batch * p.pageTableStride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    omega
  constructor
  · omega
  · rw [Nat.mul_assoc]; omega

/-- **The reads of the page-table words return their launch words** (the page indices), for
the used pages of each request. -/
theorem pageWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g k pc b i bs, b < p.batch → i < (p.kLength b + 15) / 16 →
      X.get (g, k) = some ⟨pc, .rd { loc := globalLoc (p.pageTableBase +
        4 * (b * p.pageTableStride + i)), size := 4 } bs⟩ →
      rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.page b i))) :=
  fun _ _ _ b i _ hb hi he =>
    inputWord hp hX (page_input hb hi (hp.pageTable b hb).1) (hp.pageBytes b hb i hi) he

end PTX.Kernels.TmlFa4Fwd.Proof.Local

-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashAttn4Fwd.Data.CodeWindows
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
public import Lemmas.V5.ThreadKit
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths1
public import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Lemmas.V5.Domain.Trace
import Mathlib.Tactic.CasesM
import Lean

public section

/-! # Shared loader path and register lemmas -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 16384

theorem regs_loop :
    rWarp = 336 ∧ rSmem = 337 ∧ rRank = 338 ∧ rTot = 3903 ∧ rCluster = 3936 ∧ rSk = 665 ∧
    rNb = 666 ∧ rNbMul = 667 ∧ rHeads = 668 ∧ rHMul = 669 ∧ rS16NbA = 309 ∧ rS16NbB = 310 ∧
    rS16HA = 311 ∧ rS16HB = 312 ∧ rNbS1 = 344 ∧ rNbS2 = 345 ∧ rHS1 = 348 ∧ rHS2 = 349 ∧
    rN = 350 ∧ rNm1 = 351 ∧ rKLast = 352 ∧ rNm2 = 362 ∧ rQFull0 = 353 ∧ rQEmpty1 = 830 ∧
    rQFull1L = 354 ∧ rQFull1 = 355 ∧ rQEmpty0 = 756 ∧ rWin = 356 ∧ rWinQ 0 = 357 ∧
    rWinQ 1 = 358 ∧ rWinQ 2 = 359 ∧ rWinQ 3 = 360 ∧ rGrid = 361 ∧ rMapK = 3943 ∧
    rMapQ = 3944 ∧ rMapV = 3942 ∧ rNotLead = 52 := by decide +kernel

theorem regs_item :
    rWork = 3908 ∧ rBatch = 3909 ∧ rHead = 3910 ∧ rMblk = 3911 ∧ rTrip = 3912 ∧ rSlot = 3913 ∧
    rPar = 3914 ∧ rQPar = 3915 ∧ rKCol = 363 ∧ rQRow = 364 := by decide +kernel
theorem regs_use :
    rK0Bar = 365 ∧ rK0Wait = 739 ∧ rK0Tx = 749 ∧ rK0Row = 366 ∧ rK0Full = 367 ∧ rK0Off = 750 ∧
    rK0Dst = 368 ∧ rQ0Tx = 758 ∧ rQ1Slot = 369 ∧ rQ1Par = 772 ∧ rQ1Tx = 766 ∧ rQ1Row = 370 ∧
    rV0Bar = 371 ∧ rV0Wait = 771 ∧ rV0Tx = 775 ∧ rV0Full = 779 ∧ rV0Dst = 780 ∧ rKBar = 372 ∧
    rKWait = 783 ∧ rKTx = 786 ∧ rKOff = 787 ∧ rKTile = 373 ∧ rKRow = 374 ∧ rKFull = 375 ∧
    rKDst = 376 ∧ rVSlot = 377 ∧ rVPar = 795 ∧ rVBar = 378 ∧ rVWait = 794 ∧ rVTx = 800 ∧
    rVFull = 804 ∧ rVDst = 805 ∧ rNotLead2 = 92 ∧ rTailTx = 859 := by decide +kernel
theorem regs_copy :
    rCol .k0 0 = 753 ∧ rCol .k0 1 = 755 ∧ rCol .q0 0 = 760 ∧ rCol .q0 1 = 762 ∧
    rCol .q1 0 = 768 ∧ rCol .q1 1 = 770 ∧ rCol .k 0 = 791 ∧ rCol .k 1 = 793 ∧
    rMap .k0 0 = 4073 ∧ rMap .k0 1 = 4075 ∧ rMap .q0 0 = 4078 ∧ rMap .q0 1 = 4080 ∧
    rMap .q1 0 = 4083 ∧ rMap .q1 1 = 4085 ∧ rMap .v0 0 = 4088 ∧ rMap .k 0 = 4091 ∧
    rMap .k 1 = 4093 ∧ rMap .v 0 = 4096 ∧
    rPol .k0 0 = 4074 ∧ rPol .k0 1 = 4076 ∧ rPol .q0 0 = 4079 ∧ rPol .q0 1 = 4081 ∧
    rPol .q1 0 = 4084 ∧ rPol .q1 1 = 4086 ∧ rPol .v0 0 = 4089 ∧ rPol .k 0 = 4092 ∧
    rPol .k 1 = 4094 ∧ rPol .v 0 = 4097 := by decide +kernel
theorem regs_drain :
    rDrainAddr 0 = 819 ∧ rDrainAddr 1 = 820 ∧ rDrainAddr 2 = 822 ∧ rDrainAddr 3 = 824 ∧
    rDrainAddr 4 = 826 ∧ rDrainAddr 5 = 828 ∧ rDrainPar 0 = 3914 ∧ rDrainPar 1 = 821 ∧
    rDrainPar 2 = 823 ∧ rDrainPar 3 = 825 ∧ rDrainPar 4 = 827 ∧ rDrainPar 5 = 829 ∧
    rDrainSlot 0 = 3913 ∧ rDrainSlot 1 = 834 ∧ rDrainSlot 2 = 839 ∧ rDrainSlot 3 = 844 ∧
    rDrainSlot 4 = 849 := by decide +kernel

section
variable {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState} {e : Event}

theorem fires_arrive_cont {b : Nat} {off : Int} {tx c : Opnd} {cl rel : Bool}
    {sc : MbarScope} {st : Option Nat}
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive b off tx c cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) ∧ ∃ m x y r s, e.kind = .arrive m x y r s := by
  have h : (∃ f, tmaTmpl L g t (.mbarArrive b off tx c cl rel sc st) = .ub f) ∨
      ∃ m x y, tmaTmpl L g t (.mbarArrive b off tx c cl rel sc st) =
        .arrive m x (PTX.next (mbarStateDest t st)) y rel sc := by
    simp only [tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec]
    cases cl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    [rcases mbarLoc L g t b off with f | m; rcases mbarClusterLoc L g t b off with f | m] <;>
    (try exact .inl ⟨f, rfl⟩) <;>
    rcases readBits L g t 32 tx with f | x <;> (try exact .inl ⟨f, rfl⟩) <;>
    rcases readBits L g t 32 c with f | y <;> (try exact .inl ⟨f, rfl⟩) <;>
    exact .inr ⟨m, _, _, rfl⟩
  simp only [eventTmpl] at hf
  rcases h with ⟨f, h⟩ | ⟨m, x, y, h⟩ <;> rw [h] at hf
  · simp [widenMbarScope, Fires] at hf
  · obtain ⟨sc', hw⟩ : ∃ sc', widenMbarScope A t.pc
        (.arrive m x (PTX.next (mbarStateDest t st)) y rel sc) =
        .arrive m x (PTX.next (mbarStateDest t st)) y rel sc' := by
      unfold widenMbarScope; split_ifs <;> cases rel <;> cases sc <;> exact ⟨_, rfl⟩
    rw [hw] at hf
    exact ⟨(Option.some.inj hf.2), _, _, _, _, _, by rw [hf.1]⟩

theorem fires_wait_cont {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p b off par acq sc)) e (some u)) :
    ∃ ok, u = PTX.next (setReg t p (.pred ok)) ∧ ∃ m q a s, e.kind = .wait m q ok a s := by
  have h : (∃ f, tmaTmpl L g t (.mbarWait p b off par acq sc) = .ub f) ∨
      ∃ m q, tmaTmpl L g t (.mbarWait p b off par acq sc) =
        .wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc := by
    simp only [tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec]
    rcases mbarLoc L g t b off with f | m
    · exact .inl ⟨f, rfl⟩
    rcases readBits L g t 32 par with f | x
    · exact .inl ⟨f, rfl⟩
    exact .inr ⟨m, _, rfl⟩
  simp only [eventTmpl] at hf
  rcases h with ⟨f, h⟩ | ⟨m, q, h⟩ <;> rw [h] at hf
  · simp [widenMbarScope, Fires] at hf
  · obtain ⟨sc', hw⟩ : ∃ sc', widenMbarScope A t.pc
        (.wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc) =
        .wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc' := by
      unfold widenMbarScope; split_ifs <;> cases acq <;> cases sc <;> exact ⟨_, rfl⟩
    rw [hw] at hf
    obtain ⟨ok, rfl, hu⟩ := hf
    exact ⟨ok, Option.some.inj hu, _, _, _, _, rfl⟩

theorem fires_elect_cont {ty : Option DType} {d p : Nat} {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, ty, [some d, some p], [], some mask⟩)) e
      (some u)) :
    ∃ mk inst ld, e.kind = .elect mk inst ld ∧ u = PTX.next (setReg
      (setReg t d (.bits 32 (BitVec.ofNat 64 ld))) p (.pred (laneOf L g == ld))) := by
  have hrule : WarpInstr.rule ⟨.elect, ty, [some d, some p], [], some mask⟩ =
    some .threadElect := rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl] at hf
  rcases hb : readBits L g t 32 mask with f | bits <;> rw [hb] at hf <;> dsimp only at hf
  · exact absurd hf.2 (by simp)
  · split_ifs at hf
    · obtain ⟨inst, ld, rfl, hu⟩ := hf
      exact ⟨_, inst, ld, rfl, Option.some.inj hu⟩
    · exact absurd hf.2 (by simp)

theorem fires_shfl_cont {mode : ShflMode} {d : Nat} {a b c mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl mode, some (.int .b 32), [some d], [a, b, c],
      some mask⟩)) e (some u)) :
    ∃ m av bv cv recv ok, e.kind = .shfl m av bv cv recv ok ∧ u = PTX.next (setReg t d recv) := by
  simp only [eventTmpl, warpTmpl] at hf
  change Fires pc (shflTmpl L g t mode d none a b c mask) e (some u) at hf
  unfold shflTmpl at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, hu⟩ := hf
      exact ⟨_, _, _, _, recv, ok, rfl, Option.some.inj hu⟩
    all_goals exact absurd hf.2 (by simp)
  all_goals exact absurd hf.2 (by simp)

theorem fires_cp_cont {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
    {cs : List Opnd} {lm : TensorMode} {pol : Option Opnd}
    (hf : Fires pc (eventTmpl A L g t (.cpTensor ca grp dst off map cs mb moff none lm pol)) e
      (some u)) :
    u = PTX.next t ∧ ∃ a s, e.kind = .tensorIssue a s := by
  simp only [eventTmpl, tensorTmpl, bind, Except.bind, pure, Except.pure] at hf
  rcases h1 : cachePolicyRead L g t pol with f | _ <;> rw [h1] at hf <;> dsimp only at hf
  · exact absurd hf.2 (by simp)
  rcases h2 : tensorLoadCopy L g t ca grp dst off map cs mb moff lm with f | ⟨a, s⟩ <;>
    rw [h2] at hf <;> dsimp only at hf
  · exact absurd hf.2 (by simp)
  split_ifs at hf
  · exact ⟨Option.some.inj hf.2, a, s, by rw [hf.1]⟩
  · exact absurd hf.2 (by simp)

theorem fires_setMaxReg_cont {inc : Bool} {n : Nat}
    (hf : Fires pc (eventTmpl A L g t (.setMaxReg inc n)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, SetMaxNReg.tmpl] at hf
  split_ifs at hf
  · obtain ⟨_, -, hu⟩ := hf; exact Option.some.inj hu
  · exact absurd hf.2 (by simp)

end

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- Under `Pre`, the even CTA of a thread's pair. -/
private theorem peerCta_even (hpre : Pre P L mem0) (hg : g < L.threads) :
    L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some (2 * (ctaOf L g / 2)) := by
  have hcta := cta_lt hg
  have hcl := hpre.cluster
  have hgr := hpre.grid
  unfold ctaOf at hcta ⊢
  have h1 := hpre.oneDimLaunch.1
  simp only [Launch.peerCta, Launch.oneDim_rankOfCta h1, Launch.oneDim_clusterOfCta h1,
    Launch.oneDim_clusterStart h1, Launch.oneDim_clusterSizeOf h1, hcl]
  split_ifs with hh
  · congr 1
    omega
  · exact absurd (by refine ⟨hcta, ?_, ?_⟩ <;> omega) hh

/-- **The peer-bit mask** at one of its sites, as one certified-path step. -/
theorem execInstr_peer (hpre : Pre P L mem0) (hg : g < L.threads) {t : TState}
    {pc d a k : Nat} (hf : t.fault = none) (hpc : t.pc = pc) (hs : pc ∈ Assumptions.peerBitSites)
    (hsub : t.sub = 0)
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩)
    (hr : t.regs a = some (sb L k)) (hk : k < 2 ^ 20) :
    execInstr asms L g ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩ t = some (PTX.next (setReg t d (peerV L g k))) := by
  subst hpc
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have h₁ : SegFreeAt [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.approx,
      Assumptions.swExp2] L g t := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hs' : t.pc ∉ Assumptions.swExp2Sites := by
      simp only [Assumptions.peerBitSites, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h | h | h | h | h <;> rw [h] <;> decide
    rcases ha with rfl | rfl | rfl | rfl <;> try rfl
    simp [Assumptions.swExp2, Assumption.segmentExact, hs']
  have e : asms = [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.approx,
      Assumptions.swExp2] ++ Assumptions.peerBit :: [Assumptions.tcLd,
      Assumptions.commitOrder, Assumptions.pollAgree] := rfl
  have hx : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + k))).toNat = L.sharedBase + k := by
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  rw [e, Assumptions.peerBit, execInstr_pairEvenAt hf h₁ hs hsub hc (by simpa [sb, b32] using hr)
    (by rw [hx]; omega) (by rw [L.oneDim_clusterSizeOf hpre.oneDimLaunch.1, hpre.cluster])
    (peerCta_even hpre hg), hx]
  rfl


private theorem plainOffSeg_asms : PlainNonFloatOffSeg asms
    (Assumptions.swExp2Sites ++ (Assumptions.peerBitSites ++ [])) := by
  unfold asms Assumptions.all Assumptions.idealArith Assumptions.clusterMbar Assumptions.approx
    Assumptions.swExp2 Assumptions.peerBit Assumptions.tcLd Assumptions.commitOrder
    Assumptions.pollAgree
  infer_instance

/-- The segment sites of the kernel's assumptions: the software `exp2` and the peer-bit masks. -/
scoped instance : PlainNonFloatOffSeg asms [2121, 2152, 2179, 2200, 2227, 2248, 2301, 2322,
    2349, 2370, 2397, 2418, 3136, 3167, 3194, 3215, 3242, 3263, 3316, 3337, 3364, 3385, 3412,
    3433, 222, 225, 273, 365, 396, 436] :=
  plainOffSeg_asms.mono fun _ h => by
    simpa [Assumptions.swExp2Sites, Assumptions.peerBitSites] using h


/-- A window pointer moved by a register offset (`add.s32` of a pointer and a word). -/
theorem win_off {c x k : Nat} (hx : x + k < 2 ^ 32) (hk : k < 2 ^ 31) :
    offsetPointer 32 (.ptr 32 false (.shared c c) (BitVec.ofNat 64 x))
      (toSigned 32 (truncBits 32 (BitVec.ofNat 64 k))) =
      .ok (.ptr 32 false (.shared c c) (BitVec.ofNat 64 (x + k))) := by
  have hk' : truncBits 32 (BitVec.ofNat 64 k) = BitVec.ofNat 64 k :=
    truncBits_ofNat (by omega) (by omega)
  rw [hk', PTX.V5.Arith.toSigned_ofNat_of_lt (by omega) (by simpa using hk)]
  have h1 : (BitVec.ofNat 64 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofInt 64 ((x : Int) + (k : Int))) = BitVec.ofNat 64 (x + k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  simp only [offsetPointer_shared, h1, h2, show x < 2 ^ 32 by omega,
    show (0 : Int) ≤ x + k by omega, show (x : Int) + k < 2 ^ 32 by omega, and_self,
    true_and, ↓reduceIte]
  rfl

/-- A register other than the cleared one keeps its value. -/
theorem upd_of {regs : Nat → Option Value} {r k : Nat} {v : Option Value}
    (h : regs k = v) (hk : k ≠ r := by decide) : Function.update regs r none k = v :=
  (Function.update_of_ne hk _ _).trans h

/-- The code's `add 1` of a KV slot, and its comparison with 6. -/
theorem bump {s : Nat} (hs : s < 6) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 s) + truncBits 32 (BitVec.ofInt 64 1)) =
      BitVec.ofNat 64 (s + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

theorem bump_dec {s : Nat} (hs : s < 6) :
    (((truncBits 32 (BitVec.ofNat 64 (s + 1))).toNat : Int) =
      ((truncBits 32 (BitVec.ofInt 64 6)).toNat : Int)) ↔ s + 1 = 6 := by
  simp [truncBits, BitVec.toNat_ofNat]
  omega

/-- The code's parity flips: `xor` with the wrap bit. -/
theorem xor_one {p : Nat} (hp : p < 2) :
    truncBits 32 (BitVec.ofNat 64 p) ^^^ truncBits 32 (BitVec.ofInt 64 1) =
      BitVec.ofNat 64 (1 - p) := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> decide

theorem xor_zero {p : Nat} (hp : p < 2) :
    truncBits 32 (BitVec.ofNat 64 p) ^^^ truncBits 32 (BitVec.ofInt 64 0) =
      BitVec.ofNat 64 p := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> decide

/-- The code's `shl.b32` of a word by an immediate. -/
theorem shl_imm {x v : Nat} (k : Int) (hk : 0 ≤ k ∧ k < 32) (hv : v = x * 2 ^ k.toNat)
    (hx : v < 2 ^ 32) :
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 k)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) <<<
        (truncBits 32 (BitVec.ofInt 64 k)).toNat)) = BitVec.ofNat 64 v := by
  have hk' : (truncBits 32 (BitVec.ofInt 64 k)).toNat = k.toNat := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  have hx' : x < 2 ^ 32 := by
    have : 1 ≤ 2 ^ k.toNat := Nat.one_le_two_pow
    have : x ≤ x * 2 ^ k.toNat := Nat.le_mul_of_pos_right x this
    omega
  simp only [hk', show ¬ (32 ≤ k.toNat) by omega, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx',
    ← hv, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx]

/-- The code's `sub.s32` of two words. -/
theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) - truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  rw [truncBits_ofNat ha (by omega), truncBits_ofNat (by omega) (by omega),
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) hb]
  exact truncBits_ofNat (by omega) (by omega)

/-- A window pointer moved by an immediate offset. -/
theorem win_imm {c x v : Nat} (k : Int) (hk : 0 ≤ k ∧ k < 2 ^ 31) (hv : v = x + k.toNat)
    (hx : v < 2 ^ 32) :
    offsetPointer 32 (.ptr 32 false (.shared c c) (BitVec.ofNat 64 x))
      (toSigned 32 (truncBits 32 (BitVec.ofInt 64 k))) =
      .ok (.ptr 32 false (.shared c c) (BitVec.ofNat 64 v)) := by
  have e : BitVec.ofInt 64 k = BitVec.ofNat 64 k.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  rw [e]
  have := win_off (c := c) (x := x) (k := k.toNat) (by omega) (by omega)
  rw [this, hv]

/-! ## Register groups and their frames -/

@[expose] def loopList : List Nat :=
  [rWarp, rSmem, rRank, rTot, rNotLead, rNb, rNbMul, rHeads, rHMul, rNbS1, rNbS2, rHS1, rHS2,
   rN, rNm1, rKLast, rNm2, rQFull0, rQFull1L, rQFull1, rQEmpty0, rQEmpty1, rWin, rWinQ 0,
   rWinQ 1, rWinQ 2, rWinQ 3, rGrid, rMapK, rMapQ, rMapV]
@[expose] def itemList : List Nat := [rWork, rBatch, rHead, rQPar]
@[expose] def bodyList : List Nat := [rKCol, rQRow]
@[expose] def ringList : List Nat := [rSlot, rPar]
@[expose] def ring1List : List Nat := [rQ1Slot, rQ1Par]
@[expose] def tripVList : List Nat := [rTrip, rVSlot, rVPar, rKTile]
@[expose] def drainList : List Nat := [rWarp, rSmem, rQFull1L, rQEmpty1, rNotLead2, rQPar]

/-- Registers of `rs` agree in `t'` and `t`. -/
abbrev Frame (rs : List Nat) (t t' : TState) : Prop := ∀ r ∈ rs, t'.regs r = t.regs r

private theorem frame_eq {rs : List Nat} {t t' : TState} (h : Frame rs t t') {r : Nat}
    (hr : r ∈ rs) {v : Value} (hv : t.regs r = some v) : t'.regs r = some v :=
  (h r hr).trans hv

private theorem frame_append {rs rs' : List Nat} {t t' : TState} (h : Frame (rs ++ rs') t t') :
    Frame rs t t' ∧ Frame rs' t t' :=
  ⟨fun r hr => h r (List.mem_append_left _ hr), fun r hr => h r (List.mem_append_right _ hr)⟩

/-- The frame of a register overlay: registers no write names keep their values. -/
theorem frame_over {rs : List Nat} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {pc pc' sub sub' : Nat} {cf cf' : Option Bool} {acc acc' : List Value}
    {f f' : Option Fault} (h : rs.all (freshFrom (m.map Prod.fst)) = true) :
    Frame rs ⟨pc, regs, cf, sub, acc, f⟩ ⟨pc', toRegsOver m regs, cf', sub', acc', f'⟩ :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

scoped macro "frame_close" : tactic => `(tactic|
  first
    | exact frame_over (by simp only [List.map_cons, List.map_nil]; decide +kernel)
    | exact fun r _ => rfl)

private theorem frame_head {a : Nat} {rs : List Nat} {t t' : TState}
    (h : Frame (a :: rs) t t') : t'.regs a = t.regs a := h a (.head _)

private theorem frame_tail {a : Nat} {rs : List Nat} {t t' : TState}
    (h : Frame (a :: rs) t t') : Frame rs t t' := fun r hr => h r (.tail _ hr)

-- Transport a conjunction of register facts, in the order of the frame list.
set_option hygiene false in
local macro "mono_chain" : tactic => `(tactic|
  repeat (first
    | (obtain ⟨h1, h⟩ := h; refine ⟨(frame_head hf).trans h1, ?_⟩; replace hf := frame_tail hf)
    | exact (frame_head hf).trans h))

section mono
variable {L : Launch} {g : Nat} {d d' : D} {t t' : TState}

theorem LoopRegs.mono (h : LoopRegs L g t) (hf : Frame loopList t t') :
    LoopRegs L g t' := by
  unfold LoopRegs at *; mono_chain

theorem ItemRegs.mono (h : ItemRegs L g d t) (hi : d'.i = d.i) (hq : d'.qp = d.qp)
    (hf : Frame (loopList ++ itemList) t t') : ItemRegs L g d' t' := by
  unfold ItemRegs at *; rw [hi, hq]
  obtain ⟨hl, h⟩ := h
  refine ⟨hl.mono (frame_append hf).1, ?_⟩
  replace hf := (frame_append hf).2; mono_chain

theorem BodyRegs.mono (h : BodyRegs L g d t) (hi : d'.i = d.i) (hq : d'.qp = d.qp)
    (hf : Frame (loopList ++ itemList ++ bodyList) t t') : BodyRegs L g d' t' := by
  unfold BodyRegs at *; obtain ⟨hl, h⟩ := h
  refine ⟨hl.mono hi hq (frame_append hf).1, ?_⟩
  rw [hi]; replace hf := (frame_append hf).2; mono_chain

/-- The body registers with a new Q parity. -/
private theorem BodyRegs.monoQ (h : BodyRegs L g d t) (hi : d'.i = d.i)
    (hf : Frame (loopList ++ [rWork, rBatch, rHead] ++ bodyList) t t')
    (hq : t'.regs rQPar = some (b32 d'.qp)) : BodyRegs L g d' t' := by
  obtain ⟨⟨hl, h1, h2, h3, -⟩, h4, h5⟩ := h
  have hf1 := (frame_append (frame_append hf).1).1
  have hf2 := (frame_append (frame_append hf).1).2
  have hf3 := (frame_append hf).2
  refine ⟨⟨hl.mono hf1, ?_, ?_, ?_, hq⟩, (frame_head hf3).trans h4, ?_⟩ <;> rw [hi]
  · exact (frame_head hf2).trans h1
  · exact (frame_head (frame_tail hf2)).trans h2
  · exact (frame_head (frame_tail (frame_tail hf2))).trans h3
  · exact (frame_head (frame_tail hf3)).trans h5

theorem RingRegs.mono (h : RingRegs d t) (hs : d'.s = d.s) (hp : d'.ph = d.ph)
    (hf : Frame ringList t t') : RingRegs d' t' := by
  unfold RingRegs at *; rw [hs, hp]; mono_chain

theorem Ring1Regs.mono (h : Ring1Regs d t) (hs : d'.s = d.s) (hp : d'.ph = d.ph)
    (hf : Frame ring1List t t') : Ring1Regs d' t' := by
  unfold Ring1Regs at *; rw [hs, hp]; mono_chain

theorem TripVRegs.mono (h : TripVRegs L d t) (ht : d'.t = d.t) (hs : d'.s = d.s)
    (hp : d'.ph = d.ph) (hf : Frame tripVList t t') : TripVRegs L d' t' := by
  unfold TripVRegs at *; rw [ht, hs, hp]; mono_chain

theorem DrainRegs.mono (h : DrainRegs L g d t) (hq : d'.qp = d.qp)
    (hf : Frame drainList t t') : DrainRegs L g d' t' := by
  unfold DrainRegs at *; rw [hq]; mono_chain

end mono

/-! ## Certified paths -/

/-- The loader's instruction at `pc`, from the code shards it runs through (0, 1, 2, 7). -/
@[expose] def look (pc : Nat) : Option Instr :=
  if pc < 512 then shardInstr Decoded.window0 0 pc
  else if pc < 1024 then shardInstr Decoded.window1 512 pc
  else if pc < 1536 then shardInstr Decoded.window2 1024 pc
  else shardInstr Decoded.window7 3584 pc

private theorem look_code {pc : Nat} {ins : Instr} (h : look pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold look at h
  split at h
  · exact shard_code Cert.Shard0.shardCode_ok h
  · split at h
    · exact shard_code Cert.Shard1.shardCode_ok h
    · split at h
      · exact shard_code Cert.Shard2.shardCode_ok h
      · exact shard_code Cert.Shard7.shardCode_ok h

/-- The path through `pcs` in the loader's code shards. -/
@[expose] def lp (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (look pc).getD ⟨none, .ret⟩)

theorem lp_append (a b : List Nat) : lp a ++ lp b = lp (a ++ b) := by
  simp [lp]

theorem lp_ok : ∀ {pcs : List Nat}, (pcs.all fun pc => (look pc).isSome) = true →
    checkCodeTable kernel (lp pcs)
  | [], _ => rfl
  | pc :: pcs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [lp, List.map_cons, checkCodeTable, List.cons.injEq]
    refine ⟨by rw [hi]; exact look_code hi, ?_⟩
    exact lp_ok h.2

open Lean Meta in
dsimproc_decl reduceLpV (lp _) := fun e => do
  let e ← zetaReduce e
  if e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

scoped macro "lp_table" : tactic => `(tactic| first
  | exact lp_ok (by decide +kernel)
  | (simp only [lp_append]; exact lp_ok (by decide +kernel)))

/-! ## Arithmetic of the register values -/

set_option hygiene false in
/-- Close an equation of two register values by their bits. -/
scoped macro "wnorm" : tactic => `(tactic| first
  | (refine congrArg (fun b => some (Value.pred b)) ?_
     (rcases Nat.mod_two_eq_zero_or_one (ctaOf L g) with h | h <;>
       simp [truncBits, BitVec.toNat_ofNat, h])
     done)
  | (simp only [sb, b32, peerV, win, ctaOf, kRow, Option.some.injEq, Value.bits.injEq,
       Value.ptr.injEq, true_and, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
       Nat.reducePow, Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod,
       Nat.reduceLeDiff, ↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.mul_zero,
       Nat.mul_one]
     first
       | done
       | (apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
            BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reducePow, Nat.cast_ofNat,
            Int.reduceMod, Int.reduceToNat, Nat.reduceMod]
          omega)
       | omega
       | (simp only [BitVec.ofNat_eq_ofNat]; omega)))

/-- Register aliases as numbers. -/
scoped macro "ldr_regs" : tactic => `(tactic|
  simp only [regs_loop, regs_item, regs_use, regs_copy, regs_drain] at *)

set_option hygiene false in
/-- Name the facts of a body's registers (`l…` loop, `i…` item, `b…` body), as numbers. -/
scoped macro "body_facts " h:term : tactic => `(tactic| (
  obtain ⟨⟨⟨lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1, lNbS2, lHS1,
    lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin, lWinQ0,
    lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV⟩, iWork, iBatch, iHead, iQPar⟩, bKCol,
    bQRow⟩ := id $h
  simp only [regs_loop, regs_item] at lWarp lSmem lRank lTot lNotLead lNb lNbMul lHeads lHMul ⊢
  simp only [regs_loop, regs_item] at lNbS1 lNbS2 lHS1 lHS2 lN lNm1 lKLast lNm2 lQFull0 ⊢
  simp only [regs_loop, regs_item] at lQFull1L lQFull1 lQEmpty0 lQEmpty1 lWin lWinQ0 ⊢
  simp only [regs_loop, regs_item] at lWinQ1 lWinQ2 lWinQ3 lGrid lMapK lMapQ lMapV ⊢
  simp only [regs_loop, regs_item] at iWork iBatch iHead iQPar bKCol bQRow ⊢))

set_option hygiene false in
/-- Run a path of an item's body with its register facts. -/
scoped macro "run_body" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  repeat pcc_unroll_step [lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1,
    lNbS2,
    lHS1, lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin,
    lWinQ0, lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV, iWork, iBatch, iHead, iQPar,
    bKCol, bQRow, $ts,*])

set_option hygiene false in
/-- The peer-bit mask at `pc` of the address `sb + k`, as one step of the path. -/
scoped macro "peer_step" pc:term:max k:term:max "[" ts:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
  apply execPath_step rfl (execInstr_peer hpre hg (pc := $pc) (k := $k) rfl rfl
    (by simp [Assumptions.peerBitSites]) rfl
    (shard_code Cert.Shard0.shardCode_ok (by kernel_rfl)) ?hr (by omega))
  case hr => pcc_read_eval [$ts,*]; try wnorm
  try simp only [PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk]))

/-- Split a register-fact goal down to its groups and single registers. -/
syntax "ldr_split_regs" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ldr_split_regs [$ts,*]) => `(tactic| first
    | with_reducible exact BodyRegs.mono hB rfl rfl (by frame_close)
    | with_reducible exact ItemRegs.mono hI rfl rfl (by frame_close)
    | with_reducible exact RingRegs.mono hR rfl rfl (by frame_close)
    | with_reducible exact Ring1Regs.mono hR1 rfl rfl (by frame_close)
    | with_reducible exact TripVRegs.mono hT rfl rfl rfl (by frame_close)
    | with_reducible exact DrainRegs.mono hD rfl (by frame_close)
    | (with_reducible refine BodyRegs.monoQ hB rfl (by frame_close) ?_; ldr_split_regs [$ts,*])
    | (intro h; exact absurd h (by decide))
    | (refine ⟨?_, ?_⟩ <;> ldr_split_regs [$ts,*])
    | ((try intro _); ldr_regs
       simp only [PTX.V5.Tactics.reduceToRegsOver, mapP, zero64, Nat.cast_zero,
         Int.ofNat_eq_natCast, $ts,*]
       first | done | rfl | wnorm))


set_option hygiene false in
/-- The concrete state after a path: the site's registers, the unchanged groups by their frames,
the others by evaluation. -/
scoped macro "ldr_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  (try clear hlb); (try clear hd)
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [SiteRegs]
  ldr_split_regs [$ts,*]))

/-- Inv of a state moved within an item. -/
theorem Inv.site {L : Launch} {g : Nat} {d : D} (s : Site) (hi : Inv L g d)
    (hit : s.inItem = true → d.i < T L g) (htr : s.inTrip = true → d.t + 2 ≤ n L)
    (hl : s.leadOnly = true → rank L g = 0)
    (ho : ∀ u j, (s = .elC u j ∨ s = .copy u j) → j.val < u.copies) :
    Inv L g { d with site := s } :=
  ⟨hi.s, hi.ph, hi.qp, hit, htr, hl, ho⟩

/-- `Inv` of a state moved to site `s` of the same item. -/
scoped macro "inv_site" hi:term:max : tactic => `(tactic| (
  refine Inv.site _ $hi ?_ ?_ ?_ ?_
  · intro _; exact ($hi).item rfl
  · intro h
    first | exact ($hi).trip rfl | (simp [Site.inTrip] at h; done)
  · intro h
    first | exact ($hi).lead rfl | (simp [Site.leadOnly] at h; done) | assumption
  · intro u j h
    rcases h with h | h <;> cases h <;> decide))

/-- The frame of a cleared register (an arrival's state destination). -/
theorem frame_update {rs : List Nat} {d pc pc' : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {sub : Nat} {acc : List Value} {f : Option Fault}
    (h : rs.all (· != d) = true) :
    Frame rs ⟨pc, regs, cf, sub, acc, f⟩ ⟨pc', Function.update regs d none, cf, sub, acc, f⟩ :=
  fun r hr => Function.update_of_ne (by simpa using List.all_eq_true.mp h r hr) _ _

/-! ## Continuations in register-overlay form -/

theorem next_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (f : Option Fault) :
    PTX.next ⟨pc, regs, cf, sub, acc, f⟩ = ⟨pc + 1, toRegsOver [] regs, cf, sub, acc, f⟩ := rfl

theorem next_setReg_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (f : Option Fault) (r : Nat) (v : Value) :
    PTX.next (setReg ⟨pc, regs, cf, sub, acc, f⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, sub, acc, f⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

theorem next_setReg2_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (f : Option Fault) (r r' : Nat) (v v' : Value) :
    PTX.next (setReg (setReg ⟨pc, regs, cf, sub, acc, f⟩ r v) r' v') =
      ⟨pc + 1, toRegsOver [(r', v'), (r, v)] regs, cf, sub, acc, f⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r' <;> by_cases hk' : k = r
  · subst hk hk'; simp [toRegsOver_cons, Function.update]
  · subst hk; simp [toRegsOver_cons, Function.update]
  · subst hk'; simp [toRegsOver_cons, Function.update, hk, beq_false_of_ne hk]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, hk', beq_false_of_ne hk,
      beq_false_of_ne hk']

set_option hygiene false in
/-- The common facts of a site's proof. -/
scoped macro "site_ctx" : tactic => `(tactic| (
  have hb := hpre.sharedRange; unfold sharedBytes at hb
  have hs6 : s < 6 := hi.s
  have hph : ph < 2 := hi.ph
  have hqp : qp < 2 := hi.qp
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  have _hg' := hg))

open Lean Meta in
/-- A site's PC as a literal. -/
dsimproc_decl reduceSitePcV (Site.pc _) := fun e => do
  if e.hasMVar then return .continue
  let v ← withTransparency .all (reduce e)
  return if v.isRawNatLit || (v.nat?).isSome then .done v else .continue

set_option hygiene false in
/-- A literal source state, its site facts as `hS`, and the continuation in overlay form. -/
scoped macro "src_lit" : tactic => `(tactic| (
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hS⟩ := ha
  dsimp only at hpc hsub hacc hflt; subst hpc hsub hacc hflt
  try simp only [next_setReg2_over, next_setReg_over, next_over]
  simp only [reduceSitePcV, Nat.reduceAdd]))

/-- The path to the next site and its concrete state, with the successor's invariant. -/
scoped macro "lands_go" inv:term : tactic => `(tactic| (
  apply Exists.intro; refine ⟨?_, ?_, $inv⟩))

set_option hygiene false in
/-- Run the path of a body site (`peer` steps by hand). -/
scoped macro "path_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [reduceLpV, Int.reduceNegSucc, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  run_body [$ts,*]))

/-- Run a path with the given register facts only. -/
scoped macro "path_exec" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [reduceLpV, Int.reduceNegSucc, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  repeat pcc_unroll_step [$ts,*]))

/-- The concrete state after a path. -/
scoped macro "path_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [PTX.V5.Tactics.reduceInsReg, Nat.reduceAdd]
  ldr_post [$ts,*]))

set_option hygiene false in
/-- An election site's firing, its successor by the elected lane and the source state. -/
scoped macro "elect_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨mk, inst, ld, hk, rfl⟩ := fires_elect_cont hf
  clear hf
  src_lit))

set_option hygiene false in
/-- A copy site's firing and the source state. -/
scoped macro "copy_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨rfl, _a, _sp, hk⟩ := fires_cp_cont hf
  clear hf
  src_lit))

set_option hygiene false in
/-- A poll site's firing and the source state. -/
scoped macro "wait_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨ok, rfl, _m, _q, _a, _sc, hk⟩ := fires_wait_cont hf
  clear hf
  src_lit))

set_option hygiene false in
/-- An arrival site's firing and the source state; its register facts still on `regs`. -/
scoped macro "arrive_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨rfl, _m, _x, _y, _r, _sc, hk⟩ := fires_arrive_cont hf
  clear hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hS⟩ := ha
  dsimp only at hpc hsub hacc hflt; subst hpc hsub hacc hflt))

set_option hygiene false in
/-- After an arrival: the continuation with the cleared register `r` as plain registers. -/
scoped macro "arrive_go" r:term:max : tactic => `(tactic| (
  show Step.Lands _ _ _ (⟨_, Function.update regs $r none, cf, 0, [], none⟩ : TState)
  generalize Function.update regs $r none = regs' at *
  simp only [reduceSitePcV, Nat.reduceAdd]))

set_option hygiene false in
/-- Split the ring registers `s < 6`, `ph < 2` into their values. -/
local macro "ring_cases" : tactic => `(tactic| (
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : ph = 0 ∨ ph = 1) with rfl | rfl))

set_option hygiene false in
/-- The ring's wrap test on the slot `s`, with the facts of the code's `add`, `setp`, `xor`. -/
local macro "ring_split" : tactic => `(tactic| (
  have hX := bump hs6
  have hD := bump_dec hs6
  have hx1 := xor_one hph
  have hx0 := xor_zero hph
  by_cases hw : s + 1 = 6))

set_option hygiene false in
/-- The K tile's row block of trip `tt`, as the code's `sub` and `shl` compute it. -/
scoped macro "ktile" : tactic => `(tactic| (
  have hk7a := sub_ofNat (a := (n L + 4294967294) % 4294967296) (b := tt) (by omega) (by omega)
  have hk7b := shl_imm (x := (n L + 4294967294) % 4294967296 - tt) (v := 128 * (n L - 2 - tt))
    7 (by omega) (by simp; omega) (by omega)))

/-- The KV tile count under `Pre`. -/
theorem shape_n (hpre : Pre P L mem0) : 1 ≤ n L ∧ n L ≤ 2 ^ 24 := by
  have := skOf_eq hpre; have := hpre.skPos; have := hpre.skRange
  unfold n sk; omega

/-- A path followed by a landing path. -/
theorem lands_append {p1 p2 : List (Nat × Instr)} {d' : D} {u t1 : TState}
    (hx : execPath asms L g p1 u = some t1) (hl : Step.Lands (machine L g) p2 d' t1) :
    Step.Lands (machine L g) (p1 ++ p2) d' u := by
  obtain ⟨t2, hx2, ha, hi⟩ := hl
  exact ⟨t2, by rw [PTX.V5.Cert.execPath_append, hx, Option.bind_some, hx2], ha, hi⟩

/-- A firing whose continuation runs `p0` to a state from which a certified path lands. -/
theorem post_via {d d' : D} {e : Event} {u t1 : TState} {p0 : List (Nat × Instr)}
    (hn : next L g d e = some (some d')) (hx : execPath asms L g p0 u = some t1)
    (hc : checkCodeTable kernel p0)
    (hr : ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path d' t1) :
    Step.Post (machine L g) d e u := by
  obtain ⟨path, ht, hl⟩ := hr
  exact .lands hn (Step.checkCodeTable_append hc ht) (lands_append hx hl)


/-! ## The schedule under `Pre` -/

theorem G_eq (hpre : Pre P L mem0) : G L = P.clusters := by
  simp only [G, hpre.grid, hpre.cluster]
  omega

theorem totOf_items (hpre : Pre P L mem0) : totOf L = P.items := by
  rw [totOf_eq hpre]; have := hpre.scheduleRange; omega

/-- Item `i` exists exactly when its index is below the item count. -/
theorem lt_T_iff {i : Nat} (hpre : Pre P L mem0) :
    i < T L g ↔ cid L g + i * G L < P.items := by
  have hG : 0 < G L := by rw [G_eq hpre]; exact hpre.clustersPos
  simp only [T, StaticSchedule.count, totOf_items hpre]
  constructor
  · intro h
    have h1 : (i + 1) * G L ≤ P.items - cid L g + G L - 1 := (Nat.le_div_iff_mul_le hG).mp h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro h
    apply (Nat.le_div_iff_mul_le hG).mpr
    rw [Nat.succ_mul]
    omega

/-- The item register of item `i` is its index while that index fits a word. -/
theorem workW_eq (hpre : Pre P L mem0) :
    ∀ i, cid L g + i * G L < 2 ^ 32 → workW L g i = BitVec.ofNat 64 (cid L g + i * G L)
  | 0, _ => by simp [workW]
  | i + 1, h => by
    have he : (i + 1) * G L = i * G L + G L := Nat.succ_mul i (G L)
    have hi : cid L g + i * G L < 2 ^ 32 := by omega
    rw [workW, workW_eq hpre i hi, GW, addW]
    apply BitVec.eq_of_toNat_eq
    simp [truncBits, BitVec.toNat_ofNat]
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

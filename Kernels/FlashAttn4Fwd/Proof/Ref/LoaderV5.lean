-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5Steps
public import Lemmas.V5.ThreadKit
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths1
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Lemmas.V5.Domain.Trace
import Mathlib.Tactic.CasesM
import Lean

public section

/-! # The loader as a V5 site machine: steps, entry and events

Every loader state discharges its step obligation (`steps`; the item's first uses and the drain
in `Ref/LoaderV5Steps.lean`), by symbolic execution of the certified paths from each site to
the next, and the prologue's hand-off is a state of `start` (`entry`).

The event a loader state fires is the event of its site (`Ev`, proved for every firing by
`site_event`), read off its instruction and the state's register values (`AtD`):

* a poll of the empty barrier its address register names (the KV slot of the ring registers,
  moved by the drain's steps, or a Q stage), with the parity its parity register holds;
* an arrival of one unit on the full barrier its address register names, expecting the
  transaction bytes its byte register holds;
* a tensor copy whose operands are those of the copy `CopyOf` of the site's use, item, trip and
  ring registers (`copy_ev`; the map's rank and box bytes from `Pre`);
* an election, the rank broadcast, the register request and the exit.

None of these is undefined behaviour (`tmplOk`): the copy's map is the launch's valid map, its
box is aligned in the CTA's window and it completes on the even CTA's barrier of the pair, the
polls and arrivals read their operands. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 16384

private theorem regs_loop :
    rWarp = 336 ∧ rSmem = 337 ∧ rRank = 338 ∧ rTot = 3903 ∧ rCluster = 3936 ∧ rSk = 665 ∧
    rNb = 666 ∧ rNbMul = 667 ∧ rHeads = 668 ∧ rHMul = 669 ∧ rS16NbA = 309 ∧ rS16NbB = 310 ∧
    rS16HA = 311 ∧ rS16HB = 312 ∧ rNbS1 = 344 ∧ rNbS2 = 345 ∧ rHS1 = 348 ∧ rHS2 = 349 ∧
    rN = 350 ∧ rNm1 = 351 ∧ rKLast = 352 ∧ rNm2 = 362 ∧ rQFull0 = 353 ∧ rQEmpty1 = 830 ∧
    rQFull1L = 354 ∧ rQFull1 = 355 ∧ rQEmpty0 = 756 ∧ rWin = 356 ∧ rWinQ 0 = 357 ∧
    rWinQ 1 = 358 ∧ rWinQ 2 = 359 ∧ rWinQ 3 = 360 ∧ rGrid = 361 ∧ rMapK = 3943 ∧
    rMapQ = 3944 ∧ rMapV = 3942 ∧ rNotLead = 52 := by decide +kernel

private theorem regs_item :
    rWork = 3908 ∧ rBatch = 3909 ∧ rHead = 3910 ∧ rMblk = 3911 ∧ rTrip = 3912 ∧ rSlot = 3913 ∧
    rPar = 3914 ∧ rQPar = 3915 ∧ rKCol = 363 ∧ rQRow = 364 := by decide +kernel
private theorem regs_use :
    rK0Bar = 365 ∧ rK0Wait = 739 ∧ rK0Tx = 749 ∧ rK0Row = 366 ∧ rK0Full = 367 ∧ rK0Off = 750 ∧
    rK0Dst = 368 ∧ rQ0Tx = 758 ∧ rQ1Slot = 369 ∧ rQ1Par = 772 ∧ rQ1Tx = 766 ∧ rQ1Row = 370 ∧
    rV0Bar = 371 ∧ rV0Wait = 771 ∧ rV0Tx = 775 ∧ rV0Full = 779 ∧ rV0Dst = 780 ∧ rKBar = 372 ∧
    rKWait = 783 ∧ rKTx = 786 ∧ rKOff = 787 ∧ rKTile = 373 ∧ rKRow = 374 ∧ rKFull = 375 ∧
    rKDst = 376 ∧ rVSlot = 377 ∧ rVPar = 795 ∧ rVBar = 378 ∧ rVWait = 794 ∧ rVTx = 800 ∧
    rVFull = 804 ∧ rVDst = 805 ∧ rNotLead2 = 92 ∧ rTailTx = 859 := by decide +kernel
private theorem regs_copy :
    rCol .k0 0 = 753 ∧ rCol .k0 1 = 755 ∧ rCol .q0 0 = 760 ∧ rCol .q0 1 = 762 ∧
    rCol .q1 0 = 768 ∧ rCol .q1 1 = 770 ∧ rCol .k 0 = 791 ∧ rCol .k 1 = 793 ∧
    rMap .k0 0 = 4073 ∧ rMap .k0 1 = 4075 ∧ rMap .q0 0 = 4078 ∧ rMap .q0 1 = 4080 ∧
    rMap .q1 0 = 4083 ∧ rMap .q1 1 = 4085 ∧ rMap .v0 0 = 4088 ∧ rMap .k 0 = 4091 ∧
    rMap .k 1 = 4093 ∧ rMap .v 0 = 4096 ∧
    rPol .k0 0 = 4074 ∧ rPol .k0 1 = 4076 ∧ rPol .q0 0 = 4079 ∧ rPol .q0 1 = 4081 ∧
    rPol .q1 0 = 4084 ∧ rPol .q1 1 = 4086 ∧ rPol .v0 0 = 4089 ∧ rPol .k 0 = 4092 ∧
    rPol .k 1 = 4094 ∧ rPol .v 0 = 4097 := by decide +kernel
private theorem regs_drain :
    rDrainAddr 0 = 819 ∧ rDrainAddr 1 = 820 ∧ rDrainAddr 2 = 822 ∧ rDrainAddr 3 = 824 ∧
    rDrainAddr 4 = 826 ∧ rDrainAddr 5 = 828 ∧ rDrainPar 0 = 3914 ∧ rDrainPar 1 = 821 ∧
    rDrainPar 2 = 823 ∧ rDrainPar 3 = 825 ∧ rDrainPar 4 = 827 ∧ rDrainPar 5 = 829 ∧
    rDrainSlot 0 = 3913 ∧ rDrainSlot 1 = 834 ∧ rDrainSlot 2 = 839 ∧ rDrainSlot 3 = 844 ∧
    rDrainSlot 4 = 849 := by decide +kernel

section
variable {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState} {e : Event}

private theorem fires_arrive_cont {b : Nat} {off : Int} {tx c : Opnd} {cl rel : Bool}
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

private theorem fires_wait_cont {p b : Nat} {off : Int} {par : Opnd} {acq : Bool} {sc : MbarScope}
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

private theorem fires_elect_cont {ty : Option DType} {d p : Nat} {mask : Opnd}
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

private theorem fires_shfl_cont {mode : ShflMode} {d : Nat} {a b c mask : Opnd}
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

private theorem fires_cp_cont {ca grp : Bool} {dst mb : Nat} {off moff : Int} {map : Opnd}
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

private theorem fires_setMaxReg_cont {inc : Bool} {n : Nat}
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
private theorem execInstr_peer (hpre : Pre P L mem0) (hg : g < L.threads) {t : TState}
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
private instance : PlainNonFloatOffSeg asms [2121, 2152, 2179, 2200, 2227, 2248, 2301, 2322,
    2349, 2370, 2397, 2418, 3136, 3167, 3194, 3215, 3242, 3263, 3316, 3337, 3364, 3385, 3412,
    3433, 222, 225, 273, 365, 396, 436] :=
  plainOffSeg_asms.mono fun _ h => by
    simpa [Assumptions.swExp2Sites, Assumptions.peerBitSites] using h


/-- A window pointer moved by a register offset (`add.s32` of a pointer and a word). -/
private theorem win_off {c x k : Nat} (hx : x + k < 2 ^ 32) (hk : k < 2 ^ 31) :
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
private theorem upd_of {regs : Nat → Option Value} {r k : Nat} {v : Option Value}
    (h : regs k = v) (hk : k ≠ r := by decide) : Function.update regs r none k = v :=
  (Function.update_of_ne hk _ _).trans h

/-- The code's `add 1` of a KV slot, and its comparison with 6. -/
private theorem bump {s : Nat} (hs : s < 6) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 s) + truncBits 32 (BitVec.ofInt 64 1)) =
      BitVec.ofNat 64 (s + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem bump_dec {s : Nat} (hs : s < 6) :
    (((truncBits 32 (BitVec.ofNat 64 (s + 1))).toNat : Int) =
      ((truncBits 32 (BitVec.ofInt 64 6)).toNat : Int)) ↔ s + 1 = 6 := by
  simp [truncBits, BitVec.toNat_ofNat]
  omega

/-- The code's parity flips: `xor` with the wrap bit. -/
private theorem xor_one {p : Nat} (hp : p < 2) :
    truncBits 32 (BitVec.ofNat 64 p) ^^^ truncBits 32 (BitVec.ofInt 64 1) =
      BitVec.ofNat 64 (1 - p) := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> decide

private theorem xor_zero {p : Nat} (hp : p < 2) :
    truncBits 32 (BitVec.ofNat 64 p) ^^^ truncBits 32 (BitVec.ofInt 64 0) =
      BitVec.ofNat 64 p := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> decide

/-- The code's `shl.b32` of a word by an immediate. -/
private theorem shl_imm {x v : Nat} (k : Int) (hk : 0 ≤ k ∧ k < 32) (hv : v = x * 2 ^ k.toNat)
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
private theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) - truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  rw [truncBits_ofNat ha (by omega), truncBits_ofNat (by omega) (by omega),
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) hb]
  exact truncBits_ofNat (by omega) (by omega)

/-- A window pointer moved by an immediate offset. -/
private theorem win_imm {c x v : Nat} (k : Int) (hk : 0 ≤ k ∧ k < 2 ^ 31) (hv : v = x + k.toNat)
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

private def loopList : List Nat :=
  [rWarp, rSmem, rRank, rTot, rNotLead, rNb, rNbMul, rHeads, rHMul, rNbS1, rNbS2, rHS1, rHS2,
   rN, rNm1, rKLast, rNm2, rQFull0, rQFull1L, rQFull1, rQEmpty0, rQEmpty1, rWin, rWinQ 0,
   rWinQ 1, rWinQ 2, rWinQ 3, rGrid, rMapK, rMapQ, rMapV]
private def itemList : List Nat := [rWork, rBatch, rHead, rQPar]
private def bodyList : List Nat := [rKCol, rQRow]
private def ringList : List Nat := [rSlot, rPar]
private def ring1List : List Nat := [rQ1Slot, rQ1Par]
private def tripVList : List Nat := [rTrip, rVSlot, rVPar, rKTile]
private def drainList : List Nat := [rWarp, rSmem, rQFull1L, rQEmpty1, rNotLead2, rQPar]

/-- Registers of `rs` agree in `t'` and `t`. -/
private abbrev Frame (rs : List Nat) (t t' : TState) : Prop := ∀ r ∈ rs, t'.regs r = t.regs r

private theorem frame_eq {rs : List Nat} {t t' : TState} (h : Frame rs t t') {r : Nat}
    (hr : r ∈ rs) {v : Value} (hv : t.regs r = some v) : t'.regs r = some v :=
  (h r hr).trans hv

private theorem frame_append {rs rs' : List Nat} {t t' : TState} (h : Frame (rs ++ rs') t t') :
    Frame rs t t' ∧ Frame rs' t t' :=
  ⟨fun r hr => h r (List.mem_append_left _ hr), fun r hr => h r (List.mem_append_right _ hr)⟩

/-- The frame of a register overlay: registers no write names keep their values. -/
private theorem frame_over {rs : List Nat} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {pc pc' sub sub' : Nat} {cf cf' : Option Bool} {acc acc' : List Value}
    {f f' : Option Fault} (h : rs.all (freshFrom (m.map Prod.fst)) = true) :
    Frame rs ⟨pc, regs, cf, sub, acc, f⟩ ⟨pc', toRegsOver m regs, cf', sub', acc', f'⟩ :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

local macro "frame_close" : tactic => `(tactic|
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

private theorem LoopRegs.mono (h : LoopRegs L g t) (hf : Frame loopList t t') :
    LoopRegs L g t' := by
  unfold LoopRegs at *; mono_chain

private theorem ItemRegs.mono (h : ItemRegs L g d t) (hi : d'.i = d.i) (hq : d'.qp = d.qp)
    (hf : Frame (loopList ++ itemList) t t') : ItemRegs L g d' t' := by
  unfold ItemRegs at *; rw [hi, hq]
  obtain ⟨hl, h⟩ := h
  refine ⟨hl.mono (frame_append hf).1, ?_⟩
  replace hf := (frame_append hf).2; mono_chain

private theorem BodyRegs.mono (h : BodyRegs L g d t) (hi : d'.i = d.i) (hq : d'.qp = d.qp)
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

private theorem RingRegs.mono (h : RingRegs d t) (hs : d'.s = d.s) (hp : d'.ph = d.ph)
    (hf : Frame ringList t t') : RingRegs d' t' := by
  unfold RingRegs at *; rw [hs, hp]; mono_chain

private theorem Ring1Regs.mono (h : Ring1Regs d t) (hs : d'.s = d.s) (hp : d'.ph = d.ph)
    (hf : Frame ring1List t t') : Ring1Regs d' t' := by
  unfold Ring1Regs at *; rw [hs, hp]; mono_chain

private theorem TripVRegs.mono (h : TripVRegs L d t) (ht : d'.t = d.t) (hs : d'.s = d.s)
    (hp : d'.ph = d.ph) (hf : Frame tripVList t t') : TripVRegs L d' t' := by
  unfold TripVRegs at *; rw [ht, hs, hp]; mono_chain

private theorem DrainRegs.mono (h : DrainRegs L g d t) (hq : d'.qp = d.qp)
    (hf : Frame drainList t t') : DrainRegs L g d' t' := by
  unfold DrainRegs at *; rw [hq]; mono_chain

end mono

/-! ## Certified paths -/

/-- The loader's instruction at `pc`, from the code shards it runs through (0, 1, 2, 7). -/
private def look (pc : Nat) : Option Instr :=
  if pc < 512 then shardInstr Cert.Shard0.shardCode 0 pc
  else if pc < 1024 then shardInstr Cert.Shard1.shardCode 512 pc
  else if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else shardInstr Cert.Shard7.shardCode 3584 pc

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
private def lp (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (look pc).getD ⟨none, .ret⟩)

private theorem lp_append (a b : List Nat) : lp a ++ lp b = lp (a ++ b) := by
  simp [lp]

private theorem lp_ok : ∀ {pcs : List Nat}, (pcs.all fun pc => (look pc).isSome) = true →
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

local macro "lp_table" : tactic => `(tactic| first
  | exact lp_ok (by decide +kernel)
  | (simp only [lp_append]; exact lp_ok (by decide +kernel)))

/-! ## Arithmetic of the register values -/

set_option hygiene false in
/-- Close an equation of two register values by their bits. -/
local macro "wnorm" : tactic => `(tactic| first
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
local macro "ldr_regs" : tactic => `(tactic|
  simp only [regs_loop, regs_item, regs_use, regs_copy, regs_drain] at *)

set_option hygiene false in
/-- Name the facts of a body's registers (`l…` loop, `i…` item, `b…` body), as numbers. -/
local macro "body_facts " h:term : tactic => `(tactic| (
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
local macro "run_body" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  repeat pcc_unroll_step [lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1,
    lNbS2,
    lHS1, lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin,
    lWinQ0, lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV, iWork, iBatch, iHead, iQPar,
    bKCol, bQRow, $ts,*])

set_option hygiene false in
/-- The peer-bit mask at `pc` of the address `sb + k`, as one step of the path. -/
local macro "peer_step" pc:term:max k:term:max "[" ts:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
  apply execPath_step rfl (execInstr_peer hpre hg (pc := $pc) (k := $k) rfl rfl
    (by simp [Assumptions.peerBitSites]) rfl
    (shard_code Cert.Shard0.shardCode_ok (by kernel_rfl)) ?hr (by omega))
  case hr => pcc_read_eval [$ts,*]; try wnorm
  try simp only [PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk]))

/-- Split a register-fact goal down to its groups and single registers. -/
syntax "post_splitV" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| post_splitV [$ts,*]) => `(tactic| first
    | with_reducible exact BodyRegs.mono hB rfl rfl (by frame_close)
    | with_reducible exact ItemRegs.mono hI rfl rfl (by frame_close)
    | with_reducible exact RingRegs.mono hR rfl rfl (by frame_close)
    | with_reducible exact Ring1Regs.mono hR1 rfl rfl (by frame_close)
    | with_reducible exact TripVRegs.mono hT rfl rfl rfl (by frame_close)
    | with_reducible exact DrainRegs.mono hD rfl (by frame_close)
    | (with_reducible refine BodyRegs.monoQ hB rfl (by frame_close) ?_; post_splitV [$ts,*])
    | (intro h; exact absurd h (by decide))
    | (refine ⟨?_, ?_⟩ <;> post_splitV [$ts,*])
    | ((try intro _); ldr_regs
       simp only [PTX.V5.Tactics.reduceToRegsOver, mapP, zero64, Nat.cast_zero,
         Int.ofNat_eq_natCast, $ts,*]
       first | done | rfl | wnorm))


set_option hygiene false in
/-- The concrete state after a path: the site's registers, the unchanged groups by their frames,
the others by evaluation. -/
local macro "ldr_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  (try clear hlb); (try clear hd)
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [SiteRegs]
  post_splitV [$ts,*]))

/-- Inv of a state moved within an item. -/
private theorem Inv.site {L : Launch} {g : Nat} {d : D} (s : Site) (hi : Inv L g d)
    (hit : s.inItem = true → d.i < T L g) (htr : s.inTrip = true → d.t + 2 ≤ n L)
    (hl : s.leadOnly = true → rank L g = 0)
    (ho : ∀ u j, (s = .elC u j ∨ s = .copy u j) → j.val < u.copies) :
    Inv L g { d with site := s } :=
  ⟨hi.s, hi.ph, hi.qp, hit, htr, hl, ho⟩

/-- `Inv` of a state moved to site `s` of the same item. -/
local macro "inv_site" hi:term:max : tactic => `(tactic| (
  refine Inv.site _ $hi ?_ ?_ ?_ ?_
  · intro _; exact ($hi).item rfl
  · intro h
    first | exact ($hi).trip rfl | (simp [Site.inTrip] at h; done)
  · intro h
    first | exact ($hi).lead rfl | (simp [Site.leadOnly] at h; done) | assumption
  · intro u j h
    rcases h with h | h <;> cases h <;> decide))

/-- The frame of a cleared register (an arrival's state destination). -/
private theorem frame_update {rs : List Nat} {d pc pc' : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {sub : Nat} {acc : List Value} {f : Option Fault}
    (h : rs.all (· != d) = true) :
    Frame rs ⟨pc, regs, cf, sub, acc, f⟩ ⟨pc', Function.update regs d none, cf, sub, acc, f⟩ :=
  fun r hr => Function.update_of_ne (by simpa using List.all_eq_true.mp h r hr) _ _

/-! ## Continuations in register-overlay form -/

private theorem next_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (f : Option Fault) :
    PTX.next ⟨pc, regs, cf, sub, acc, f⟩ = ⟨pc + 1, toRegsOver [] regs, cf, sub, acc, f⟩ := rfl

private theorem next_setReg_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
    (sub : Nat) (acc : List Value) (f : Option Fault) (r : Nat) (v : Value) :
    PTX.next (setReg ⟨pc, regs, cf, sub, acc, f⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, sub, acc, f⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem next_setReg2_over (pc : Nat) (regs : Nat → Option Value) (cf : Option Bool)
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
local macro "site_ctx" : tactic => `(tactic| (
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
local macro "src_lit" : tactic => `(tactic| (
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hS⟩ := ha
  dsimp only at hpc hsub hacc hflt; subst hpc hsub hacc hflt
  try simp only [next_setReg2_over, next_setReg_over, next_over]
  simp only [reduceSitePcV, Nat.reduceAdd]))

/-- The path to the next site and its concrete state, with the successor's invariant. -/
local macro "lands_go" inv:term : tactic => `(tactic| (
  apply Exists.intro; refine ⟨?_, ?_, $inv⟩))

set_option hygiene false in
/-- Run the path of a body site (`peer` steps by hand). -/
local macro "path_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [reduceLpV, Int.reduceNegSucc, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  run_body [$ts,*]))

/-- Run a path with the given register facts only. -/
local macro "path_exec" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [reduceLpV, Int.reduceNegSucc, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  repeat pcc_unroll_step [$ts,*]))

/-- The concrete state after a path. -/
local macro "path_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [PTX.V5.Tactics.reduceInsReg, Nat.reduceAdd]
  ldr_post [$ts,*]))

set_option hygiene false in
/-- An election site's firing, its successor by the elected lane and the source state. -/
local macro "elect_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨mk, inst, ld, hk, rfl⟩ := fires_elect_cont hf
  clear hf
  src_lit))

set_option hygiene false in
/-- A copy site's firing and the source state. -/
local macro "copy_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨rfl, _a, _sp, hk⟩ := fires_cp_cont hf
  clear hf
  src_lit))

set_option hygiene false in
/-- A poll site's firing and the source state. -/
local macro "wait_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨ok, rfl, _m, _q, _a, _sc, hk⟩ := fires_wait_cont hf
  clear hf
  src_lit))

set_option hygiene false in
/-- An arrival site's firing and the source state; its register facts still on `regs`. -/
local macro "arrive_pre" : tactic => `(tactic| (
  intro t e u ha hi hf
  site_ctx
  obtain ⟨rfl, _m, _x, _y, _r, _sc, hk⟩ := fires_arrive_cont hf
  clear hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hS⟩ := ha
  dsimp only at hpc hsub hacc hflt; subst hpc hsub hacc hflt))

set_option hygiene false in
/-- After an arrival: the continuation with the cleared register `r` as plain registers. -/
local macro "arrive_go" r:term:max : tactic => `(tactic| (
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
local macro "ktile" : tactic => `(tactic| (
  have hk7a := sub_ofNat (a := (n L + 4294967294) % 4294967296) (b := tt) (by omega) (by omega)
  have hk7b := shl_imm (x := (n L + 4294967294) % 4294967296 - tt) (v := 128 * (n L - 2 - tt))
    7 (by omega) (by simp; omega) (by omega)))

/-- The KV tile count under `Pre`. -/
private theorem shape_n (hpre : Pre P L mem0) : 1 ≤ n L ∧ n L ≤ 2 ^ 24 := by
  have := skOf_eq hpre; have := hpre.skPos; have := hpre.skRange
  unfold n sk; omega

/-- A path followed by a landing path. -/
private theorem lands_append {p1 p2 : List (Nat × Instr)} {d' : D} {u t1 : TState}
    (hx : execPath asms L g p1 u = some t1) (hl : Step.Lands (machine L g) p2 d' t1) :
    Step.Lands (machine L g) (p1 ++ p2) d' u := by
  obtain ⟨t2, hx2, ha, hi⟩ := hl
  exact ⟨t2, by rw [PTX.V5.Cert.execPath_append, hx, Option.bind_some, hx2], ha, hi⟩

/-- A firing whose continuation runs `p0` to a state from which a certified path lands. -/
private theorem post_via {d d' : D} {e : Event} {u t1 : TState} {p0 : List (Nat × Instr)}
    (hn : next L g d e = some (some d')) (hx : execPath asms L g p0 u = some t1)
    (hc : checkCodeTable kernel p0)
    (hr : ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path d' t1) :
    Step.Post (machine L g) d e u := by
  obtain ⟨path, ht, hl⟩ := hr
  exact .lands hn (Step.checkCodeTable_append hc ht) (lands_append hx hl)


/-! ## The schedule under `Pre` -/

private theorem G_eq (hpre : Pre P L mem0) : G L = P.clusters := by
  simp only [G, hpre.grid, hpre.cluster]
  omega

private theorem totOf_items (hpre : Pre P L mem0) : totOf L = P.items := by
  rw [totOf_eq hpre]; have := hpre.scheduleRange; omega

/-- Item `i` exists exactly when its index is below the item count. -/
private theorem lt_T_iff {i : Nat} (hpre : Pre P L mem0) :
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
private theorem workW_eq (hpre : Pre P L mem0) :
    ∀ i, cid L g + i * G L < 2 ^ 32 → workW L g i = BitVec.ofNat 64 (cid L g + i * G L)
  | 0, _ => by simp [workW]
  | i + 1, h => by
    have he : (i + 1) * G L = i * G L + G L := Nat.succ_mul i (G L)
    have hi : cid L g + i * G L < 2 ^ 32 := by omega
    rw [workW, workW_eq hpre i hi, GW, addW]
    apply BitVec.eq_of_toNat_eq
    simp [truncBits, BitVec.toNat_ofNat]
    omega

/-- The registers the item end writes before its branch. -/
private def itemEndWrites : List Nat :=
  [3908, 808, 809, 810, 811, 812, 813, 3911, 814, 815, 816, 817, 3909, 818, 3910]

/-- **The next item's registers**: the code's `add` of the cluster count and the two
`FastDivmod` splits. -/
private theorem run_itemEnd {L : Launch} {g i : Nat} {regs : Nat → Option Value}
    {cf : Option Bool}
    (h3908 : regs 3908 = some (.bits 32 (workW L g i))) (h361 : regs 361 = some (.bits 32 (GW L)))
    (h667 : regs 667 = some (b32 (nbMul L))) (h344 : regs 344 = some (.bits 32 (nbS1W L)))
    (h345 : regs 345 = some (.bits 32 (nbS2W L))) (h666 : regs 666 = some (b32 (nb L)))
    (h669 : regs 669 = some (b32 (hMul L))) (h348 : regs 348 = some (.bits 32 (hS1W L)))
    (h349 : regs 349 = some (.bits 32 (hS2W L))) (h668 : regs 668 = some (b32 (heads L))) :
    ∃ t', execPath asms L g (lp [450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461,
      462, 463, 464]) ⟨450, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 465 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ itemEndWrites → t'.regs r = regs r) ∧
      t'.regs 3911 = some (.bits 32 (mblkW L g (i + 1))) ∧
      t'.regs 3909 = some (.bits 32 (batchW L g (i + 1))) ∧
      t'.regs 3910 = some (.bits 32 (headW L g (i + 1))) ∧
      t'.regs 3908 = some (.bits 32 (workW L g (i + 1))) := by
  simp only [reduceLpV]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat pcc_unroll_step [h3908, h361, h667, h344, h345, h666, h669, h348, h349, h668]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [itemEndWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    have hbq : (some IType.u == some IType.s) = false := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold_w; try simp only [rd, PTX.V5.Core.truncBits_idem,
      ge_iff_le, hbq, Bool.false_eq_true, ↓reduceIte])

/-- The code's signed test of the item loop: the next item exists. -/
private theorem loop_iff (hpre : Pre P L mem0) (hg : g < L.threads) {i : Nat}
    (hit : i < T L g) :
    toSigned 32 (truncBits 32 (workW L g (i + 1))) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) ↔ i + 1 < T L g := by
  have hc := clusterOf_lt hpre hg
  have hsr := hpre.scheduleRange
  have htot := totOf_items hpre
  have hG := G_eq hpre
  have h0 := (lt_T_iff (g := g) hpre).mp hit
  have h1 := lt_T_iff (g := g) (i := i + 1) hpre
  have hw : cid L g + (i + 1) * G L < 2 ^ 31 := by
    have hc' : cid L g < P.clusters := hc
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [workW_eq hpre (i + 1) (by omega), truncBits_ofNat (by omega) (by omega),
    truncBits_ofNat (by omega) (by omega),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by omega) (by simpa using hw),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by omega) (by simp; omega), h1, htot]
  omega

private theorem land_itemEnd (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hit : d.i < T L g) (hs6 : d.s < 6) (hph : d.ph < 2) (hqp : d.qp < 2) (hpc : u.pc = 450)
    (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hI : ItemRegs L g d u) (hR : RingRegs d u) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path
      (afterUse.itemEndOf L g d) u := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hs6 hph hqp; subst hpc hsub hacc hf
  obtain ⟨⟨lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1, lNbS2, lHS1,
    lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin, lWinQ0,
    lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV⟩, iWork, iBatch, iHead, iQPar⟩ := id hI
  obtain ⟨rSl, rPa⟩ := id hR
  ldr_regs
  obtain ⟨t1, hx, h1pc, h1sub, h1acc, h1f, h1fr, h1Mblk, h1Batch, h1Head, h1Work⟩ :=
    run_itemEnd (cf := cf) iWork lGrid lNbMul lNbS1 lNbS2 lNb lHMul lHS1 lHS2 lHeads
  have e3903 := (h1fr 3903 (by decide)).trans lTot
  have e338 := (h1fr 338 (by decide)).trans lRank
  by_cases hlt : i + 1 < T L g
  · have hL := (loop_iff hpre hg hit).mpr hlt
    rw [show afterUse.itemEndOf L g ⟨site, i, tt, s, ph, qp⟩ = ⟨.head, i + 1, 0, s, ph, qp⟩ by
      simp [afterUse.itemEndOf, hlt]]
    refine ⟨lp [450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464] ++
      lp [465, 466, 248], Step.checkCodeTable_append (by lp_table) (by lp_table), ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, execPath_over rfl, hx, Option.bind_some]
      path_exec []
      pcc_unroll_run [e3903, e338, h1Work, h1pc, h1sub, h1acc, h1f, hL]
    · have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      any_goals rfl
      dsimp only [SiteRegs, ItemRegs, LoopRegs, RingRegs]
      ldr_regs
      simp only [PTX.V5.Tactics.reduceToRegsOver]
      and_intros
      all_goals first
        | exact (h1fr _ (by decide)).trans (by assumption)
        | assumption
        | wnorm
    · exact ⟨hs6, hph, hqp, fun _ => hlt, by simp [Site.inTrip], by simp [Site.leadOnly],
        by intro u j h; rcases h with h | h <;> cases h⟩
  · have hL : ¬ toSigned 32 (truncBits 32 (workW L g (i + 1))) <
        toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) :=
      fun h => hlt ((loop_iff hpre hg hit).mp h)
    rw [show afterUse.itemEndOf L g ⟨site, i, tt, s, ph, qp⟩ = ⟨.drain 0, i, tt, s, ph, qp⟩ by
      simp [afterUse.itemEndOf, hlt]]
    have e336 := (h1fr 336 (by decide)).trans lWarp
    have e337 := (h1fr 337 (by decide)).trans lSmem
    have e3913 := (h1fr 3913 (by decide)).trans rSl
    refine ⟨lp [450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464] ++
      lp [465, 466, 467, 468, 469, 470], Step.checkCodeTable_append (by lp_table) (by lp_table),
      ?_⟩
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, execPath_over rfl, hx, Option.bind_some]
      path_exec []
      pcc_unroll_run [e3903, e338, e336, e337, e3913, h1Work, h1pc, h1sub, h1acc, h1f, hL]
    · have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
      have hb := hpre.sharedRange
      unfold sharedBytes at hb
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      any_goals rfl
      dsimp only [SiteRegs, DrainRegs]
      ldr_regs
      simp only [PTX.V5.Tactics.reduceToRegsOver, sAfter, pAfter, Fin.isValue, Fin.val_zero]
      and_intros
      all_goals first
        | exact (h1fr _ (by decide)).trans (by assumption)
        | (intro _; exact (h1fr _ (by decide)).trans (by assumption))
        | wnorm
    · exact ⟨hs6, hph, hqp, nofun, by simp [Site.inTrip], by simp [Site.leadOnly],
        by intro u j h; rcases h with h | h <;> cases h⟩

private theorem pnext_lt {s p : Nat} (hp : p < 2) : pnext s p < 2 := by
  unfold pnext; split_ifs <;> omega

/-- The code's signed test `n < 2` of the KV tile count. -/
private theorem n_lt_iff (hpre : Pre P L mem0) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 (n L))) <
      toSigned 32 (truncBits 32 (BitVec.ofInt 64 2)) ↔ n L < 2 := by
  have hn := shape_n hpre
  have h2 : truncBits 32 (BitVec.ofInt 64 2) = BitVec.ofNat 64 2 := by decide
  rw [h2, truncBits_ofNat (n := n L) (by omega) (by omega)]
  unfold toSigned
  simp only [BitVec.toNat_ofNat]
  split_ifs <;> omega

set_option hygiene false in
/-- The run of `371 … 381` to the first trip's K wait, for one outcome `hw` of the wrap test. -/
local macro "v0k_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp; subst hpc hsub hacc hf
  ldr_regs
  body_facts hB
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hN := n_lt_iff hpre
  have hn2' : ¬ (n L < 2) := by omega
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  lands_go (⟨snext_lt hs1, pnext_lt hp1, hqp, fun _ => hit, fun _ => by omega,
    by simp [Site.leadOnly], by intro u j h; rcases h with h | h <;> cases h⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [r1S, r1P, hX, hD, hw, hN, hn2']
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [r1S, r1P, hw, hx0, hx1, snext, pnext]))

/-- The path from `371` to the first trip's K wait. -/
private abbrev pathV0K : List (Nat × Instr) :=
  lp [371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381]

private theorem land_v0k_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : 2 ≤ n L)
    (hw : s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    Step.Lands (machine L g) pathV0K ⟨.wait .k, d.i, 0, snext s1, pnext s1 p1, d.qp⟩ u := by
  v0k_body

private theorem land_v0k_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : 2 ≤ n L)
    (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    Step.Lands (machine L g) pathV0K ⟨.wait .k, d.i, 0, snext s1, pnext s1 p1, d.qp⟩ u := by
  v0k_body

set_option hygiene false in
/-- The run of `371 … 377` to the item's end, for one outcome `hw` of the wrap test. -/
local macro "v0e_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp; subst hpc hsub hacc hf
  have hI := hB.1
  ldr_regs
  body_facts hB
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hN := n_lt_iff hpre
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [execPath_over rfl]; dsimp only
    path_run [r1S, r1P, hX, hD, hw, hN, hn2]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · exact ItemRegs.mono hI rfl rfl (by frame_close)
  · refine ⟨?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, snext, pnext, hw, hx0, hx1,
        ↓reduceIte] <;> wnorm))

private abbrev pathV0E : List (Nat × Instr) := lp [371, 372, 373, 374, 375, 376, 377]

private theorem run_v0e_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : n L < 2)
    (hw : s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    ∃ t1, execPath asms L g pathV0E u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1 } t1 := by
  v0e_body

private theorem run_v0e_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (hn2 : n L < 2)
    (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 371) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (r1S : u.regs rQ1Slot = some (b32 s1))
    (r1P : u.regs rQ1Par = some (b32 p1)) :
    ∃ t1, execPath asms L g pathV0E u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1 } t1 := by
  v0e_body

/-- **After the item's last V tile** (from `371`): the first trip's K tile, or the item's end. -/
private theorem land_tailV0 (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hit : d.i < T L g) (hs6 : d.s < 6) (hph : d.ph < 2) (hqp : d.qp < 2) (hpc : u.pc = 371)
    (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (hR1 : Ring1Regs d u) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path (afterUse L g d .v0) u := by
  obtain ⟨r1S, r1P⟩ := hR1
  have hs1 := snext_lt hs6
  have hp1 := pnext_lt (s := d.s) hph
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only [afterUse]
  split_ifs with hn2
  · refine ⟨pathV0K, by lp_table, ?_⟩
    by_cases hw : snext s + 1 = 6
    · exact land_v0k_wrap hpre hit hqp hs1 hp1 hn2 hw hpc hsub hacc hf hB r1S r1P
    · exact land_v0k_step hpre hit hqp hs1 hp1 hn2 hw hpc hsub hacc hf hB r1S r1P
  · have hn2' : n L < 2 := by omega
    obtain ⟨t1, hx, h1pc, h1sub, h1acc, h1f, hI, hR⟩ :
        ∃ t1, execPath asms L g pathV0E u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none ∧
          ItemRegs L g ⟨site, i, tt, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 ∧
          RingRegs ⟨site, i, tt, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 := by
      by_cases hw : snext s + 1 = 6
      · exact run_v0e_wrap hpre hit hqp hs1 hp1 hn2' hw hpc hsub hacc hf hB r1S r1P
      · exact run_v0e_step hpre hit hqp hs1 hp1 hn2' hw hpc hsub hacc hf hB r1S r1P
    obtain ⟨p2, hc2, hl2⟩ := land_itemEnd hpre hg (d := ⟨site, i, tt, snext (snext s),
      pnext (snext s) (pnext s ph), qp⟩) hit (snext_lt hs1) (pnext_lt hp1) hqp h1pc h1sub h1acc
      h1f hI hR
    exact ⟨pathV0E ++ p2, Step.checkCodeTable_append (by lp_table) hc2, lands_append hx hl2⟩

private theorem step_wait_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.wait .v0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarWait_3 rfl (fun _ _ => rfl) ?_
  wait_pre
  obtain ⟨hB, hR1, x1, x2⟩ := hS
  obtain ⟨r1S, r1P⟩ := id hR1
  ldr_regs
  body_facts hB
  cases ok with
  | false =>
    refine .lands (d' := (⟨.wait .v0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
      (path := lp [352, 353]) (by lp_table) ?_
    lands_go hi
    · path_run [r1S, r1P, x1, x2]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1, x2]
  | true =>
    by_cases hr0 : rank L g = 0
    · have hd : decide (rank L g ≠ 0) = false := by simp [hr0]
      refine .lands (d' := (⟨.elA .v0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [352, 354]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [r1S, r1P, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [r1S, r1P, x1, x2]
    · have hd : decide (rank L g ≠ 0) = true := by simp [hr0]
      refine .lands (d' := (⟨.elC .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [352, 354]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [r1S, r1P, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [r1S, r1P, x1, x2]

private theorem step_elA_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elA .v0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_24 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR1, x1⟩ := hS
  obtain ⟨r1S, r1P⟩ := id hR1
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.arrive .v0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [356, 357, 358]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [r1S, r1P, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine .lands (d' := (⟨.elC .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [356, 357]) (by lp_table) ?_
    clear hl
    lands_go (by inv_site hi)
    · path_run [r1S, r1P, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1]

private theorem step_arrive_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.arrive .v0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarArrive_3 rfl (fun _ _ => rfl) ?_
  arrive_pre
  obtain ⟨hB, hR1, x1, -⟩ := hS
  replace hB := hB.mono (t' := ⟨0, Function.update regs 4087 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  replace hR1 := hR1.mono (t' := ⟨0, Function.update regs 4087 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  ldr_regs
  have x1' := upd_of (r := 4087) x1
  refine .lands (d' := (⟨.elC .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
    (path := lp []) (by lp_table) ?_
  arrive_go 4087
  lands_go (by inv_site hi)
  · rfl
  · path_post [x1']

private theorem step_elC_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.elC .v0 j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_25 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain rfl : j = 0 := Fin.ext (by
    have := hi.one .v0 j (.inl rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hR1, x1⟩ := hS
  obtain ⟨r1S, r1P⟩ := id hR1
  have hsn := snext_lt hs6
  have hit : i < T L g := hi.item rfl
  by_cases hl : laneOf L g = ld
  · ldr_regs
    body_facts hB
    have hlb : (laneOf L g == ld) = true := by simp [hl]
    have hS14 := shl_imm (x := snext s) (v := 16384 * snext s) 14 (by omega) (by simp; omega)
      (by omega)
    have w1 := win_off (c := ctaOf L g) (x := L.sharedBase + 0) (k := 16384 * snext s)
      (by omega) (by omega)
    refine .lands (d' := (⟨.copy .v0 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [361, 362, 363, 364, 365, 366, 367, 368, 369]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [r1S, r1P, x1, hlb]
      peer_step 365 (32 + 8 * snext s) [x1]
      run_body [r1S, r1P, x1, hlb, hS14, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [r1S, r1P, x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := afterUse L g ⟨.elC .v0 0, i, tt, s, ph, qp⟩ .v0)
      (by simp [next, hk, hl, afterCopy, UseK.copies]) (t1 := ?t1) ?hx (p0 := lp [361, 362])
      (by lp_table) ?hr
    clear hl
    case hx =>
      simp only [reduceLpV]
      repeat pcc_unroll_step [hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      exact land_tailV0 hpre hg hit hs6 hph hqp rfl rfl rfl rfl
        (hB.mono rfl rfl (by frame_close)) (hR1.mono rfl rfl (by frame_close))

private theorem step_copy_v0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.copy .v0 j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_6 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain rfl : j = 0 := Fin.ext (by
    have := hi.one .v0 j (.inr rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hR1, -⟩ := hS
  have hit : i < T L g := hi.item rfl
  obtain ⟨path, ht, hland⟩ := land_tailV0 hpre hg (d := ⟨.copy .v0 0, i, tt, s, ph, qp⟩)
    (u := ⟨371, toRegsOver [] regs, cf, 0, [], none⟩) hit hs6 hph hqp rfl rfl rfl rfl
    (hB.mono rfl rfl (by frame_close)) (hR1.mono rfl rfl (by frame_close))
  refine .lands (d' := afterUse L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ .v0)
    (by simp [next, hk, afterCopy, UseK.copies]) ht ?_
  exact hland

/-- **Before a trip's K copies** (from `391`): the K tile's row, barrier and destination. -/
private theorem land_kpre (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hd : d.site = .wait .k ∨ d.site = .elA .k ∨ d.site = .arrive .k) (hi : Inv L g d)
    (hpc : u.pc = 391) (hsub : u.sub = 0) (hacc : u.acc = []) (hf : u.fault = none)
    (hB : BodyRegs L g d u) (hR : RingRegs d u) (x1 : u.regs rTrip = some (b32 d.t))
    (x2 : u.regs rKBar = some (sb L (8 * d.s))) :
    Step.Lands (machine L g) (lp [391, 392, 393, 394, 395, 396])
      ⟨.elC .k 0, d.i, d.t, d.s, d.ph, d.qp⟩ u := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hd x1 x2; subst hpc hsub hacc hf
  have hs6 : s < 6 := hi.s
  have htr : tt + 2 ≤ n L := by rcases hd with rfl | rfl | rfl <;> exact hi.trip rfl
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  obtain ⟨rSl, rPa⟩ := id hR
  ldr_regs
  body_facts hB
  ktile
  lands_go (⟨hi.s, hi.ph, hi.qp, fun _ => hi.item (by rcases hd with rfl | rfl | rfl <;> rfl),
    fun _ => htr, by simp [Site.leadOnly],
    by intro u j h; (rcases h with h | h <;> cases h); decide⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [rSl, rPa, x1, x2, hk7a, hk7b]
    peer_step 396 (32 + 8 * s) [x2]
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [rSl, rPa, x1, x2]

private theorem step_wait_k (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.wait .k, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarWait_4 rfl (fun _ _ => rfl) ?_
  wait_pre
  obtain ⟨hB, hR, x1, x2, x3⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  cases ok with
  | false =>
    refine .lands (d' := (⟨.wait .k, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
      (path := lp [383, 384]) (by lp_table) ?_
    lands_go hi
    · path_run [rSl, rPa, x1, x2, x3]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3]
  | true =>
    by_cases hr0 : rank L g = 0
    · have hd : decide (rank L g ≠ 0) = false := by simp [hr0]
      refine .lands (d' := (⟨.elA .k, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [383, 385]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [rSl, rPa, x1, x2, x3, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [rSl, rPa, x1, x2, x3]
    · have hd : decide (rank L g ≠ 0) = true := by simp [hr0]
      refine post_via (d' := (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (t1 := ?t1) ?hx (p0 := lp [383, 385]) (by lp_table) ?hr
      case hx =>
        path_run [rSl, rPa, x1, x2, x3, hd]
        rw [PTX.V5.Cert.execPath_nil]
      case hr =>
        exact ⟨lp [391, 392, 393, 394, 395, 396], by lp_table,
          land_kpre hpre hg (.inl rfl) hi rfl rfl rfl rfl
          (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])⟩

private theorem step_elA_k (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elA .k, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_26 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR, x1, x2⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.arrive .k, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [387, 388, 389]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (t1 := ?t1) ?hx (p0 := lp [387, 388]) (by lp_table) ?hr
    clear hl
    case hx =>
      path_run [rSl, rPa, x1, x2, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      exact ⟨lp [391, 392, 393, 394, 395, 396], by lp_table,
        land_kpre hpre hg (.inr (.inl rfl)) hi rfl rfl rfl rfl
        (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
        (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
        (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])⟩

private theorem step_arrive_k (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.arrive .k, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarArrive_4 rfl (fun _ _ => rfl) ?_
  arrive_pre
  obtain ⟨hB, hR, x1, x2, -⟩ := hS
  have htr : tt + 2 ≤ n L := hi.trip rfl
  replace hB := hB.mono (t' := ⟨0, Function.update regs 4090 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  replace hR := hR.mono (t' := ⟨0, Function.update regs 4090 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  ldr_regs
  have x1' := upd_of (r := 4090) x1
  have x2' := upd_of (r := 4090) x2
  refine .lands (d' := (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
    (path := lp [391, 392, 393, 394, 395, 396]) (by lp_table) ?_
  arrive_go 4090
  ktile
  lands_go (by inv_site hi)
  · rw [execPath_over rfl]; dsimp only
    obtain ⟨rSl, rPa⟩ := id hR
    ldr_regs
    body_facts hB
    path_run [rSl, rPa, x1', x2', hk7a, hk7b]
    peer_step 396 (32 + 8 * s) [x2']
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [x1', x2']

private theorem step_elC_k_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elC .k 0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_27 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, x5, -⟩ := hS
  replace x5 := x5 rfl
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  have w1 := win_off (c := ctaOf L g) (x := L.sharedBase + 0) (k := 16384 * s) (by omega)
    (by omega)
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.copy .k 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [398, 399, 400, 401, 402, 403, 404]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, x3, x4, x5, hlb, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3, x4, x5]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine .lands (d' := (⟨.elC .k 1, i, tt, s, ph, qp⟩ : D))
      (by simp [next, hk, hl, afterCopy, UseK.copies]) (path := lp [398, 399, 400])
      (by lp_table) ?_
    clear hl
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, x3, x4, x5, hlb, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3, x4, x5]

set_option hygiene false in
/-- The run of `414 … 421` to the trip's V wait, for one outcome `hw` of the wrap test. -/
local macro "kv_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hs6 hph x1 x2 hd hw; subst hpc hsub hacc hf
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hn := shape_n hpre
  have hX := bump hs6
  have hD := bump_dec hs6
  have hx1 := xor_one hph
  have hx0 := xor_zero hph
  obtain ⟨rSl, rPa⟩ := id hR
  ldr_regs
  body_facts hB
  lands_go (⟨hi.s, hi.ph, hi.qp, fun _ => hi.item (by rcases hd with rfl | rfl <;> rfl),
    fun _ => hi.trip (by rcases hd with rfl | rfl <;> rfl), by simp [Site.leadOnly],
    by intro u j h; rcases h with h | h <;> cases h⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [rSl, rPa, x1, x2, hX, hD, hw]
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [rSl, rPa, x1, x2, hw, hx0, hx1, snext, pnext]))

private abbrev pathKV : List (Nat × Instr) := lp [414, 415, 416, 417, 418, 419, 420, 421]

private theorem land_kv_wrap (hpre : Pre P L mem0) {d : D} {u : TState}
    (hd : d.site = .elC .k 1 ∨ d.site = .copy .k 1) (hi : Inv L g d) (hs6 : d.s < 6)
    (hph : d.ph < 2) (hw : d.s + 1 = 6) (hpc : u.pc = 414) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u) (hR : RingRegs d u)
    (x1 : u.regs rTrip = some (b32 d.t))
    (x2 : u.regs rKTile = some (b32 (128 * (n L - 2 - d.t)))) :
    Step.Lands (machine L g) pathKV ⟨.wait .v, d.i, d.t, d.s, d.ph, d.qp⟩ u := by
  kv_body

private theorem land_kv_step (hpre : Pre P L mem0) {d : D} {u : TState}
    (hd : d.site = .elC .k 1 ∨ d.site = .copy .k 1) (hi : Inv L g d) (hs6 : d.s < 6)
    (hph : d.ph < 2) (hw : ¬ d.s + 1 = 6) (hpc : u.pc = 414) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u) (hR : RingRegs d u)
    (x1 : u.regs rTrip = some (b32 d.t))
    (x2 : u.regs rKTile = some (b32 (128 * (n L - 2 - d.t)))) :
    Step.Lands (machine L g) pathKV ⟨.wait .v, d.i, d.t, d.s, d.ph, d.qp⟩ u := by
  kv_body

private theorem step_elC_k_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elC .k 1, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_28 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, -, x5⟩ := hS
  replace x5 := x5 rfl
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.copy .k 1, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [407, 408, 409, 410, 411, 412]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [rSl, rPa, x1, x2, x3, x4, x5, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [rSl, rPa, x1, x2, x3, x4, x5]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := (⟨.wait .v, i, tt, s, ph, qp⟩ : D))
      (by simp [next, hk, hl, afterCopy, afterUse, UseK.copies]) (t1 := ?t1) ?hx
      (p0 := lp [407, 408]) (by lp_table) ?hr
    clear hl
    case hx =>
      path_run [rSl, rPa, x1, x2, x3, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      refine ⟨pathKV, by lp_table, ?_⟩
      by_cases hw : s + 1 = 6
      · exact land_kv_wrap hpre (.inl rfl) hi hs6 hph hw rfl rfl rfl rfl
          (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])
      · exact land_kv_step hpre (.inl rfl) hi hs6 hph hw rfl rfl rfl rfl
          (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])

private theorem step_copy_k_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.copy .k 0, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_7 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, x5, -⟩ := hS
  ldr_regs
  refine .lands (d' := (⟨.elC .k 1, i, tt, s, ph, qp⟩ : D))
    (by simp [next, hk, afterCopy, UseK.copies]) (path := lp []) (by lp_table) ?_
  lands_go (by inv_site hi)
  · rfl
  · path_post [x1, x2, x3, x4, x5]

private theorem step_copy_k_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.copy .k 1, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_8 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain ⟨hB, hR, x1, x2, x3, x4, -⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  have htr : tt + 2 ≤ n L := hi.trip rfl
  ldr_regs
  body_facts hB
  refine .lands (d' := (⟨.wait .v, i, tt, s, ph, qp⟩ : D))
    (by simp [next, hk, afterCopy, afterUse, UseK.copies]) (path := pathKV) (by lp_table) ?_
  by_cases hw : s + 1 = 6
  · exact land_kv_wrap hpre (.inr rfl) hi hs6 hph hw rfl rfl rfl rfl
      (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])
  · exact land_kv_step hpre (.inr rfl) hi hs6 hph hw rfl rfl rfl rfl
      (hB.mono rfl rfl (by frame_close)) (hR.mono rfl rfl (by frame_close))
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, x1])
      (by simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use, x2])

private theorem step_wait_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.wait .v, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarWait_5 rfl (fun _ _ => rfl) ?_
  wait_pre
  obtain ⟨hB, hT, x1, x2⟩ := hS
  obtain ⟨tT, tS, tP, tK⟩ := id hT
  ldr_regs
  body_facts hB
  cases ok with
  | false =>
    refine .lands (d' := (⟨.wait .v, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
      (path := lp [423, 424]) (by lp_table) ?_
    lands_go hi
    · path_run [tT, tS, tP, tK, x1, x2]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1, x2]
  | true =>
    by_cases hr0 : rank L g = 0
    · have hd : decide (rank L g ≠ 0) = false := by simp [hr0]
      refine .lands (d' := (⟨.elA .v, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [423, 425]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [tT, tS, tP, tK, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [x1, x2]
    · have hd : decide (rank L g ≠ 0) = true := by simp [hr0]
      refine .lands (d' := (⟨.elC .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hr0])
        (path := lp [423, 425]) (by lp_table) ?_
      lands_go (by inv_site hi)
      · path_run [tT, tS, tP, tK, x1, x2, hd]
        rw [PTX.V5.Cert.execPath_nil]
      · path_post [x1, x2]

private theorem step_elA_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.elA .v, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_29 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain ⟨hB, hT, x1⟩ := hS
  obtain ⟨tT, tS, tP, tK⟩ := id hT
  ldr_regs
  body_facts hB
  by_cases hl : laneOf L g = ld
  · have hlb : (laneOf L g == ld) = true := by simp [hl]
    refine .lands (d' := (⟨.arrive .v, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [427, 428, 429]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [tT, tS, tP, tK, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine .lands (d' := (⟨.elC .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [427, 428]) (by lp_table) ?_
    clear hl
    lands_go (by inv_site hi)
    · path_run [tT, tS, tP, tK, x1, hlb]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1]

private theorem step_arrive_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.arrive .v, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_mbarArrive_5 rfl (fun _ _ => rfl) ?_
  arrive_pre
  obtain ⟨hB, hT, x1, -⟩ := hS
  replace hB := hB.mono (t' := ⟨0, Function.update regs 4095 none, cf, 0, [], none⟩) rfl rfl
    (frame_update (by decide +kernel))
  replace hT := hT.mono (t' := ⟨0, Function.update regs 4095 none, cf, 0, [], none⟩) rfl rfl
    rfl (frame_update (by decide +kernel))
  ldr_regs
  have x1' := upd_of (r := 4095) x1
  refine .lands (d' := (⟨.elC .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
    (path := lp []) (by lp_table) ?_
  arrive_go 4095
  lands_go (by inv_site hi)
  · rfl
  · path_post [x1']

/-- The code's `add 1` of a word, and its equality test. -/
private theorem bumpN {t : Nat} (h : t + 1 < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 t) + truncBits 32 (BitVec.ofInt 64 1)) =
      BitVec.ofNat 64 (t + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem eqN_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (((truncBits 32 (BitVec.ofNat 64 a)).toNat : Int) =
      ((truncBits 32 (BitVec.ofNat 64 b)).toNat : Int)) ↔ a = b := by
  simp [truncBits, BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- The run of `442 … 449, 379 … 381` to the next trip's K wait, for one outcome `hw`. -/
local macro "vk_body" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp htr hnx tT; subst hpc hsub hacc hf
  ldr_regs
  body_facts hB
  have hn := shape_n hpre
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hT1 := bumpN (t := tt) (by omega)
  have hE := eqN_iff (a := tt + 1) (b := n L - 1) (by omega) (by omega)
  have hne : ¬ (tt + 1 = n L - 1) := by omega
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  lands_go (⟨snext_lt hs1, pnext_lt hp1, hqp, fun _ => hit, fun _ => by dsimp only; omega,
    by simp [Site.leadOnly], by intro u j h; rcases h with h | h <;> cases h⟩)
  · rw [execPath_over rfl]; dsimp only
    path_run [tT, tS, tP, hX, hD, hw, hT1, hE, hne, ne_eq, $ts,*]
    rw [PTX.V5.Cert.execPath_nil]
  · path_post [hw, hx0, hx1, snext, pnext]))

/-- The path from `442` to the next trip's K wait. -/
private abbrev pathVK : List (Nat × Instr) :=
  lp [442, 443, 444, 445, 446, 447, 448, 449, 379, 380, 381]

private theorem land_vk_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : d.t + 1 + 1 < n L) (hw : s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    Step.Lands (machine L g) pathVK ⟨.wait .k, d.i, d.t + 1, snext s1, pnext s1 p1, d.qp⟩ u := by
  have h66 : truncBits 32 (BitVec.ofNat 64 6) = truncBits 32 (BitVec.ofInt 64 6) := by decide
  have hz3 : (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofInt 64 0) <<< (truncBits 32 (BitVec.ofInt 64 3)).toNat))
      = BitVec.ofNat 64 0 := by decide
  vk_body [h66, hz3]

private theorem land_vk_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : d.t + 1 + 1 < n L) (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    Step.Lands (machine L g) pathVK ⟨.wait .k, d.i, d.t + 1, snext s1, pnext s1 p1, d.qp⟩ u := by
  vk_body []

set_option hygiene false in
/-- The run of `442 … 449` to the item's end, for one outcome `hw` of the wrap test. -/
local macro "ve_body" : tactic => `(tactic| (
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hsub hacc hf hit hqp htr hnx tT; subst hpc hsub hacc hf
  have hI := hB.1
  ldr_regs
  body_facts hB
  have hn := shape_n hpre
  have hX := bump hs1
  have hD := bump_dec hs1
  have hx1 := xor_one hp1
  have hx0 := xor_zero hp1
  have hT1 := bumpN (t := tt) (by omega)
  have hE := eqN_iff (a := tt + 1) (b := n L - 1) (by omega) (by omega)
  have hne : tt + 1 = n L - 1 := by omega
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [execPath_over rfl]; dsimp only
    path_run [tT, tS, tP, hX, hD, hw, hT1, hE, hne, ne_eq]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · exact ItemRegs.mono hI rfl rfl (by frame_close)
  · refine ⟨?_, ?_⟩ <;>
      simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, snext, pnext, hw, hx0, hx1,
        ↓reduceIte] <;> wnorm))

private abbrev pathVE : List (Nat × Instr) := lp [442, 443, 444, 445, 446, 447, 448, 449]

private theorem run_ve_wrap (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : ¬ d.t + 1 + 1 < n L) (hw : s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    ∃ t1, execPath asms L g pathVE u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 := by
  ve_body

private theorem run_ve_step (hpre : Pre P L mem0) {d : D} {u : TState} {s1 p1 : Nat}
    (hit : d.i < T L g) (hqp : d.qp < 2) (hs1 : s1 < 6) (hp1 : p1 < 2) (htr : d.t + 2 ≤ n L)
    (hnx : ¬ d.t + 1 + 1 < n L) (hw : ¬ s1 + 1 = 6) (hpc : u.pc = 442) (hsub : u.sub = 0)
    (hacc : u.acc = []) (hf : u.fault = none) (hB : BodyRegs L g d u)
    (tT : u.regs rTrip = some (b32 d.t)) (tS : u.regs rVSlot = some (b32 s1))
    (tP : u.regs rVPar = some (b32 p1)) :
    ∃ t1, execPath asms L g pathVE u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.fault = none ∧ ItemRegs L g { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 ∧
      RingRegs { d with s := snext s1, ph := pnext s1 p1, t := d.t + 1 } t1 := by
  ve_body

/-- **After a trip's V tile** (from `442`): the next trip's K tile, or the item's end. -/
private theorem land_tailV (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    (hit : d.i < T L g) (hs6 : d.s < 6) (hph : d.ph < 2) (hqp : d.qp < 2)
    (htr : d.t + 2 ≤ n L) (hpc : u.pc = 442) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hf : u.fault = none) (hB : BodyRegs L g d u) (hT : TripVRegs L d u) :
    ∃ path, checkCodeTable kernel path ∧ Step.Lands (machine L g) path (afterUse L g d .v) u := by
  obtain ⟨tT, tS, tP, -⟩ := hT
  have hs1 := snext_lt hs6
  have hp1 := pnext_lt (s := d.s) hph
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only [afterUse]
  split_ifs with hnx
  · refine ⟨pathVK, by lp_table, ?_⟩
    by_cases hw : snext s + 1 = 6
    · exact land_vk_wrap hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
    · exact land_vk_step hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
  · obtain ⟨t1, hx, h1pc, h1sub, h1acc, h1f, hI, hR⟩ :
        ∃ t1, execPath asms L g pathVE u = some t1 ∧ t1.pc = 450 ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none ∧
          ItemRegs L g ⟨site, i, tt + 1, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 ∧
          RingRegs ⟨site, i, tt + 1, snext (snext s), pnext (snext s) (pnext s ph), qp⟩ t1 := by
      by_cases hw : snext s + 1 = 6
      · exact run_ve_wrap hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
      · exact run_ve_step hpre hit hqp hs1 hp1 htr hnx hw hpc hsub hacc hf hB tT tS tP
    obtain ⟨p2, hc2, hl2⟩ := land_itemEnd hpre hg (d := ⟨site, i, tt + 1, snext (snext s),
      pnext (snext s) (pnext s ph), qp⟩) hit (snext_lt hs1) (pnext_lt hp1) hqp h1pc h1sub h1acc
      h1f hI hR
    exact ⟨pathVE ++ p2, Step.checkCodeTable_append (by lp_table) hc2, lands_append hx hl2⟩

private theorem step_elC_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.elC .v j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_elect_30 rfl (fun _ _ => rfl) ?_
  elect_pre
  obtain rfl : j = 0 :=
    Fin.ext (by have := hi.one .v j (.inl rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hT, x1⟩ := hS
  obtain ⟨tT, tS, tP, tK⟩ := id hT
  have hsn := snext_lt hs6
  have hit : i < T L g := hi.item rfl
  have htr : tt + 2 ≤ n L := hi.trip rfl
  by_cases hl : laneOf L g = ld
  · ldr_regs
    body_facts hB
    have hlb : (laneOf L g == ld) = true := by simp [hl]
    have hS14 := shl_imm (x := snext s) (v := 16384 * snext s) 14 (by omega) (by simp; omega)
      (by omega)
    have w1 := win_off (c := ctaOf L g) (x := L.sharedBase + 0) (k := 16384 * snext s)
      (by omega) (by omega)
    refine .lands (d' := (⟨.copy .v 0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk, hl])
      (path := lp [432, 433, 434, 435, 436, 437, 438, 439, 440]) (by lp_table) ?_
    lands_go (by inv_site hi)
    · path_run [tT, tS, tP, tK, x1, hlb]
      peer_step 436 (32 + 8 * snext s) [x1]
      run_body [tT, tS, tP, tK, x1, hlb, hS14, win, w1]
      rw [PTX.V5.Cert.execPath_nil]
    · path_post [x1]
  · have hlb : (laneOf L g == ld) = false := beq_false_of_ne hl
    refine post_via (d' := afterUse L g ⟨.elC .v 0, i, tt, s, ph, qp⟩ .v)
      (by simp [next, hk, hl, afterCopy, UseK.copies]) (t1 := ?t1) ?hx (p0 := lp [432, 433])
      (by lp_table) ?hr
    clear hl
    case hx =>
      simp only [reduceLpV]
      repeat pcc_unroll_step [hlb]
      rw [PTX.V5.Cert.execPath_nil]
    case hr =>
      exact land_tailV hpre hg hit hs6 hph hqp htr rfl rfl rfl rfl
        (hB.mono rfl rfl (by frame_close)) (hT.mono rfl rfl rfl (by frame_close))

private theorem step_copy_v (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) (j : Fin 2) :
    (machine L g).StepAt (⟨.copy .v j, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_bulkCopy_9 rfl (fun _ _ => rfl) ?_
  copy_pre
  obtain rfl : j = 0 :=
    Fin.ext (by have := hi.one .v j (.inr rfl); simp [UseK.copies] at this; omega)
  obtain ⟨hB, hT, -⟩ := hS
  have hit : i < T L g := hi.item rfl
  have htr : tt + 2 ≤ n L := hi.trip rfl
  obtain ⟨path, ht, hland⟩ := land_tailV hpre hg (d := ⟨.copy .v 0, i, tt, s, ph, qp⟩)
    (u := ⟨442, toRegsOver [] regs, cf, 0, [], none⟩) hit hs6 hph hqp htr rfl rfl rfl rfl
    (hB.mono rfl rfl (by frame_close)) (hT.mono rfl rfl rfl (by frame_close))
  exact .lands (d' := afterUse L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ .v)
    (by simp [next, hk, afterCopy, UseK.copies]) ht hland

private theorem step_exit (i tt s ph qp : Nat) :
    (machine L g).StepAt (⟨.exit, i, tt, s, ph, qp⟩ : D) :=
  stepAt_exit Cert.Shard9.code_exit_0 (.inl rfl) (fun _ _ => rfl)

/-- The code's parity of the broadcast rank (`shr`, `add`, `and -2`, `sub`). -/
private theorem rank_par {r : Nat} (hr : r < 2) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 r) - truncBits 32 (truncBits 32
      (truncBits 32 (BitVec.ofNat 64 r) + truncBits 32 (if 32 ≤ (truncBits 32
        (BitVec.ofInt 64 31)).toNat then 0 else truncBits 32 (BitVec.ofNat 64 r) >>>
          (truncBits 32 (BitVec.ofInt 64 31)).toNat)) &&& truncBits 32 (BitVec.ofInt 64 (-2)))) =
      BitVec.ofNat 64 r := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide +kernel

/-- The rank's part of the query row: `shl 7`. -/
private theorem shlW_rank {r : Nat} (hr : r < 2) :
    shlW (BitVec.ofNat 64 r) (BitVec.ofInt 64 7) = BitVec.ofNat 64 (128 * r) := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> decide +kernel

private theorem step_head (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.head, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_shfl_4 rfl (fun _ _ => rfl) ?_
  intro t e u ha hi hf
  site_ctx
  obtain ⟨_m, _av, _bv, _cv, recv, _ok, hk, rfl⟩ := fires_shfl_cont hf
  clear hf
  src_lit
  obtain ⟨hI, x1, hR⟩ := hS
  obtain ⟨rSl, rPa⟩ := id hR
  obtain ⟨⟨lWarp, lSmem, lRank, lTot, lNotLead, lNb, lNbMul, lHeads, lHMul, lNbS1, lNbS2, lHS1,
    lHS2, lN, lNm1, lKLast, lNm2, lQFull0, lQFull1L, lQFull1, lQEmpty0, lQEmpty1, lWin, lWinQ0,
    lWinQ1, lWinQ2, lWinQ3, lGrid, lMapK, lMapQ, lMapV⟩, iWork, iBatch, iHead, iQPar⟩ := id hI
  ldr_regs
  cases recv with
  | bits w v =>
    by_cases hv : v = BitVec.ofNat 64 (rank L g)
    · subst hv
      refine .lands (d' := (⟨.wait .k0, i, tt, s, ph, qp⟩ : D)) (by simp [next, hk])
        (path := lp [250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260]) (by lp_table) ?_
      have hP := rank_par hrk
      have h6 := shl_imm (x := rank L g) (v := 64 * rank L g) 6 (by omega) (by simp; omega)
        (by omega)
      have h7 := shl_imm (x := rank L g) (v := 128 * rank L g) 7 (by omega) (by simp; omega)
        (by omega)
      lands_go (by inv_site hi)
      · path_exec [x1, rSl, rPa, lSmem, hP, h6, h7]
        rw [PTX.V5.Cert.execPath_nil]
      · refine ⟨rfl, rfl, rfl, rfl, ⟨ItemRegs.mono hI rfl rfl (by frame_close), ?_, ?_⟩,
          RingRegs.mono hR rfl rfl (by frame_close), ?_, ?_⟩
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item]
          rfl
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_item, qRowW, shlW_rank hrk]
          simp only [addW, shlW, ge_iff_le]
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use]
          wnorm
        · simp only [PTX.V5.Tactics.reduceToRegsOver, regs_use]
          wnorm
    · exact .stop (by simp [next, hk, hv])
  | _ => exact .stop (by simp [next, hk])

/-- The registers the start's first split writes. -/
private def startAWrites : List Nat :=
  [344, 345, 724, 725, 726, 727, 346, 347, 348, 349, 728, 729, 730, 731, 3909]

/-- **The first item's coordinates**: the `FastDivmod` splits of the cluster index. -/
private theorem run_startA {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (h309 : regs 309 = some (.bits 16 (BitVec.ofNat 64 (nbS1 L))))
    (h310 : regs 310 = some (.bits 16 (BitVec.ofNat 64 (nbS2 L))))
    (h311 : regs 311 = some (.bits 16 (BitVec.ofNat 64 (hS1 L))))
    (h312 : regs 312 = some (.bits 16 (BitVec.ofNat 64 (hS2 L))))
    (h667 : regs 667 = some (b32 (nbMul L))) (h3936 : regs 3936 = some (b32 (cid L g)))
    (h666 : regs 666 = some (b32 (nb L))) (h669 : regs 669 = some (b32 (hMul L))) :
    ∃ t', execPath asms L g (lp [195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206,
      207, 208, 209]) ⟨195, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 210 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startAWrites → t'.regs r = regs r) ∧
      t'.regs 344 = some (.bits 32 (nbS1W L)) ∧ t'.regs 345 = some (.bits 32 (nbS2W L)) ∧
      t'.regs 348 = some (.bits 32 (hS1W L)) ∧ t'.regs 349 = some (.bits 32 (hS2W L)) ∧
      t'.regs 346 = some (.bits 32 (qbW L g 0)) ∧
      t'.regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))) ∧
      t'.regs 3909 = some (.bits 32 (batchW L g 0)) := by
  simp only [reduceLpV]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat pcc_unroll_step [h309, h310, h311, h312, h667, h3936, h666, h669]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startAWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    have hbq : (some IType.u == some IType.s) = false := rfl
    have hp : ((2 : Int) ^ (32 : Nat)) = pow32 := rfl
    simp only [hp]
    dsimp only [qbW, batchW, quotW, workW]
    rw [mulHiW_comm (BitVec.ofNat 64 (cid L g))]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [nbS1W, nbS2W, hS1W, hS2W, cvtW, quotW, remW, addW, subW, mulLoW, mulHiW,
         shrW, rd]
       try simp only [PTX.V5.Core.truncBits_idem, ge_iff_le, hbq, Bool.false_eq_true,
         ↓reduceIte])

private theorem land_shift (x a b : Nat) :
    x &&& (2 ^ a * (2 ^ b - 1)) = x / 2 ^ a % 2 ^ b * 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 2 ^ a * (2 ^ b - 1) = (2 ^ b - 1) <<< a by
      rw [Nat.shiftLeft_eq, Nat.mul_comm],
    show x / 2 ^ a % 2 ^ b * 2 ^ a = (x / 2 ^ a % 2 ^ b) <<< a by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h : a ≤ i
  · have e : a + (i - a) = i := by omega
    simp [h, e, Bool.and_comm]
  · simp [h]

private theorem andNeg128 (x : Nat) : x &&& 4294967168 = x / 128 % 33554432 * 128 :=
  land_shift x 7 25

private theorem sk_signed {S : Nat} (h : S < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 S)) = S := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]

/-- The sign correction of the code's signed division of a non-negative `sk` by `128`. -/
private theorem ceil_inner {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 25)).toNat then 0
        else truncBits 32 (BitVec.ofInt 64 (↑S / 2 ^ min (truncBits 32 (BitVec.ofInt 64 31)).toNat
          32)) >>> (truncBits 32 (BitVec.ofInt 64 25)).toNat)) = BitVec.ofNat 64 S := by
  have h25 : (truncBits 32 (BitVec.ofInt 64 25)).toNat = 25 := by decide
  have h31 : (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 := by decide
  have h0 : (S : Int) / 2 ^ min 31 32 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by simp; omega)
  rw [h25, h31, h0]
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.reduceLeDiff, ↓reduceIte]
  simp
  omega

/-- The code's signed division of a non-negative `sk` by `128`. -/
private theorem sdiv128 {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (BitVec.ofInt 64 (↑S / 2 ^ min (truncBits 32 (BitVec.ofInt 64 7)).toNat 32)) =
      BitVec.ofNat 64 (S / 128) := by
  have h7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by decide
  rw [h7]
  have e : ((S : Int) / 2 ^ min 7 32) = ((S / 128 : Nat) : Int) := by
    rw [show min 7 32 = 7 from rfl]; omega
  rw [e, PTX.V5.Arith.truncBits_ofInt (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- The rounding test of the ceiling: `sk` is not a multiple of `128`. -/
private theorem round_eq {S : Nat} (hS : S < 2 ^ 31) :
    (((truncBits 32 (BitVec.ofNat 64 S)).toNat : Int) =
      ((truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) &&&
        truncBits 32 (BitVec.ofInt 64 (-128)))).toNat :
        Int)) ↔ S % 128 = 0 := by
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.reducePow, Int.reduceNeg]
  simp only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt, andNeg128]
  omega

private theorem sign_pos {S : Nat} :
    toSigned 32 (truncBits 32 (BitVec.ofInt 64 (-1))) < (S : Int) := by
  have : toSigned 32 (truncBits 32 (BitVec.ofInt 64 (-1))) = -1 := by decide
  rw [this]; omega

/-- The registers the start's ceiling writes. -/
private def startBWrites : List Nat := [732, 733, 734, 735, 736, 48, 49, 50, 737, 350]

set_option hygiene false in
/-- The start's ceiling `⌈sk / 128⌉`, for one outcome `hm` of the rounding test. -/
local macro "startB_body" : tactic => `(tactic| (
  have h1 := sk_signed hS
  have h2 := ceil_inner hS
  have h3 := sdiv128 hS
  have h4 := round_eq hS
  have h5 := sign_pos (S := S)
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h665, h1, h2, h3, h4, h5, hm, ne_eq, decide_true, decide_false, Bool.true_and,
      not_true_eq_false, not_false_eq_true]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startBWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    wnorm))

/-- The path of the start's ceiling. -/
private abbrev pathStartB : List (Nat × Instr) :=
  lp [210, 211, 212, 213, 214, 215, 216, 217, 218, 219]

private theorem run_startB_mul {L : Launch} {g S : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} (hS : S < 2 ^ 31) (hm : S % 128 = 0) (h665 : regs 665 = some (b32 S)) :
    ∃ t', execPath asms L g pathStartB ⟨210, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 220 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startBWrites → t'.regs r = regs r) ∧
      t'.regs 350 = some (b32 ((S + 127) / 128)) := by
  startB_body

private theorem run_startB_rem {L : Launch} {g S : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} (hS : S < 2 ^ 31) (hm : ¬ S % 128 = 0) (h665 : regs 665 = some (b32 S)) :
    ∃ t', execPath asms L g pathStartB ⟨210, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 220 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startBWrites → t'.regs r = regs r) ∧
      t'.regs 350 = some (b32 ((S + 127) / 128)) := by
  startB_body

/-- The code's `add -1` of a positive word. -/
private theorem dec1 {x : Nat} (h1 : 1 ≤ x) (h2 : x < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) + truncBits 32 (BitVec.ofInt 64 (-1))) =
      BitVec.ofNat 64 (x - 1) := by
  have h1' : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 := by decide
  rw [truncBits_ofNat (n := x) h2 (by omega), h1', BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [PTX.V5.Arith.truncBits_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The code's signed test at the start: the cluster has no item. -/
private theorem start_iff (hpre : Pre P L mem0) (hg : g < L.threads) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) ≤
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (cid L g))) ↔ T L g = 0 := by
  have hc := clusterOf_lt hpre hg
  have hsr := hpre.scheduleRange
  have htot := totOf_items hpre
  have h0 := lt_T_iff (g := g) (i := 0) hpre
  have hc' : cid L g < P.clusters := hc
  rw [sk_signed (by omega), sk_signed (by omega), htot]
  rw [Nat.zero_mul, Nat.add_zero] at h0
  omega

/-- The registers the start's constants write. -/
private def startCWrites : List Nat := [351, 352, 353, 830, 354, 355, 51, 3913, 3915, 3914]

private theorem run_startC (hpre : Pre P L mem0) (hg : g < L.threads) {regs : Nat → Option Value}
    {cf : Option Bool} (h350 : regs 350 = some (b32 (n L))) (h337 : regs 337 = some (sb L 0))
    (h3936 : regs 3936 = some (b32 (cid L g))) (h3903 : regs 3903 = some (b32 (totOf L))) :
    ∃ t', execPath asms L g (lp [220, 221, 222, 223, 224, 225, 226, 227, 228, 229])
      ⟨220, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 230 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startCWrites → t'.regs r = regs r) ∧
      t'.regs 351 = some (b32 (n L - 1)) ∧ t'.regs 352 = some (b32 (128 * (n L - 1))) ∧
      t'.regs 353 = some (peerV L g 0) ∧ t'.regs 830 = some (sb L 24) ∧
      t'.regs 354 = some (sb L 8) ∧ t'.regs 355 = some (peerV L g 8) ∧
      t'.regs 51 = some (.pred (decide (T L g = 0))) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3915 = some (b32 1) ∧ t'.regs 3914 = some (b32 1) := by
  have hn := shape_n hpre
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hd := dec1 (x := n L) (by omega) (by omega)
  have h7 := shl_imm (x := n L - 1) (v := 128 * (n L - 1)) 7 (by omega) (by simp; omega)
    (by omega)
  have hS := start_iff hpre hg
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h350, h337, h3936, h3903, hd, h7]
    peer_step 222 0 [h337]
    path_exec [h350, h337, h3936, h3903, hd, h7]
    peer_step 225 8 [h337]
    path_exec [h350, h337, h3936, h3903, hd, h7]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startCWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver, hS]
    and_intros
    all_goals first | rfl | wnorm

/-- The registers the first item's start writes: the windows, then the item's registers. -/
private def startD1Writes : List Nat := [4069, 4070, 4071, 356, 357, 358, 359, 360]
private def startD2Writes : List Nat := [361, 362, 738, 3910, 3911, 3913, 3914, 3908, 3915, 52]

/-- The CTA's window and the Q destinations in it. -/
private theorem run_startD1 (hpre : Pre P L mem0) (hg : g < L.threads)
    {regs : Nat → Option Value} {cf : Option Bool} (h51 : regs 51 = some (.pred false))
    (h337 : regs 337 = some (sb L 0)) :
    ∃ t', execPath asms L g (lp [230, 231, 232, 233, 234, 235, 236, 237, 238])
      ⟨230, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 239 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startD1Writes → t'.regs r = regs r) ∧
      t'.regs 356 = some (win L g 0) ∧ t'.regs 357 = some (win L g 68608) ∧
      t'.regs 358 = some (win L g 84992) ∧ t'.regs 359 = some (win L g 101376) ∧
      t'.regs 360 = some (win L g 117760) := by
  have hcta : g / L.block < L.grid := cta_lt hg
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hsb : L.sharedBase < 2 ^ 32 := by omega
  have h4069 : truncBits 64 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 0))) =
      BitVec.ofNat 64 L.sharedBase := by
    rw [Nat.add_zero, truncBits_ofNat hsb (by omega), truncBits_ofNat (by omega) (by omega)]
  have hsbn : (BitVec.ofNat 64 L.sharedBase).toNat = L.sharedBase := by simp; omega
  have h64 : truncBits 64 (BitVec.ofNat 64 L.sharedBase) = BitVec.ofNat 64 L.sharedBase :=
    truncBits_ofNat (by omega) (by omega)
  have w1 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 68608) 68608
    (by omega) (by simp) (by omega)
  have w2 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 84992) 84992
    (by omega) (by simp) (by omega)
  have w3 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 101376) 101376
    (by omega) (by simp) (by omega)
  have w4 := win_imm (c := g / L.block) (x := L.sharedBase) (v := L.sharedBase + 117760) 117760
    (by omega) (by simp) (by omega)
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h51, h337, hg, hcta, hsb, readSharedAddress, h4069, hsbn, h64, or_true, true_or,
      and_self, and_true, Bool.false_and, Bool.true_and, w1, w2, w3, w4]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startD1Writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver]
    and_intros
    all_goals wnorm

/-- The code's `add -2` of a word. -/
private theorem dec2 {x : Nat} (h2 : x < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 x) + truncBits 32 (BitVec.ofInt 64 (-2))) =
      BitVec.ofNat 64 ((x + 4294967294) % 4294967296) := by
  have h2' : truncBits 32 (BitVec.ofInt 64 (-2)) = BitVec.ofNat 64 4294967294 := by decide
  rw [truncBits_ofNat (n := x) h2 (by omega), h2', BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [PTX.V5.Arith.truncBits_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The first item's registers. -/
private theorem run_startD2 (hpre : Pre P L mem0) {regs : Nat → Option Value}
    {cf : Option Bool}
    (h350 : regs 350 = some (b32 (n L))) (h3909 : regs 3909 = some (.bits 32 (batchW L g 0)))
    (h668 : regs 668 = some (b32 (heads L))) (h346 : regs 346 = some (.bits 32 (qbW L g 0)))
    (h3936 : regs 3936 = some (b32 (cid L g)))
    (h347 : regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))))
    (h338 : regs 338 = some (b32 (rank L g))) :
    ∃ t', execPath asms L g (lp [239, 240, 241, 242, 243, 244, 245, 246, 247, 248])
      ⟨239, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 249 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startD2Writes → t'.regs r = regs r) ∧
      t'.regs 361 = some (.bits 32 (GW L)) ∧
      t'.regs 362 = some (b32 ((n L + 4294967294) % 4294967296)) ∧
      t'.regs 3910 = some (.bits 32 (headW L g 0)) ∧
      t'.regs 3911 = some (.bits 32 (mblkW L g 0)) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3914 = some (b32 1) ∧ t'.regs 3908 = some (.bits 32 (workW L g 0)) ∧
      t'.regs 3915 = some (b32 1) ∧
      t'.regs 52 = some (.pred (decide (rank L g ≠ 0))) := by
  have hn := shape_n hpre
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hd := dec2 (x := n L) (by omega)
  have hG : (L.nclusteridOf (g / L.block)).get Dim.x = G L := by
    simp [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1, Dim3.get, G]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · path_exec [h350, h3909, h668, h346, h3936, h347, h338, hd]
    rw [PTX.V5.Cert.execPath_nil]
  all_goals try rfl
  · intro r hr
    simp only [startD2Writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [toRegsOver, hr, beq_iff_eq, ↓reduceIte]
  · simp only [PTX.V5.Tactics.reduceToRegsOver, hG]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [GW]
    · wnorm
    · simp only [headW, remW, subW, mulLoW, rd, PTX.V5.Core.truncBits_idem]
    · simp only [mblkW, remW, subW, mulLoW, rd, workW, PTX.V5.Core.truncBits_idem]
    · wnorm
    · wnorm
    · simp only [workW]
    · wnorm
    · wnorm

private theorem run_startD (hpre : Pre P L mem0) (hg : g < L.threads) {regs : Nat → Option Value}
    {cf : Option Bool} (h51 : regs 51 = some (.pred false)) (h337 : regs 337 = some (sb L 0))
    (h350 : regs 350 = some (b32 (n L))) (h3909 : regs 3909 = some (.bits 32 (batchW L g 0)))
    (h668 : regs 668 = some (b32 (heads L))) (h346 : regs 346 = some (.bits 32 (qbW L g 0)))
    (h3936 : regs 3936 = some (b32 (cid L g)))
    (h347 : regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))))
    (h338 : regs 338 = some (b32 (rank L g))) :
    ∃ t', execPath asms L g (lp [230, 231, 232, 233, 234, 235, 236, 237, 238] ++
      lp [239, 240, 241, 242, 243, 244, 245, 246, 247, 248]) ⟨230, toRegsOver [] regs, cf, 0, [],
        none⟩ = some t' ∧ t'.pc = 249 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startD1Writes → r ∉ startD2Writes → t'.regs r = regs r) ∧
      t'.regs 356 = some (win L g 0) ∧ t'.regs 357 = some (win L g 68608) ∧
      t'.regs 358 = some (win L g 84992) ∧ t'.regs 359 = some (win L g 101376) ∧
      t'.regs 360 = some (win L g 117760) ∧ t'.regs 361 = some (.bits 32 (GW L)) ∧
      t'.regs 362 = some (b32 ((n L + 4294967294) % 4294967296)) ∧
      t'.regs 3910 = some (.bits 32 (headW L g 0)) ∧
      t'.regs 3911 = some (.bits 32 (mblkW L g 0)) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3914 = some (b32 1) ∧ t'.regs 3908 = some (.bits 32 (workW L g 0)) ∧
      t'.regs 3915 = some (b32 1) ∧
      t'.regs 52 = some (.pred (decide (rank L g ≠ 0))) := by
  obtain ⟨t1, hx1, p1, s1, a1, f1, fr1, e356, e357, e358, e359, e360⟩ :=
    run_startD1 (cf := cf) hpre hg h51 h337
  have k : ∀ r, r ∉ startD1Writes → ∀ {v}, regs r = some v → t1.regs r = some v :=
    fun r h _ hv => (fr1 r h).trans hv
  obtain ⟨t2, hx2, p2, s2, a2, f2, fr2, e361, e362, e3910, e3911, e3913, e3914, e3908, e3915,
    e52⟩ := run_startD2 (cf := t1.cf) hpre (k 350 (by decide) h350) (k 3909 (by decide) h3909)
      (k 668 (by decide) h668) (k 346 (by decide) h346) (k 3936 (by decide) h3936)
      (k 347 (by decide) h347) (k 338 (by decide) h338)
  refine ⟨t2, ?_, p2, s2, a2, f2, fun r h1 h2 => (fr2 r h2).trans (fr1 r h1),
    (fr2 _ (by decide)).trans e356, (fr2 _ (by decide)).trans e357,
    (fr2 _ (by decide)).trans e358, (fr2 _ (by decide)).trans e359,
    (fr2 _ (by decide)).trans e360, e361, e362, e3910, e3911, e3913, e3914, e3908, e3915, e52⟩
  rw [PTX.V5.Cert.execPath_append, hx1, Option.bind_some, execPath_over f1, p1, s1, a1, hx2]

/-- The start's path before its branch on the item count. -/
private abbrev pathStartABC : List (Nat × Instr) :=
  lp [195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209] ++
    pathStartB ++ lp [220, 221, 222, 223, 224, 225, 226, 227, 228, 229]

/-- **The start's constants**: the coordinates of the first item, `n` and the barriers. -/
private theorem run_startABC (hpre : Pre P L mem0) (hg : g < L.threads)
    {regs : Nat → Option Value} {cf : Option Bool}
    (h309 : regs 309 = some (.bits 16 (BitVec.ofNat 64 (nbS1 L))))
    (h310 : regs 310 = some (.bits 16 (BitVec.ofNat 64 (nbS2 L))))
    (h311 : regs 311 = some (.bits 16 (BitVec.ofNat 64 (hS1 L))))
    (h312 : regs 312 = some (.bits 16 (BitVec.ofNat 64 (hS2 L))))
    (h667 : regs 667 = some (b32 (nbMul L))) (h3936 : regs 3936 = some (b32 (cid L g)))
    (h666 : regs 666 = some (b32 (nb L))) (h669 : regs 669 = some (b32 (hMul L)))
    (h665 : regs 665 = some (b32 (skOf L))) (h337 : regs 337 = some (sb L 0))
    (h3903 : regs 3903 = some (b32 (totOf L))) :
    ∃ t', execPath asms L g pathStartABC ⟨195, toRegsOver [] regs, cf, 0, [], none⟩ = some t' ∧
      t'.pc = 230 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startAWrites → r ∉ startBWrites → r ∉ startCWrites → t'.regs r = regs r) ∧
      t'.regs 344 = some (.bits 32 (nbS1W L)) ∧ t'.regs 345 = some (.bits 32 (nbS2W L)) ∧
      t'.regs 348 = some (.bits 32 (hS1W L)) ∧ t'.regs 349 = some (.bits 32 (hS2W L)) ∧
      t'.regs 346 = some (.bits 32 (qbW L g 0)) ∧
      t'.regs 347 = some (.bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))) ∧
      t'.regs 3909 = some (.bits 32 (batchW L g 0)) ∧ t'.regs 350 = some (b32 (n L)) ∧
      t'.regs 351 = some (b32 (n L - 1)) ∧ t'.regs 352 = some (b32 (128 * (n L - 1))) ∧
      t'.regs 353 = some (peerV L g 0) ∧ t'.regs 830 = some (sb L 24) ∧
      t'.regs 354 = some (sb L 8) ∧ t'.regs 355 = some (peerV L g 8) ∧
      t'.regs 51 = some (.pred (decide (T L g = 0))) ∧ t'.regs 3913 = some (b32 0) ∧
      t'.regs 3915 = some (b32 1) ∧ t'.regs 3914 = some (b32 1) := by
  have hS : skOf L < 2 ^ 31 := by have := skOf_eq hpre; have := hpre.skRange; omega
  obtain ⟨t1, hx1, p1, s1, a1, f1, fr1, e344, e345, e348, e349, e346, e347, e3909⟩ :=
    run_startA (cf := cf) h309 h310 h311 h312 h667 h3936 h666 h669
  have h665' : t1.regs 665 = some (b32 (skOf L)) := (fr1 665 (by decide)).trans h665
  obtain ⟨t2, hx2, p2, s2, a2, f2, fr2, e350⟩ : ∃ t', execPath asms L g pathStartB
      ⟨210, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ = some t' ∧
      t'.pc = 220 ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      (∀ r, r ∉ startBWrites → t'.regs r = t1.regs r) ∧
      t'.regs 350 = some (b32 ((skOf L + 127) / 128)) := by
    by_cases hm : skOf L % 128 = 0
    · exact run_startB_mul hS hm h665'
    · exact run_startB_rem hS hm h665'
  have g337 : t2.regs 337 = some (sb L 0) :=
    (fr2 337 (by decide)).trans ((fr1 337 (by decide)).trans h337)
  have g3936 : t2.regs 3936 = some (b32 (cid L g)) :=
    (fr2 3936 (by decide)).trans ((fr1 3936 (by decide)).trans h3936)
  have g3903 : t2.regs 3903 = some (b32 (totOf L)) :=
    (fr2 3903 (by decide)).trans ((fr1 3903 (by decide)).trans h3903)
  obtain ⟨t3, hx3, p3, s3, a3, f3, fr3, c351, c352, c353, c830, c354, c355, c51, c3913, c3915,
    c3914⟩ := run_startC (cf := t2.cf) hpre hg e350 g337 g3936 g3903
  refine ⟨t3, ?_, p3, s3, a3, f3, ?_, ?_⟩
  · rw [PTX.V5.Cert.execPath_append, PTX.V5.Cert.execPath_append, hx1, Option.bind_some,
      execPath_over f1, p1, s1, a1, hx2, Option.bind_some, execPath_over f2, p2, s2, a2, hx3]
  · intro r ha hb hc
    rw [fr3 r hc, fr2 r hb, fr1 r ha]
  · have k := fun r (hc : r ∉ startCWrites) (hb : r ∉ startBWrites) => (fr3 r hc).trans (fr2 r hb)
    exact ⟨(k _ (by decide) (by decide)).trans e344, (k _ (by decide) (by decide)).trans e345,
      (k _ (by decide) (by decide)).trans e348, (k _ (by decide) (by decide)).trans e349,
      (k _ (by decide) (by decide)).trans e346, (k _ (by decide) (by decide)).trans e347,
      (k _ (by decide) (by decide)).trans e3909, (fr3 _ (by decide)).trans e350, c351, c352,
      c353, c830, c354, c355, c51, c3913, c3915, c3914⟩

set_option hygiene false in
/-- A register of the start's state at a branch: by the frames of the start's runs. -/
local macro "start_reg" : tactic => `(tactic| first
  | assumption
  | exact (fr _ (by decide) (by decide) (by decide)).trans (by assumption)
  | exact (fr4 _ (by decide) (by decide)).trans (by assumption)
  | exact (fr4 _ (by decide) (by decide)).trans ((fr _ (by decide) (by decide) (by decide)).trans
      (by assumption))
  | wnorm)

private theorem step_setMaxReg (hpre : Pre P L mem0) (hg : g < L.threads)
    (i tt s ph qp : Nat) : (machine L g).StepAt (⟨.setMaxReg, i, tt, s, ph, qp⟩ : D) := by
  refine stepAt_of_post Cert.Shard0.code_setMaxReg_1 rfl (fun _ _ => rfl) ?_
  intro t e u ha _ hf
  obtain rfl := fires_setMaxReg_cont hf
  clear hf
  src_lit
  obtain ⟨sW, sS, sR, sT, sC, sK, sNb, sNbM, sH, sHM, sA, sB, sHA, sHB, sQ0, sMK, sMQ, sMV⟩ := hS
  ldr_regs
  obtain ⟨t3, hx, p3, s3, a3, f3, fr, e344, e345, e348, e349, e346, e347, e3909, e350, c351,
    c352, c353, c830, c354, c355, c51, c3913, c3915, c3914⟩ :=
    run_startABC (cf := cf) hpre hg sA sB sHA sHB sNbM sC sNb sHM sK sS sT
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  have g337 : t3.regs 337 = some (sb L 0) := (fr 337 (by decide) (by decide) (by decide)).trans sS
  have g338 : t3.regs 338 = some (b32 (rank L g)) :=
    (fr 338 (by decide) (by decide) (by decide)).trans sR
  by_cases hT : T L g = 0
  · have c51' : t3.regs 51 = some (.pred true) := by rw [c51]; simp [hT]
    refine .lands (d' := (⟨.drain 0, 0, 0, 0, 1, 1⟩ : D)) (by simp [next, hT])
      (path := pathStartABC ++ lp [230, 467, 468, 469, 470])
      (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (by lp_table) (by lp_table)) (by lp_table)) (by lp_table)) ?_
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, hx, Option.bind_some, execPath_over f3, p3, s3, a3]
      path_exec [c51', g337, g338, c3913]
      rw [PTX.V5.Cert.execPath_nil]
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      dsimp only [SiteRegs, DrainRegs]
      ldr_regs
      simp only [PTX.V5.Tactics.reduceToRegsOver, sAfter, pAfter, Fin.isValue, Fin.val_zero]
      and_intros
      all_goals first
        | start_reg
        | (intro _; start_reg)
    · exact ⟨by decide, by decide, by decide, nofun, by simp [Site.inTrip],
        by simp [Site.leadOnly], by intro u j h; rcases h with h | h <;> cases h⟩
  · have c51' : t3.regs 51 = some (.pred false) := by rw [c51]; simp [hT]
    obtain ⟨t4, hx4, p4, s4, a4, f4, fr4, d356, d357, d358, d359, d360, d361, d362, d3910, d3911,
      d3913, d3914, d3908, d3915, d52⟩ :=
      run_startD (cf := t3.cf) hpre hg c51' g337 e350 e3909
        ((fr 668 (by decide) (by decide) (by decide)).trans sH) e346
        ((fr 3936 (by decide) (by decide) (by decide)).trans sC) e347 g338
    refine .lands (d' := (⟨.head, 0, 0, 0, 1, 1⟩ : D)) (by simp [next, Nat.pos_of_ne_zero hT])
      (path := pathStartABC ++ (lp [230, 231, 232, 233, 234, 235, 236, 237, 238] ++
        lp [239, 240, 241, 242, 243, 244, 245, 246, 247, 248]))
      (Step.checkCodeTable_append (Step.checkCodeTable_append (Step.checkCodeTable_append
        (by lp_table) (by lp_table)) (by lp_table))
        (Step.checkCodeTable_append (by lp_table) (by lp_table))) ?_
    refine ⟨t4, ?_, ?_, ?_⟩
    · rw [PTX.V5.Cert.execPath_append, hx, Option.bind_some, execPath_over f3, p3, s3, a3, hx4]
    · refine ⟨p4, s4, a4, f4, ?_⟩
      dsimp only [SiteRegs, ItemRegs, LoopRegs, RingRegs]
      ldr_regs
      and_intros
      all_goals start_reg
    · exact ⟨by decide, by decide, by decide, fun _ => Nat.pos_of_ne_zero hT,
        by simp [Site.inTrip], by simp [Site.leadOnly],
        by intro u j h; rcases h with h | h <;> cases h⟩

/-! ## The obligation of every state -/

/-- **Every loader state discharges its step obligation.** -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨site, i, tt, s, ph, qp⟩
  obtain ⟨hU, hDr, hDq, hEt, hAt⟩ := steps_kq_drain hpre hg i tt s ph qp
  have hk0 := hU .k0 (.inl rfl)
  have hq0 := hU .q0 (.inr (.inl rfl))
  have hq1 := hU .q1 (.inr (.inr rfl))
  cases site with
  | setMaxReg => exact step_setMaxReg hpre hg i tt s ph qp
  | head => exact step_head hpre hg i tt s ph qp
  | wait u =>
    cases u
    · exact hk0.1
    · exact hq0.1
    · exact hq1.1
    · exact step_wait_v0 hpre hg i tt s ph qp
    · exact step_wait_k hpre hg i tt s ph qp
    · exact step_wait_v hpre hg i tt s ph qp
  | elA u =>
    cases u
    · exact hk0.2.1
    · exact hq0.2.1
    · exact hq1.2.1
    · exact step_elA_v0 hpre hg i tt s ph qp
    · exact step_elA_k hpre hg i tt s ph qp
    · exact step_elA_v hpre hg i tt s ph qp
  | arrive u =>
    cases u
    · exact hk0.2.2.1
    · exact hq0.2.2.1
    · exact hq1.2.2.1
    · exact step_arrive_v0 hpre hg i tt s ph qp
    · exact step_arrive_k hpre hg i tt s ph qp
    · exact step_arrive_v hpre hg i tt s ph qp
  | elC u j =>
    cases u
    · exact hk0.2.2.2.1 j
    · exact hq0.2.2.2.1 j
    · exact hq1.2.2.2.1 j
    · exact step_elC_v0 hpre hg i tt s ph qp j
    · obtain rfl | rfl := fin2_cases j
      · exact step_elC_k_0 hpre hg i tt s ph qp
      · exact step_elC_k_1 hpre hg i tt s ph qp
    · exact step_elC_v hpre hg i tt s ph qp j
  | copy u j =>
    cases u
    · exact hk0.2.2.2.2 j
    · exact hq0.2.2.2.2 j
    · exact hq1.2.2.2.2 j
    · exact step_copy_v0 hpre hg i tt s ph qp j
    · obtain rfl | rfl := fin2_cases j
      · exact step_copy_k_0 hpre hg i tt s ph qp
      · exact step_copy_k_1 hpre hg i tt s ph qp
    · exact step_copy_v hpre hg i tt s ph qp j
  | drain k => exact hDr k
  | drainQ => exact hDq
  | elTail => exact hEt
  | arriveTail => exact hAt
  | exit => exact step_exit i tt s ph qp

private theorem warp_loader {w : Nat} (h : RoleKind.ofWarp w = .loader) : w = 14 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The loader warp's entry**: the prologue's hand-off at its `setmaxnreg`. -/
theorem entry (_hpre : Pre P L mem0) (_hg : g < L.threads)
    (hw : RoleKind.ofWarp (warpOf L g) = .loader) {t : TState} (he : Entry L g .loader t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  rw [warp_loader hw] at hb
  refine ⟨⟨he.pc, he.sub, he.acc, he.fault, ?_⟩, ?_⟩
  · exact ⟨hb.warp, hb.smem, hb.parity, he.tot 3903 rfl, hb.cluster, hb.sk, hb.nbDiv, hb.nbMul,
      hb.hDiv, hb.hMul, hb.nbS1, hb.nbS2, hb.hS1, hb.hS2, hb.bar16, hb.map5, hb.map4, hb.map6⟩
  · exact ⟨by decide, by decide, by decide, nofun, nofun, nofun,
      by intro u j h; rcases h with h | h <;> cases h⟩

section
open PTX.V5.Domain
variable {t : TState} {e : Event} {o : Option TState}

/-! ### Registers and barrier addresses -/

/-- A poll or arrival through a register holding `sb + k`: the thread's CTA's barrier. -/
theorem loc_b32 (hpre : Pre P L mem0) {r k : Nat} (hk : k < 512) (h8 : k % 8 = 0)
    (hr : t.regs r = some (sb L k)) :
    mbarLoc L g t r 0 = .ok ⟨.shared, ctaOf L g, L.sharedBase + k⟩ := by
  have hb := hpre.sharedRange
  have ha := hpre.sharedAlignment
  unfold sharedBytes at hb
  exact mbarLoc_b32 hr (by omega) (by omega)

/-- A barrier addressed by a register holding `sb + k` plus an offset `o`. -/
theorem loc_off (hpre : Pre P L mem0) {r k o : Nat} (hk : k + o < 512) (h8 : (k + o) % 8 = 0)
    (hr : t.regs r = some (sb L k)) :
    mbarLoc L g t r (o : Int) = .ok ⟨.shared, ctaOf L g, L.sharedBase + (k + o)⟩ := by
  have hb := hpre.sharedRange
  have ha := hpre.sharedAlignment
  unfold sharedBytes at hb
  have hv : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + k)) +
      BitVec.ofInt 64 (o : Int))).toNat = L.sharedBase + (k + o) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  have h8' : (L.sharedBase + (k + o)) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, sb, b32, readBits, hv, h8',
    bind, Except.bind, pure, Except.pure, ↓reduceIte, ctaOf]

/-- A copy's barrier through a register holding `peerV L g k`: the even CTA's barrier. -/
theorem loc_peer (hpre : Pre P L mem0) (hg : g < L.threads) {r k : Nat} (hk : k < 512)
    (h8 : k % 8 = 0) (hr : t.regs r = some (peerV L g k)) :
    mbarClusterLoc L g t r 0 = .ok ⟨.shared, 2 * (ctaOf L g / 2), L.sharedBase + k⟩ := by
  have hb := hpre.sharedRange
  have ha := hpre.sharedAlignment
  have hcta := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  unfold sharedBytes at hb
  unfold ctaOf at hcta
  refine mbarClusterLoc_ptr hr hg ?_ ?_ (by omega) (by omega)
  · unfold ctaOf; omega
  · simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hcl, ctaOf]; omega

/-- A copy's destination through a register holding the CTA's window at `a`, plus `o`. -/
private theorem dst_win (hpre : Pre P L mem0) (hg : g < L.threads) {r a o : Nat} {off : Int}
    (hr : t.regs r = some (win L g a)) (ha : a + o ≤ 232448) (ho : off = o) :
    sharedEffAddr L g t true r off = .ok ⟨.shared, ctaOf L g, L.sharedBase + a + o⟩ := by
  subst ho
  have hb := hpre.sharedRange
  unfold sharedBytes at hb
  have hcta := cta_lt hg
  have h64 : L.sharedBase + a < 2 ^ 64 := by omega
  have hoff : (BitVec.ofNat 64 (L.sharedBase + a)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; omega
  have hl := readSharedAddress_ptr (gen := false) (cl := true) hr (.inl rfl) hg hcta rfl
    (.inl rfl) (.inr rfl) hoff
  have hv : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + a) + BitVec.ofInt 64 (o : Int))).toNat =
      L.sharedBase + a + o := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_add]
    omega
  simp only [sharedEffAddr, readReg, hr, win, hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, bind,
    Except.bind, pure, Except.pure, hv, ctaOf]

/-! ### The copies' maps -/

theorem bytes_encodeTiled (base rows heads batch boxRows : Nat) (fill : TensorDescriptor.Fill)
    (cls : TensorDescriptor.AllocationClass) :
    TensorTransfer.bytes (encodeTiled base rows heads batch boxRows fill cls) =
      64 * boxRows * 2 := by
  simp [TensorTransfer.bytes, encodeTiled, TensorTile.count, TensorTile.step, TensorTile.rows,
    TensorTile.rowsOf, TensorDescriptor.Format.bytes]

/-- The map of a copy, read through its parameter: the launch's valid map of its parameter
object, of half-precision elements, whose box holds `bytes` bytes. -/
private theorem map_spec (hpre : Pre P L mem0) {rm bytes : Nat} {cs : List Opnd} {name : String}
    (hcs : cs.length = 4) (hr : t.regs rm = some (.ptr 64 true (.param name) 0))
    (hn : name = param "4" ∧ bytes = 16384 ∨ name = param "5" ∧ bytes = 8192 ∨
      name = param "6" ∧ bytes = 16384) :
    ∃ a d, tensorMap L g t (.reg rm) cs .tile = .ok (a, ⟨3, d⟩) ∧ d.format = .f16 ∧
      (∃ decl, L.paramObjects name = some (decl, a)) ∧ L.tensorMaps a = some ⟨3, d⟩ ∧
      TensorTransfer.bytes d = bytes := by
  have hal := hpre.mapAlignment
  have hra := hpre.mapRange
  have hta := hpre.tensorAlignment
  have hsq := hpre.sqRange
  have hsk := hpre.skRange
  have hsqp := hpre.sqPos
  have hskp := hpre.skPos
  have hst := hpre.strideRange
  have hbr := hpre.batchRange
  have hbp := hpre.bPos
  have hhp := hpre.hPos
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hv : TensorDescriptor.Valid (mapQ P.qBase P.sq P.h P.b P.qFill P.qClass) :=
      encodeTiled_valid hta.1 ⟨hsqp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.1 ⟨by decide, by decide⟩
    refine ⟨P.qMap, mapQ P.qBase P.sq P.h P.b P.qFill P.qClass, ?_, rfl, ⟨_, hpre.paramQ⟩,
      hpre.mapQ, by rw [mapQ, bytes_encodeTiled]⟩
    exact tensorMap_of_address (tensorMapAddress_param_reg hr hpre.paramQ
      ⟨rfl, by decide, by decide, hal.1,
        by have := hra.1; simp only [mapParam, ParamObjectDecl.bytes]; omega⟩) hal.1
      hpre.mapQ (by rw [hcs]; rfl) hv (.inl rfl)
  · have hv : TensorDescriptor.Valid (mapK P.kBase P.sk P.h P.b P.kFill P.kClass) :=
      encodeTiled_valid hta.2.1 ⟨hskp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.2 ⟨by decide, by decide⟩
    refine ⟨P.kMap, mapK P.kBase P.sk P.h P.b P.kFill P.kClass, ?_, rfl, ⟨_, hpre.paramK⟩,
      hpre.mapK, by rw [mapK, bytes_encodeTiled]⟩
    exact tensorMap_of_address (tensorMapAddress_param_reg hr hpre.paramK
      ⟨rfl, by decide, by decide, hal.2.1,
        by have := hra.2.1; simp only [mapParam, ParamObjectDecl.bytes]; omega⟩) hal.2.1
      hpre.mapK (by rw [hcs]; rfl) hv (.inl rfl)
  · have hv : TensorDescriptor.Valid (mapV P.vBase P.sk P.h P.b P.vFill P.vClass) :=
      encodeTiled_valid hta.2.2.1 ⟨hskp, by omega⟩ hhp ⟨hbp, hbr⟩ hst.2 ⟨by decide, by decide⟩
    refine ⟨P.vMap, mapV P.vBase P.sk P.h P.b P.vFill P.vClass, ?_, rfl, ⟨_, hpre.paramV⟩,
      hpre.mapV, by rw [mapV, bytes_encodeTiled]⟩
    exact tensorMap_of_address (tensorMapAddress_param_reg hr hpre.paramV
      ⟨rfl, by decide, by decide, hal.2.2.1,
        by have := hra.2.2.1; simp only [mapParam, ParamObjectDecl.bytes]; omega⟩)
      hal.2.2.1 hpre.mapV (by rw [hcs]; rfl) hv (.inl rfl)

/-- The map of a copy, read through its parameter, is the launch's valid map, of half-precision
elements. -/
theorem map_ok (hpre : Pre P L mem0) {rm : Nat} {cs : List Opnd} {name : String}
    (hcs : cs.length = 4) (hr : t.regs rm = some (.ptr 64 true (.param name) 0))
    (hn : name = param "4" ∨ name = param "5" ∨ name = param "6") :
    ∃ a d, tensorMap L g t (.reg rm) cs .tile = .ok (a, ⟨3, d⟩) ∧ d.format = .f16 := by
  rcases hn with h | h | h
  · obtain ⟨a, d, h1, h2, -⟩ := map_spec (g := g) (bytes := 16384) hpre hcs hr (.inl ⟨h, rfl⟩)
    exact ⟨a, d, h1, h2⟩
  · obtain ⟨a, d, h1, h2, -⟩ := map_spec (g := g) (bytes := 8192) hpre hcs hr (.inr (.inl ⟨h, rfl⟩))
    exact ⟨a, d, h1, h2⟩
  · obtain ⟨a, d, h1, h2, -⟩ := map_spec (g := g) (bytes := 16384) hpre hcs hr
      (.inr (.inr ⟨h, rfl⟩))
    exact ⟨a, d, h1, h2⟩

/-! ### The events of the instructions -/

/-- A poll through registers holding the barrier at `sb + k` and the parity `v`. -/
theorem wait_ev (hpre : Pre P L mem0) {pc x base par k v : Nat} {acq : Bool} {sc : MbarScope}
    (hb : t.regs base = some (sb L k)) (hk : k < 512) (h8 : k % 8 = 0)
    (hp : t.regs par = some (b32 v))
    (hf : Fires pc (eventTmpl asms L g t (.mbarWait x base 0 (.reg par) acq sc)) e o) :
    ∃ ok acq' sc', e.kind = .wait ⟨.shared, ctaOf L g, L.sharedBase + k⟩ (v % 2) ok acq' sc' := by
  have hq : readBits L g t 32 (.reg par) = .ok (truncBits 32 (BitVec.ofNat 64 v)) := by
    simp only [readBits, readReg, hp, b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨ok, acq', sc', he, -⟩ := fires_wait_at (loc_b32 hpre hk h8 hb) hq hf
  refine ⟨ok, acq', sc', ?_⟩
  rw [he]
  simp only [truncBits, BitVec.toNat_ofNat]
  congr 1
  omega

/-- An arrival of one unit through a register holding `sb + k` plus `o`, with the byte count
`v`. -/
theorem arrive_ev (hpre : Pre P L mem0) {pc base k o k' tx v : Nat} {rel : Bool}
    {sc : MbarScope} {st : Option Nat} {o' : Option TState}
    (hb : t.regs base = some (sb L k))
    (hk : k + o < 512) (h8 : (k + o) % 8 = 0) (hko : k + o = k') (hp : t.regs tx = some (b32 v))
    (hv : v < 2 ^ 32)
    (hf : Fires pc (eventTmpl asms L g t (.mbarArrive base o (.reg tx) (.imm 1) false rel sc st))
      e o') :
    ∃ rel' sc', e.kind = .arrive ⟨.shared, ctaOf L g, L.sharedBase + k'⟩ v 1 rel' sc' := by
  subst hko
  have hm := loc_off (g := g) hpre hk h8 hb
  have hbt : readBits L g t 32 (.reg tx) = .ok (BitVec.ofNat 64 v) := readBits_b32 hp hv
  have hbc : readBits L g t 32 (.imm 1) = .ok (truncBits 32 (BitVec.ofInt 64 1)) := rfl
  simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, hm, hbt, hbc, bind,
    Except.bind, pure, Except.pure, ofExec] at hf
  have hv' : (BitVec.ofNat 64 v).toNat = v := by simp only [BitVec.toNat_ofNat]; omega
  have h1 : (truncBits 32 (BitVec.ofInt 64 1)).toNat = 1 := by decide
  cases rel <;> cases sc <;> simp only [widenMbarScope] at hf <;> split_ifs at hf <;>
  exact ⟨_, _, by rw [hf.1, hv', h1]⟩

/-- An election with the full mask. -/
theorem elect_ev {pc : Nat} {dst : Option Nat} {p : Nat}
    (hf : Fires pc (eventTmpl asms L g t (.warp ⟨.elect, none, [dst, some p], [],
      some (.imm (-1))⟩)) e o) : ∃ mask inst ld, e.kind = .elect mask inst ld := by
  have hm := electMember_full (Nat.mod_lt (g % L.block) (show 0 < 32 by decide))
  have hr : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  have h1 : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 4294967295 := by decide
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, electTmpl, hr, h1, laneOf, hm,
    ↓reduceIte] at hf
  obtain ⟨inst, ld, he, -⟩ := hf
  exact ⟨_, inst, ld, by rw [he]⟩

/-- **A firing of a loader copy instruction** issues a tensor copy: the copy `CopyAt` its
operand registers name (the map parameter, the destination in the CTA's window, the even CTA's
barrier, the four coordinate words). It is never undefined behaviour. -/
theorem copy_ev (hpre : Pre P L mem0) (hg : g < L.threads) {pc dst rm r0 r1 r2 r3 mb pr : Nat}
    {off : Int} {name : String} {kd o' dd k bytes : Nat} {w0 w1 w2 w3 : BitVec 64}
    (hf : Fires pc (eventTmpl asms L g t (.cpTensor true true dst off (.reg rm)
      [.reg r0, .reg r1, .reg r2, .reg r3] mb 0 none .tile (some (.reg pr)))) e o)
    (hm : t.regs rm = some (.ptr 64 true (.param name) 0))
    (hn : name = param "4" ∧ bytes = 16384 ∨ name = param "5" ∧ bytes = 8192 ∨
      name = param "6" ∧ bytes = 16384)
    (hd : t.regs dst = some (win L g kd)) (ho : off = o') (hdd : kd + o' = dd)
    (hb : kd + o' ≤ 232448) (h128 : (kd + o') % 128 = 0)
    (hbar : t.regs mb = some (peerV L g k)) (hk : k < 512)
    (h8 : k % 8 = 0) (hr0 : t.regs r0 = some (.bits 32 w0)) (hr1 : t.regs r1 = some (.bits 32 w1))
    (hr2 : t.regs r2 = some (.bits 32 w2)) (hr3 : t.regs r3 = some (.bits 32 w3))
    (hx0 : (truncBits 32 w0).toNat < 2 ^ 31) (hx8 : (truncBits 32 w0).toNat % 8 = 0)
    (hp : t.regs pr = some zero64) :
    ∃ a sp, e.kind = .tensorIssue a sp ∧
      CopyAt L g name [truncBits 32 w0, truncBits 32 w1, truncBits 32 w2, truncBits 32 w3]
        dd k bytes a sp := by
  subst hdd
  obtain ⟨a, d, hmap, hfmt, hpar, hdesc, hby⟩ :=
    map_spec (g := g) (cs := [.reg r0, .reg r1, .reg r2, .reg r3]) hpre rfl hm hn
  have hdl := dst_win hpre hg hd hb ho
  have hml := loc_peer hpre hg hk h8 hbar
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  have hvs : [Opnd.reg r0, .reg r1, .reg r2, .reg r3].mapM (readBits L g t 32) =
      .ok [truncBits 32 w0, truncBits 32 w1, truncBits 32 w2, truncBits 32 w3] := by
    simp [readBits, readReg, hr0, hr1, hr2, hr3, bind, Except.bind, pure, Except.pure]
  have hbox : TensorDescriptor.BoxAligned (TensorMode.tile.transfer d) (fun axis =>
      (BitVec.ofNat 32 ([truncBits 32 w0, truncBits 32 w1, truncBits 32 w2,
        truncBits 32 w3].getD axis.val 0).toNat).toInt) := by
    simp only [TensorMode.transfer, TensorDescriptor.BoxAligned, hfmt,
      TensorDescriptor.Format.bytes, Fin.val_zero, List.getD_cons_zero]
    rw [toInt_ofNat_lt32 hx0]
    omega
  have hrt : TensorRoute L (g / L.block) true (if true = true then .two else .one)
      ⟨.shared, ctaOf L g, L.sharedBase + kd + o'⟩
      ⟨.shared, 2 * (ctaOf L g / 2), L.sharedBase + k⟩ := by
    have h1d := hpre.oneDimLaunch.1
    unfold ctaOf at hcta
    refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, ?_⟩
    simp only [CtaInCluster, SameCtaGroup, Launch.ctaGroupRanks, Launch.oneDim_clusterOfCta h1d,
      Launch.oneDim_rankOfCta h1d, hcl, hgr, CtaGroup.size, ctaOf, ↓reduceIte]
    and_intros <;> first | trivial | omega | (intro h; cases h) | simp
  have hpol : cachePolicyRead L g t (some (.reg pr)) = .ok () := by
    simp [cachePolicyRead, readBits, readReg, hp, zero64, bind, Except.bind, pure, Except.pure]
  have hsb : (L.sharedBase + kd + o') % 128 = 0 := by omega
  rw [cpTensor_tmpl_gen hmap hdl hsb hml hvs hbox hrt hpol] at hf
  obtain ⟨he, -⟩ := hf
  exact ⟨a, _, by rw [he], hpar, rfl, fun _ => rfl, by rw [Nat.add_assoc], rfl, hby, hdesc, rfl,
    rfl, rfl⟩

/-! ### The shape table -/

private theorem er_loop :
    rWarp = 336 ∧ rSmem = 337 ∧ rRank = 338 ∧ rTot = 3903 ∧ rNb = 666 ∧ rNbMul = 667 ∧
    rHeads = 668 ∧ rHMul = 669 ∧ rNbS1 = 344 ∧ rNbS2 = 345 ∧ rHS1 = 348 ∧ rHS2 = 349 ∧
    rN = 350 ∧ rNm1 = 351 ∧ rKLast = 352 ∧ rNm2 = 362 ∧ rQFull0 = 353 ∧ rQEmpty1 = 830 ∧
    rQFull1L = 354 ∧ rQFull1 = 355 ∧ rQEmpty0 = 756 ∧ rWin = 356 ∧ rWinQ 0 = 357 ∧
    rWinQ 1 = 358 ∧ rWinQ 2 = 359 ∧ rWinQ 3 = 360 ∧ rGrid = 361 ∧ rMapK = 3943 ∧
    rMapQ = 3944 ∧ rMapV = 3942 ∧ rNotLead = 52 := by decide +kernel

private theorem er_item :
    rWork = 3908 ∧ rBatch = 3909 ∧ rHead = 3910 ∧ rMblk = 3911 ∧ rTrip = 3912 ∧ rSlot = 3913 ∧
    rPar = 3914 ∧ rQPar = 3915 ∧ rKCol = 363 ∧ rQRow = 364 := by decide +kernel

private theorem er_use :
    rK0Bar = 365 ∧ rK0Wait = 739 ∧ rK0Tx = 749 ∧ rK0Row = 366 ∧ rK0Full = 367 ∧
    rK0Dst = 368 ∧ rQ0Tx = 758 ∧ rQ1Slot = 369 ∧ rQ1Par = 772 ∧ rQ1Tx = 766 ∧ rQ1Row = 370 ∧
    rV0Bar = 371 ∧ rV0Wait = 771 ∧ rV0Tx = 775 ∧ rV0Full = 779 ∧ rV0Dst = 780 ∧ rKBar = 372 ∧
    rKWait = 783 ∧ rKTx = 786 ∧ rKTile = 373 ∧ rKRow = 374 ∧ rKFull = 375 ∧
    rKDst = 376 ∧ rVSlot = 377 ∧ rVPar = 795 ∧ rVBar = 378 ∧ rVWait = 794 ∧ rVTx = 800 ∧
    rVFull = 804 ∧ rVDst = 805 ∧ rNotLead2 = 92 ∧ rTailTx = 859 := by decide +kernel

private theorem er_copy :
    rCol .k0 0 = 753 ∧ rCol .k0 1 = 755 ∧ rCol .q0 0 = 760 ∧ rCol .q0 1 = 762 ∧
    rCol .q1 0 = 768 ∧ rCol .q1 1 = 770 ∧ rCol .k 0 = 791 ∧ rCol .k 1 = 793 ∧
    rMap .k0 0 = 4073 ∧ rMap .k0 1 = 4075 ∧ rMap .q0 0 = 4078 ∧ rMap .q0 1 = 4080 ∧
    rMap .q1 0 = 4083 ∧ rMap .q1 1 = 4085 ∧ rMap .v0 0 = 4088 ∧ rMap .k 0 = 4091 ∧
    rMap .k 1 = 4093 ∧ rMap .v 0 = 4096 ∧
    rPol .k0 0 = 4074 ∧ rPol .k0 1 = 4076 ∧ rPol .q0 0 = 4079 ∧ rPol .q0 1 = 4081 ∧
    rPol .q1 0 = 4084 ∧ rPol .q1 1 = 4086 ∧ rPol .v0 0 = 4089 ∧ rPol .k 0 = 4092 ∧
    rPol .k 1 = 4094 ∧ rPol .v 0 = 4097 := by decide +kernel

private theorem er_drain :
    rDrainAddr 0 = 819 ∧ rDrainAddr 1 = 820 ∧ rDrainAddr 2 = 822 ∧ rDrainAddr 3 = 824 ∧
    rDrainAddr 4 = 826 ∧ rDrainAddr 5 = 828 ∧ rDrainPar 0 = 3914 ∧ rDrainPar 1 = 821 ∧
    rDrainPar 2 = 823 ∧ rDrainPar 3 = 825 ∧ rDrainPar 4 = 827 ∧ rDrainPar 5 = 829 := by
  decide +kernel

set_option hygiene false in
/-- The register facts of a state, one hypothesis per register (register indices as numbers),
and the instruction `ins` of its site from the code lookup `code`. -/
local macro "site_regs " code:term : tactic => `(tactic| (
  obtain rfl := Option.some.inj (hc.symm.trans $code)
  obtain ⟨-, -, -, -, hS⟩ := hat
  simp only [SiteRegs, BodyRegs, ItemRegs, LoopRegs, RingRegs, Ring1Regs, TripVRegs, DrainRegs,
    er_loop, er_item, er_use, er_copy, er_drain] at hS
  casesm* _ ∧ _))

set_option hygiene false in
/-- The common context of a site's event. -/
local macro "ev_ctx" : tactic => `(tactic| (
  intro hat hi hc hf
  have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6))

/-- A small coordinate word's value. -/
local macro "w32_ok" : tactic => `(tactic| (simp only [truncBits, BitVec.toNat_ofNat]; omega))

section
variable {ins : Instr}

private theorem ev_wait (hpre : Pre P L mem0) (u : UseK) (i tt s ph qp : Nat) :
    AtD L g ⟨.wait u, i, tt, s, ph, qp⟩ t → Inv L g ⟨.wait u, i, tt, s, ph, qp⟩ →
    kernel.code[(Site.wait u).pc]? = some ins →
    Fires (Site.wait u).pc (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.wait u, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  cases u <;> simp only [Ev, PollIs]
  · site_regs Cert.Shard0.code_mbarWait_0
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_1
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_2
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_3
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_4
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  · site_regs Cert.Shard0.code_mbarWait_5
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf

private theorem ev_drain (hpre : Pre P L mem0) (k : Fin 6) (i tt s ph qp : Nat) :
    AtD L g ⟨.drain k, i, tt, s, ph, qp⟩ t → Inv L g ⟨.drain k, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.drain k)]? = some ins →
    Fires (Site.pc (.drain k)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.drain k, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have hA := sAfter_lt hs6
  simp only [Ev, PollIs]
  match k with
  | 0 =>
    have := hA ((0 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_6
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 1 =>
    have := hA ((1 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_7
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 2 =>
    have := hA ((2 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_8
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 3 =>
    have := hA ((3 : Fin 6).val)
    site_regs Cert.Shard0.code_mbarWait_9
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 4 =>
    have := hA ((4 : Fin 6).val)
    site_regs Cert.Shard1.code_mbarWait_10
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf
  | 5 =>
    have := hA ((5 : Fin 6).val)
    site_regs Cert.Shard1.code_mbarWait_11
    exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf

private theorem ev_drainQ (hpre : Pre P L mem0) (i tt s ph qp : Nat) :
    AtD L g ⟨.drainQ, i, tt, s, ph, qp⟩ t → Inv L g ⟨.drainQ, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.drainQ)]? = some ins →
    Fires (Site.pc (.drainQ)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.drainQ, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, PollIs]
  site_regs Cert.Shard1.code_mbarWait_12
  exact wait_ev hpre (by assumption) (by omega) (by omega) (by assumption) hf

private theorem ev_elA (u : UseK) (i tt s ph qp : Nat) :
    AtD L g ⟨.elA u, i, tt, s, ph, qp⟩ t → Inv L g ⟨.elA u, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.elA u)]? = some ins →
    Fires (Site.pc (.elA u)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.elA u, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev]
  cases u
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_15)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_18)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_21)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_24)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_26)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_29)
    exact elect_ev hf

private theorem ev_elC (u : UseK) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.elC u j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.elC u j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.elC u j)]? = some ins →
    Fires (Site.pc (.elC u j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.elC u j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev]
  cases u <;> obtain rfl | rfl := fin2_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_16)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_17)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_19)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_20)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_22)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_23)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_25)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_25)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_27)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_28)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_30)
    exact elect_ev hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_30)
    exact elect_ev hf

private theorem ev_elTail (i tt s ph qp : Nat) :
    AtD L g ⟨.elTail, i, tt, s, ph, qp⟩ t → Inv L g ⟨.elTail, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.elTail)]? = some ins →
    Fires (Site.pc (.elTail)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.elTail, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev]
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_elect_31)
  exact elect_ev hf

private theorem ev_arrive (hpre : Pre P L mem0) (u : UseK) (i tt s ph qp : Nat) :
    AtD L g ⟨.arrive u, i, tt, s, ph, qp⟩ t → Inv L g ⟨.arrive u, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.arrive u)]? = some ins →
    Fires (Site.pc (.arrive u)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.arrive u, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, ArriveIs]
  cases u
  · site_regs Cert.Shard0.code_mbarArrive_0
    exact arrive_ev hpre (k := 8 * s) (o := 32) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_1
    exact arrive_ev hpre (k := 0) (o := 0) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_2
    exact arrive_ev hpre (k := 8) (o := 0) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_3
    exact arrive_ev hpre (k := 8 * snext s) (o := 32) (by assumption) (by omega) (by omega)
      (by omega) (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_4
    exact arrive_ev hpre (k := 8 * s) (o := 32) (by assumption) (by omega) (by omega) (by omega)
      (by assumption) (by omega) hf
  · site_regs Cert.Shard0.code_mbarArrive_5
    exact arrive_ev hpre (k := 8 * snext s) (o := 32) (by assumption) (by omega) (by omega)
      (by omega) (by assumption) (by omega) hf

private theorem ev_arriveTail (hpre : Pre P L mem0) (i tt s ph qp : Nat) :
    AtD L g ⟨.arriveTail, i, tt, s, ph, qp⟩ t → Inv L g ⟨.arriveTail, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.arriveTail)]? = some ins →
    Fires (Site.pc (.arriveTail)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.arriveTail, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, ArriveIs]
  site_regs Cert.Shard1.code_mbarArrive_6
  exact arrive_ev hpre (k := 8) (o := 0) (by assumption) (by omega) (by omega) (by omega)
    (by assumption) (by omega) hf

private theorem ev_setMaxReg (i tt s ph qp : Nat) :
    AtD L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ t → Inv L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.setMaxReg)]? = some ins →
    Fires (Site.pc (.setMaxReg)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  obtain ⟨inst, he, -⟩ := site_set_max_reg hc Cert.Shard0.code_setMaxReg_1 (by decide) hf
  exact ⟨_, _, inst, by rw [he]⟩

private theorem ev_head (hpre : Pre P L mem0) (i tt s ph qp : Nat) :
    AtD L g ⟨.head, i, tt, s, ph, qp⟩ t → Inv L g ⟨.head, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.head)]? = some ins →
    Fires (Site.pc (.head)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.head, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  site_regs Cert.Shard0.code_shfl_4
  obtain ⟨recv, ok, he, -⟩ := site_shfl (p := none) (av := b32 (rank L g)) hc
    Cert.Shard0.code_shfl_4 rfl (by decide)
    (by rw [hpre.block]) (by simp [readValue, readReg, *, pure, Except.pure]) rfl rfl rfl hf
  exact ⟨_, _, _, _, recv, ok, by rw [he]⟩

private theorem ev_exit (i tt s ph qp : Nat) :
    AtD L g ⟨.exit, i, tt, s, ph, qp⟩ t → Inv L g ⟨.exit, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.exit)]? = some ins →
    Fires (Site.pc (.exit)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.exit, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  obtain ⟨he, -⟩ := site_ret hc Cert.Shard9.code_exit_0 hf
  simp only [Ev]
  rw [he]

private theorem ev_copy_k0 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .k0 j)]? = some ins →
    Fires (Site.pc (.copy .k0 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_0
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 134144)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_1
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 142336)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_q0 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .q0 j)]? = some ins →
    Fires (Site.pc (.copy .q0 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_2
    exact copy_ev hpre hg hf (kd := 68608) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_3
    exact copy_ev hpre hg hf (kd := 84992) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_q1 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .q1 j)]? = some ins →
    Fires (Site.pc (.copy .q1 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_4
    exact copy_ev hpre hg hf (kd := 101376) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_5
    exact copy_ev hpre hg hf (kd := 117760) (o' := 0)
      (by assumption) (.inl ⟨rfl, rfl⟩) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_k (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .k j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .k j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .k j)]? = some ins →
    Fires (Site.pc (.copy .k j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .k j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have htr : tt + 2 ≤ n L := hi.trip rfl
  have hn := (shape hpre).2.2.2.2.2.1
  simp only [Ev, CopyOf, copyWords]
  obtain rfl | rfl := fin2_cases j
  · site_regs Cert.Shard0.code_bulkCopy_7
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 134144)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)
  · site_regs Cert.Shard0.code_bulkCopy_8
    exact copy_ev hpre hg hf (kd := 16384 * s) (o' := 142336)
      (by assumption) (.inr (.inl ⟨rfl, rfl⟩)) (by assumption) rfl
      (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
      (by assumption) (by assumption) (by assumption) (by w32_ok)
      (by w32_ok) (by assumption)

private theorem ev_copy_v0 (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .v0 j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .v0 j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .v0 j)]? = some ins →
    Fires (Site.pc (.copy .v0 j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .v0 j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  simp only [Ev, CopyOf, copyWords]
  site_regs Cert.Shard0.code_bulkCopy_6
  exact copy_ev hpre hg hf (kd := 16384 * snext s) (o' := 134144)
      (by assumption) (.inr (.inr ⟨rfl, rfl⟩)) (by assumption) rfl
    (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
    (by assumption) (by assumption) (by assumption) (by w32_ok)
    (by w32_ok) (by assumption)

private theorem ev_copy_v (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 2)
    (i tt s ph qp : Nat) :
    AtD L g ⟨.copy .v j, i, tt, s, ph, qp⟩ t → Inv L g ⟨.copy .v j, i, tt, s, ph, qp⟩ →
    kernel.code[Site.pc (.copy .v j)]? = some ins →
    Fires (Site.pc (.copy .v j)) (eventTmpl asms L g t ins.op) e o →
    Ev L g ⟨.copy .v j, i, tt, s, ph, qp⟩ e := by
  ev_ctx
  have hrk : rank L g < 2 := Nat.mod_lt _ (by decide)
  simp only [Ev, CopyOf, copyWords]
  site_regs Cert.Shard0.code_bulkCopy_9
  exact copy_ev hpre hg hf (kd := 16384 * snext s) (o' := 134144)
      (by assumption) (.inr (.inr ⟨rfl, rfl⟩)) (by assumption) rfl
    (by omega) (by omega) (by omega) (by assumption) (by omega) (by omega) (by assumption)
    (by assumption) (by assumption) (by assumption) (by w32_ok)
    (by w32_ok) (by assumption)

end


/-- **The event a loader state fires is the event of its site.** -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) :
    Shape (machine L g) (Ev L g) := by
  intro d t ins e o hat hi hc hf
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  cases site with
  | setMaxReg => exact ev_setMaxReg i tt s ph qp hat hi hc hf
  | head => exact ev_head hpre i tt s ph qp hat hi hc hf
  | wait u => exact ev_wait hpre u i tt s ph qp hat hi hc hf
  | elA u => exact ev_elA u i tt s ph qp hat hi hc hf
  | arrive u => exact ev_arrive hpre u i tt s ph qp hat hi hc hf
  | elC u j => exact ev_elC u j i tt s ph qp hat hi hc hf
  | copy u j =>
    cases u
    · exact ev_copy_k0 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_q0 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_q1 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_v0 hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_k hpre hg j i tt s ph qp hat hi hc hf
    · exact ev_copy_v hpre hg j i tt s ph qp hat hi hc hf
  | drain k => exact ev_drain hpre k i tt s ph qp hat hi hc hf
  | drainQ => exact ev_drainQ hpre i tt s ph qp hat hi hc hf
  | elTail => exact ev_elTail i tt s ph qp hat hi hc hf
  | arriveTail => exact ev_arriveTail hpre i tt s ph qp hat hi hc hf
  | exit => exact ev_exit i tt s ph qp hat hi hc hf

/-- `site_event` in the argument order of the Flow-based tree, over the V5 `AtD`. -/
theorem site_event' (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {u : TState}
    {ins : Instr} (hi : Inv L g d) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Ev L g d e :=
  site_event hpre hg (d := d) h hi hc hf

/-- No site's event is undefined behaviour. -/
theorem ev_not_ub {d : D} {pc : Nat} {f : Fault} (h : Ev L g d ⟨pc, .ub f⟩) : False := by
  simp only [Ev] at h
  split at h <;> simp [PollIs, ArriveIs] at h

/-- **Every loader site has a template that excludes undefined behaviour.** -/
theorem tmplOk (hpre : Pre P L mem0) (hg : g < L.threads) : (machine L g).TmplOk :=
  fun d t _ hat hi hc f htm => ev_not_ub (site_event hpre hg (d := d) (o := none) hat hi hc
    (by rw [htm]; exact ⟨rfl, rfl⟩))

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

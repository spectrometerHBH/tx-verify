-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepArithMax1
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepWaitLd

public section

/-! # First and loop tile exponential arithmetic steps (`gen0_pst`, `gen1_pst`) -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

set_option maxRecDepth 100000

theorem exp0A_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g 1863
      (valueOf L g d) exp0A :=
  ⟨pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), trivial⟩

theorem exp0B_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g (chainStop 1863 exp0A)
      (chainV (valueOf L g d) exp0A) exp0B :=
  ⟨pieceSeg_sw Flow.code_2121 rfl (by decide) swMatch_2121 rfl
      (.inl rfl) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2152 rfl (by decide) swMatch_2152 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2179 rfl (by decide) swMatch_2179 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2200 rfl (by decide) swMatch_2200 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2227 rfl (by decide) swMatch_2227 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2248 rfl (by decide) swMatch_2248 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), trivial⟩

theorem exp0C_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g (chainStop (chainStop 1863 exp0A) exp0B)
      (chainV (chainV (valueOf L g d) exp0A) exp0B) exp0C :=
  ⟨pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2301 rfl (by decide) swMatch_2301 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2322 rfl (by decide) swMatch_2322 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2349 rfl (by decide) swMatch_2349 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2370 rfl (by decide) swMatch_2370 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2397 rfl (by decide) swMatch_2397 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_2418 rfl (by decide) swMatch_2418 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), trivial⟩

theorem exp0D_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g (chainStop (chainStop (chainStop 1863 exp0A) exp0B) exp0C)
      (chainV (chainV (chainV (valueOf L g d) exp0A) exp0B) exp0C) exp0D :=
  ⟨pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), trivial⟩

/-- **The first tile's named barrier and exponentials**: `bar.arrive` of generation 0, then
the exponent arguments `s · scale - scale · max` (`fma.rn.f32x2` by the scale pair), the
exponentials (`ex2.approx` and the software `exp2`), and the half-precision packs, to the
first probability store. -/
theorem step_gen0_pst : StepSpec (.gen 0) := by
  intro P L mem0 g d t u e ins hpre hs hi h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_barArrive_0)
  have hA : At t 1862 (factsAt L g 1862 ⟨.gen 0, i, tt, s, m, l⟩) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      (facts_eq (d := ⟨.gen 0, i, tt, s, m, l⟩) rfl) ▸ h.2.2.2.2⟩
  have hr : t.regs 1017 = some (b32 (kOf L g + 3 + 4 * stOf L g)) :=
    (reg_of h (by table_decide)).trans rfl
  obtain ⟨-, rfl⟩ := fires_barArrive_reg hr (by simp only [stOf, kOf] at hk ⊢; omega)
    (by decide) (by decide) (by decide) (by rw [hpre.block]; decide) hf
  let d0 : D := ⟨.gen 0, i, tt, s, m, l⟩
  have hu' : At (PTX.next t) 1863 (factsFrom (Ref.Live.live 1862) (valueOf L g d0)) := hA.next
  have hch := chain_seg (L := L) (g := g) exp0Pieces 1863 (valueOf L g d0)
    (chainSeg_append _ _ _ _ (exp0A_seg d0) (chainSeg_append _ _ _ _ (exp0B_seg d0)
      (chainSeg_append _ _ _ _ (exp0C_seg d0) (exp0D_seg d0))))
  have hseg : SegD kernel asms L g 416 1863 (factsFrom (Ref.Live.live 1862) (valueOf L g d0)) 2529
      (factsAt L g 2529 ⟨.pst false 0, i, tt, s, m, l⟩) (ExpOk0 L g d0) :=
    ((hch.weaken_start fun _ h => holds_live_sub (by decide +kernel) h).weaken_end
      fun _ h => holds_live_congr (by kernel_rfl) h).iff expOk0_iff.symm
  refine step_of_segD (d' := ⟨.pst false 0, i, tt, s, m, l⟩) (C := ExpOk0 L g d0)
    (fun hC => by simp only [next, d0, hC, ite_true])
    (fun hC => by simp only [next, d0, hC, ite_false])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl hseg hu'

theorem exp1A_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g 2941
      (valueOf L g d) exp1A :=
  ⟨pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), trivial⟩

theorem exp1B_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g (chainStop 2941 exp1A)
      (chainV (valueOf L g d) exp1A) exp1B :=
  ⟨pieceSeg_sw Flow.code_3136 rfl (by decide) swMatch_3136 rfl
      (.inl rfl) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3167 rfl (by decide) swMatch_3167 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3194 rfl (by decide) swMatch_3194 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3215 rfl (by decide) swMatch_3215 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3242 rfl (by decide) swMatch_3242 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3263 rfl (by decide) swMatch_3263 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), trivial⟩

theorem exp1C_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g (chainStop (chainStop 2941 exp1A) exp1B)
      (chainV (chainV (valueOf L g d) exp1A) exp1B) exp1C :=
  ⟨pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3316 rfl (by decide) swMatch_3316 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3337 rfl (by decide) swMatch_3337 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3364 rfl (by decide) swMatch_3364 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3385 rfl (by decide) swMatch_3385 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3412 rfl (by decide) swMatch_3412 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    pieceSeg_sw Flow.code_3433 rfl (by decide) swMatch_3433 rfl
      (.inr ⟨by decide +kernel, by kernel_rfl⟩) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), trivial⟩

theorem exp1D_seg {L : Launch} {g : Nat} (d : D) :
    ChainSeg L g (chainStop (chainStop (chainStop 2941 exp1A) exp1B) exp1C)
      (chainV (chainV (chainV (valueOf L g d) exp1A) exp1B) exp1C) exp1D :=
  ⟨pieceSeg_run (by decide +kernel) (by decide +kernel) (by kernel_rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), trivial⟩

/-- **A loop tile's named barrier and exponentials**: `bar.arrive` of generation 1, then
the exponent arguments `s · scale - scale · mN` (`fma.rn.f32x2` by the scale pair), the
exponentials (`ex2.approx` and the software `exp2`), and the half-precision packs, to the
first probability store. -/
theorem step_gen1_pst : StepSpec (.gen 1) := by
  intro P L mem0 g d t u e ins hpre hs hi h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_barArrive_1)
  have hA : At t 2940 (factsAt L g 2940 ⟨.gen 1, i, tt, s, m, l⟩) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      (facts_eq (d := ⟨.gen 1, i, tt, s, m, l⟩) rfl) ▸ h.2.2.2.2⟩
  have hr : t.regs 1017 = some (b32 (kOf L g + 3 + 4 * stOf L g)) :=
    (reg_of h (by table_decide)).trans rfl
  obtain ⟨-, rfl⟩ := fires_barArrive_reg hr (by simp only [stOf, kOf] at hk ⊢; omega)
    (by decide) (by decide) (by decide) (by rw [hpre.block]; decide) hf
  let d0 : D := ⟨.gen 1, i, tt, s, m, l⟩
  have hu' : At (PTX.next t) 2941 (factsFrom (Ref.Live.live 2940) (valueOf L g d0)) := hA.next
  have hch := chain_seg (L := L) (g := g) exp1Pieces 2941 (valueOf L g d0)
    (chainSeg_append _ _ _ _ (exp1A_seg d0) (chainSeg_append _ _ _ _ (exp1B_seg d0)
      (chainSeg_append _ _ _ _ (exp1C_seg d0) (exp1D_seg d0))))
  have hseg : SegD kernel asms L g 353 2941 (factsFrom (Ref.Live.live 2940) (valueOf L g d0)) 3544
      (factsAt L g 3544 ⟨.pst true 0, i, tt, s, m, l⟩) (ExpOk1 L g d0) :=
    ((hch.weaken_start fun _ h => holds_live_sub (by decide +kernel) h).weaken_end
      fun _ h => holds_live_congr (by kernel_rfl) h).iff expOk1_iff.symm
  refine step_of_segD (d' := ⟨.pst true 0, i, tt, s, m, l⟩) (C := ExpOk1 L g d0)
    (fun hC => by simp only [next, d0, hC, ite_true])
    (fun hC => by simp only [next, d0, hC, ite_false])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl hseg hu'

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

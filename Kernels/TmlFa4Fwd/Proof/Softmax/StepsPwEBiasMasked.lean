-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.StepsPwE
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # The first round's bias successor with a masked maximum

The segment carries the negative-infinity maximum into the biased round. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (i32 sub32 addi scmpi add32 shrs shru sel scmp andi)
open PTX.Kernels.TmlFa4Fwd.Proof.Mma (neg32)

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private def pwBiNMid5032 (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) :
    List (Nat × Value) :=
  (441, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 441) ::
  (1062, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 1062) ::
  (1069, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 1069) ::
  (1215, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 1215) ::
  (1229, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 1229) ::
  (1230, negS p) ::
  (1359, .bits 32 (r299 p L g v)) ::
  (1361, .bits 32 (r301 p L g v)) ::
  (2390, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 2390) ::
  (2535, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 2535) ::
  (5127, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 5127) ::
  (6495, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 6495) ::
  (6497, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 6497) ::
  (7132, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7132) ::
  (7248, .bits 32 (sub32 (r299 p L g v) (r166 p L g v))) ::
  (7249, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 1229) ::
  (7250, .bits 32 (i32 1)) ::
  (7251, ninf32) ::
  (7253, .bits 32 (i32 1)) ::
  (7257, .float .f32 x) ::
  (7258, .bits 32 (i32 1)) ::
  (7500, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7500) ::
  (7501, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7501) ::
  (7502, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7502) ::
  (7503, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7503) ::
  (7506, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7506) ::
  (7896, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 7896) :: []

private def pwBiNMid5046 (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) :
    List (Nat × Value) :=
  (631, .pred (stg L g)) ::
  (3967, .bits 32 (tidW L g)) ::
  (3970, .bits 32 (tmS L g)) ::
  (3971, .bits 32 (Mma.ori (tmS L g) 96)) ::
  (3972, .bits 32 (Mma.ori (tmS L g) 32)) ::
  (3973, .bits 32 (Mma.ori (tmS L g) 64)) ::
  (3976, .bits 32 (rowSb L g)) ::
  (3977, .bits 32 (bOff L g)) ::
  (3978, .bits 32 (add32 (rowSb L g) (bOff L g))) ::
  pwBiNMid5032 p L g v x

private def pwBiNMid5070 (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) :
    List (Nat × Value) :=
  (3982, .bits 32 (bAddr L g (bOffs.getD 0 0))) ::
  (3986, .bits 32 (bAddr L g (bOffs.getD 1 0))) ::
  (3990, .bits 32 (bAddr L g (bOffs.getD 2 0))) ::
  (3994, .bits 32 (bAddr L g (bOffs.getD 3 0))) ::
  (3998, .bits 32 (bAddr L g (bOffs.getD 4 0))) ::
  (4002, .bits 32 (bAddr L g (bOffs.getD 5 0))) ::
  pwBiNMid5046 p L g v x

private def pwBiNMid5094 (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) :
    List (Nat × Value) :=
  (4006, .bits 32 (bAddr L g (bOffs.getD 6 0))) ::
  (4010, .bits 32 (bAddr L g (bOffs.getD 7 0))) ::
  (4014, .bits 32 (bAddr L g (bOffs.getD 8 0))) ::
  (4018, .bits 32 (bAddr L g (bOffs.getD 9 0))) ::
  (4022, .bits 32 (bAddr L g (bOffs.getD 10 0))) ::
  (4026, .bits 32 (bAddr L g (bOffs.getD 11 0))) ::
  pwBiNMid5070 p L g v x

private def pwBiNMid5102 (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) :
    List (Nat × Value) :=
  (4030, .bits 32 (bAddr L g (bOffs.getD 12 0))) ::
  (4034, .bits 32 (bAddr L g (bOffs.getD 13 0))) ::
  pwBiNMid5094 p L g v x

private theorem pwBiN_seg1a (hp : Pre p L m) (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5022 ((630, .pred false) :: pwMid p L g v (ninf32) x)
      5032 (pwBiNMid5032 p L g v x) := by
  have hparams := params hp
  unfold pwMid pwBiNMid5032
  seg_sym using (soft_seg)

private theorem pwBiN_seg1b (hp : Pre p L m) (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5032 (pwBiNMid5032 p L g v x) 5046
      (pwBiNMid5046 p L g v x) := by
  have hparams := params hp
  unfold pwBiNMid5046 pwBiNMid5032
  seg_sym using (soft_seg)

private theorem pwBiN_seg2 (hp : Pre p L m) (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5046 (pwBiNMid5046 p L g v x) 5070
      (pwBiNMid5070 p L g v x) := by
  have hparams := params hp
  unfold pwBiNMid5070 pwBiNMid5046 pwBiNMid5032
  seg_sym using (soft_seg)

private theorem pwBiN_seg3 (hp : Pre p L m) (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5070 (pwBiNMid5070 p L g v x) 5094
      (pwBiNMid5094 p L g v x) := by
  have hparams := params hp
  unfold pwBiNMid5094 pwBiNMid5070 pwBiNMid5046 pwBiNMid5032
  seg_sym using (soft_seg)

private theorem pwBiN_seg4a (hp : Pre p L m) (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5094 (pwBiNMid5094 p L g v x) 5102
      (pwBiNMid5102 p L g v x) := by
  have hparams := params hp
  unfold pwBiNMid5102 pwBiNMid5094 pwBiNMid5070 pwBiNMid5046 pwBiNMid5032
  seg_sym using (soft_seg)

private abbrev biasVN (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) : V :=
  { v with
    ppar := i32 1, spar := i32 1, mf := false, mr := 0, rs := x,
    nb := sub32 (r299 p L g v) (r166 p L g v), bt := addi (r169 p L g v) (-1),
    bpar := i32 1 }

private theorem vof_eqN (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) (reg : Nat)
    (h : reg ∈ [441, 1062, 1069, 1215, 2390, 2535, 5127, 6495, 6497, 7132, 7500, 7501, 7502,
      7503, 7506, 7896]) :
    valueOf p L g ⟨.pwend .first, v, 0, []⟩ reg =
      valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) reg := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

private def pwBiNMid5109 (p : Params) (L : Launch) (g : Nat) (v : V) (x : ℝ) :
    List (Nat × Value) :=
  (441, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 441) ::
  (631, .pred (stg L g)) ::
  (632, .pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ::
  (1062, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 1062) ::
  (1069, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 1069) ::
  (1215, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 1215) ::
  (1229, valueOf p L g ⟨.pwend .first, v, 0, []⟩ 1229) ::
  (1230, negS p) ::
  (1359, .bits 32 (r299 p L g v)) ::
  (1361, .bits 32 (r301 p L g v)) ::
  (2390, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 2390) ::
  (2535, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 2535) ::
  (3964, sbSi L g 80) ::
  (3970, .bits 32 (tmS L g)) ::
  (3971, .bits 32 (Mma.ori (tmS L g) 96)) ::
  (3972, .bits 32 (Mma.ori (tmS L g) 32)) ::
  (3973, .bits 32 (Mma.ori (tmS L g) 64)) ::
  (3976, .bits 32 (rowSb L g)) ::
  (3977, .bits 32 (bOff L g)) ::
  (3982, .bits 32 (bAddr L g (bOffs.getD 0 0))) ::
  (3986, .bits 32 (bAddr L g (bOffs.getD 1 0))) ::
  (3990, .bits 32 (bAddr L g (bOffs.getD 2 0))) ::
  (3994, .bits 32 (bAddr L g (bOffs.getD 3 0))) ::
  (3998, .bits 32 (bAddr L g (bOffs.getD 4 0))) ::
  (4002, .bits 32 (bAddr L g (bOffs.getD 5 0))) ::
  (4006, .bits 32 (bAddr L g (bOffs.getD 6 0))) ::
  (4010, .bits 32 (bAddr L g (bOffs.getD 7 0))) ::
  (4014, .bits 32 (bAddr L g (bOffs.getD 8 0))) ::
  (4018, .bits 32 (bAddr L g (bOffs.getD 9 0))) ::
  (4022, .bits 32 (bAddr L g (bOffs.getD 10 0))) ::
  (4026, .bits 32 (bAddr L g (bOffs.getD 11 0))) ::
  (4030, .bits 32 (bAddr L g (bOffs.getD 12 0))) ::
  (4034, .bits 32 (bAddr L g (bOffs.getD 13 0))) ::
  (4037, .bits 32 (sbS L g)) ::
  (5127, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 5127) ::
  (6495, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 6495) ::
  (6497, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 6497) ::
  (7132, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7132) ::
  (7248, .bits 32 (sub32 (r299 p L g v) (r166 p L g v))) ::
  (7249, .bits 32 (addi (r169 p L g v) (-1))) ::
  (7250, .bits 32 (i32 1)) ::
  (7251, ninf32) ::
  (7253, .bits 32 (i32 1)) ::
  (7257, .float .f32 x) ::
  (7258, .bits 32 (i32 1)) ::
  (7500, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7500) ::
  (7501, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7501) ::
  (7502, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7502) ::
  (7503, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7503) ::
  (7506, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7506) ::
  (7896, valueOf p L g (D.mk' (.ws .bias) (biasVN p L g v x)) 7896) :: []

private theorem pwBiN_seg4b (hp : Pre p L m) (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5102 (pwBiNMid5102 p L g v x) 5109
      (pwBiNMid5109 p L g v x) := by
  have hparams := params hp
  unfold pwBiNMid5109 pwBiNMid5102 pwBiNMid5094 pwBiNMid5070 pwBiNMid5046 pwBiNMid5032
  have hv := vof_eqN p L g v x
  simp only [hv 441 (by decide), hv 1062 (by decide), hv 1069 (by decide), hv 1215 (by decide),
    hv 2390 (by decide), hv 2535 (by decide), hv 5127 (by decide), hv 6495 (by decide),
    hv 6497 (by decide), hv 7132 (by decide), hv 7500 (by decide), hv 7501 (by decide),
    hv 7502 (by decide), hv 7503 (by decide), hv 7506 (by decide), hv 7896 (by decide)]
  seg_sym using (soft_seg)

private theorem pwBiN_close_a1 (v : V) (x : ℝ) {regs : Nat → Option Value}
    (h : Holds regs (pwBiNMid5109 p L g v x)) {reg : Nat} (hb : reg < 1300)
    (hr : reg ∈ Flow.live 5109) :
    regs reg = some (valueOfD p L g (D.mk' (.ws .bias) (biasVN p L g v x)) reg) := by
  have hmem : reg ∈ Flow.live_5109 := hr
  simp only [Flow.live_5109, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (refine holds_mem h ?_
       simp only [pwBiNMid5109, List.mem_cons, List.not_mem_nil, or_false]
       repeat first | exact Or.inl rfl | apply Or.inr)

private theorem holds_of_forallN {regs : Nat → Option Value} {F : List (Nat × Value)}
    (h : ∀ rv ∈ F, regs rv.1 = some rv.2) : Holds regs F := by
  induction F with
  | nil => trivial
  | cons rv rest ih => exact ⟨h rv (by simp), ih fun q hq => h q (by simp [hq])⟩

private theorem pwBiN_close_a2 (v : V) (x : ℝ) {regs : Nat → Option Value}
    (h : Holds regs (pwBiNMid5109 p L g v x)) {reg : Nat} (h1 : 1300 ≤ reg) (h2 : reg < 2000)
    (hr : reg ∈ Flow.live 5109) :
    regs reg = some (valueOfD p L g (D.mk' (.ws .bias) (biasVN p L g v x)) reg) := by
  have hmem : reg ∈ Flow.live_5109 := hr
  have hor : reg = 1359 ∨ reg = 1361 := by
    simp only [Flow.live_5109, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hor with rfl | rfl
  · have h299 : r299 p L g (biasVN p L g v x) = r299 p L g v := by
      simp only [r299, r166, r168, r165, r1808]
    change regs 1359 = some (.bits 32 (r299 p L g (biasVN p L g v x)))
    rw [h299]
    exact h.2.2.2.2.2.2.2.2.1
  · have h301 : r301 p L g (biasVN p L g v x) = r301 p L g v := by
      simp only [r301, r165]
    change regs 1361 = some (.bits 32 (r301 p L g (biasVN p L g v x)))
    rw [h301]
    exact h.2.2.2.2.2.2.2.2.2.1

private theorem pwBiN_close_a3 (v : V) (x : ℝ) {regs : Nat → Option Value}
    (h : Holds regs (pwBiNMid5109 p L g v x)) {reg : Nat} (h1 : 2000 ≤ reg) (h2 : reg < 3970)
    (hr : reg ∈ Flow.live 5109) :
    regs reg = some (valueOfD p L g (D.mk' (.ws .bias) (biasVN p L g v x)) reg) := by
  have hmem : reg ∈ Flow.live_5109 := hr
  simp only [Flow.live_5109, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (refine holds_mem h ?_
       simp only [pwBiNMid5109, List.mem_cons, List.not_mem_nil, or_false]
       repeat first | exact Or.inl rfl | apply Or.inr)

private theorem pwBiN_close_b (v : V) (x : ℝ) {regs : Nat → Option Value}
    (h : Holds regs (pwBiNMid5109 p L g v x)) {reg : Nat} (h1 : 3970 ≤ reg) (h2 : reg < 4018)
    (hr : reg ∈ Flow.live 5109) :
    regs reg = some (valueOfD p L g (D.mk' (.ws .bias) (biasVN p L g v x)) reg) := by
  have hmem : reg ∈ Flow.live_5109 := hr
  simp only [Flow.live_5109, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (refine holds_mem h ?_
       simp only [pwBiNMid5109, List.mem_cons, List.not_mem_nil, or_false]
       repeat first | exact Or.inl rfl | apply Or.inr)

private theorem pwBiN_close_c (v : V) (x : ℝ) {regs : Nat → Option Value}
    (h : Holds regs (pwBiNMid5109 p L g v x)) {reg : Nat} (hb : 4018 ≤ reg)
    (hr : reg ∈ Flow.live 5109) :
    regs reg = some (valueOfD p L g (D.mk' (.ws .bias) (biasVN p L g v x)) reg) := by
  have hmem : reg ∈ Flow.live_5109 := hr
  simp only [Flow.live_5109, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (refine holds_mem h ?_
       simp only [pwBiNMid5109, List.mem_cons, List.not_mem_nil, or_false]
       repeat first | exact rfl | exact Or.inl rfl | apply Or.inr)

private theorem pwBiN_close (v : V) (x : ℝ) :
    ∃ n, Seg kernel Assumptions.all L g n 5109 (pwBiNMid5109 p L g v x) 5109
      (factsD p L g (D.mk' (.ws .bias) (biasVN p L g v x))) :=
  ⟨0, fun t h => ⟨t, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by
    refine holds_of_forallN fun rv hmem => ?_
    simp only [factsD, factsFrom, List.mem_map] at hmem
    obtain ⟨reg', hr', rfl⟩ := hmem
    by_cases h0 : reg' < 1300
    · exact pwBiN_close_a1 v x h.2.2.2.2 h0 hr'
    · by_cases h1 : reg' < 2000
      · exact pwBiN_close_a2 v x h.2.2.2.2 (by omega) h1 hr'
      · by_cases h2 : reg' < 3970
        · exact pwBiN_close_a3 v x h.2.2.2.2 (by omega) h2 hr'
        · by_cases h3 : reg' < 4018
          · exact pwBiN_close_b v x h.2.2.2.2 (by omega) h3 hr'
          · exact pwBiN_close_c v x h.2.2.2.2 (by omega) hr'⟩⟩

theorem pwBiN (hp : Pre p L m) (v : V) (x : ℝ)
    (_h1 : ¬ scmpi .lt .s (sub32 (r169 p L g v) (r299 p L g v)) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 5022 ((630, .pred false) :: pwMid p L g v (ninf32) x) 5109
      (factsD p L g (D.mk' (.ws .bias) { v with
          ppar := i32 1, spar := i32 1, mf := false, mr := 0, rs := x,
          nb := sub32 (r299 p L g v) (r166 p L g v), bt := addi (r169 p L g v) (-1),
          bpar := i32 1 })) :=
  Seg.comp_ex (pwBiN_seg1a hp v x)
    (Seg.comp_ex (pwBiN_seg1b hp v x)
      (Seg.comp_ex (pwBiN_seg2 hp v x)
        (Seg.comp_ex (pwBiN_seg3 hp v x)
          (Seg.comp_ex (pwBiN_seg4a hp v x)
            (Seg.comp_ex (pwBiN_seg4b hp v x) (pwBiN_close v x))))))

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

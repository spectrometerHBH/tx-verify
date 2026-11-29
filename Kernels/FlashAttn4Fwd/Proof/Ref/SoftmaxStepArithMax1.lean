-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepArithBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepWaitLd

public section

/-! # Loop tile row-maximum arithmetic step (`ldW3_alphaSt`) and shared switch helpers -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

set_option maxRecDepth 100000

theorem swMatch_2121 : Assumption.cuteExp2.matchAt kernel 2121 = some m2121 := by
  rfl

theorem swMatch_2152 : Assumption.cuteExp2.matchAt kernel 2152 = some m2152 := by
  rfl

theorem swMatch_2179 : Assumption.cuteExp2.matchAt kernel 2179 = some m2179 := by
  rfl

theorem swMatch_2200 : Assumption.cuteExp2.matchAt kernel 2200 = some m2200 := by
  rfl

theorem swMatch_2227 : Assumption.cuteExp2.matchAt kernel 2227 = some m2227 := by
  rfl

theorem swMatch_2248 : Assumption.cuteExp2.matchAt kernel 2248 = some m2248 := by
  rfl

theorem swMatch_2301 : Assumption.cuteExp2.matchAt kernel 2301 = some m2301 := by
  rfl

theorem swMatch_2322 : Assumption.cuteExp2.matchAt kernel 2322 = some m2322 := by
  rfl

theorem swMatch_2349 : Assumption.cuteExp2.matchAt kernel 2349 = some m2349 := by
  rfl

theorem swMatch_2370 : Assumption.cuteExp2.matchAt kernel 2370 = some m2370 := by
  rfl

theorem swMatch_2397 : Assumption.cuteExp2.matchAt kernel 2397 = some m2397 := by
  rfl

theorem swMatch_2418 : Assumption.cuteExp2.matchAt kernel 2418 = some m2418 := by
  rfl

theorem swMatch_3136 : Assumption.cuteExp2.matchAt kernel 3136 = some m3136 := by
  rfl

theorem swMatch_3167 : Assumption.cuteExp2.matchAt kernel 3167 = some m3167 := by
  rfl

theorem swMatch_3194 : Assumption.cuteExp2.matchAt kernel 3194 = some m3194 := by
  rfl

theorem swMatch_3215 : Assumption.cuteExp2.matchAt kernel 3215 = some m3215 := by
  rfl

theorem swMatch_3242 : Assumption.cuteExp2.matchAt kernel 3242 = some m3242 := by
  rfl

theorem swMatch_3263 : Assumption.cuteExp2.matchAt kernel 3263 = some m3263 := by
  rfl

theorem swMatch_3316 : Assumption.cuteExp2.matchAt kernel 3316 = some m3316 := by
  rfl

theorem swMatch_3337 : Assumption.cuteExp2.matchAt kernel 3337 = some m3337 := by
  rfl

theorem swMatch_3364 : Assumption.cuteExp2.matchAt kernel 3364 = some m3364 := by
  rfl

theorem swMatch_3385 : Assumption.cuteExp2.matchAt kernel 3385 = some m3385 := by
  rfl

theorem swMatch_3412 : Assumption.cuteExp2.matchAt kernel 3412 = some m3412 := by
  rfl

theorem swMatch_3433 : Assumption.cuteExp2.matchAt kernel 3433 = some m3433 := by
  rfl

/-- The packs of the last load's words. -/
theorem segMax1_packs {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 16 2780
      (factsFrom (Ref.Live.live 2779 ++ ldRegs true 3)
        (valueEx (valueOf L g { d with site := .ldW true 3 }) [])) 2796
      (factsFrom (Ref.Live.live 2796) (valueEx (valueOf L g { d with site := .ldW true 3 })
        (packVals (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
          (ldPacks true 3) ++ [])))
      (packsOk (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
        (ldPacks true 3) = true) :=
  SegD.packs (liveT := Ref.Live.live 2796) noPack_asms (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (segFree_asms (by decide +kernel))
    (by decide +kernel)

/-- The unpacks and the `max.f32` chain of the row maximum, with the reference maximum. -/
theorem segMax1_2796 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 130 2796
      (factsFrom (Ref.Live.live 2796) (valueEx (valueOf L g { d with site := .ldW true 3 })
        (packVals (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
          (ldPacks true 3) ++ []))) 2926
      (factsFrom (Ref.Live.live 2926) (valueEx (valueOf L g { d with site := .ldW true 3 })
        (exMax1_2926 L d ++ (packVals (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
          (ldPacks true 3) ++ []))))
      (rCond (valueEx (valueOf L g { d with site := .ldW true 3 })
        (packVals (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
          (ldPacks true 3) ++ [])) readsMax1_2796) := by
  refine SegD.reads (pc := 2796) (keys := [2386]) (by decide +kernel) (by decide +kernel)
    (by kernel_rfl) (by decide +kernel) (noItemRule_asms _) (segFree_asms (by decide +kernel))
    (ideal_max_range (by decide +kernel)) (decline_max_range (by decide +kernel))
    (by kernel_rfl) rfl (by decide +kernel) (by decide +kernel)

theorem segMax1_2926 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 9 2926 (factsFrom (Ref.Live.live 2926)
      (valueEx (valueOf L g { d with site := .ldW true 3 }) (exMax1_2926 L d ++
        (packVals (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
          (ldPacks true 3) ++ [])))) 2935
      (factsAt L g 2935 { d with site := .alphaSt })
      (oCond (valueEx (valueOf L g { d with site := .ldW true 3 }) (exMax1_2926 L d ++
        (packVals (valueEx (valueOf L g { d with site := .ldW true 3 }) [])
          (ldPacks true 3) ++ []))) max1T) :=
  (SegD.outs (pc := 2926) (liveT := Ref.Live.live 2935) (by decide +kernel) (by decide +kernel)
    (by kernel_rfl) (by decide +kernel) (orules_asms _ _ (by decide +kernel))
    (by decide +kernel)).weaken_end fun _ h => holds_live_congr (by kernel_rfl) h

theorem segMax1_addr {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (d : D) :
    Seg kernel asms L g 4 2935 (factsAt L g 2935 { d with site := .alphaSt }) 2939
      (factsAt L g 2939 { d with site := .alphaSt }) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have htid : tidOf L g < 512 := hpre.block ▸ Nat.mod_lt _ (by rw [hpre.block]; decide)
  intro t h
  ar_seg_with h [] using exact alpha_addr _ _ htid hbase

/-- **A loop tile's last wait, row maximum and lazy rescale**: the implicit wait of the last
load, the maximum `mx` of the reference maximum and the scores, its test against `-∞`,
`gap = sc · (m - mx)` and `2 ^ gap`, then the selections by `gap ≥ -8` of the new reference
maximum (`mNV`), the exponent maximum (`mExpV`) and the register of `α` (`alphaV`), to the store
of `α`. -/
theorem step_ldW3_alphaSt : StepSpec (.ldW true 3) := by
  intro P L mem0 g d t u e ins hpre hs hi h hc hf
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  let d0 : D := ⟨.ldW true 3, i, tt, s, m, l⟩
  have hu' : At u 2780 (factsFrom (Ref.Live.live 2779 ++ ldRegs true 3)
      (valueEx (valueOf L g { d0 with site := .ldW true 3 }) [])) := hu
  have hseg := ((((segMax1_packs (L := L) (g := g) d0).comp (segMax1_2796 (L := L) (g := g)
    d0)).comp (segMax1_2926 (L := L) (g := g) d0)).comp
    (SegD.of_seg (segMax1_addr (L := L) (g := g) hpre d0))).of_len (n := 159) rfl
  refine step_of_segD (d' := ⟨.alphaSt, i, tt, s, m, l⟩) (C := Max1Ok L g d0)
    (fun hC => by
      have h' : WaitOk L g true 3 d0 := waitOk_max1.mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g true 3 d0 := mt waitOk_max1.mp hC
      simp only [next, d0, h', ite_false])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
    (hseg.iff (by simp only [Max1Ok, and_true, and_assoc]; exact Iff.rfl)) hu'

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

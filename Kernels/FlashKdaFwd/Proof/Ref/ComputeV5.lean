-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute
open PTX PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Flow (matrixVals matrixDstBits fires_matrix_recv afterMatrix_ok afterMatrix_fault
  matrixVals_length factsFrom valueEx)
open PTX.Flow.Code (at_afterMatrix)

noncomputable section
set_option maxRecDepth 4096

variable {L : Launch} {g : Nat} {d0 d : D}

private theorem adjacent_matrix_step {i : MatrixInstr} {after : List Value → D}
    (hcode : kernel.code[d.site.pc]? = some ⟨none, .matrix i⟩)
    (hop : ∀ m, i.op ≠ .move m) (hw : matrixDstBits i.op = 32) (hnd : i.dsts.Nodup)
    (hnext : ∀ own recv, Thread.next L g d ⟨d.site.pc, .matrix i.op own recv⟩ =
      match matrixVals 32 i.dsts.length recv with
      | .ok vs => some (some (after vs))
      | .error _ => none)
    (hpc : ∀ vs, d.site.pc + 1 = (after vs).site.pc)
    (hsub : ∀ vs, (after vs).site.sub = 0)
    (hacc : ∀ vs, (after vs).site.acc = [])
    (hcover : ∀ vs, subAsc ((live (after vs).site.pc).filter fun r => !i.dsts.contains r)
      (live d.site.pc) = true)
    (hval : ∀ vs, valueOf (after vs) = valueEx (valueOf d) (i.dsts.zip vs)) :
    (siteMachine (codeFrom L g d0)).StepAt d := by
  refine V5.Step.stepAt_of_post (C := siteMachine (codeFrom L g d0)) hcode rfl trivial ?_
  intro t e u ht _ hf
  obtain ⟨own, recv, rfl, hu⟩ := fires_matrix_recv hop hf
  rw [hw] at hu
  subst u
  cases hv : matrixVals 32 i.dsts.length recv with
  | error f =>
    apply V5.Step.Post.fault (f := f)
    · change Thread.next L g d ⟨d.site.pc, .matrix i.op own recv⟩ = none
      rw [hnext, hv]
    · rw [afterMatrix_fault hv]
  | ok vs =>
    rw [afterMatrix_ok hv]
    have hat := at_afterMatrix ht.1 ht.2.2.2.1 ht.2.2.2.2 hnd (vs := vs)
    refine V5.Step.Post.here (d' := after vs) ?_
      ⟨hat.1.trans (hpc vs), hat.2.1.trans (hsub vs).symm,
        hat.2.2.1.trans (hacc vs).symm, hat.2.2.2.1, ?_⟩ trivial
    · change Thread.next L g d ⟨d.site.pc, .matrix i.op own recv⟩ = some (some (after vs))
      rw [hnext, hv]
    · change PTX.Proof.Holds _ (factsFrom (live (after vs).site.pc) (valueOf (after vs)))
      exact holds_after (matrixVals_length hv).1.symm hat.2.2.2.2 (hcover vs)
        (fun r _ => congrFun (hval vs) r)

variable {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

private def asMatrix (ins : Instr) : MatrixInstr :=
  match ins.op with
  | .matrix i => i
  | _ => { op := .transpose }

-- Each use names the warp MMA state and its decoded instruction in the certificate.
local macro "adjacent_mma " n:num shard:ident entry:num : tactic => do
  let cert := shard.getId
  let pc := Lean.mkIdent (cert ++ Lean.Name.mkSimple s!"pc_mma_{entry.getNat}")
  let ins := Lean.mkIdent (cert ++ Lean.Name.mkSimple s!"instr_mma_{entry.getNat}")
  let code := Lean.mkIdent (cert ++ Lean.Name.mkSimple s!"code_mma_{entry.getNat}")
  let next := Lean.mkIdent (Lean.Name.mkSimple s!"next_warpMma_{n.getNat}")
  let after := Lean.mkIdent (Lean.Name.mkSimple s!"after_warpMma_{n.getNat}")
  let L := Lean.mkIdent `L
  let g := Lean.mkIdent `g
  let w := Lean.mkIdent `w
  let p := Lean.mkIdent `p
  let x := Lean.mkIdent `x
  `(tactic| exact adjacent_matrix_step (i := asMatrix $ins)
    (after := $after $L $g ⟨.warpMma $n, $w, $p, $x⟩)
    (by
      change Decoded.kernel.code[$pc]? = _
      exact $code)
    (by simp [asMatrix, $ins:term]) rfl (by decide)
    (fun _ _ => by rw [$next:term]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => by kernel_rfl) (fun vs =>
      valueOf_zip (s := .warpMma $n) (w := $w) (p := $p) (x := $x)
        (ds := (asMatrix $ins).dsts) (vs := vs) (by kernel_rfl)))

theorem mma_0_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 0, w, p, x⟩ := by
  adjacent_mma 0 Shard4 4

theorem mma_1_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 1, w, p, x⟩ := by
  adjacent_mma 1 Shard4 5

theorem mma_2_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 2, w, p, x⟩ := by
  adjacent_mma 2 Shard4 6

theorem mma_4_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 4, w, p, x⟩ := by
  adjacent_mma 4 Shard4 11

theorem mma_5_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 5, w, p, x⟩ := by
  adjacent_mma 5 Shard4 12

theorem mma_6_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 6, w, p, x⟩ := by
  adjacent_mma 6 Shard4 13

theorem mma_7_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 7, w, p, x⟩ := by
  adjacent_mma 7 Shard4 14

theorem mma_8_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 8, w, p, x⟩ := by
  adjacent_mma 8 Shard4 16

theorem mma_9_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 9, w, p, x⟩ := by
  adjacent_mma 9 Shard4 17

theorem mma_10_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 10, w, p, x⟩ := by
  adjacent_mma 10 Shard4 18

theorem mma_12_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 12, w, p, x⟩ := by
  adjacent_mma 12 Shard4 23

theorem mma_13_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 13, w, p, x⟩ := by
  adjacent_mma 13 Shard4 24

theorem mma_14_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 14, w, p, x⟩ := by
  adjacent_mma 14 Shard4 25

theorem mma_15_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 15, w, p, x⟩ := by
  adjacent_mma 15 Shard4 26

theorem mma_16_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 16, w, p, x⟩ := by
  adjacent_mma 16 Shard4 28

theorem mma_17_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 17, w, p, x⟩ := by
  adjacent_mma 17 Shard4 29

theorem mma_18_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 18, w, p, x⟩ := by
  adjacent_mma 18 Shard4 30

theorem mma_20_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 20, w, p, x⟩ := by
  adjacent_mma 20 Shard4 35

theorem mma_21_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 21, w, p, x⟩ := by
  adjacent_mma 21 Shard4 36

theorem mma_22_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 22, w, p, x⟩ := by
  adjacent_mma 22 Shard4 37

theorem mma_23_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 23, w, p, x⟩ := by
  adjacent_mma 23 Shard4 38

theorem mma_24_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 24, w, p, x⟩ := by
  adjacent_mma 24 Shard4 40

theorem mma_25_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 25, w, p, x⟩ := by
  adjacent_mma 25 Shard4 41

theorem mma_26_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 26, w, p, x⟩ := by
  adjacent_mma 26 Shard4 42

theorem mma_28_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 28, w, p, x⟩ := by
  adjacent_mma 28 Shard4 47

theorem mma_29_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 29, w, p, x⟩ := by
  adjacent_mma 29 Shard4 48

theorem mma_30_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 30, w, p, x⟩ := by
  adjacent_mma 30 Shard4 49

theorem mma_31_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 31, w, p, x⟩ := by
  adjacent_mma 31 Shard4 50

theorem mma_32_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 32, w, p, x⟩ := by
  adjacent_mma 32 Shard4 52

theorem mma_33_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 33, w, p, x⟩ := by
  adjacent_mma 33 Shard4 53

theorem mma_34_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 34, w, p, x⟩ := by
  adjacent_mma 34 Shard4 54

theorem mma_36_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 36, w, p, x⟩ := by
  adjacent_mma 36 Shard4 59

theorem mma_37_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 37, w, p, x⟩ := by
  adjacent_mma 37 Shard4 60

theorem mma_38_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 38, w, p, x⟩ := by
  adjacent_mma 38 Shard4 61

theorem mma_39_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 39, w, p, x⟩ := by
  adjacent_mma 39 Shard4 62

theorem mma_40_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 40, w, p, x⟩ := by
  adjacent_mma 40 Shard4 64

theorem mma_41_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 41, w, p, x⟩ := by
  adjacent_mma 41 Shard4 65

theorem mma_42_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 42, w, p, x⟩ := by
  adjacent_mma 42 Shard4 66

theorem mma_44_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 44, w, p, x⟩ := by
  adjacent_mma 44 Shard4 71

theorem mma_45_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 45, w, p, x⟩ := by
  adjacent_mma 45 Shard4 72

theorem mma_46_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 46, w, p, x⟩ := by
  adjacent_mma 46 Shard4 73

theorem mma_47_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 47, w, p, x⟩ := by
  adjacent_mma 47 Shard4 74

theorem mma_48_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 48, w, p, x⟩ := by
  adjacent_mma 48 Shard4 76

theorem mma_49_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 49, w, p, x⟩ := by
  adjacent_mma 49 Shard4 77

theorem mma_50_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 50, w, p, x⟩ := by
  adjacent_mma 50 Shard4 78

theorem mma_52_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 52, w, p, x⟩ := by
  adjacent_mma 52 Shard4 83

theorem mma_53_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 53, w, p, x⟩ := by
  adjacent_mma 53 Shard4 84

theorem mma_54_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 54, w, p, x⟩ := by
  adjacent_mma 54 Shard4 85

theorem mma_55_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 55, w, p, x⟩ := by
  adjacent_mma 55 Shard4 86

theorem mma_56_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 56, w, p, x⟩ := by
  adjacent_mma 56 Shard4 88

theorem mma_57_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 57, w, p, x⟩ := by
  adjacent_mma 57 Shard4 89

theorem mma_58_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 58, w, p, x⟩ := by
  adjacent_mma 58 Shard4 90

theorem mma_59_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 59, w, p, x⟩ := by
  adjacent_mma 59 Shard4 91

theorem mma_60_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 60, w, p, x⟩ := by
  adjacent_mma 60 Shard4 92

theorem mma_61_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 61, w, p, x⟩ := by
  adjacent_mma 61 Shard4 93

theorem mma_62_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 62, w, p, x⟩ := by
  adjacent_mma 62 Shard4 94

theorem mma_64_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 64, w, p, x⟩ := by
  adjacent_mma 64 Shard4 103

theorem mma_66_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 66, w, p, x⟩ := by
  adjacent_mma 66 Shard4 109

theorem mma_68_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 68, w, p, x⟩ := by
  adjacent_mma 68 Shard4 116

theorem mma_70_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 70, w, p, x⟩ := by
  adjacent_mma 70 Shard4 122

theorem mma_72_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 72, w, p, x⟩ := by
  adjacent_mma 72 Shard4 127

theorem mma_73_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 73, w, p, x⟩ := by
  adjacent_mma 73 Shard4 128

theorem mma_74_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 74, w, p, x⟩ := by
  adjacent_mma 74 Shard4 129

theorem mma_76_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 76, w, p, x⟩ := by
  adjacent_mma 76 Shard5 134

theorem mma_77_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 77, w, p, x⟩ := by
  adjacent_mma 77 Shard5 135

theorem mma_78_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 78, w, p, x⟩ := by
  adjacent_mma 78 Shard5 136

theorem mma_80_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 80, w, p, x⟩ := by
  adjacent_mma 80 Shard5 141

theorem mma_81_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 81, w, p, x⟩ := by
  adjacent_mma 81 Shard5 142

theorem mma_82_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 82, w, p, x⟩ := by
  adjacent_mma 82 Shard5 143

theorem mma_84_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 84, w, p, x⟩ := by
  adjacent_mma 84 Shard5 148

theorem mma_85_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 85, w, p, x⟩ := by
  adjacent_mma 85 Shard5 149

theorem mma_86_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 86, w, p, x⟩ := by
  adjacent_mma 86 Shard5 150

theorem mma_88_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 88, w, p, x⟩ := by
  adjacent_mma 88 Shard5 155

theorem mma_89_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 89, w, p, x⟩ := by
  adjacent_mma 89 Shard5 156

theorem mma_90_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 90, w, p, x⟩ := by
  adjacent_mma 90 Shard5 157

theorem mma_92_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 92, w, p, x⟩ := by
  adjacent_mma 92 Shard5 162

theorem mma_93_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 93, w, p, x⟩ := by
  adjacent_mma 93 Shard5 163

theorem mma_94_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 94, w, p, x⟩ := by
  adjacent_mma 94 Shard5 164

theorem mma_96_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 96, w, p, x⟩ := by
  adjacent_mma 96 Shard5 169

theorem mma_97_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 97, w, p, x⟩ := by
  adjacent_mma 97 Shard5 170

theorem mma_98_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 98, w, p, x⟩ := by
  adjacent_mma 98 Shard5 171

theorem mma_100_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 100, w, p, x⟩ := by
  adjacent_mma 100 Shard5 176

theorem mma_101_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 101, w, p, x⟩ := by
  adjacent_mma 101 Shard5 177

theorem mma_102_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.warpMma 102, w, p, x⟩ := by
  adjacent_mma 102 Shard5 178

end
end PTX.Kernels.FlashKdaFwd.Proof.Ref.Compute

-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Cert.Paths2
import Kernels.FlashKdaFwd.Proof.Cert.Paths3
public import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl

public section

/-! # Adjacent tensor issues in the Producer loop

The certified local path prepares the destination and coordinates of the next issue. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

open PTX PTX.V5.Cert PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Flow (holds_of_pointwise mem_factsFrom)

noncomputable section
set_option maxRecDepth 4096

variable {L : Launch} {g : Nat} {d0 : D}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

private theorem tensor_next {t u : TState} {ca grp : Bool} {dst mb : Nat} {off moff : Int}
    {map : Opnd} {cs : List Opnd} {mode : TensorMode} {policy : Option Opnd}
    {pc : Nat} {e : Event} (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor ca grp dst off map cs mb moff none mode policy)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, tensorTmpl] at hf
  cases hp : cachePolicyRead L g t policy with
  | error f => simp [hp, bind, Except.bind, ofExec, Fires] at hf
  | ok accepted =>
    cases hl : tensorLoadCopy L g t ca grp dst off map cs mb moff mode with
    | error f => simp [hp, hl, bind, Except.bind, ofExec, Fires] at hf
    | ok v =>
      obtain ⟨a, s⟩ := v
      by_cases route : TensorRoute L (g / L.block) s.clusterAddress s.group s.sharedBase s.mbar
      · simp only [hp, hl, route, bind, Except.bind, pure, Except.pure, ofExec,
          ↓reduceIte, Fires] at hf
        exact Option.some.inj hf.2
      · simp only [hp, hl, route, bind, Except.bind, throw,
          ofExec, ↓reduceIte, Fires] at hf
        cases hf.2

/-- Transfer a certified path and its register frame to a successor site. -/
theorem copy_lands {d d' : D} {path : List (Nat × Instr)}
    {reads : List (Nat × Value)} {write : (Nat → Option Value) → Nat → Option Value}
    (hread : ∀ R, PTX.Proof.Holds R (facts d) → V5.Cert.Holds R reads)
    (heval : ∀ (R : Nat → Option Value) (cf : Option Bool),
      execPath Assumptions.all L g path
        ⟨d.site.pc + 1, toRegsOver reads R, cf, d.site.sub, d.site.acc, none⟩ =
        some ⟨d'.site.pc, write (toRegsOver reads R), cf, d'.site.sub, d'.site.acc, none⟩)
    (hframe : ∀ R, PTX.Proof.Holds R (facts d) → PTX.Proof.Holds (write R) (facts d'))
    {t : TState} (ht : (codeFrom L g d0).AtD d t) :
    V5.Step.Lands (siteMachine (codeFrom L g d0)) path d' (PTX.next t) := by
  obtain ⟨hpc, hsub, hacc, hf, hr⟩ := ht
  have hrs := toRegsOver_eq_of_holds (hread _ hr)
  refine ⟨⟨d'.site.pc, write t.regs, t.cf, d'.site.sub, d'.site.acc, none⟩, ?_,
    ⟨rfl, rfl, rfl, rfl, hframe t.regs hr⟩, trivial⟩
  have hstate : t = ⟨d.site.pc, t.regs, t.cf, d.site.sub, d.site.acc, none⟩ := by
    cases t with
    | mk pc regs cf sub acc fault =>
      change pc = d.site.pc at hpc
      change sub = d.site.sub at hsub
      change acc = d.site.acc at hacc
      change fault = none at hf
      subst pc sub acc fault
      rfl
  rw [show PTX.next t = ⟨d.site.pc + 1, t.regs, t.cf, d.site.sub, d.site.acc, none⟩ from
    congrArg PTX.next hstate]
  simpa only [hrs] using heval t.regs t.cf

-- The two local word instructions between adjacent tensor issues.
local macro "copy_pair " n:num code:term:max path:term:max after:ident
    src₁:num src₂:num dst₁:num dst₂:num : tactic => do
  let L := Lean.mkIdent `L
  let g := Lean.mkIdent `g
  let d0 := Lean.mkIdent `d0
  let w := Lean.mkIdent `w
  let p := Lean.mkIdent `p
  let x := Lean.mkIdent `x
  `(tactic| (
    let d : D := ⟨.tensorCopy $n, $w, $p, $x⟩
    let d' := $after $L $g d
    refine V5.Step.stepAt_next (C := siteMachine (codeFrom $L $g $d0)) (d := d) (d' := d')
      $code rfl trivial $path (fun _ _ hf => tensor_next hf) ?_
    intro t e ht _ _
    refine ⟨rfl, copy_lands (reads := [($src₁, .bits 32 ($w $src₁)),
        ($src₂, .bits 32 ($w $src₂))])
      (write := fun R =>
        Function.update (Function.update R $dst₁ (some (valueOf d' $dst₁))) $dst₂
          (some (valueOf d' $dst₂)))
      ?_ (fun _ _ => rfl) ?_ ht⟩
    · intro R hr
      exact ⟨PTX.Proof.holds_lookup hr (by kernel_rfl),
        PTX.Proof.holds_lookup hr (by kernel_rfl), trivial⟩
    · intro R hr
      apply holds_of_pointwise
      intro r hm
      change r ∈ live d'.site.pc at hm
      have hc : (live d'.site.pc).all (fun r => r == $dst₁ || r == $dst₂ ||
          (live d.site.pc).contains r) = true := by kernel_rfl
      have hmem := List.all_eq_true.mp hc r hm
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hmem
      by_cases h₁ : r = $dst₁
      · subst r
        rfl
      by_cases h₂ : r = $dst₂
      · subst r
        rfl
      rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
      have hv : valueOf d' r = valueOf d r := by
        unfold valueOf
        have hh : d'.w r = d.w r := by
          simp only [d', $after:term, setW_apply, List.lookup,
            beq_eq_false_iff_ne.mpr h₁, beq_eq_false_iff_ne.mpr h₂, Option.getD_none]
        rw [hh]
        rfl
      rw [hv]
      exact PTX.Proof.holds_mem hr (mem_factsFrom (hmem.resolve_left
        (fun h => h.elim h₁ h₂)))))

theorem copy_16_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 16, w, p, x⟩ := by
  copy_pair 16 Shard2.code_bulkCopy_16 Paths2.path_bulkCopy_16_to_bulkCopy_17_ok
    after_tensorCopy_16 793 321 683 684

theorem copy_17_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 17, w, p, x⟩ := by
  copy_pair 17 Shard2.code_bulkCopy_17 Paths2.path_bulkCopy_17_to_bulkCopy_18_ok
    after_tensorCopy_17 793 321 686 687

theorem copy_18_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 18, w, p, x⟩ := by
  copy_pair 18 Shard2.code_bulkCopy_18 Paths2.path_bulkCopy_18_to_bulkCopy_19_ok
    after_tensorCopy_18 793 321 688 689

theorem copy_19_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 19, w, p, x⟩ := by
  copy_pair 19 Shard2.code_bulkCopy_19 Paths2.path_bulkCopy_19_to_bulkCopy_20_ok
    after_tensorCopy_19 793 321 690 691

theorem copy_20_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 20, w, p, x⟩ := by
  copy_pair 20 Shard2.code_bulkCopy_20 Paths2.path_bulkCopy_20_to_bulkCopy_21_ok
    after_tensorCopy_20 793 321 692 693

theorem copy_21_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 21, w, p, x⟩ := by
  copy_pair 21 Shard2.code_bulkCopy_21 Paths2.path_bulkCopy_21_to_bulkCopy_22_ok
    after_tensorCopy_21 793 321 694 695

theorem copy_22_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 22, w, p, x⟩ := by
  copy_pair 22 Shard2.code_bulkCopy_22 Paths2.path_bulkCopy_22_to_bulkCopy_23_ok
    after_tensorCopy_22 793 321 696 697

theorem copy_23_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 23, w, p, x⟩ := by
  copy_pair 23 Shard2.code_bulkCopy_23 Paths2.path_bulkCopy_23_to_bulkCopy_24_ok
    after_tensorCopy_23 793 321 698 699

theorem copy_24_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 24, w, p, x⟩ := by
  copy_pair 24 Shard2.code_bulkCopy_24 Paths2.path_bulkCopy_24_to_bulkCopy_25_ok
    after_tensorCopy_24 793 321 700 701

theorem copy_25_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 25, w, p, x⟩ := by
  copy_pair 25 Shard2.code_bulkCopy_25 Paths2.path_bulkCopy_25_to_bulkCopy_26_ok
    after_tensorCopy_25 793 321 702 703

theorem copy_26_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 26, w, p, x⟩ := by
  copy_pair 26 Shard2.code_bulkCopy_26 Paths2.path_bulkCopy_26_to_bulkCopy_27_ok
    after_tensorCopy_26 793 321 704 705

theorem copy_27_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 27, w, p, x⟩ := by
  copy_pair 27 Shard2.code_bulkCopy_27 Paths2.path_bulkCopy_27_to_bulkCopy_28_ok
    after_tensorCopy_27 793 321 706 707

theorem copy_28_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 28, w, p, x⟩ := by
  copy_pair 28 Shard2.code_bulkCopy_28 Paths2.path_bulkCopy_28_to_bulkCopy_29_ok
    after_tensorCopy_28 793 321 708 709

theorem copy_29_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 29, w, p, x⟩ := by
  copy_pair 29 Shard2.code_bulkCopy_29 Paths2.path_bulkCopy_29_to_bulkCopy_30_ok
    after_tensorCopy_29 793 321 710 711

theorem copy_30_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 30, w, p, x⟩ := by
  copy_pair 30 Shard2.code_bulkCopy_30 Paths2.path_bulkCopy_30_to_bulkCopy_31_ok
    after_tensorCopy_30 793 321 712 713

theorem copy_86_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 86, w, p, x⟩ := by
  copy_pair 86 Shard3.code_bulkCopy_86 Paths3.path_bulkCopy_86_to_bulkCopy_87_ok
    after_tensorCopy_86 916 321 807 808

theorem copy_87_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 87, w, p, x⟩ := by
  copy_pair 87 Shard3.code_bulkCopy_87 Paths3.path_bulkCopy_87_to_bulkCopy_88_ok
    after_tensorCopy_87 916 321 810 811

theorem copy_88_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 88, w, p, x⟩ := by
  copy_pair 88 Shard3.code_bulkCopy_88 Paths3.path_bulkCopy_88_to_bulkCopy_89_ok
    after_tensorCopy_88 916 321 812 813

theorem copy_89_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 89, w, p, x⟩ := by
  copy_pair 89 Shard3.code_bulkCopy_89 Paths3.path_bulkCopy_89_to_bulkCopy_90_ok
    after_tensorCopy_89 916 321 814 815

theorem copy_90_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 90, w, p, x⟩ := by
  copy_pair 90 Shard3.code_bulkCopy_90 Paths3.path_bulkCopy_90_to_bulkCopy_91_ok
    after_tensorCopy_90 916 321 816 817

theorem copy_91_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 91, w, p, x⟩ := by
  copy_pair 91 Shard3.code_bulkCopy_91 Paths3.path_bulkCopy_91_to_bulkCopy_92_ok
    after_tensorCopy_91 916 321 818 819

theorem copy_92_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 92, w, p, x⟩ := by
  copy_pair 92 Shard3.code_bulkCopy_92 Paths3.path_bulkCopy_92_to_bulkCopy_93_ok
    after_tensorCopy_92 916 321 820 821

theorem copy_93_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 93, w, p, x⟩ := by
  copy_pair 93 Shard3.code_bulkCopy_93 Paths3.path_bulkCopy_93_to_bulkCopy_94_ok
    after_tensorCopy_93 916 321 822 823

theorem copy_94_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 94, w, p, x⟩ := by
  copy_pair 94 Shard3.code_bulkCopy_94 Paths3.path_bulkCopy_94_to_bulkCopy_95_ok
    after_tensorCopy_94 916 321 824 825

theorem copy_95_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 95, w, p, x⟩ := by
  copy_pair 95 Shard3.code_bulkCopy_95 Paths3.path_bulkCopy_95_to_bulkCopy_96_ok
    after_tensorCopy_95 916 321 826 827

theorem copy_96_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 96, w, p, x⟩ := by
  copy_pair 96 Shard3.code_bulkCopy_96 Paths3.path_bulkCopy_96_to_bulkCopy_97_ok
    after_tensorCopy_96 916 321 828 829

theorem copy_97_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 97, w, p, x⟩ := by
  copy_pair 97 Shard3.code_bulkCopy_97 Paths3.path_bulkCopy_97_to_bulkCopy_98_ok
    after_tensorCopy_97 916 321 830 831

theorem copy_98_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 98, w, p, x⟩ := by
  copy_pair 98 Shard3.code_bulkCopy_98 Paths3.path_bulkCopy_98_to_bulkCopy_99_ok
    after_tensorCopy_98 916 321 832 833

theorem copy_99_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 99, w, p, x⟩ := by
  copy_pair 99 Shard3.code_bulkCopy_99 Paths3.path_bulkCopy_99_to_bulkCopy_100_ok
    after_tensorCopy_99 916 321 834 835

theorem copy_100_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 100, w, p, x⟩ := by
  copy_pair 100 Shard3.code_bulkCopy_100 Paths3.path_bulkCopy_100_to_bulkCopy_101_ok
    after_tensorCopy_100 916 321 836 837

theorem copy_156_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 156, w, p, x⟩ := by
  copy_pair 156 Shard3.code_bulkCopy_156 Paths3.path_bulkCopy_156_to_bulkCopy_157_ok
    after_tensorCopy_156 1043 321 936 937

theorem copy_157_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 157, w, p, x⟩ := by
  copy_pair 157 Shard3.code_bulkCopy_157 Paths3.path_bulkCopy_157_to_bulkCopy_158_ok
    after_tensorCopy_157 321 1043 940 939

theorem copy_158_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 158, w, p, x⟩ := by
  copy_pair 158 Shard3.code_bulkCopy_158 Paths3.path_bulkCopy_158_to_bulkCopy_159_ok
    after_tensorCopy_158 321 1043 942 941

theorem copy_159_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 159, w, p, x⟩ := by
  copy_pair 159 Shard3.code_bulkCopy_159 Paths3.path_bulkCopy_159_to_bulkCopy_160_ok
    after_tensorCopy_159 321 1043 944 943

theorem copy_160_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 160, w, p, x⟩ := by
  copy_pair 160 Shard3.code_bulkCopy_160 Paths3.path_bulkCopy_160_to_bulkCopy_161_ok
    after_tensorCopy_160 321 1043 946 945

theorem copy_161_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 161, w, p, x⟩ := by
  copy_pair 161 Shard3.code_bulkCopy_161 Paths3.path_bulkCopy_161_to_bulkCopy_162_ok
    after_tensorCopy_161 321 1043 948 947

theorem copy_162_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 162, w, p, x⟩ := by
  copy_pair 162 Shard3.code_bulkCopy_162 Paths3.path_bulkCopy_162_to_bulkCopy_163_ok
    after_tensorCopy_162 321 1043 950 949

theorem copy_163_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 163, w, p, x⟩ := by
  copy_pair 163 Shard3.code_bulkCopy_163 Paths3.path_bulkCopy_163_to_bulkCopy_164_ok
    after_tensorCopy_163 321 1043 952 951

theorem copy_164_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 164, w, p, x⟩ := by
  copy_pair 164 Shard3.code_bulkCopy_164 Paths3.path_bulkCopy_164_to_bulkCopy_165_ok
    after_tensorCopy_164 321 1043 954 953

theorem copy_165_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 165, w, p, x⟩ := by
  copy_pair 165 Shard3.code_bulkCopy_165 Paths3.path_bulkCopy_165_to_bulkCopy_166_ok
    after_tensorCopy_165 321 1043 956 955

theorem copy_166_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 166, w, p, x⟩ := by
  copy_pair 166 Shard3.code_bulkCopy_166 Paths3.path_bulkCopy_166_to_bulkCopy_167_ok
    after_tensorCopy_166 321 1043 958 957

theorem copy_167_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 167, w, p, x⟩ := by
  copy_pair 167 Shard3.code_bulkCopy_167 Paths3.path_bulkCopy_167_to_bulkCopy_168_ok
    after_tensorCopy_167 321 1043 960 959

theorem copy_168_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 168, w, p, x⟩ := by
  copy_pair 168 Shard3.code_bulkCopy_168 Paths3.path_bulkCopy_168_to_bulkCopy_169_ok
    after_tensorCopy_168 321 1043 962 961

theorem copy_169_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 169, w, p, x⟩ := by
  copy_pair 169 Shard3.code_bulkCopy_169 Paths3.path_bulkCopy_169_to_bulkCopy_170_ok
    after_tensorCopy_169 321 1043 964 963

theorem copy_170_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.tensorCopy 170, w, p, x⟩ := by
  copy_pair 170 Shard3.code_bulkCopy_170 Paths3.path_bulkCopy_170_to_bulkCopy_171_ok
    after_tensorCopy_170 321 1043 966 965

end
end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

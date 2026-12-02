-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.ComputeTailRunProofsV5
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.LocalTailV5
import Kernels.FlashKdaFwd.Proof.Ref.ReplaySegmentV5
import Kernels.FlashKdaFwd.Proof.Ref.ProducerV5
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Paths5
import Kernels.FlashKdaFwd.Proof.Cert.Paths6
import Lemmas.V5.Step.Combinators
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Tactics.KernelRfl

public section

/-! # Store event step obligations -/

section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- The sites at the end of a loop body have long segments with several branches.
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat} {d0 : D} (w : Nat → BitVec 64) (p : Nat → Bool)
  (x : Nat → Value)

theorem stepAt_loadEl2_0 (v0 v1 : Value) : (codeFrom L g d0).StepAt ⟨.loadEl2 0 v0 v1, w, p,
    x⟩ := by
  ev_ldv_mid (fun v => ⟨.loadEl3 0 v0 v1 v, w, p, x⟩) trans [next_loadEl2_0]

theorem stepAt_loadEl3_0 (v0 v1 v2 : Value) : (codeFrom L g d0).StepAt ⟨.loadEl3 0 v0 v1 v2, w, p,
    x⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, (cert_code% 3020), rfl, trivial⟩) ?_
  refine step_ldv_last_x (cert_code% 3020) rfl rfl rfl (Nat.lt_irrefl 4) (by decide)
    (fun xa bs v hv _ u hu => ?_) (fun xa bs f hf => ?_)
  · have hv' : rebuild 3 bs = .ok v := hv
    have h1 : At u 3021 (factsAt 3021 ⟨.loadEl3 0 v0 v1 v2, w, p,
          (valueEx x ([1126, 1127, 1128, 1129].zip [v0, v1, v2, v]))⟩) :=
      hu.mono (holds_after (ds := [1126, 1127, 1128, 1129]) (vs := [v0, v1, v2, v]) rfl hu.2.2.2.2
          (by kernel_rfl)
        fun r _ => congrFun (valueOf_zip (by kernel_rfl)) r)
    have hrun := SegD.run_land (liveS := Ref.live 3021) (liveT := Ref.live 3025)
      Rules.rulesFrame (Run.r3021_run L g (valueOf ⟨.loadEl3 0 v0 v1 v2, w, p,
              (valueEx x ([1126, 1127, 1128, 1129].zip [v0, v1, v2, v]))⟩)) rfl
      (by kernel_rfl) (Rules.segFree_range _ _) rfl (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) (by kernel_rfl)
    rw [← valueOf_ex (by kernel_rfl)] at hrun
    exact cont_across (C := codeFrom L g d0)
        (d' := (after_loadEl3_0 L g ⟨.loadEl3 0 v0 v1 v2, w, p, x⟩ v0 v1 v2 v))
      h1 hrun rfl rfl trivial (by simp [codeFrom, next_loadEl3_0, hv'])
  · have hf' : rebuild 3 bs = .error f := hf
    simp [codeFrom, next_loadEl3_0, hf']

theorem stepAt_store_10 : (codeFrom L g d0).StepAt ⟨.store 10, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_10]

theorem stepAt_store_11 : (codeFrom L g d0).StepAt ⟨.store 11, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_11]

theorem stepAt_store_12 : (codeFrom L g d0).StepAt ⟨.store 12, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_12]

theorem stepAt_store_13 : (codeFrom L g d0).StepAt ⟨.store 13, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_13]

theorem stepAt_store_14 : (codeFrom L g d0).StepAt ⟨.store 14, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_14]

theorem stepAt_store_15 : (codeFrom L g d0).StepAt ⟨.store 15, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_15]

theorem stepAt_store_16 : (codeFrom L g d0).StepAt ⟨.store 16, w, p, x⟩ := by
  ev_store _ (by replay_to_site 0) trans [next_store_16]

private theorem local_store_17_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h61 : scmpi .ne .b (addi (w 2117) 8) 128 = true) :
    Local (codeFrom L g d0) ((Site.store 17).pc + 1)
      (factsAt (Site.store 17).pc ⟨.store 17, w, p, x⟩)
      (some (some (after_store_17 L g ⟨.store 17, w, p, x⟩))) := by
  unfold after_store_17
  dsimp only
  simp only [h61, ↓reduceIte]
  lsite

private theorem local_store_17_f_t_seg1a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h61 : scmpi .ne .b (addi (w 2117) 8) 128 = false)
    (h62 : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 17).pc + 1)
      (factsAt (Site.store 17).pc ⟨.store 17, w, p, x⟩) 3084
      (factsAt 3084 ⟨.store 17, w, p, x⟩) := by
  lseg

private theorem local_store_17_f_t_seg1b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 3084
      (factsAt 3084 ⟨.store 17, w, p, x⟩) 3088
      (factsAt 3088 ⟨.store 17,
        setW [(1133, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(63, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) := by
  lseg

private theorem local_store_17_f_t_seg1 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h61 : scmpi .ne .b (addi (w 2117) 8) 128 = false)
    (h62 : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 17).pc + 1)
      (factsAt (Site.store 17).pc ⟨.store 17, w, p, x⟩) 3088
      (factsAt 3088 ⟨.store 17,
        setW [(1133, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(63, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) :=
  Seg.comp_ex (local_store_17_f_t_seg1a w p x h61 h62) (local_store_17_f_t_seg1b w p x)

private theorem local_store_17_f_t_seg2_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1133 : BitVec 64) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.store 17, setW [(1133, v1133)] w, setP [(63, false)] p, x⟩)
      (some (some ⟨.bulkWait 0, w,
        setP [(66, scmpi .gt .u (sel (scmpi .eq .b v1133 2) (i32 2) (i32 0)) 1)] p, x⟩)) := by
  lsite

private theorem local_store_17_f_t_seg2_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1133 : BitVec 64) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.store 17, setW [(1133, v1133)] w, setP [(63, true)] p, x⟩)
      (some (some ⟨.bulkWait 0, w,
        setP [(66, scmpi .gt .u (i32 1) 1)] p, x⟩)) := by
  lsite

private theorem local_store_17_f_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h61 : scmpi .ne .b (addi (w 2117) 8) 128 = false)
    (h62 : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) = true) :
    Local (codeFrom L g d0) ((Site.store 17).pc + 1)
      (factsAt (Site.store 17).pc ⟨.store 17, w, p, x⟩)
      (some (some (after_store_17 L g ⟨.store 17, w, p, x⟩))) := by
  refine Local.cut (local_store_17_f_t_seg1 w p x h61 h62) ?_
  unfold after_store_17
  dsimp only
  simp only [h61, h62, Bool.false_eq_true, ↓reduceIte]
  cases hp : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128
  · simpa [sel] using local_store_17_f_t_seg2_f w p x
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))
  · simpa [sel] using local_store_17_f_t_seg2_t w p x
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))

private theorem local_store_17_f_f (hL : Launched L) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h61 : scmpi .ne .b (addi (w 2117) 8) 128 = false)
    (h62 : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16)) = false) :
    Local (codeFrom L g d0) ((Site.store 17).pc + 1)
      (factsAt (Site.store 17).pc ⟨.store 17, w, p, x⟩)
      (some (some (after_store_17 L g ⟨.store 17, w, p, x⟩))) := by
  unfold after_store_17
  dsimp only
  simp only [h61, h62, Bool.false_eq_true, ↓reduceIte]
  exact Local.cut (by lseg) (local_tail_2997 hL _ _ _ _)

theorem stepAt_store_17 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 17, w, p, x⟩ := by
  ev_store (some (some (after_store_17 L g ⟨.store 17, w, p, x⟩)))
    (by
      cases h61 : scmpi .ne .b (addi (w 2117) 8) 128
      · cases h62 : scmp .eq .b (addi (w 2115) 1) (min32 (max32 (w 2111) (i32 1)) (i32 16))
        · exact local_store_17_f_f hL w p x h61 h62
        · exact local_store_17_f_t w p x h61 h62
      · exact local_store_17_t w p x h61)
    trans [next_store_17]

private theorem tensor_store_next {t u : TState} {map : Opnd} {cs : List Opnd}
    {src pc : Nat} {off : Int} {policy : Option Opnd} {mode : TensorMode} {reduce : Option AtomOp}
    {e : Event} (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensorStore map cs src off policy mode reduce)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f =>
    simp only [hs, bind, Except.bind, ofExec, Fires] at hf
    cases hf.2
  | ok v =>
    obtain ⟨addr, sp⟩ := v
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    exact Option.some.inj hf.2

-- A single word instruction prepares the source of the next tensor store.
local macro "tensor_store_pair " n:num code:term:max path:term:max
    after:ident dst:num : tactic => do
  let L := Lean.mkIdent `L
  let g := Lean.mkIdent `g
  let d0 := Lean.mkIdent `d0
  let w := Lean.mkIdent `w
  let p := Lean.mkIdent `p
  let x := Lean.mkIdent `x
  `(tactic| (
    let d : D := ⟨.tensorCopy $n, $w, $p, $x⟩
    let d' := $after $L $g d
    apply Ref.flowStepAt
    refine V5.Step.stepAt_next (C := Ref.siteMachine (codeFrom $L $g $d0)) (d := d) (d' := d')
      $code rfl trivial $path (fun _ _ hf => tensor_store_next hf) ?_
    intro t e ht _ _
    refine ⟨rfl, Ref.Producer.copy_lands (reads := [(1117, .bits 32 ($w 1117))])
      (write := fun R => Function.update R $dst (some (valueOf d' $dst)))
      ?_ (fun _ _ => rfl) ?_ ht⟩
    · intro R hr
      exact ⟨PTX.Proof.holds_lookup hr (by kernel_rfl), trivial⟩
    · intro R hr
      apply holds_of_pointwise
      intro r hm
      change r ∈ Ref.live d'.site.pc at hm
      have hc : (Ref.live d'.site.pc).all (fun r => r == $dst ||
          (Ref.live d.site.pc).contains r) = true := by kernel_rfl
      have hmem := List.all_eq_true.mp hc r hm
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hmem
      by_cases h : r = $dst
      · subst r
        rfl
      rw [Function.update_of_ne h]
      have hv : valueOf d' r = valueOf d r := by
        unfold valueOf
        have hw : d'.w r = d.w r := by
          simp only [d', $after:term, setW_apply, List.lookup,
            beq_eq_false_iff_ne.mpr h, Option.getD_none]
        rw [hw]
        rfl
      rw [hv]
      exact PTX.Proof.holds_mem hr (mem_factsFrom (hmem.resolve_left h))))

theorem stepAt_tensorCopy_226 : (codeFrom L g d0).StepAt ⟨.tensorCopy 226, w, p, x⟩ := by
  tensor_store_pair 226 Shard5.code_bulkCopy_226 Paths5.path_bulkCopy_226_to_bulkCopy_227_ok
    after_tensorCopy_226 1084

theorem stepAt_tensorCopy_227 : (codeFrom L g d0).StepAt ⟨.tensorCopy 227, w, p, x⟩ := by
  tensor_store_pair 227 Shard5.code_bulkCopy_227 Paths5.path_bulkCopy_227_to_bulkCopy_228_ok
    after_tensorCopy_227 1087

theorem stepAt_tensorCopy_228 : (codeFrom L g d0).StepAt ⟨.tensorCopy 228, w, p, x⟩ := by
  tensor_store_pair 228 Shard5.code_bulkCopy_228 Paths5.path_bulkCopy_228_to_bulkCopy_229_ok
    after_tensorCopy_228 1089

theorem stepAt_tensorCopy_229 : (codeFrom L g d0).StepAt ⟨.tensorCopy 229, w, p, x⟩ := by
  tensor_store_pair 229 Shard5.code_bulkCopy_229 Paths5.path_bulkCopy_229_to_bulkCopy_230_ok
    after_tensorCopy_229 1091

theorem stepAt_tensorCopy_230 : (codeFrom L g d0).StepAt ⟨.tensorCopy 230, w, p, x⟩ := by
  tensor_store_pair 230 Shard5.code_bulkCopy_230 Paths5.path_bulkCopy_230_to_bulkCopy_231_ok
    after_tensorCopy_230 1093

theorem stepAt_tensorCopy_231 : (codeFrom L g d0).StepAt ⟨.tensorCopy 231, w, p, x⟩ := by
  tensor_store_pair 231 Shard5.code_bulkCopy_231 Paths5.path_bulkCopy_231_to_bulkCopy_232_ok
    after_tensorCopy_231 1095

theorem stepAt_tensorCopy_232 : (codeFrom L g d0).StepAt ⟨.tensorCopy 232, w, p, x⟩ := by
  tensor_store_pair 232 Shard5.code_bulkCopy_232 Paths5.path_bulkCopy_232_to_bulkCopy_233_ok
    after_tensorCopy_232 1097

theorem stepAt_tensorCopy_233 : (codeFrom L g d0).StepAt ⟨.tensorCopy 233, w, p, x⟩ := by
  tensor_store_pair 233 Shard5.code_bulkCopy_233 Paths5.path_bulkCopy_233_to_bulkCopy_234_ok
    after_tensorCopy_233 1099

theorem stepAt_tensorCopy_234 : (codeFrom L g d0).StepAt ⟨.tensorCopy 234, w, p, x⟩ := by
  tensor_store_pair 234 Shard5.code_bulkCopy_234 Paths5.path_bulkCopy_234_to_bulkCopy_235_ok
    after_tensorCopy_234 1101

theorem stepAt_tensorCopy_235 : (codeFrom L g d0).StepAt ⟨.tensorCopy 235, w, p, x⟩ := by
  tensor_store_pair 235 Shard5.code_bulkCopy_235 Paths5.path_bulkCopy_235_to_bulkCopy_236_ok
    after_tensorCopy_235 1103

theorem stepAt_tensorCopy_236 : (codeFrom L g d0).StepAt ⟨.tensorCopy 236, w, p, x⟩ := by
  tensor_store_pair 236 Shard6.code_bulkCopy_236 Paths6.path_bulkCopy_236_to_bulkCopy_237_ok
    after_tensorCopy_236 1105

theorem stepAt_tensorCopy_237 : (codeFrom L g d0).StepAt ⟨.tensorCopy 237, w, p, x⟩ := by
  tensor_store_pair 237 Shard6.code_bulkCopy_237 Paths6.path_bulkCopy_237_to_bulkCopy_238_ok
    after_tensorCopy_237 1107

theorem stepAt_tensorCopy_238 : (codeFrom L g d0).StepAt ⟨.tensorCopy 238, w, p, x⟩ := by
  tensor_store_pair 238 Shard6.code_bulkCopy_238 Paths6.path_bulkCopy_238_to_bulkCopy_239_ok
    after_tensorCopy_238 1109

theorem stepAt_tensorCopy_239 : (codeFrom L g d0).StepAt ⟨.tensorCopy 239, w, p, x⟩ := by
  tensor_store_pair 239 Shard6.code_bulkCopy_239 Paths6.path_bulkCopy_239_to_bulkCopy_240_ok
    after_tensorCopy_239 1111

theorem stepAt_tensorCopy_240 : (codeFrom L g d0).StepAt ⟨.tensorCopy 240, w, p, x⟩ := by
  tensor_store_pair 240 Shard6.code_bulkCopy_240 Paths6.path_bulkCopy_240_to_bulkCopy_241_ok
    after_tensorCopy_240 1113

theorem stepAt_tensorCopy_241 : (codeFrom L g d0).StepAt ⟨.tensorCopy 241, w, p, x⟩ := by
  let d : D := ⟨.tensorCopy 241, w, p, x⟩
  let d' := after_tensorCopy_241 L g d
  apply Ref.flowStepAt
  refine V5.Step.stepAt_next (C := Ref.siteMachine (codeFrom L g d0)) (d := d) (d' := d')
    Shard6.code_bulkCopy_241 rfl trivial V5.Step.checkCodeTable_nil
    (fun _ _ hf => tensor_store_next hf) ?_
  intro t e ht _ _
  refine ⟨rfl, PTX.next t, rfl, ?_, trivial⟩
  refine ⟨congrArg (· + 1) ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
  apply holds_of_pointwise
  intro r hm
  change r ∈ Ref.live d'.site.pc at hm
  have hc : (Ref.live d'.site.pc).all (Ref.live d.site.pc).contains = true := by kernel_rfl
  have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hc r hm)
  exact PTX.Proof.holds_mem ht.2.2.2.2 (mem_factsFrom hmem)

private theorem local_bulkCommit_0_seg1 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.bulkCommit 0).pc + 1)
      (factsAt (Site.bulkCommit 0).pc ⟨.bulkCommit 0, w, p, x⟩) 3088
      (factsAt 3088 ⟨.bulkCommit 0,
        setW [(1133, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(63, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) := by
  lseg

private theorem local_bulkCommit_0_seg2_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1133 : BitVec 64) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.bulkCommit 0, setW [(1133, v1133)] w, setP [(63, false)] p, x⟩)
      (some (some ⟨.bulkWait 0, w,
        setP [(66, scmpi .gt .u (sel (scmpi .eq .b v1133 2) (i32 2) (i32 0)) 1)] p, x⟩)) := by
  lsite

private theorem local_bulkCommit_0_seg2_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1133 : BitVec 64) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.bulkCommit 0, setW [(1133, v1133)] w, setP [(63, true)] p, x⟩)
      (some (some ⟨.bulkWait 0, w,
        setP [(66, scmpi .gt .u (i32 1) 1)] p, x⟩)) := by
  lsite

private theorem local_bulkCommit_0_seg2 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    Local (codeFrom L g d0) 3088
      (factsAt 3088 ⟨.bulkCommit 0,
        setW [(1133, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(63, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩)
      (some (some (after_bulkCommit_0 L g ⟨.bulkCommit 0, w, p, x⟩))) := by
  unfold after_bulkCommit_0
  dsimp only
  cases hp : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128
  · simpa [sel] using local_bulkCommit_0_seg2_f w p x
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))
  · simpa [sel] using local_bulkCommit_0_seg2_t w p x
      (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))

theorem stepAt_bulkCommit_0 : (codeFrom L g d0).StepAt ⟨.bulkCommit 0, w, p, x⟩ := by
  ev_issue (some (some (after_bulkCommit_0 L g ⟨.bulkCommit 0, w, p, x⟩)))
    (Local.cut (local_bulkCommit_0_seg1 w p x) (local_bulkCommit_0_seg2 w p x))
    trans [next_bulkCommit_0]

theorem stepAt_bulkWait_0 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.bulkWait 0, w, p, x⟩ := by
  ev_issue (after_bulkWait_0 L g ⟨.bulkWait 0, w, p, x⟩)
    (by
      unfold after_bulkWait_0
      dsimp only
      refine Local.ite (fun _ => ?_) (fun _ => ?_)
      · exact Local.cut (by lseg) (local_tail_3100 hL _ _ _ _)
      · lsite)
    trans [next_bulkWait_0]

private theorem local_mbarArrive_6_pre1 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.mbarArrive 6).pc + 1)
      (factsAt (Site.mbarArrive 6).pc ⟨.mbarArrive 6, w, p, x⟩) 3104
      (factsAt 3104 ⟨.mbarArrive 6,
        setW [(1141, addi (w 2114) 1)] w,
        setP [(67, scmpi .eq .b (addi (w 2114) 1) 2)] p, x⟩) := by
  lseg

private theorem local_mbarArrive_6_pre2 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 3104
      (factsAt 3104 ⟨.mbarArrive 6, w, p, x⟩) 3107
      (factsAt 3107 ⟨.mbarArrive 6,
        setW [(2114, sel (p 67) (i32 0) (w 1141)),
          (2113, xor32 (w 2113) (sel (p 67) (i32 1) (i32 0)))] w, p, x⟩) := by
  lseg

private theorem local_mbarArrive_6_f (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h68 : scmp .ne .b (addi (w 2112) 1) (w 326) = false) :
    Local (codeFrom L g d0) 3107
      (factsAt 3107 ⟨.mbarArrive 6,
        setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
          (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_mbarArrive_6 L g ⟨.mbarArrive 6, w, p, x⟩))) := by
  unfold after_mbarArrive_6
  dsimp only
  simp only [h68, Bool.false_eq_true, ↓reduceIte]
  lsite

private theorem local_mbarArrive_6_t_seg1a (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h68 : scmp .ne .b (addi (w 2112) 1) (w 326) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 3107
      (factsAt 3107 ⟨.mbarArrive 6,
        setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
          (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0)))] w,
        p, x⟩) 2971
      (factsAt 2971 ⟨.mbarArrive 6,
        setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
          (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0))),
          (2112, addi (w 2112) 1), (2111, addi (w 2111) (-16))] w,
        p, x⟩) := by
  lseg

private theorem local_mbarArrive_6_t_seg1b_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h160 : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 2971
      (factsAt 2971 ⟨.mbarArrive 6, w, p, x⟩) 2975
      (factsAt 2975 ⟨.mbarArrive 6, setW [(1070, i32 2)] w,
        setP [(55, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) :=
  ⟨4, by site_norm; replay_path⟩

private theorem local_mbarArrive_6_t_seg1b_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h160 : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 2971
      (factsAt 2971 ⟨.mbarArrive 6, w, p, x⟩) 2975
      (factsAt 2975 ⟨.mbarArrive 6, setW [(1070, i32 1)] w,
        setP [(55, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) :=
  ⟨4, by site_norm; replay_path⟩

private theorem local_mbarArrive_6_t_seg1b (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    ∃ n, Seg kernel Assumptions.all L g n 2971
      (factsAt 2971 ⟨.mbarArrive 6, w, p, x⟩) 2975
      (factsAt 2975 ⟨.mbarArrive 6,
        setW [(1070, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))] w,
        setP [(55, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) := by
  cases h : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160
  · simpa [sel] using local_mbarArrive_6_t_seg1b_f w p x h
  · simpa [sel] using local_mbarArrive_6_t_seg1b_t w p x h

private theorem local_mbarArrive_6_t_seg1 (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h68 : scmp .ne .b (addi (w 2112) 1) (w 326) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 3107
      (factsAt 3107 ⟨.mbarArrive 6,
        setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
          (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0)))] w,
        p, x⟩) 2975
      (factsAt 2975 ⟨.mbarArrive 6,
        setW [(1070, sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))]
          (setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
            (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0))),
            (2112, addi (w 2112) 1), (2111, addi (w 2111) (-16))] w),
        setP [(55, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) :=
  Seg.comp_ex (local_mbarArrive_6_t_seg1a w p x h68) (local_mbarArrive_6_t_seg1b _ p x)

private theorem local_mbarArrive_6_t_seg2_f (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1070 : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 2975
      (factsAt 2975 ⟨.mbarArrive 6, setW [(1070, v1070)] w, setP [(55, false)] p, x⟩) 2980
      (factsAt 2980 ⟨.mbarArrive 6, w,
        setP [(58, scmpi .gt .u (sel (scmpi .eq .b v1070 2) (i32 2) (i32 0)) 1)] p, x⟩) := by
  lseg

private theorem local_mbarArrive_6_t_seg2_t (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (v1070 : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 2975
      (factsAt 2975 ⟨.mbarArrive 6, setW [(1070, v1070)] w, setP [(55, true)] p, x⟩) 2980
      (factsAt 2980 ⟨.mbarArrive 6, w,
        setP [(58, scmpi .gt .u (i32 1) 1)] p, x⟩) := by
  lseg

private theorem local_mbarArrive_6_t_rest (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value)
    (h68 : scmp .ne .b (addi (w 2112) 1) (w 326) = true) :
    Local (codeFrom L g d0) 2980
      (factsAt 2980 ⟨.mbarArrive 6,
        setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
          (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0))),
          (2112, addi (w 2112) 1), (2111, addi (w 2111) (-16))] w,
        setP [(58, scmpi .gt .u
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 1)
            (sel (scmpi .eq .b
              (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0)
                (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2))) 2)
              (i32 2) (i32 0))) 1)] p, x⟩)
      (some (some (after_mbarArrive_6 L g ⟨.mbarArrive 6, w, p, x⟩))) := by
  unfold after_mbarArrive_6
  dsimp only
  simp only [h68, ↓reduceIte]
  refine Local.iteD (fun _ => ?_) (fun _ => ?_)
  · lsite
  · lsite

private theorem local_mbarArrive_6_t (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value)
    (h68 : scmp .ne .b (addi (w 2112) 1) (w 326) = true) :
    Local (codeFrom L g d0) 3107
      (factsAt 3107 ⟨.mbarArrive 6,
        setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
          (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0)))] w,
        p, x⟩)
      (some (some (after_mbarArrive_6 L g ⟨.mbarArrive 6, w, p, x⟩))) := by
  refine Local.cut (local_mbarArrive_6_t_seg1 w p x h68) ?_
  let w' := setW [(2114, sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 0) (addi (w 2114) 1)),
    (2113, xor32 (w 2113) (sel (scmpi .eq .b (addi (w 2114) 1) 2) (i32 1) (i32 0))),
    (2112, addi (w 2112) 1), (2111, addi (w 2111) (-16))] w
  let v1070 := sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160) (i32 1) (i32 2)
  have hseg2 : ∃ n, Seg kernel Assumptions.all L g n 2975
      (factsAt 2975 ⟨.mbarArrive 6, setW [(1070, v1070)] w',
        setP [(55, scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128)] p, x⟩) 2980
      (factsAt 2980 ⟨.mbarArrive 6, w',
        setP [(58, scmpi .gt .u
          (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 1)
            (sel (scmpi .eq .b
              (sel (scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128) (i32 0) v1070) 2)
              (i32 2) (i32 0))) 1)] p, x⟩) := by
    cases hp : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128
    · simpa [sel] using local_mbarArrive_6_t_seg2_f w' p x v1070
    · simpa [sel] using local_mbarArrive_6_t_seg2_t w' p x v1070
  exact Local.cut hseg2 (local_mbarArrive_6_t_rest w p x h68)

theorem stepAt_mbarArrive_6 : (codeFrom L g d0).StepAt ⟨.mbarArrive 6, w, p, x⟩ := by
  ev_arrive (some (some (after_mbarArrive_6 L g ⟨.mbarArrive 6, w, p, x⟩)))
    (Local.cut (local_mbarArrive_6_pre1 w p x)
      (Local.cut (local_mbarArrive_6_pre2 _ _ x) (by
        cases h68 : scmp .ne .b (addi (w 2112) 1) (w 326)
        · exact local_mbarArrive_6_f w p x h68
        · exact local_mbarArrive_6_t w p x h68)))
    trans [next_mbarArrive_6]

theorem stepAt_bar_7 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.bar 7, w, p, x⟩ := by
  ev_issue (after_bar_7 L g ⟨.bar 7, w, p, x⟩)
    (by
      unfold after_bar_7
      dsimp only
      refine Local.ite (fun _ => ?_) (fun _ => ?_)
      · cases h160 : scmpi .lt .u (w 2042) 160 <;> lsite
      · exact Local.cut (by lseg) (local_tail_3126 hL _ _ _ _))
    trans [next_bar_7]

theorem stepAt_store_18 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 18, w, p, x⟩ := by
  ev_store (after_store_18 L g ⟨.store 18, w, p, x⟩)
    (by
      unfold after_store_18
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3133 hL _ _ _ _))
    trans [next_store_18]

theorem stepAt_store_19 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 19, w, p, x⟩ := by
  ev_store (after_store_19 L g ⟨.store 19, w, p, x⟩)
    (by
      unfold after_store_19
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3138 hL _ _ _ _))
    trans [next_store_19]

theorem stepAt_store_20 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 20, w, p, x⟩ := by
  ev_store (after_store_20 L g ⟨.store 20, w, p, x⟩)
    (by
      unfold after_store_20
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3143 hL _ _ _ _))
    trans [next_store_20]

theorem stepAt_store_21 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 21, w, p, x⟩ := by
  ev_store (after_store_21 L g ⟨.store 21, w, p, x⟩)
    (by
      unfold after_store_21
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3148 hL _ _ _ _))
    trans [next_store_21]

theorem stepAt_store_22 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 22, w, p, x⟩ := by
  ev_store (after_store_22 L g ⟨.store 22, w, p, x⟩)
    (by
      unfold after_store_22
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3153 hL _ _ _ _))
    trans [next_store_22]

theorem stepAt_store_23 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 23, w, p, x⟩ := by
  ev_store (after_store_23 L g ⟨.store 23, w, p, x⟩)
    (by
      unfold after_store_23
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3158 hL _ _ _ _))
    trans [next_store_23]

theorem stepAt_store_24 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 24, w, p, x⟩ := by
  ev_store (after_store_24 L g ⟨.store 24, w, p, x⟩)
    (by
      unfold after_store_24
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3163 hL _ _ _ _))
    trans [next_store_24]

theorem stepAt_store_25 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 25, w, p, x⟩ := by
  ev_store (after_store_25 L g ⟨.store 25, w, p, x⟩)
    (by
      unfold after_store_25
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3168 hL _ _ _ _))
    trans [next_store_25]

theorem stepAt_store_26 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 26, w, p, x⟩ := by
  ev_store (after_store_26 L g ⟨.store 26, w, p, x⟩)
    (by
      unfold after_store_26
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3173 hL _ _ _ _))
    trans [next_store_26]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end

section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- The sites at the end of a loop body have long segments with several branches.
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat} {d0 : D} (w : Nat → BitVec 64) (p : Nat → Bool)
  (x : Nat → Value)

theorem stepAt_store_27 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 27, w, p, x⟩ := by
  ev_store (after_store_27 L g ⟨.store 27, w, p, x⟩)
    (by
      unfold after_store_27
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3178 hL _ _ _ _))
    trans [next_store_27]

theorem stepAt_store_28 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 28, w, p, x⟩ := by
  ev_store (after_store_28 L g ⟨.store 28, w, p, x⟩)
    (by
      unfold after_store_28
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3183 hL _ _ _ _))
    trans [next_store_28]

theorem stepAt_store_29 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 29, w, p, x⟩ := by
  ev_store (after_store_29 L g ⟨.store 29, w, p, x⟩)
    (by
      unfold after_store_29
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3188 hL _ _ _ _))
    trans [next_store_29]

theorem stepAt_store_30 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 30, w, p, x⟩ := by
  ev_store (after_store_30 L g ⟨.store 30, w, p, x⟩)
    (by
      unfold after_store_30
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3193 hL _ _ _ _))
    trans [next_store_30]

theorem stepAt_store_31 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 31, w, p, x⟩ := by
  ev_store (after_store_31 L g ⟨.store 31, w, p, x⟩)
    (by
      unfold after_store_31
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3198 hL _ _ _ _))
    trans [next_store_31]

theorem stepAt_store_32 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 32, w, p, x⟩ := by
  ev_store (after_store_32 L g ⟨.store 32, w, p, x⟩)
    (by
      unfold after_store_32
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3203 hL _ _ _ _))
    trans [next_store_32]

theorem stepAt_store_33 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 33, w, p, x⟩ := by
  ev_store (after_store_33 L g ⟨.store 33, w, p, x⟩)
    (by
      unfold after_store_33
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3208 hL _ _ _ _))
    trans [next_store_33]

theorem stepAt_store_34 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 34, w, p, x⟩ := by
  ev_store (after_store_34 L g ⟨.store 34, w, p, x⟩)
    (by
      unfold after_store_34
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3213 hL _ _ _ _))
    trans [next_store_34]

theorem stepAt_store_35 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 35, w, p, x⟩ := by
  ev_store (after_store_35 L g ⟨.store 35, w, p, x⟩)
    (by
      unfold after_store_35
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3218 hL _ _ _ _))
    trans [next_store_35]

theorem stepAt_store_36 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 36, w, p, x⟩ := by
  ev_store (after_store_36 L g ⟨.store 36, w, p, x⟩)
    (by
      unfold after_store_36
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3223 hL _ _ _ _))
    trans [next_store_36]

theorem stepAt_store_37 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 37, w, p, x⟩ := by
  ev_store (after_store_37 L g ⟨.store 37, w, p, x⟩)
    (by
      unfold after_store_37
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3228 hL _ _ _ _))
    trans [next_store_37]

theorem stepAt_store_38 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 38, w, p, x⟩ := by
  ev_store (after_store_38 L g ⟨.store 38, w, p, x⟩)
    (by
      unfold after_store_38
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3233 hL _ _ _ _))
    trans [next_store_38]

theorem stepAt_store_39 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 39, w, p, x⟩ := by
  ev_store (after_store_39 L g ⟨.store 39, w, p, x⟩)
    (by
      unfold after_store_39
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3238 hL _ _ _ _))
    trans [next_store_39]

theorem stepAt_store_40 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 40, w, p, x⟩ := by
  ev_store (after_store_40 L g ⟨.store 40, w, p, x⟩)
    (by
      unfold after_store_40
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3243 hL _ _ _ _))
    trans [next_store_40]

theorem stepAt_store_41 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 41, w, p, x⟩ := by
  ev_store (after_store_41 L g ⟨.store 41, w, p, x⟩)
    (by
      unfold after_store_41
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3248 hL _ _ _ _))
    trans [next_store_41]

theorem stepAt_store_42 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 42, w, p, x⟩ := by
  ev_store (after_store_42 L g ⟨.store 42, w, p, x⟩)
    (by
      unfold after_store_42
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3253 hL _ _ _ _))
    trans [next_store_42]

theorem stepAt_store_43 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 43, w, p, x⟩ := by
  ev_store (after_store_43 L g ⟨.store 43, w, p, x⟩)
    (by
      unfold after_store_43
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3258 hL _ _ _ _))
    trans [next_store_43]

theorem stepAt_store_44 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 44, w, p, x⟩ := by
  ev_store (after_store_44 L g ⟨.store 44, w, p, x⟩)
    (by
      unfold after_store_44
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3263 hL _ _ _ _))
    trans [next_store_44]

theorem stepAt_store_45 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 45, w, p, x⟩ := by
  ev_store (after_store_45 L g ⟨.store 45, w, p, x⟩)
    (by
      unfold after_store_45
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3268 hL _ _ _ _))
    trans [next_store_45]

theorem stepAt_store_46 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 46, w, p, x⟩ := by
  ev_store (after_store_46 L g ⟨.store 46, w, p, x⟩)
    (by
      unfold after_store_46
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3273 hL _ _ _ _))
    trans [next_store_46]

theorem stepAt_store_47 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 47, w, p, x⟩ := by
  ev_store (after_store_47 L g ⟨.store 47, w, p, x⟩)
    (by
      unfold after_store_47
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3278 hL _ _ _ _))
    trans [next_store_47]

theorem stepAt_store_48 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 48, w, p, x⟩ := by
  ev_store (after_store_48 L g ⟨.store 48, w, p, x⟩)
    (by
      unfold after_store_48
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3283 hL _ _ _ _))
    trans [next_store_48]

theorem stepAt_store_49 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 49, w, p, x⟩ := by
  ev_store (after_store_49 L g ⟨.store 49, w, p, x⟩)
    (by
      unfold after_store_49
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3288 hL _ _ _ _))
    trans [next_store_49]

theorem stepAt_store_50 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 50, w, p, x⟩ := by
  ev_store (after_store_50 L g ⟨.store 50, w, p, x⟩)
    (by
      unfold after_store_50
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3293 hL _ _ _ _))
    trans [next_store_50]

theorem stepAt_store_51 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 51, w, p, x⟩ := by
  ev_store (after_store_51 L g ⟨.store 51, w, p, x⟩)
    (by
      unfold after_store_51
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3298 hL _ _ _ _))
    trans [next_store_51]

theorem stepAt_store_52 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 52, w, p, x⟩ := by
  ev_store (after_store_52 L g ⟨.store 52, w, p, x⟩)
    (by
      unfold after_store_52
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3303 hL _ _ _ _))
    trans [next_store_52]

theorem stepAt_store_53 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 53, w, p, x⟩ := by
  ev_store (after_store_53 L g ⟨.store 53, w, p, x⟩)
    (by
      unfold after_store_53
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3308 hL _ _ _ _))
    trans [next_store_53]

theorem stepAt_store_54 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 54, w, p, x⟩ := by
  ev_store (after_store_54 L g ⟨.store 54, w, p, x⟩)
    (by
      unfold after_store_54
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3313 hL _ _ _ _))
    trans [next_store_54]

theorem stepAt_store_55 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 55, w, p, x⟩ := by
  ev_store (after_store_55 L g ⟨.store 55, w, p, x⟩)
    (by
      unfold after_store_55
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3318 hL _ _ _ _))
    trans [next_store_55]

theorem stepAt_store_56 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 56, w, p, x⟩ := by
  ev_store (after_store_56 L g ⟨.store 56, w, p, x⟩)
    (by
      unfold after_store_56
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3323 hL _ _ _ _))
    trans [next_store_56]

theorem stepAt_store_57 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 57, w, p, x⟩ := by
  ev_store (after_store_57 L g ⟨.store 57, w, p, x⟩)
    (by
      unfold after_store_57
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3328 hL _ _ _ _))
    trans [next_store_57]

theorem stepAt_store_58 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 58, w, p, x⟩ := by
  ev_store (after_store_58 L g ⟨.store 58, w, p, x⟩)
    (by
      unfold after_store_58
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3333 hL _ _ _ _))
    trans [next_store_58]

theorem stepAt_store_59 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 59, w, p, x⟩ := by
  ev_store (after_store_59 L g ⟨.store 59, w, p, x⟩)
    (by
      unfold after_store_59
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3338 hL _ _ _ _))
    trans [next_store_59]

theorem stepAt_store_60 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 60, w, p, x⟩ := by
  ev_store (after_store_60 L g ⟨.store 60, w, p, x⟩)
    (by
      unfold after_store_60
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3343 hL _ _ _ _))
    trans [next_store_60]

theorem stepAt_store_61 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 61, w, p, x⟩ := by
  ev_store (after_store_61 L g ⟨.store 61, w, p, x⟩)
    (by
      unfold after_store_61
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3348 hL _ _ _ _))
    trans [next_store_61]

theorem stepAt_store_62 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 62, w, p, x⟩ := by
  ev_store (after_store_62 L g ⟨.store 62, w, p, x⟩)
    (by
      unfold after_store_62
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3353 hL _ _ _ _))
    trans [next_store_62]

theorem stepAt_store_63 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 63, w, p, x⟩ := by
  ev_store (after_store_63 L g ⟨.store 63, w, p, x⟩)
    (by
      unfold after_store_63
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3358 hL _ _ _ _))
    trans [next_store_63]

theorem stepAt_store_64 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 64, w, p, x⟩ := by
  ev_store (after_store_64 L g ⟨.store 64, w, p, x⟩)
    (by
      unfold after_store_64
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3363 hL _ _ _ _))
    trans [next_store_64]

theorem stepAt_store_65 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 65, w, p, x⟩ := by
  ev_store (after_store_65 L g ⟨.store 65, w, p, x⟩)
    (by
      unfold after_store_65
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3368 hL _ _ _ _))
    trans [next_store_65]

theorem stepAt_store_66 (hL : Launched L) : (codeFrom L g d0).StepAt ⟨.store 66, w, p, x⟩ := by
  ev_store (after_store_66 L g ⟨.store 66, w, p, x⟩)
    (by
      unfold after_store_66
      dsimp only
      exact Local.cut (by refine ⟨0, ?_⟩; replay_segment) (local_tail_3373 hL _ _ _ _))
    trans [next_store_66]

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end

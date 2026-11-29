-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Data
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
import Kernels.TmlFa4Fwd.Proof.Softmax.GenRules
import Kernels.TmlFa4Fwd.Proof.Softmax.RunLand
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBarr1
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBarr1Chain
import Lemmas.Flow.SegFrameSet
import Std.Tactic.BVDecide.Normalize.Prop
import Tactics.KernelRfl
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # The first round's bias barrier steps

The bias-slot arrival and the preceding warp-group barrier use the segment in
`StepsBarr1Chain.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (andi scmpi)

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ### The steps -/

/-- **The first round's bias-slot arrival** (lane 0 of a warp), and the chain to the named-barrier
arrival. -/
theorem stepAt_barr1 (hp : Pre p L m) (v : V) :
    (codeD p L g).StepAt ⟨.barr false, v, 0, []⟩ := by
  refine Code.StepAt.of (fun _ => ⟨_, by code_lookup, by rfl, by trivial⟩) ?_
  refine Code.step_arrive (dn := D.mk' (.narr .first) v) (by code_lookup) ?_
    (fun _ => rfl) rfl rfl ⟨fun _ => ?_, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
  · intro r hr q hq e
    cases hr
    have hk : (liveD (livePc ⟨.barr false, v, 0, []⟩)).contains 7894 = false := by kernel_rfl
    simp only [factsD, factsFrom, List.mem_map] at hq
    obtain ⟨r', hr', rfl⟩ := hq
    simp only at e
    subst e
    rw [List.contains_iff_mem.mpr hr'] at hk
    cases hk
  · exact seg_start_ex (chain1 hp v) fun R hR => holds_sub hR (by kernel_rfl)

private theorem stepAt_bsync1_seg_false_core (hp : Pre p L m) (v : V) :
    ∃ n, Seg kernel Assumptions.all L g n 3585
      [(1062, valueOfD p L g ⟨.bsync false, v, 0, []⟩ 1062),
       (2535, valueOfD p L g ⟨.bsync false, v, 0, []⟩ 2535)] 3590
      [(3077, valueOfD p L g (D.mk' (.barr false) v) 3077),
       (3078, valueOfD p L g (D.mk' (.barr false) v) 3078)] := by
  have hparams := params hp
  seg_sym using (soft_seg)

private theorem stepAt_bsync1_seg_false (hp : Pre p L m) (v : V)
    (hc : scmpi .ne .b (andi (tidW L g) 31) 0 = false) :
    ∃ n, Seg kernel Assumptions.all L g n (Site.pc (.bsync false) + 1)
      (factsD p L g ⟨.bsync false, v, 0, []⟩) (Site.pc (.barr false))
      (factsD p L g (D.mk' (.barr false) v)) := by
  have h482m : (liveD 3583).contains 482 = true := by kernel_rfl
  have h482' : (482, Value.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∈
      factsD p L g ⟨.bsync false, v, 0, []⟩ :=
    mem_factsFrom (List.contains_iff_mem.mp h482m)
  have h482 : (482, Value.pred false) ∈ factsD p L g ⟨.bsync false, v, 0, []⟩ := by
    rwa [hc] at h482'
  have hbra : Seg kernel Assumptions.all L g 1 3584 (factsD p L g ⟨.bsync false, v, 0, []⟩) 3585
      (factsD p L g ⟨.bsync false, v, 0, []⟩) := by
    have h := Seg.bra (L := L) (g := g) (uni := false) Flow.code_3584 h482
      (fun t _ a ha => by
        simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (Epilogue.segFree (by decide))
    simpa using h
  obtain ⟨n, hcore⟩ := stepAt_bsync1_seg_false_core (g := g) hp v
  have hv : valueOfD p L g ⟨.bsync false, v, 0, []⟩ = valueOfD p L g (D.mk' (.barr false) v) := rfl
  have hfr := Seg.frameSet Gen.rulesFrame (S := [3585, 3586, 3587, 3588, 3589])
    (H := factsD p L g ⟨.bsync false, v, 0, []⟩)
    (by
      have hmap : (factsD p L g ⟨.bsync false, v, 0, []⟩).map Prod.fst = liveD 3583 := by
        simp [factsD, factsFrom, livePc, Site.pc, Function.comp_def]
      rw [hmap]; kernel_rfl)
    (fun pc hpc => Epilogue.segFree (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide))
    (by decide) hcore
  have hrest : Seg kernel Assumptions.all L g n 3585 (factsD p L g ⟨.bsync false, v, 0, []⟩) 3590
      (factsD p L g (D.mk' (.barr false) v)) := by
    intro t ht
    have hF : Holds t.regs [(1062, valueOfD p L g ⟨.bsync false, v, 0, []⟩ 1062),
        (2535, valueOfD p L g ⟨.bsync false, v, 0, []⟩ 2535)] :=
      ⟨holds_mem ht.2.2.2.2 (mem_factsFrom (List.contains_iff_mem.mp (by kernel_rfl))),
       holds_mem ht.2.2.2.2 (mem_factsFrom (List.contains_iff_mem.mp (by kernel_rfl))), trivial⟩
    obtain ⟨u, hr, hpc, hsub, hacc, hf, hH⟩ :=
      hfr t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, (holds_append _ _ _).mpr ⟨hF, ht.2.2.2.2⟩⟩
    obtain ⟨⟨h3077, h3078, -⟩, hRest⟩ := (holds_append _ _ _).mp hH
    refine ⟨u, hr, hpc, hsub, hacc, hf, ?_⟩
    have hpair : Holds u.regs (factsFrom (3077 :: 3078 :: liveD 3583)
        (valueOfD p L g (D.mk' (.barr false) v))) := by
      simp only [factsFrom, List.map_cons, holds_cons]
      exact ⟨h3077, h3078, by rw [← hv]; exact hRest⟩
    have hsub2 : ((liveD 3590).all fun r => (3077 :: 3078 :: liveD 3583).contains r) = true := by
      kernel_rfl
    exact holds_sub hpair hsub2
  exact ⟨1 + n, hbra.comp hrest⟩

private theorem stepAt_bsync1_seg_true (hp : Pre p L m) (v : V)
    (hc : scmpi .ne .b (andi (tidW L g) 31) 0 = true) :
    ∃ n, Seg kernel Assumptions.all L g n (Site.pc (.bsync false) + 1)
      (factsD p L g ⟨.bsync false, v, 0, []⟩) 3591
      (factsFrom (liveD 3591) (valueOfD p L g ⟨.bsync false, v, 0, []⟩)) := by
  have hparams := params hp
  have h482 : (482, Value.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∈
      factsD p L g ⟨.bsync false, v, 0, []⟩ :=
    mem_factsFrom (List.contains_iff_mem.mp (by kernel_rfl))
  refine Seg.pred_ex h482 hc ?_
  seg_sym using (soft_seg)

/-- **The first round's named barrier**: lane 0 of a warp continues to the bias-slot arrival, the
other lanes branch to the products and run the chain to the named-barrier arrival. -/
theorem stepAt_bsync1 (hp : Pre p L m) (v : V) :
    (codeD p L g).StepAt ⟨.bsync false, v, 0, []⟩ := by
  have key : ∀ e, (codeD p L g).next ⟨.bsync false, v, 0, []⟩ e =
      some (some (D.ite (scmpi .ne .b (andi (tidW L g) 31) 0) (D.mk' (.narr .first) v)
        (D.mk' (.barr false) v))) := fun _ => rfl
  have hv : valueOfD p L g ⟨.bsync false, v, 0, []⟩ = valueOfD p L g ⟨.barr false, v, 0, []⟩ :=
    rfl
  refine Code.StepAt.of (fun _ => ⟨_, by code_lookup, by rfl, by trivial⟩) ?_
  cases hc : scmpi .ne .b (andi (tidW L g) 31) 0
  · refine Code.step_issue (dn := D.mk' (.barr false) v) (by code_lookup)
      (fun hf => fires_barSyncN_next hf) (fun e => by rw [key e, hc]; rfl) rfl rfl
      ⟨fun _ => stepAt_bsync1_seg_false hp v hc, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
  · refine Code.step_issue (dn := D.mk' (.narr .first) v) (by code_lookup)
      (fun hf => fires_barSyncN_next hf) (fun e => by rw [key e, hc]; rfl) rfl rfl
      ⟨fun _ => Seg.comp_ex (stepAt_bsync1_seg_true hp v hc) (by rw [hv]; exact chain1 hp v),
        rfl, rfl, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Control.Machine
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsNarrBA
import Kernels.TmlFa4Fwd.Proof.Common.Havoc
import Lemmas.Flow.SegCtl
import Kernels.TmlFa4Fwd.Flow.Code.Part068
import Kernels.TmlFa4Fwd.Flow.Code.Part107
import Kernels.TmlFa4Fwd.Gen.StepSoftmax
import Lemmas.Flow.AdvanceU
import Lemmas.Flow.Step.TcSteps
import Kernels.TmlFa4Fwd.Flow.Code.Part088
import Kernels.TmlFa4Fwd.Flow.Code.Part090
import Kernels.TmlFa4Fwd.Flow.Code.Part093
import Lemmas.Flow.SegJump
import Kernels.TmlFa4Fwd.Flow.Code.Part118
import Lemmas.Flow.StoreU
import Kernels.TmlFa4Fwd.Flow.Code.Part075
import Kernels.TmlFa4Fwd.Flow.Code.Part101
import Kernels.TmlFa4Fwd.Flow.Code.Part115
import Kernels.TmlFa4Fwd.Flow.Code.Part116
import Lemmas.Flow.TensorStoreU
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Flow.Code.Part102
import Lemmas.Flow.ArriveU

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

set_option maxRecDepth 100000

section Exponent
open PTX.Proof PTX.Flow KernelHavoc

set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

/-- The first round's exponent stretch ends at its first probability store or at UB. -/
theorem stepAt_narr_firstU (v : V) : (code p L g).StepAtU ⟨.narr .first,v,0,[]⟩ := by
  refine Code.advanceU (dn := ⟨.pst .first 0,v,0,[]⟩) Flow.code_4397 rfl
    (fun hf => fires_barArrive_next hf) (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

/-- The plain round's exponent stretch ends at its plain probability store or at UB. -/
theorem stepAt_narr_plainU (v : V) : (code p L g).StepAtU ⟨.narr .plain,v,0,[]⟩ := by
  refine Code.advanceU (dn := ⟨.pst .plain 0,v,0,[]⟩) Flow.code_6891 rfl
    (fun hf => fires_barArrive_next hf) (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok
end Exponent

section ExponentBiasBranch
open PTX.Proof PTX.Flow KernelHavoc
noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

namespace BiasExponent

private abbrev before (p : Params) (L : Launch) (g : Nat) (v : V) :=
  valueOf p L g (narrB v.scheduler)
private abbrev after (p : Params) (L : Launch) (g : Nat) (v : V) :=
  valueOf p L g (pstB0 v.scheduler)
private abbrev pred (p : Params) (L : Launch) (g : Nat) (v : V) :=
  Epilogue.scmp .lt .u v.bt (r301 p L g v.scheduler)

private theorem ctl_eq (d : Softmax.D) (pc : Nat) :
    factsFrom (ctlLive pc) (valueOfD p L g d) = factsFrom (ctlLive pc) (valueOf p L g d) := by
  apply List.map_congr_left
  intro r hr
  rw [valueOfD_ctl _ (List.mem_filter.mp hr).2]

private theorem ctl_tail (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 6299 (factsFrom (ctlLive 6299) (before p L g v))
      6508 (factsFrom (ctlLive 6508) (after p L g v)) := by
  obtain ⟨n,h⟩ := ctlTail hp v.scheduler
  rw [ctl_eq,ctl_eq] at h
  refine (SegU.of_seg h).comp ?_
  seg_ctl rules_frame, hooks_ok

private theorem ctl_branch (v : V) :
    SegU kernel Assumptions.all L g 5815
      ((634,.pred (pred p L g v)) :: factsFrom (ctlLive 6299) (before p L g v))
      6299 (factsFrom (ctlLive 6299) (before p L g v)) := by
  cases he : pred p L g v with
  | true =>
    refine (SegU.of_seg (Seg.bra (pick := true) Flow.code_5815 List.mem_cons_self
      (braFree _ _ _) (Gen.segFree _ (by decide)))).comp ?_
    seg_ctl rules_frame, hooks_ok
  | false =>
    refine (SegU.of_seg (Seg.bra (pick := false) Flow.code_5815 List.mem_cons_self
      (braFree _ _ _) (Gen.segFree _ (by decide)))).comp ?_
    refine SegU.comp (b := 5976) (G := factsFrom (ctlLive 6299) (before p L g v)) ?_ ?_
    · seg_ctl rules_frame, hooks_ok
    · exact SegU.of_seg (seg_jmp Flow.code_5976 (braFree _ _ _) (Gen.segFree _ (by decide)))

end BiasExponent

end
end ExponentBiasBranch

section ExponentBias
open PTX.Proof PTX.Flow KernelHavoc
noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

open BiasExponent in
theorem stepAt_narr_biasU (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.narr .bias,v,0,[]⟩ := by
  refine Code.advanceU (dn := ⟨.pst .bias 0,v,0,[]⟩) Flow.code_5683 rfl
    (fun hf => fires_barArrive_next hf) (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  refine SegU.comp (b := 5815)
    (G := (634,.pred (pred p L g v)) :: factsFrom (ctlLive 6299) (before p L g v)) ?_ ?_
  · dsimp only [code,Softmax.facts]
    seg_ctl rules_frame, hooks_ok
  · exact (ctl_branch v).comp (ctl_tail hp v)

end
end ExponentBias

section Statistics
open PTX.Proof PTX.Flow KernelHavoc

set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

theorem stepAt_stat_biasU (v : V) : (code p L g).StepAtU ⟨.stat false,v,0,[]⟩ := by
  refine Code.scalarStoreU (dn := ⟨.narr .bias,v,0,[]⟩) Flow.code_5682 rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_stat_plainU (v : V) : (code p L g).StepAtU ⟨.stat true,v,0,[]⟩ := by
  refine Code.scalarStoreU (dn := ⟨.narr .plain,v,0,[]⟩) Flow.code_6890 rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_fin_sumU (v : V) : (code p L g).StepAtU ⟨.fin 0,v,0,[]⟩ := by
  refine Code.scalarStoreU (dn := ⟨.fin 1,v,0,[]⟩) Flow.code_7614 rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_fin_maxU (v : V) : (code p L g).StepAtU ⟨.fin 1,v,0,[]⟩ := by
  refine Code.scalarStoreU (dn := ⟨.finarr,v,0,[]⟩) Flow.code_7615 rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok
end Statistics

section StoresFirst
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

theorem stepAt_pst_first0U (v : V) : (code p L g).StepAtU ⟨.pst .first 0,v,1,[]⟩ := by
  refine Code.tensorStoreU (dn := ⟨.pst .first 1,v,0,[]⟩) true Flow.code_4826
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl rfl (fun _ => rfl) rfl rfl
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_pst_first1U (v : V) : (code p L g).StepAtU ⟨.pst .first 1,v,0,[]⟩ := by
  refine Code.tensorStoreU (dn := ⟨.pst .first 2,v,0,[]⟩) false Flow.code_4835
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl rfl (fun _ => rfl) rfl rfl
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_pst_first_waitU (v : V) : (code p L g).StepAtU ⟨.pst .first 0,v,0,[]⟩ := by
  apply Code.StepAt.toStepAtU
  refine Code.StepAt.of (fun _ => ⟨_,Flow.code_4826,rfl,trivial⟩) ?_
  exact Code.step_tcStWait (dn := ⟨.pst .first 0,v,1,[]⟩) Flow.code_4826
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl (fun _ => rfl) rfl rfl rfl rfl
    (fun _ => .inr ⟨rfl,rfl⟩)
end StoresFirst

section Stores
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

theorem stepAt_pst_bias0U (v : V) : (code p L g).StepAtU ⟨.pst .bias 0,v,1,[]⟩ := by
  refine Code.tensorStoreU (dn := ⟨.pst .bias 1,v,0,[]⟩) true Flow.code_6508
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl rfl (fun _ => rfl) rfl rfl
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_pst_bias1U (v : V) : (code p L g).StepAtU ⟨.pst .bias 1,v,0,[]⟩ := by
  refine Code.tensorStoreU (dn := ⟨.pst .bias 2,v,0,[]⟩) false Flow.code_6517
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl rfl (fun _ => rfl) rfl rfl
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_pst_bias_waitU (v : V) : (code p L g).StepAtU ⟨.pst .bias 0,v,0,[]⟩ := by
  apply Code.StepAt.toStepAtU
  refine Code.StepAt.of (fun _ => ⟨_,Flow.code_6508,rfl,trivial⟩) ?_
  exact Code.step_tcStWait (dn := ⟨.pst .bias 0,v,1,[]⟩) Flow.code_6508
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl (fun _ => rfl) rfl rfl rfl rfl
    (fun _ => .inr ⟨rfl,rfl⟩)

theorem stepAt_pst_plain0U (v : V) : (code p L g).StepAtU ⟨.pst .plain 0,v,0,[]⟩ := by
  refine Code.tensorStoreU (dn := ⟨.pst .plain 1,v,0,[]⟩) false Flow.code_7416
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl rfl (fun _ => rfl) rfl rfl
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok

theorem stepAt_pst_plain1U (v : V) : (code p L g).StepAtU ⟨.pst .plain 1,v,0,[]⟩ := by
  refine Code.tensorStoreU (dn := ⟨.pst .plain 2,v,0,[]⟩) false Flow.code_7425
    ((Assumptions.all_tcStWaitLd _).trans rfl) rfl rfl (fun _ => rfl) rfl rfl
    (.inl ⟨rfl,rfl,rfl⟩) ?_
  dsimp only [code,Softmax.facts]
  seg_ctl rules_frame, hooks_ok
end Stores

section Arrivals
open PTX.Flow PTX.Proof KernelHavoc
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat}

private theorem keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp only [factsFrom, List.map_map, Function.comp_def]
  exact List.map_id _

theorem stepAt_parr_firstU (v : V) : (code p L g).StepAtU ⟨.parr .first,v,0,[]⟩ := by
  refine Code.arriveU (dn := ⟨.pst .first 3,v,0,[]⟩) Flow.code_4847 ?_
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  · change _ ∉ (factsFrom _ _).map Prod.fst
    rw [keys]
    dsimp only [D.scheduler,livePc]
    decide +kernel
  · dsimp only [code,Softmax.facts]
    seg_ctl rules_frame, hooks_ok

theorem stepAt_parr_biasU (v : V) : (code p L g).StepAtU ⟨.parr .bias,v,0,[]⟩ := by
  refine Code.arriveU (dn := ⟨.pst .bias 3,v,0,[]⟩) Flow.code_6532 ?_
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  · change _ ∉ (factsFrom _ _).map Prod.fst
    rw [keys]
    dsimp only [D.scheduler,livePc]
    decide +kernel
  · dsimp only [code,Softmax.facts]
    seg_ctl rules_frame, hooks_ok

theorem stepAt_parr_plainU (v : V) : (code p L g).StepAtU ⟨.parr .plain,v,0,[]⟩ := by
  refine Code.arriveU (dn := ⟨.pst .plain 3,v,0,[]⟩) Flow.code_7437 ?_
    (fun _ => rfl) rfl rfl rfl rfl (.inl ⟨rfl,rfl,rfl⟩) ?_
  · change _ ∉ (factsFrom _ _).map Prod.fst
    rw [keys]
    dsimp only [D.scheduler,livePc]
    decide +kernel
  · dsimp only [code,Softmax.facts]
    seg_ctl rules_frame, hooks_ok
end Arrivals

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

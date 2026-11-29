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
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # One site of the softmax warps' scan loop

Lane 31's total and the group's decision of the `loop2` scan (`.total .loop2`),
checked on its own so that the sites of the family build in parallel. The family theorem
is `stepAt_scan_loop2`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 2000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem land_loop_exit_wend (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc)
      (ctaR p L g) = true)
    (h2 : Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = true)
    (h3 : Epilogue.scmp .ge .s
      (Epilogue.min32
        (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
        (Epilogue.batchOf p true))
      (Epilogue.batchOf p true) = true) :
    (codeD p L g).Lands ⟨.total .loop2, v, 0, []⟩ 7716
      ((7264, .bits 32 x) :: factsD p L g ⟨.total .loop2, v, 0, []⟩)
      (D.mk' (.wend true)
        (scAt ⟨.total .loop2, v, 0, []⟩ (.total .loop2) fun c => { c with tot := x }).v) := by
  have hparams := params hp
  simp only [D.mk']
  lands_auto (soft_seg) (soft_inv)

private theorem land_loop_exit_vote (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc)
      (ctaR p L g) = true)
    (h2 : Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = true)
    (h3 : ¬ Epilogue.scmp .ge .s
      (Epilogue.min32
        (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
        (Epilogue.batchOf p true))
      (Epilogue.batchOf p true) = true) :
    (codeD p L g).Lands ⟨.total .loop2, v, 0, []⟩ 7716
      ((7264, .bits 32 x) :: factsD p L g ⟨.total .loop2, v, 0, []⟩)
      (scAt (scAt ⟨.total .loop2, v, 0, []⟩ (.total .loop2) fun c => { c with tot := x })
        (.vote true) fun c =>
          { c with
            gx := Epilogue.min32
              (Epilogue.addi
                (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
              (Epilogue.batchOf p true),
            cur := Epilogue.addi (ctaR p L g) 1 }) := by
  have hparams := params hp
  simp only [scAt, D.mk']
  lands_auto (soft_seg) (soft_inv)

private theorem land_loop_down (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc)
      (ctaR p L g) = true)
    (h2 : ¬ Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = true)
    (h3 : Epilogue.scmp .gt .s
      (Epilogue.reqOf L g
        (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)))
      (Epilogue.batchOf p true) = true) :
    (codeD p L g).Lands ⟨.total .loop2, v, 0, []⟩ 7716
      ((7264, .bits 32 x) :: factsD p L g ⟨.total .loop2, v, 0, []⟩)
      (scAt (scAt ⟨.total .loop2, v, 0, []⟩ (.total .loop2) fun c => { c with tot := x })
        (.down .loop2) fun c =>
          { c with
            grp := Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true),
            acc := Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc,
            w := Epilogue.i32 0 }) := by
  have hparams := params hp
  simp only [scAt, D.mk']
  lands_auto (soft_seg) (soft_inv)

private theorem land_loop_word (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc)
      (ctaR p L g) = true)
    (h2 : ¬ Epilogue.scmp .ge .s
      (Epilogue.addi (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)) 31)
      (Epilogue.batchOf p true) = true)
    (h3 : ¬ Epilogue.scmp .gt .s
      (Epilogue.reqOf L g
        (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true)))
      (Epilogue.batchOf p true) = true) :
    (codeD p L g).Lands ⟨.total .loop2, v, 0, []⟩ 7716
      ((7264, .bits 32 x) :: factsD p L g ⟨.total .loop2, v, 0, []⟩)
      (scAt (scAt ⟨.total .loop2, v, 0, []⟩ (.total .loop2) fun c => { c with tot := x })
        (.word .loop2) fun c =>
          { c with
            grp := Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true),
            acc := Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc }) := by
  have hparams := params hp
  simp only [scAt, D.mk']
  lands_auto (soft_seg) (soft_inv)

private theorem land_exit_wend (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : ¬ Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc)
      (ctaR p L g) = true)
    (h2 : Epilogue.scmp .ge .s
      (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true))
      (Epilogue.batchOf p true) = true) :
    (codeD p L g).Lands ⟨.total .loop2, v, 0, []⟩ 7716
      ((7264, .bits 32 x) :: factsD p L g ⟨.total .loop2, v, 0, []⟩)
      (D.mk' (.wend true)
        (scAt ⟨.total .loop2, v, 0, []⟩ (.total .loop2) fun c => { c with tot := x }).v) := by
  have hparams := params hp
  simp only [D.mk']
  lands_auto (soft_seg) (soft_inv)

private theorem land_exit_vote (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : ¬ Epilogue.scmp .le .s (Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc)
      (ctaR p L g) = true)
    (h2 : ¬ Epilogue.scmp .ge .s
      (Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true))
      (Epilogue.batchOf p true) = true) :
    (codeD p L g).Lands ⟨.total .loop2, v, 0, []⟩ 7716
      ((7264, .bits 32 x) :: factsD p L g ⟨.total .loop2, v, 0, []⟩)
      (scAt (scAt ⟨.total .loop2, v, 0, []⟩ (.total .loop2) fun c => { c with tot := x })
        (.vote true) fun c =>
          { c with
            gx := Epilogue.min32 (Epilogue.addi v.sc.grp 31) (Epilogue.batchOf p true),
            cur := Epilogue.mad32 x (Epilogue.headsW p) v.sc.acc }) := by
  have hparams := params hp
  simp only [scAt, D.mk']
  lands_auto (soft_seg) (soft_inv)

theorem stepAt_scan_loop2_total (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = []) (hs : d.site = .total .loop2) :
    (codeD p L g).StepAt d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha; cases hs
  refine PTX.Flow.Code.StepAt.of (by site_event (trivial)) ?_
  refine' (PTX.Flow.Code.step_shfl_sel (nv := fun recv =>
      word32 recv (afterTotal p L g .loop2 ⟨.total .loop2, v, 0, []⟩))
    ?hc ?hr ?hn rfl rfl ?hnn ?hl)
  case hc => code_lookup
  case hr => fact_free
  case hn => intro m av bv cv recv ok; rfl
  case hnn => intro recv; simp only [word32]; split <;> simp
  case hl =>
    intro recv d' hv
    cases recv with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        simp only [word32, Option.some.injEq] at hv
        subst hv
        simp only [afterTotal, Epilogue.Scan.late, ctaOf, D.ite, ↓reduceIte]
        split
        · rename_i h1
          simp only [loopHead, ctaOf, Epilogue.loopOf, D.ite, ↓reduceIte]
          split
          · rename_i h2
            simp only [scanExit, D.ite, ↓reduceIte]
            split
            · rename_i h3; exact land_loop_exit_wend hp _hg v x h1 h2 h3
            · rename_i h3; exact land_loop_exit_vote hp _hg v x h1 h2 h3
          · rename_i h2
            split
            · rename_i h3; exact land_loop_down hp _hg v x h1 h2 h3
            · rename_i h3; exact land_loop_word hp _hg v x h1 h2 h3
        · rename_i h1
          simp only [scanExit, D.ite, ↓reduceIte]
          split
          · rename_i h2; exact land_exit_wend hp _hg v x h1 h2
          · rename_i h2; exact land_exit_vote hp _hg v x h1 h2
      · simp [word32, hw] at hv
    | _ => simp [word32] at hv

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Loader.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code0
import Kernels.TmlFa4Fwd.Proof.Cert.Code1
import Kernels.TmlFa4Fwd.Proof.Cert.Code2
import Kernels.TmlFa4Fwd.Proof.Cert.Code3
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Kernels.TmlFa4Fwd.Proof.Loader.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepEarly

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (scmp mad32 headsW ctaW i32 addi min32 batchOf reqOf
  loopOf Scan)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_scan_loop2_pre (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (d : D) (hk : d.k = 0)
    (hs : d.site = .word .loop2 ∨ d.site = .down .loop2 ∨ ∃ j, d.site = .up .loop2 j) :
    (code p L g w ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with rfl | rfl | ⟨j, rfl⟩
  · load_step
  · load_step
  · load_sites j

private theorem total_loop2_dw0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31)
      (batchOf p true) = true)
    (h3 : scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31)
      (batchOf p true)) (batchOf p true) = true) :
    (code p L g w ent).Lands ⟨.total .loop2, v, 0⟩ 1844
      ((7189, .bits 32 x) :: (code p L g w ent).facts ⟨.total .loop2, v, 0⟩)
      (D.mk' (.dw 0) { v with sc := { v.sc with tot := x }, qp := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem total_loop2_vote0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31)
      (batchOf p true) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31)
      (batchOf p true)) (batchOf p true) = true) :
    (code p L g w ent).Lands ⟨.total .loop2, v, 0⟩ 1844
      ((7189, .bits 32 x) :: (code p L g w ent).facts ⟨.total .loop2, v, 0⟩)
      (D.mk' (.vote true) { v with qp := i32 0, sc := ({ v.sc with
        tot := x,
        gx := min32 (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31) (batchOf p true),
        cur := addi (ctaW L g) 1 }) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg => intro _; site_norm; seg_sym using load_seg

private theorem total_loop2_down (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31)
      (batchOf p true) = true)
    (h3 : scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (batchOf p true)))
      (batchOf p true) = true) :
    (code p L g w ent).Lands ⟨.total .loop2, v, 0⟩ 1844
      ((7189, .bits 32 x) :: (code p L g w ent).facts ⟨.total .loop2, v, 0⟩)
      (D.mk' (.down .loop2) { v with sc := ({ v.sc with
        tot := x, grp := min32 (addi v.sc.grp 31) (batchOf p true),
        acc := mad32 x (headsW p) v.sc.acc, w := i32 0 }) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem total_loop2_word (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (min32 (addi v.sc.grp 31) (batchOf p true)) 31)
      (batchOf p true) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (min32 (addi v.sc.grp 31) (batchOf p true)))
      (batchOf p true) = true) :
    (code p L g w ent).Lands ⟨.total .loop2, v, 0⟩ 1844
      ((7189, .bits 32 x) :: (code p L g w ent).facts ⟨.total .loop2, v, 0⟩)
      (D.mk' (.word .loop2) { v with sc := ({ v.sc with
        tot := x, grp := min32 (addi v.sc.grp 31) (batchOf p true),
        acc := mad32 x (headsW p) v.sc.acc }) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem total_loop2_dw1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : scmp .ge .s (min32 (addi v.sc.grp 31) (batchOf p true)) (batchOf p true) = true) :
    (code p L g w ent).Lands ⟨.total .loop2, v, 0⟩ 1844
      ((7189, .bits 32 x) :: (code p L g w ent).facts ⟨.total .loop2, v, 0⟩)
      (D.mk' (.dw 0) { v with sc := { v.sc with tot := x }, qp := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem total_loop2_vote1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : ¬scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (min32 (addi v.sc.grp 31) (batchOf p true)) (batchOf p true) = true) :
    (code p L g w ent).Lands ⟨.total .loop2, v, 0⟩ 1844
      ((7189, .bits 32 x) :: (code p L g w ent).facts ⟨.total .loop2, v, 0⟩)
      (D.mk' (.vote true) { v with qp := i32 0, sc := ({ v.sc with
        tot := x, gx := min32 (addi v.sc.grp 31) (batchOf p true),
        cur := mad32 x (headsW p) v.sc.acc }) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem stepAt_scan_loop2_total (hp : Pre p L m) (hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) : (code p L g w ent).StepAt ⟨.total .loop2, v, 0⟩ := by
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_shfl_sel
    (nv := fun val => word32 val (afterTotal p L g .loop2 ⟨.total .loop2, v, 0⟩))
    Flow.code_1843 (by fact_free) (fun _ _ _ _ _ _ => rfl) rfl rfl
    (fun val => by unfold word32; split <;> simp) ?_
  intro val d' hv
  unfold word32 at hv
  split at hv
  · simp only [Option.some.injEq] at hv
    subst hv
    simp only [afterTotal, Scan.late, scanExit, loopHead, loopOf, scAt, D.ite, ↓reduceIte]
    split_ifs with h1 h2 h3 h4 h5
    · exact total_loop2_dw0 hp hg hw v _ h1 h2 h3
    · exact total_loop2_vote0 hp hg hw v _ h1 h2 h3
    · exact total_loop2_down hp hg hw v _ h1 h2 h4
    · exact total_loop2_word hp hg hw v _ h1 h2 h4
    · exact total_loop2_dw1 hp hg hw v _ h1 h5
    · exact total_loop2_vote1 hp hg hw v _ h1 h5
  · simp at hv

theorem stepAt_scan_loop2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0)
    (hs : d.site = .word .loop2 ∨ d.site = .down .loop2 ∨
      (∃ j, d.site = .up .loop2 j) ∨ d.site = .total .loop2) :
    (code p L g w ent).StepAt d := by
  rcases hs with h | h | h | h
  · exact stepAt_scan_loop2_pre hp _hg hw d hk (Or.inl h)
  · exact stepAt_scan_loop2_pre hp _hg hw d hk (Or.inr (Or.inl h))
  · exact stepAt_scan_loop2_pre hp _hg hw d hk (Or.inr (Or.inr h))
  · obtain ⟨s, v, k⟩ := d; cases hk; subst h; exact stepAt_scan_loop2_total hp _hg hw v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

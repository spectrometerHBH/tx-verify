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
import Lemmas.Flow.Step.SiteIte
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepEarly

public section

/-! # The copy arrivals of the first block's K half and of the warm rounds

An arrival ends the half of a block (the next half, a TMA group, the next round or the end of
the warm rounds). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (scmp scmpi addi i32 laneW paramW)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_arr_prime_f (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.arrive .prime false, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_arr_warm_f (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.arrive .warm false, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem arr_warm_t_warmPgSt (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : rowCond p L g (roundV v) .warm 0 = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.pgSt .warm 0) { roundV v with pw := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h2
  lands_auto (load_seg) (load_inv)

private theorem arr_warm_t_warmPgLd_1 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V)
    (h1 : scmp .ne .b (addi v.rnd 1) (warmRounds v) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩) 921
      (Flow.factsFrom (Flow.live 921) (fun r => if r = 775 then .pred true else
        valueOf p L g w ent (D.mk' (.pgLd .warm 0) (roundV v)) r)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_warm_t_warmPgLd_2 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V)
    (h2 : ¬rowCond p L g (roundV v) .warm 0 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 921
      (Flow.factsFrom (Flow.live 921) (fun r => if r = 775 then .pred true else
        valueOf p L g w ent (D.mk' (.pgLd .warm 0) (roundV v)) r))
      (Site.pgLd .warm 0).pc
      ((code p L g w ent).facts (D.mk' (.pgLd .warm 0) (roundV v))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h2
  site_norm
  seg_sym using load_seg

private theorem arr_warm_t_warmPgLd (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : ¬rowCond p L g (roundV v) .warm 0 = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.pgLd .warm 0) (roundV v)) := by
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg =>
    intro _
    exact Seg.comp_ex (arr_warm_t_warmPgLd_1 hp hg hw v h1)
      (arr_warm_t_warmPgLd_2 hp hg hw v h2)

private theorem arr_warm_t_down (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : ¬scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : (not14 w ||
      !(scmpi .gt .s (blocks p L g (roundV v)) 10 && scmpi .lt .s (roundV v).su.r29 0)) = true)
    (h3 : scmp .ge .s (warmRounds (roundV v)) (roundV v).su.r31 = true)
    (h4 : scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.down .second)
        { roundV v with rnd := warmRounds (roundV v), sc := { v.sc with w := i32 0 } }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem arr_warm_t_word (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : ¬scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : (not14 w ||
      !(scmpi .gt .s (blocks p L g (roundV v)) 10 && scmpi .lt .s (roundV v).su.r29 0)) = true)
    (h3 : scmp .ge .s (warmRounds (roundV v)) (roundV v).su.r31 = true)
    (h4 : ¬scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.word .second) { roundV v with rnd := warmRounds (roundV v) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem arr_warm_t_steadyPgSt (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V)
    (h1 : ¬scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : (not14 w ||
      !(scmpi .gt .s (blocks p L g (roundV v)) 10 && scmpi .lt .s (roundV v).su.r29 0)) = true)
    (h3 : ¬scmp .ge .s (warmRounds (roundV v)) (roundV v).su.r31 = true)
    (h4 : rowCond p L g { roundV v with rnd := warmRounds (roundV v) } .steady 0 = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.pgSt .steady 0) { roundV v with rnd := warmRounds (roundV v), pw := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h4
  lands_auto (load_seg) (load_inv)

private theorem arr_warm_t_steadyPgLd (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V)
    (h1 : ¬scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : (not14 w ||
      !(scmpi .gt .s (blocks p L g (roundV v)) 10 && scmpi .lt .s (roundV v).su.r29 0)) = true)
    (h3 : ¬scmp .ge .s (warmRounds (roundV v)) (roundV v).su.r31 = true)
    (h4 : ¬rowCond p L g { roundV v with rnd := warmRounds (roundV v) } .steady 0 = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.pgLd .steady 0) { roundV v with rnd := warmRounds (roundV v) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h4
  lands_auto (load_seg) (load_inv)

private theorem arr_warm_t_tw6 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : ¬scmp .ne .b (addi v.rnd 1) (warmRounds v) = true)
    (h2 : ¬(not14 w ||
      !(scmpi .gt .s (blocks p L g (roundV v)) 10 && scmpi .lt .s (roundV v).su.r29 0)) = true) :
    (code p L g w ent).Lands ⟨.arrive .warm true, v, 0⟩ 1343
      ((code p L g w ent).facts ⟨.arrive .warm true, v, 0⟩)
      (D.mk' (.tw 6) (roundV v)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem stepAt_arr_warm_t (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.arrive .warm true, v, 0⟩ := by
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_issue (dn := warmEnd p L g w ⟨.arrive .warm true, v, 0⟩)
    Flow.code_1342 (by advances) (fun _ => rfl) rfl rfl ?_
  simp only [warmEnd, afterWarm, afterTail, pgEnter, passStart, scAt, D.iteS, D.ite, D.mk',
    ↓reduceIte]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact arr_warm_t_warmPgSt hp hg hw v h1 h2
  · exact arr_warm_t_warmPgLd hp hg hw v h1 h2
  · exact arr_warm_t_down hp hg hw v h1 h3 h4 h5
  · exact arr_warm_t_word hp hg hw v h1 h3 h4 h5
  · exact arr_warm_t_steadyPgSt hp hg hw v h1 h3 h4 h6
  · exact arr_warm_t_steadyPgLd hp hg hw v h1 h3 h4 h6
  · exact arr_warm_t_tw6 hp hg hw v h1 h3

theorem stepAt_arr_warm (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0)
    (hs : ∃ per b, d.site = .arrive per b ∧
      ¬ (per = .prime ∧ b = true) ∧ per ≠ .steady) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨per, b, rfl, hnt, hns⟩
  cases per
  · cases b
    · exact stepAt_arr_prime_f hp _hg hw v
    · exact absurd ⟨rfl, rfl⟩ hnt
  · cases b
    · exact stepAt_arr_warm_f hp _hg hw v
    · exact stepAt_arr_warm_t hp _hg hw v
  · exact absurd rfl hns

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

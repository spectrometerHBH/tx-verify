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

/-! # The copy arrivals of the steady rounds

An arrival ends the half of a block (the next half, the next round or the scheduler's second
pass). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (scmp addi i32 laneW paramW)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_arr_steady_f (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.arrive .steady false, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem arr_steady_t_pgSt (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : scmp .lt .s (addi v.rnd 1) v.su.r31 = true)
    (h2 : rowCond p L g (roundV v) .steady 0 = true) :
    (code p L g w ent).Lands ⟨.arrive .steady true, v, 0⟩ 1736
      ((code p L g w ent).facts ⟨.arrive .steady true, v, 0⟩)
      (D.mk' (.pgSt .steady 0) { roundV v with pw := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h2
  lands_auto (load_seg) (load_inv)

private theorem arr_steady_t_pgLd (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : scmp .lt .s (addi v.rnd 1) v.su.r31 = true)
    (h2 : ¬rowCond p L g (roundV v) .steady 0 = true) :
    (code p L g w ent).Lands ⟨.arrive .steady true, v, 0⟩ 1736
      ((code p L g w ent).facts ⟨.arrive .steady true, v, 0⟩)
      (D.mk' (.pgLd .steady 0) (roundV v)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h2
  lands_auto (load_seg) (load_inv)

private theorem arr_steady_t_down (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : ¬scmp .lt .s (addi v.rnd 1) v.su.r31 = true)
    (h2 : scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    (code p L g w ent).Lands ⟨.arrive .steady true, v, 0⟩ 1736
      ((code p L g w ent).facts ⟨.arrive .steady true, v, 0⟩)
      (D.mk' (.down .second) { roundV v with sc := { v.sc with w := i32 0 } }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem arr_steady_t_word (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V)
    (h1 : ¬scmp .lt .s (addi v.rnd 1) v.su.r31 = true)
    (h2 : ¬scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    (code p L g w ent).Lands ⟨.arrive .steady true, v, 0⟩ 1736
      ((code p L g w ent).facts ⟨.arrive .steady true, v, 0⟩)
      (D.mk' (.word .second) (roundV v)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  lands_auto (load_seg) (load_inv)

private theorem stepAt_arr_steady_t (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.arrive .steady true, v, 0⟩ := by
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_issue (dn := steadyEnd p L g ⟨.arrive .steady true, v, 0⟩)
    Flow.code_1735 (by advances) (fun _ => rfl) rfl rfl ?_
  simp only [steadyEnd, pgEnter, passStart, scAt, D.iteS, D.ite, D.mk', ↓reduceIte]
  split_ifs with h1 h2 h3
  · exact arr_steady_t_pgSt hp hg hw v h1 h2
  · exact arr_steady_t_pgLd hp hg hw v h1 h2
  · exact arr_steady_t_down hp hg hw v h1 h3
  · exact arr_steady_t_word hp hg hw v h1 h3

theorem stepAt_arr_steady (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0) (hs : ∃ b, d.site = .arrive .steady b) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨false | true, rfl⟩
  · exact stepAt_arr_steady_f hp _hg hw v
  · exact stepAt_arr_steady_t hp _hg hw v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

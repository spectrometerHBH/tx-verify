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

/-! # Warp 14's TMA groups: waits, elections and arrivals

The wait for a Q or Bias stage to be empty, the three elections and the elected lane's
expect-tx arrival of each of the seven groups. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_tma_tw (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (t : Fin 7) (v : V) : (code p L g w ent).StepAt ⟨.tw t, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites t

private theorem stepAt_tma_te0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (t : Fin 7) (v : V) : (code p L g w ent).StepAt ⟨.te t 0, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites t

private theorem stepAt_tma_te1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (t : Fin 7) (v : V) : (code p L g w ent).StepAt ⟨.te t 1, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites t

private theorem stepAt_tma_te2_0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 0 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2_1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 1 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2_2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 2 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2_3 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 3 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2_4 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 4 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2_5 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 5 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2_6 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.te 6 2, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_tma_te2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (t : Fin 7) (v : V) : (code p L g w ent).StepAt ⟨.te t 2, v, 0⟩ := by
  fin_cases t
  · exact stepAt_tma_te2_0 hp _hg hw v
  · exact stepAt_tma_te2_1 hp _hg hw v
  · exact stepAt_tma_te2_2 hp _hg hw v
  · exact stepAt_tma_te2_3 hp _hg hw v
  · exact stepAt_tma_te2_4 hp _hg hw v
  · exact stepAt_tma_te2_5 hp _hg hw v
  · exact stepAt_tma_te2_6 hp _hg hw v

private theorem stepAt_tma_ta (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (t : Fin 7) (v : V) : (code p L g w ent).StepAt ⟨.ta t, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites t

theorem stepAt_tma (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0)
    (hs : (∃ t, d.site = .tw t) ∨ (∃ t e, d.site = .te t e) ∨ ∃ t, d.site = .ta t) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨t, rfl⟩ | ⟨t, e, rfl⟩ | ⟨t, rfl⟩
  · exact stepAt_tma_tw hp _hg hw t v
  · fin_cases e
    · exact stepAt_tma_te0 hp _hg hw t v
    · exact stepAt_tma_te1 hp _hg hw t v
    · exact stepAt_tma_te2 hp _hg hw t v
  · exact stepAt_tma_ta hp _hg hw t v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

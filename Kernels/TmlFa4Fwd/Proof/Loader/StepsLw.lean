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
import Kernels.TmlFa4Fwd.Proof.Ref.StepEarly

public section

/-! # The packets' address loads

The two-word local load of the row addresses of each half of a packet's rows, both elements
(sub-steps 0 and 1), in the three periods. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_lw_k0_prime (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (b : Bool) (h : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.lw .prime b h, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites b h

private theorem stepAt_lw_k0_warm_f (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (h : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.lw .warm false h, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites h

private theorem stepAt_lw_k0_warm_t (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (h : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.lw .warm true h, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites h

private theorem stepAt_lw_k0_steady_f (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (h : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.lw .steady false h, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites h

private theorem stepAt_lw_k0_steady_t (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (h : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.lw .steady true h, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites h

private theorem stepAt_lw_k1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (per : Per) (b : Bool) (h : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.lw per b h, v, 1⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites per b h

theorem stepAt_lw (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hs : ∃ per b h, d.site = .lw per b h) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  obtain ⟨per, b, h, rfl⟩ := hs
  fin_cases k
  · cases per
    · exact stepAt_lw_k0_prime hp _hg hw b h v
    · cases b
      · exact stepAt_lw_k0_warm_f hp _hg hw h v
      · exact stepAt_lw_k0_warm_t hp _hg hw h v
    · cases b
      · exact stepAt_lw_k0_steady_f hp _hg hw h v
      · exact stepAt_lw_k0_steady_t hp _hg hw h v
  · exact stepAt_lw_k1 hp _hg hw per b h v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

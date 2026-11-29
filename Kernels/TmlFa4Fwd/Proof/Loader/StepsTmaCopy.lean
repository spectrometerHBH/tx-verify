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

/-! # Warp 14's TMA groups: tensor copies

The elected lane's two tensor copies of each of the seven groups; the second ends the group. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_tma_copy_0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 0 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

private theorem stepAt_tma_copy_1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 1 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

private theorem stepAt_tma_copy_2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 2 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

private theorem stepAt_tma_copy_3 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 3 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

private theorem stepAt_tma_copy_4 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 4 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

private theorem stepAt_tma_copy_5 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 5 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

private theorem stepAt_tma_copy_6 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (c : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.tc 6 c, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites c

theorem stepAt_tma_copy (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0) (hs : ∃ t c, d.site = .tc t c) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  obtain ⟨t, c, rfl⟩ := hs
  fin_cases t
  · exact stepAt_tma_copy_0 hp _hg hw c v
  · exact stepAt_tma_copy_1 hp _hg hw c v
  · exact stepAt_tma_copy_2 hp _hg hw c v
  · exact stepAt_tma_copy_3 hp _hg hw c v
  · exact stepAt_tma_copy_4 hp _hg hw c v
  · exact stepAt_tma_copy_5 hp _hg hw c v
  · exact stepAt_tma_copy_6 hp _hg hw c v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

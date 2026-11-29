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

/-! # The pointer loops' address stores

Both rounds of the pointer loop of each half of a block, in the three periods. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_ptS_prime (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (b : Bool) (it : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.ptS .prime b it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites b it

private theorem stepAt_ptS_warm (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (b : Bool) (it : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.ptS .warm b it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites b it

private theorem stepAt_ptS_steady (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (b : Bool) (it : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.ptS .steady b it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites b it

theorem stepAt_ptS (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0) (hs : ∃ per b it, d.site = .ptS per b it) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  obtain ⟨per, b, it, rfl⟩ := hs
  cases per
  · exact stepAt_ptS_prime hp _hg hw b it v
  · exact stepAt_ptS_warm hp _hg hw b it v
  · exact stepAt_ptS_steady hp _hg hw b it v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

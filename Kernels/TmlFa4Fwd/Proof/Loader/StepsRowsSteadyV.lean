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

/-! # The rows of a steady block's V packet

Per row the two shuffles of its address and its two asynchronous copies. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_rows_steadyV_xl (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 16) (v : V) :
    (code p L g w ent).StepAt ⟨.xl .steady true i, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_steadyV_xh_lo (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 8) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .steady true ⟨i.val, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_steadyV_xh_hi (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 8) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .steady true ⟨i.val + 8, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_steadyV_cp0 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 16) (v : V) :
    (code p L g w ent).StepAt ⟨.cp .steady true i 0, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_steadyV_cp1 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 16) (v : V) :
    (code p L g w ent).StepAt ⟨.cp .steady true i 1, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

theorem stepAt_rows_steadyV (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (d : D) (hk : d.k = 0)
    (hs : (∃ i, d.site = .xl .steady true i) ∨ (∃ i, d.site = .xh .steady true i) ∨
      ∃ i c, d.site = .cp .steady true i c) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · exact stepAt_rows_steadyV_xl hp _hg hw i v
  · if hi : i.val < 8 then
      exact stepAt_rows_steadyV_xh_lo hp _hg hw ⟨i.val, hi⟩ v
    else
      have h := stepAt_rows_steadyV_xh_hi (ent := ent) hp _hg hw ⟨i.val - 8, by omega⟩ v
      have heq : (⟨(i.val - 8) + 8, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
      rwa [heq] at h
  · fin_cases c
    · exact stepAt_rows_steadyV_cp0 hp _hg hw i v
    · exact stepAt_rows_steadyV_cp1 hp _hg hw i v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

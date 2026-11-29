-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Mma.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code3
import Kernels.TmlFa4Fwd.Proof.Cert.Code4
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Kernels.TmlFa4Fwd.Proof.Mma.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepMma

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {ent : Nat → Value}

private theorem stepAt_ce_lo (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ c : Fin 12, c.val < 6 ∧ d.site = .ce c) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_ce_hi (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ c : Fin 12, 6 ≤ c.val ∧ d.site = .ce c) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_cm_lo (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ c : Fin 12, c.val < 6 ∧ d.site = .cm c) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_cm_hi (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ c : Fin 12, 6 ≤ c.val ∧ d.site = .cm c) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

theorem stepAt_commit (hp : Pre p L m) (hg : g < L.threads) (d : D)
    (hs : (∃ c, d.site = .ce c) ∨ ∃ c, d.site = .cm c) :
    (code p L g ent).StepAt d := by
  rcases hs with ⟨c, h⟩ | ⟨c, h⟩
  · by_cases hc : c.val < 6
    · exact stepAt_ce_lo hp hg d ⟨c, hc, h⟩
    · exact stepAt_ce_hi hp hg d ⟨c, Nat.le_of_not_lt hc, h⟩
  · by_cases hc : c.val < 6
    · exact stepAt_cm_lo hp hg d ⟨c, hc, h⟩
    · exact stepAt_cm_hi hp hg d ⟨c, Nat.le_of_not_lt hc, h⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Mma

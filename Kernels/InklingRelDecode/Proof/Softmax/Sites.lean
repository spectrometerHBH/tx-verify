-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Assumption.IdealReal
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Machine
import Tactics.KernelRfl
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Core.Values
public import Kernels.InklingRelDecode.Proof.Contracts
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Spec

/-! ## Softmax.Sites -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX

/-- Decoded instruction order includes the backward branch into the P-store block,
and the first epilogue poll as the hand-off site. -/
@[expose] def allSites : List Site :=
  [.setMaxReg,.bar0] ++ (List.finRange 64).map Site.pre ++
  [.bar20,.tmemSt,.tmemWait,.bar21,.arrive] ++ (List.finRange 64).map Site.nxt ++
  [.waitS,.shfl4,.ldS,.waitLd,.shfl5,.shfl6,.waitO,.bar22,.shfl7,.shfl8,.shfl9,.shfl10,
   .store10,.bar23,.ldL,.shfl11,.shfl12,.ldO,.waitLdO,.bar24,.stO,.waitStO,.epilogue]

theorem sites_nodup : (allSites.map Site.pc).Nodup := by decide +kernel

theorem Site.pc_range (s : Site) : (574 ≤ s.pc ∧ s.pc < 2331) ∨ s = .epilogue := by
  cases s <;> first | exact .inl (by decide) | exact .inr rfl |
    (rename_i j; left; change 574 ≤ _ + 2*j.val ∧ _ + 2*j.val < 2331; omega)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

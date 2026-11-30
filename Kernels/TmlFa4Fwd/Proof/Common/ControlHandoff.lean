-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Common.Roles
import Kernels.TmlFa4Fwd.Proof.Common.DataSound
import Kernels.TmlFa4Fwd.Proof.Correction.Handoff
import Kernels.TmlFa4Fwd.Proof.Softmax.Handoff

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof
open PTX.Flow PTX.Proof

set_option maxRecDepth 100000 in
private theorem corr_facts_init (p : Params) (L : Launch) (g : Nat) :
    (Correction.Control.code p L g).facts (Correction.Control.code p L g).init =
      (Correction.Data.code p L g).facts (Correction.Data.code p L g).init := rfl

private theorem soft_facts_init (p : Params) (L : Launch) (g : Nat) :
    (Softmax.Control.code p L g).facts (Softmax.Control.code p L g).init =
      (Softmax.codeD p L g).facts (Softmax.codeD p L g).init := by
  change factsFrom (Softmax.ctlLive 3102) _ = factsFrom (Softmax.liveD 3102) _
  rw [Softmax.liveD_3102.trans Softmax.ctlLive_3102.symm]
  apply List.map_congr_left
  intro r hr
  rw [Softmax.valueOfD_ctl _ (List.mem_filter.mp hr).2]
  rfl

theorem handoffU {p L m g} (hp : Pre p L m) (hg : g < L.threads) :
    Code.Handoff (Startup.code p L g) (frag p L g) (exit L g) := by
  intro d i t hx hat hi
  obtain ⟨h,href⟩ := handoffD hp hg d i t hx hat hi
  cases i with
  | correction =>
    obtain ⟨pc, sub, acc, fault, regs⟩ := h
    exact ⟨⟨pc, sub, acc, fault, by
      change Holds t.regs
        ((Correction.Control.code p L g).facts (Correction.Control.code p L g).init)
      rw [corr_facts_init p L g]; exact regs⟩,
      .inl rfl⟩
  | softmax =>
    obtain ⟨pc, sub, acc, fault, regs⟩ := h
    exact ⟨⟨pc, sub, acc, fault, by
      change Holds t.regs ((Softmax.Control.code p L g).facts (Softmax.Control.code p L g).init)
      rw [soft_facts_init p L g]; exact regs⟩,
      .inl ⟨rfl,rfl,rfl⟩,href.2.1⟩
  | _ => exact ⟨h,href⟩

end PTX.Kernels.TmlFa4Fwd.Proof

-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Softmax.Data.SoftFired
public import Kernels.InklingRelDecode.Proof.Softmax.EventKinds
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard4

/-! ## Softmax.Shape -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
variable {Q : Params} {L : Launch} {m : Mem0} {g i : Nat} {v : Carry} {e : Entry}
  {ev : Event} {o : Option TState} {t : TState} {ins : Instr}

private theorem shared_reg {r a} (hp : Pre Q L m)
    (hv : t.regs r = some (Ref.Softmax.u32 (L.sharedBase+a)))
    (bound : a < sharedBytes) (aligned : a%8=0) :
    mbarLoc L g t r 0 = .ok (MbarRow.loc L g a) := by
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have ha : L.sharedBase+a < 2^32 := by omega
  rw [Ref.Softmax.u32, Nat.mod_eq_of_lt ha] at hv
  exact V5.Core.mbarLoc_b32 hv ha (by omega)

private theorem poll {pc dst base par a q} (loc : mbarLoc L g t base 0 =
    .ok (MbarRow.loc L g a)) (reg : t.regs par = some (b32 q)) (small : q < 2)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait dst base 0 (.reg par) true .cta))
      ev o) : RowCert.Wait ev (MbarRow.loc L g a) q := by
  have hb := V5.Core.readBits_b32 (L := L) (g := g) reg (by omega)
  obtain ⟨ok,h⟩ := Export.V5Ops.fires_wait_exact (by rfl) loc hb hf
  refine ⟨ok,?_⟩
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt small] using h

theorem object_shape {y : Data.D} (hp : Pre Q L m) (ht : (softValEx e L g).AtD y t)
    (hc : kernel.code[y.c.site.pc]? = some ins)
    (hf : Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o) :
    ObjectEv L g y.c.i y.c.site ev := by
  obtain ⟨⟨R, hin, -, ⟨ha, -⟩, -⟩, -⟩ := id ht
  have hF := ha.2.2.2.2.1
  have hC := ha.2.2.2.2.2.1
  obtain ⟨⟨s, i, v⟩, w⟩ := y
  change Ref.Softmax.Ctl e L g ⟨s, i, v⟩ t at hC
  change ObjectEv L g i s ev
  change kernel.code[s.pc]? = some ins at hc
  change Fires s.pc (eventTmpl Assumptions.all L g t ins.op) ev o at hf
  cases s <;> try trivial
  case waitS =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1257))
    simp only [Ref.Softmax.Ctl, Ref.Softmax.RoundRegs] at hC
    obtain ⟨-, -, ⟨-, h874, h875⟩, -⟩ := hC
    apply poll (base := 874) (par := 875) _ h875 (by omega) hf
    apply shared_reg hp (a := 213280 + 8*(i%2))
    · rw [h874]; congr 2; omega
    · change 213280 + 8*(i%2) < 213340; omega
    · omega
  case waitO =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2239))
    simp only [Ref.Softmax.Ctl, Ref.Softmax.Late] at hC
    obtain ⟨-, -, -, -, h1532⟩ := hC
    apply poll (base := 623) (par := 1532) _ h1532 (by omega) hf
    have h623 : t.regs 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)) :=
      (hF 623 (Ref.Softmax.input_fresh (by simp))).trans hin.2.oDone
    exact shared_reg hp h623 (by decide) (by decide)
  case arrive =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1013))
    simp only [Ref.Softmax.Ctl, Ref.Softmax.LoopRegs] at hC
    obtain ⟨-, ⟨-, -, hI, -⟩⟩ := hC
    obtain ⟨x, hx, h2446, h1709⟩ := Data.adr_at (pc := 1013) ht rfl .c1709 (by decide +kernel)
    rw [show Ref.Softmax.rI = 2446 by kernel_rfl, h2446] at hI
    have hxi : x = i % 2 ^ 64 := by
      simp only [Option.some.injEq, V5.Core.b64, Value.bits.injEq, true_and] at hI
      have := congrArg BitVec.toNat hI
      simp only [BitVec.toNat_ofNat] at this
      omega
    apply Export.V5Ops.fires_arrive_exact (b := 0) (n := 1) (by rfl) _ (by rfl) (by rfl) hf
    apply shared_reg hp (a := 213296 + 8*(i%2))
    · rw [h1709, hxi]; congr 2; omega
    · unfold sharedBytes; omega
    · omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

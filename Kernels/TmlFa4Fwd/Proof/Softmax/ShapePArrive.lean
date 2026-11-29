-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Shape
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17

public section

/-! # Event shapes at probability-credit arrivals -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem shapeAt_parr_case (hp : Pre p L m) (s : Site) {v : V} {acc : List Value}
    {base : Nat} {off : Int} {rc : Nat} {st : Option Nat} {offN : Nat}
    (hc0 : kernel.code[s.pc]? =
      some { op := .mbarArrive base off (.imm 0) (.reg rc) false true .cta st })
    (hA : Assumptions.all.any (·.clusterScopeMbar s.pc) = false)
    (hEv : ∀ pc, Ev p L g ⟨s, v, 0, acc⟩ ⟨pc, .arrive (bl L g offN) 0 1 true .cta⟩)
    (h0 : 0 ≤ off) (hn : 0 + off.toNat < 1000) (h8 : (0 + off.toNat) % 8 = 0)
    (hoffEq : 0 + off.toNat = offN)
    (hbase : ∀ t, (code p L g).AtD ⟨s, v, 0, acc⟩ t →
      t.regs base = some (b32 (L.sharedBase + (stS L g + 0))))
    (hcnt : ∀ t, (code p L g).AtD ⟨s, v, 0, acc⟩ t →
      t.regs rc = some (.bits 32 (Epilogue.i32 1))) :
    (code p L g).ShapeAt (Ev p L g) ⟨s, v, 0, acc⟩ := by
  intro t ins e o hat _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hc0)
  refine PTX.Flow.shape_arrive (m := bl L g offN) (n := Epilogue.i32 1) hf
    (by rw [hat.1]; exact hA) rfl ?_ ?_ ?_
  · simp only [PTX.readBits, PTX.readReg, hcnt t hat, bind, Except.bind, pure, Except.pure]
    rfl
  · have hm := loc_bl hp h0 hn h8 (hbase t hat)
    rw [hoffEq] at hm
    exact hm
  · exact hEv _

private theorem shapeAt_parr_first (hp : Pre p L m) (v : V) (acc : List Value) :
    (code p L g).ShapeAt (Ev p L g) ⟨.parr .first, v, 0, acc⟩ :=
  shapeAt_parr_case hp (.parr .first) (base := 3217) (off := 96) (rc := 3927) (st := some 8186)
    (offN := 96) (by code_lookup) rfl (fun _ => rfl) (by decide) (by decide) (by decide) rfl
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans (by soft_val))
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans rfl)

private theorem shapeAt_parr_bias (hp : Pre p L m) (v : V) (acc : List Value) :
    (code p L g).ShapeAt (Ev p L g) ⟨.parr .bias, v, 0, acc⟩ :=
  shapeAt_parr_case hp (.parr .bias) (base := 5097) (off := 96) (rc := 5098) (st := some 8603)
    (offN := 96) (by code_lookup) rfl (fun _ => rfl) (by decide) (by decide) (by decide) rfl
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans (by soft_val))
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans rfl)

private theorem shapeAt_parr_plain (hp : Pre p L m) (v : V) (acc : List Value) :
    (code p L g).ShapeAt (Ev p L g) ⟨.parr .plain, v, 0, acc⟩ :=
  shapeAt_parr_case hp (.parr .plain) (base := 5187) (off := 96) (rc := 5781) (st := some 8850)
    (offN := 96) (by code_lookup) rfl (fun _ => rfl) (by decide) (by decide) (by decide) rfl
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans (by soft_val))
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans rfl)

private theorem shapeAt_parr2_first (hp : Pre p L m) (v : V) (acc : List Value) :
    (code p L g).ShapeAt (Ev p L g) ⟨.parr2 .first, v, 0, acc⟩ :=
  shapeAt_parr_case hp (.parr2 .first) (base := 3946) (off := 112) (rc := 3947) (st := some 8187)
    (offN := 112) (by code_lookup) rfl (fun _ => rfl) (by decide) (by decide) (by decide) rfl
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans (by soft_val))
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans rfl)

private theorem shapeAt_parr2_bias (hp : Pre p L m) (v : V) (acc : List Value) :
    (code p L g).ShapeAt (Ev p L g) ⟨.parr2 .bias, v, 0, acc⟩ :=
  shapeAt_parr_case hp (.parr2 .bias) (base := 5117) (off := 112) (rc := 5118) (st := some 8604)
    (offN := 112) (by code_lookup) rfl (fun _ => rfl) (by decide) (by decide) (by decide) rfl
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans (by soft_val))
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans rfl)

private theorem shapeAt_parr2_plain (hp : Pre p L m) (v : V) (acc : List Value) :
    (code p L g).ShapeAt (Ev p L g) ⟨.parr2 .plain, v, 0, acc⟩ :=
  shapeAt_parr_case hp (.parr2 .plain) (base := 5800) (off := 112) (rc := 5801) (st := some 8851)
    (offN := 112) (by code_lookup) rfl (fun _ => rfl) (by decide) (by decide) (by decide) rfl
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans (by soft_val))
    (fun _ hat => (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans rfl)

theorem shapeAt_pArrive (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ r, d.site = .parr r) ∨ ∃ r, d.site = .parr2 r) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k', acc⟩ := d
  cases hk
  rcases hs with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · cases r
    · exact shapeAt_parr_first hp v acc
    · exact shapeAt_parr_bias hp v acc
    · exact shapeAt_parr_plain hp v acc
  · cases r
    · exact shapeAt_parr2_first hp v acc
    · exact shapeAt_parr2_bias hp v acc
    · exact shapeAt_parr2_plain hp v acc

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Lemmas.Kernel.Progress.Warp
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Ev
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Ev
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Ev
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.Stage
import Lemmas.Flow.Step.ShapeClasses
import Lemmas.Flow.Step.ElectFull
import Lemmas.Flow.Step.ShapeNc
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code4

public section
-- Merged from CollElect.lean
/-! # The elections' templates name the full warp

`elect_tmpl_shape`: the template of an `elect.sync` whose mask operand reads as all 32 lanes is
the election over the full mask (its static part is `.elect 4294967295`). For a state waiting at
one of the eight elections (pcs 16, 31, 1350, 1507, 1664, 1822, 1853, 2165), the mask register
holds `-1` by the role's facts (`startup_elect_tmpl`, `w0_elect_tmpl`, `mma_elect_tmpl`,
`tma_elect_tmpl`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

noncomputable section

/-- **The template of an election whose mask reads as the full warp** has the full static part. -/
theorem elect_tmpl_shape {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {dst : Option Nat} {p : Nat} {mask : Opnd} {ty : Option DType} {bits : BitVec 64}
    (hm : readBits L g t 32 mask = .ok bits) (hb : bits.toNat = 2 ^ 32 - 1) :
    Sched.tmplShape (eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some mask⟩)) =
      some (.elect 4294967295) := by
  have hl : PTX.laneOf L g < 32 := by simp only [PTX.laneOf]; omega
  have ht : (2 ^ 32 - 1).testBit (PTX.laneOf L g) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hl
  simp only [eventTmpl, warpTmpl_elect, electTmpl, hm, electMember, hb, ht, hl, and_self,
    ite_true, Sched.tmplShape]
  rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from CollElectMma.lean
/-! # The MMA warp's election waits with the full mask (`mma_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- **The MMA warp's election site** waits with the full mask. -/
theorem mma_elect_tmpl (d : D) (hs : d.site = .elect) :
    ∀ t ins, (code P L g).AtD d t → kernel.code[(code P L g).pc d]? =
      some ins → Sched.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  cases hs
  intro t ins hat hc
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  try dsimp only [Flow.Code.AtD, code, facts, Site.pc, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact elect_tmpl_shape (readBits_of (regs_of_factsFrom hF (r := 794) (by decide))) (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Mma
end

public section
-- Merged from CollElectSt.lean
/-! # The startup's elections wait with the full mask (`startup_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

/-- **The startup's election sites** (pcs 16 and 31) wait with the full mask. -/
theorem startup_elect_tmpl (j : Fin 2) (x1 x2 : BitVec 64) :
    ∀ t ins, (code L g).AtD ⟨.elect j, x1, x2⟩ t → (code L g).inv ⟨.elect j, x1, x2⟩ →
      kernel.code[(code L g).pc ⟨.elect j, x1, x2⟩]? = some ins →
      Sched.tmplShape (eventTmpl Assumptions.all L g t ins.op) = some (.elect 4294967295) := by
  intro t ins hat _ hc
  fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_16)
    exact elect_tmpl_shape (readBits_reg (holds_mem (atD_holds hat) (mem_factsFrom (by lit_mem))))
      (by decide)
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_31)
    exact elect_tmpl_shape (readBits_reg (holds_mem (atD_holds hat) (mem_factsFrom (by lit_mem))))
      (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

public section
-- Merged from CollElectTma.lean
/-! # The TMA warp's election waits with the full mask (`tma_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- **The TMA warp's election site** waits with the full mask. -/
theorem tma_elect_tmpl (d : D) (hs : d.site = .elect) :
    ∀ t ins, (code P L g).AtD d t → kernel.code[(code P L g).pc d]? =
      some ins → Sched.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  tma_state d
  cases hs
  intro t ins hat hc
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  try dsimp only [Flow.Code.AtD, code, facts, Site.pc, coordPc, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two] at hpc hc hF ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  exact elect_tmpl_shape (readBits_reg (regs_of_factsFrom hF (r := 663) (by decide))) (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
end

public section
-- Merged from CollElectW0.lean
/-! # Warpgroup 0's elections wait with the full mask (`w0_elect_tmpl`) -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.Flow Control

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option hygiene false in
/-- A site's election with the full mask in register `r`, as a template. -/
macro "w0_elect_t " r:num : tactic => `(tactic| (
  intro t ins hat _ hc
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  w0_body
  exact elect_tmpl_shape
    (readBits_reg (regs_of_factsFrom hF (r := $r) (by decide +kernel))) (by decide)))

/-- **Warpgroup 0's output election sites** wait with the full mask. -/
theorem w0_elect_tmpl (d : D) (hs : ∃ c, d.site = .oel c) :
    ∀ t ins, (code P L g w).AtD d t → (code P L g w).inv d → kernel.code[(code P L g w).pc d]? =
      some ins → Sched.tmplShape (eventTmpl Assumptions.all L g t ins.op) =
        some (.elect 4294967295) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  · w0_elect_t 1912
  · w0_elect_t 2081
  · w0_elect_t 2250
  · w0_elect_t 2420

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
end

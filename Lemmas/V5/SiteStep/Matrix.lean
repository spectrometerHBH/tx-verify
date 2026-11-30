-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Template-first warp-level matrix event-site combinators (`SiteStep.Matrix`)

Covers `Op.matrix` (`mma.sync`, `ldmatrix`, `stmatrix`, `movmatrix`) via `Core.Sync.Matrix`'s
`matrixTmpl` (`tmpl_matrix_*` + `site_matrix_*`). -/

namespace PTX.V5
open PTX PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- Exact template for a warp-level `mma.sync` instruction. -/
theorem tmpl_matrix_mma {gd : Option (Nat × Bool)} {i : MatrixInstr} {s : MmaSpec}
    {own : List (Option Byte)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .matrix i })
    (hb : L.block % 32 = 0) (hr : i.rule = some .threadMma) (hop : i.op = .mma s)
    (hown : mmaOwn L g t s i.srcs = .ok own) :
    eventTmpl A L g t ins.op =
      .matrix (.mma s) own (afterMatrix t (MmaSpec.regBits s.types.d) i.dsts) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, hop, hown]

/-- Firing corollary for a warp-level `mma.sync` instruction. -/
theorem site_matrix_mma {gd : Option (Nat × Bool)} {i : MatrixInstr} {s : MmaSpec}
    {own : List (Option Byte)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .matrix i })
    (hb : L.block % 32 = 0) (hr : i.rule = some .threadMma) (hop : i.op = .mma s)
    (hown : mmaOwn L g t s i.srcs = .ok own)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ recv, e = ⟨pc, .matrix (.mma s) own recv⟩ ∧
      o = some (afterMatrix t (MmaSpec.regBits s.types.d) i.dsts recv) := by
  rw [tmpl_matrix_mma hc hcode hb hr hop hown] at hf
  exact hf

/-- Exact template for a warp-level `ldmatrix` / `stmatrix` instruction. -/
theorem tmpl_matrix_move {gd : Option (Nat × Bool)} {i : MatrixInstr} {m : MatrixMove}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .matrix i })
    (hb : L.block % 32 = 0) (hr : i.rule = some .threadMatrix) (hop : i.op = .move m) :
    eventTmpl A L g t ins.op = matrixMoveTmpl L g t i m := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, hop]

/-- Exact template for a warp-level `movmatrix` (`transpose`) instruction. -/
theorem tmpl_matrix_transpose {gd : Option (Nat × Bool)} {i : MatrixInstr} {d : Nat} {a : Opnd}
    {own : List (Option Byte)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .matrix i })
    (hb : L.block % 32 = 0) (hr : i.rule = some .threadMatrix) (hop : i.op = .transpose)
    (hd : i.dsts = [d]) (ha : i.srcs = [a]) (hown : regBytes L g t 32 [a] = .ok own) :
    eventTmpl A L g t ins.op = .matrix .transpose own (afterMatrix t 32 [d]) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, matrixTmpl, hb, ↓reduceIte, hr, hop, hd, ha, hown]

/-- Firing corollary for a warp-level `movmatrix` (`transpose`) instruction. -/
theorem site_matrix_transpose {gd : Option (Nat × Bool)} {i : MatrixInstr} {d : Nat} {a : Opnd}
    {own : List (Option Byte)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .matrix i })
    (hb : L.block % 32 = 0) (hr : i.rule = some .threadMatrix) (hop : i.op = .transpose)
    (hd : i.dsts = [d]) (ha : i.srcs = [a]) (hown : regBytes L g t 32 [a] = .ok own)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ recv, e = ⟨pc, .matrix .transpose own recv⟩ ∧
      o = some (afterMatrix t 32 [d] recv) := by
  rw [tmpl_matrix_transpose hc hcode hb hr hop hd ha hown] at hf
  exact hf

end
end PTX.V5

-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Machine
public import Lemmas.V5.SiteStep.Matrix
public import Lemmas.V5.Cert.UnrollCheck
public import Lemmas.V5.Cert.ShardLookup

@[expose] public section

/-! # Warp-matrix sites and their trailing local paths

Each step consumes one event. A supplier's `ldmatrix` read and its fragment exchange,
or its `stmatrix` exchange and write, can use distinct abstract states at the same PC.
An empty local path connects such states directly. -/

namespace PTX.V5.Step

open PTX PTX.V5.Cert

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  {C : SiteMachine mode K A L g}

/-- The continuation of a matrix site. The transition and invariant can use the received
bytes, and the local path can include guarded operations or assumption hooks. -/
inductive MatrixPost (C : SiteMachine mode K A L g) (d : C.D) (e : Event) (u : TState)
    (path : List (Nat × Instr)) : Prop where
  | follow {d' : C.D} {t' : TState} :
      C.next d e = some (some d') → execPath A L g path u = some t' →
      C.AtD d' t' → C.inv d' → MatrixPost C d e u path
  | unfollow : C.next d e = some none → MatrixPost C d e u path
  | dead : C.next d e = none → UbEnd K A L g u → MatrixPost C d e u path

/-- A receive that sets a fault can take the machine's dead transition. -/
theorem MatrixPost.of_fault {d : C.D} {e : Event} {u : TState} {path : List (Nat × Instr)}
    {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    MatrixPost C d e u path :=
  .dead hn (Core.Machine.dead_of_fault hf)

private theorem stepAt_matrixOfFire {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl A L g t (.matrix instr)) e (some u) →
      MatrixPost C d e u path) : C.StepAt d := by
  refine ⟨fun hi => ⟨_, hc, rfl, hg hi⟩, ?_⟩
  intro t e u ins ht hi hcode hf
  have h := Option.some.inj (hcode.symm.trans hc)
  subst ins
  cases hpost ht hi hf with
  | follow hn hex hat hinv =>
    exact .inl (.inr ⟨_, _, hn, PTX.V5.Core.run_rtg (runPath_generic hpath hex),
      SiteMachine.good_of_atD hat hinv⟩)
  | unfollow hn => exact .inl (.inl hn)
  | dead hn hd => exact .inr ⟨hn, hd⟩

/-- Lift any warp-matrix event template to a site with a certified trailing path. -/
theorem stepAt_matrix {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (matrixTmpl L g t instr) e (some u) →
      MatrixPost C d e u path) : C.StepAt d :=
  stepAt_matrixOfFire hc hg hpath hpost

/-- For `mma.sync`, discharge the continuation directly on the supplied and received bytes. -/
theorem stepAt_mma {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr} {s : MmaSpec}
    {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMma) (hop : instr.op = .mma s)
    (hpath : checkCodeTable K path)
    (hown : ∀ {t}, C.AtD d t → C.inv d →
      ∃ own, mmaOwn L g t s instr.srcs = .ok own)
    (hpost : ∀ {t own}, C.AtD d t → C.inv d → mmaOwn L g t s instr.srcs = .ok own →
      ∀ recv, MatrixPost C d ⟨C.pc d, .matrix (.mma s) own recv⟩
        (afterMatrix t (MmaSpec.regBits s.types.d) instr.dsts recv) path) : C.StepAt d := by
  apply stepAt_matrixOfFire hc hg hpath
  intro t e u ht hi hf
  obtain ⟨own, ho⟩ := hown ht hi
  obtain ⟨recv, rfl, hu⟩ := site_matrix_mma hc hc hb hr hop ho hf
  cases hu
  exact hpost ht hi ho recv

/-- For `ldmatrix` and `stmatrix`, specialize to the move template, which selects the
memory or exchange event from the lane and the current sub-step. -/
theorem stepAt_matrixMove {d : C.D} {gd : Option (Nat × Bool)} {instr : MatrixInstr}
    {move : MatrixMove} {path : List (Nat × Instr)}
    (hc : K.code[C.pc d]? = some ⟨gd, .matrix instr⟩)
    (hg : C.inv d → C.guardOk d gd)
    (hb : L.block % 32 = 0) (hr : instr.rule = some .threadMatrix) (hop : instr.op = .move move)
    (hpath : checkCodeTable K path)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (matrixMoveTmpl L g t instr move) e (some u) →
      MatrixPost C d e u path) : C.StepAt d := by
  apply stepAt_matrixOfFire hc hg hpath
  intro t e u ht hi hf
  rw [tmpl_matrix_move hc hc hb hr hop] at hf
  exact hpost ht hi hf

/-- Enumerate a two-dimensional unroll, with the event instruction at the head of each row. -/
def matrixGridSpec {M N : Nat} (pc : Fin M × Fin N → Nat)
    (guard : Fin M × Fin N → Option (Nat × Bool)) (instr : Fin M × Fin N → MatrixInstr)
    (tail : Fin M × Fin N → List (Nat × Instr)) : UnrollSpec (Fin M × Fin N) where
  rows := (List.finRange M).flatMap fun i => (List.finRange N).map fun j => (i, j)
  tmpl := fun ij => (pc ij, ⟨guard ij, .matrix (instr ij)⟩) :: tail ij

/-- Project the site instruction and trailing path for use with any matrix builder. -/
theorem matrixGrid_code {M N : Nat} {pc : Fin M × Fin N → Nat}
    {guard : Fin M × Fin N → Option (Nat × Bool)} {instr : Fin M × Fin N → MatrixInstr}
    {tail : Fin M × Fin N → List (Nat × Instr)}
    (hcode : checkUnrollCode K (matrixGridSpec pc guard instr tail)) (ij : Fin M × Fin N) :
    K.code[pc ij]? = some ⟨guard ij, .matrix (instr ij)⟩ ∧ checkCodeTable K (tail ij) := by
  have hm : ij ∈ (matrixGridSpec pc guard instr tail).rows :=
    List.mem_flatMap.mpr ⟨ij.1, List.mem_finRange _, List.mem_map.mpr
      ⟨ij.2, List.mem_finRange _, rfl⟩⟩
  have hrow := checkUnrollCode_row hcode hm
  simpa only [matrixGridSpec, checkCodeTable, List.map_cons, List.cons.injEq] using hrow

/-- Use one code certificate for the entire matrix grid. A shard-local certificate can
supply it through `shard_table` applied to the grid's `allEntries`. -/
theorem stepAt_matrixGrid {M N : Nat} (site : Fin M × Fin N → C.D)
    {guard : Fin M × Fin N → Option (Nat × Bool)} {instr : Fin M × Fin N → MatrixInstr}
    {tail : Fin M × Fin N → List (Nat × Instr)}
    (hcode : checkUnrollCode K (matrixGridSpec (C.pc ∘ site) guard instr tail))
    (hg : ∀ ij, C.inv (site ij) → C.guardOk (site ij) (guard ij))
    (hpost : ∀ ij {t e u}, C.AtD (site ij) t → C.inv (site ij) →
      Fires (C.pc (site ij)) (matrixTmpl L g t (instr ij)) e (some u) →
      MatrixPost C (site ij) e u (tail ij))
    (ij : Fin M × Fin N) : C.StepAt (site ij) := by
  obtain ⟨hc, htail⟩ := matrixGrid_code hcode ij
  exact stepAt_matrix hc (hg ij) htail (hpost ij)

end PTX.V5.Step

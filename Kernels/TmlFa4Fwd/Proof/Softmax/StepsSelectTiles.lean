-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Data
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
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax

public section

/-! # One site of the softmax warps' select

The tile choice of the first pass (`tiles false`), checked on its own so that the three sites build
in parallel; the family theorem is `stepAt_select`.
-/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private abbrev scNt (v : V) (x : BitVec 64) : Epilogue.D :=
  { v.sc with nt := x }

private def mid3286 (p : Params) (L : Launch) (g : Nat) (v : V) (x : BitVec 64) :
    List (Nat × Value) :=
  (7247, .bits 32 (Epilogue.chosen (scNt v x))) ::
  (7246, .bits 32 (rowOff p L g (scNt v x))) ::
  (5127, .bits 32 (nbW L g)) ::
  factsFrom [441, 1062, 1069, 1215, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]
    (valueOfD p L g ⟨.tiles false, v, 0, []⟩)

private theorem q0_seg1 (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n1
      (Mma.coords p L g (scNt v x)).d1 = true)
    (h2 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n2
      (Mma.coords p L g (scNt v x)).d2 = true)
    (h3 : Epilogue.scmp .lt .s (Epilogue.chosen (scNt v x)) (Epilogue.paramW p.batch) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 3232
      ((2730, .bits 32 x) :: factsD p L g ⟨.tiles false, v, 0, []⟩) 3286
      (mid3286 p L g v x) := by
  have hparams := params hp
  unfold mid3286
  dsimp only [factsFrom, List.map]
  seg_sym using (soft_seg)

private theorem q0_seg2 (hp : Pre p L m) (v : V) (x : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 3286 (mid3286 p L g v x) 3369
      (factsD p L g (D.mk' .q0 { v with sc := scNt v x })) := by
  have hparams := params hp
  unfold mid3286
  dsimp only [factsFrom, List.map]
  seg_sym using (soft_seg)

private theorem land_q0 (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n1
      (Mma.coords p L g (scNt v x)).d1 = true)
    (h2 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n2
      (Mma.coords p L g (scNt v x)).d2 = true)
    (h3 : Epilogue.scmp .lt .s (Epilogue.chosen (scNt v x)) (Epilogue.paramW p.batch) = true) :
    (codeD p L g).Lands ⟨.tiles false, v, 0, []⟩ 3232
      ((2730, .bits 32 x) :: factsD p L g ⟨.tiles false, v, 0, []⟩)
      (D.mk' .q0 { v with sc := scNt v x }) := by
  refine ⟨?seg, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
  intro _
  exact Seg.comp_ex (q0_seg1 hp _hg v x h1 h2 h3) (q0_seg2 hp v x)

private theorem land_wend (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n1
      (Mma.coords p L g (scNt v x)).d1 = true)
    (h2 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n2
      (Mma.coords p L g (scNt v x)).d2 = true)
    (h3 : ¬ Epilogue.scmp .lt .s (Epilogue.chosen (scNt v x))
      (Epilogue.paramW p.batch) = true) :
    (codeD p L g).Lands ⟨.tiles false, v, 0, []⟩ 3232
      ((2730, .bits 32 x) :: factsD p L g ⟨.tiles false, v, 0, []⟩)
      (D.mk' (.wend false) { v with sc := scNt v x, ppar := Epilogue.i32 1 }) := by
  have hparams := params hp
  simp only [D.mk']
  lands_auto (soft_seg) (soft_inv)

private theorem dead_div1 (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : ¬ Epilogue.divOk (Mma.coords p L g (scNt v x)).n1
      (Mma.coords p L g (scNt v x)).d1 = true) :
    PTX.Flow.DeadFrom kernel Assumptions.all L g 3232
      ((2730, .bits 32 x) :: factsD p L g ⟨.tiles false, v, 0, []⟩) := by
  have hparams := params hp
  dead_close (soft_seg)

private theorem dead_div2 (hp : Pre p L m) (_hg : g < L.threads) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (Mma.coords p L g (scNt v x)).n1
      (Mma.coords p L g (scNt v x)).d1 = true)
    (h2 : ¬ Epilogue.divOk (Mma.coords p L g (scNt v x)).n2
      (Mma.coords p L g (scNt v x)).d2 = true) :
    PTX.Flow.DeadFrom kernel Assumptions.all L g 3232
      ((2730, .bits 32 x) :: factsD p L g ⟨.tiles false, v, 0, []⟩) := by
  have hparams := params hp
  dead_close (soft_seg)

theorem stepAt_select_tiles (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hk : d.k = 0) (ha : d.acc = []) (hs : d.site = .tiles false) :
    (codeD p L g).StepAt d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk; cases ha; cases hs
  refine PTX.Flow.Code.StepAt.of (by site_event (trivial)) ?_
  refine' (PTX.Flow.Code.step_shfl_dead (nv := fun recv => match recv with
      | .bits 32 x => (afterTiles p L g ⟨.tiles false, v, 0, []⟩ x).map some
      | _ => some none)
    ?hc ?hr ?hn rfl rfl ?hl ?hdead)
  case hc => code_lookup
  case hr => fact_free
  case hn => intro m av bv cv recv ok; rfl
  case hl =>
    intro recv d' hv
    cases recv with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        simp only [afterTiles, D.mk', D.ite, Option.map_eq_some_iff] at hv
        split at hv
        · split at hv
          · obtain ⟨d'', h1, h2⟩ := hv
            cases h1; cases h2
            split
            · exact land_q0 hp _hg v x ‹_› ‹_› ‹_›
            · exact land_wend hp _hg v x ‹_› ‹_› ‹_›
          · simp at hv
        · simp at hv
      · simp [hw] at hv
    | _ => simp at hv
  case hdead =>
    intro recv hv _
    cases recv with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw
        simp only [afterTiles, D.mk', D.ite, Option.map_eq_none_iff] at hv
        split at hv
        · split at hv
          · simp at hv
          · exact dead_div2 hp _hg v x ‹_› ‹_›
        · exact dead_div1 hp _hg v x ‹_›
      · simp [hw] at hv
    | _ => simp at hv

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

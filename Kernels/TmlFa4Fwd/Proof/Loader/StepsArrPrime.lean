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

/-! # The first block's V arrival: the transition into the later blocks

The arrival ends the first block. Its segment computes the later blocks' first block
`%r56 = %r28 - 2` (pc 907, `add.s32` with the immediate `-2`) and then branches on it: into the
warm rounds (the first page round's row is an offset from `%r56`), or past them (the last Bias
block, the steady rounds or the scheduler's second pass). A term that adds the 32-bit pattern of
`-2` to a free word runs away when evaluated, so the segment is cut at pc 909, after `%r56` and
the first branch's predicate are computed (`cutRegs`: the facts there are the arrival's table
with these four registers), and the rest of the walk runs with `%r56` as a free word `r56`: the
successor's recorded `V.r56` and the register are both `r56`, so no condition the walk decides
contains the literal. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (scmp scmpi addi i32 laneW paramW)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

/-- The registers the arrival's segment computes before pc 909: the predicates of the last Bias
block (`%p165`, `%p7`), the later blocks' first block `x` (`%r56`) and whether the tile has
fewer than two blocks (`%p166`). -/
@[expose] def cutRegs (v : V) (x : BitVec 64) : List (Nat × Value) :=
  [(165, .pred (scmpi .gt .s v.su.r28 10)),
   (7, .pred (scmpi .gt .s v.su.r28 10 && scmpi .lt .s v.su.r29 0)),
   (1116, .bits 32 x), (166, .pred (scmpi .lt .s v.su.r28 2))]

/-- The register values at pc 909: `cutRegs`, else the arrival's table. -/
@[expose]
def valCut (p : Params) (L : Launch) (g w : Nat) (ent : Nat → Value) (v : V) (x : BitVec 64)
    (r : Nat) : Value :=
  ((cutRegs v x).lookup r).getD (valueOf p L g w ent (D.mk' (.arrive .prime true) v) r)

private theorem arr_prime_seg1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) :
    ∃ n, Seg kernel Assumptions.all L g n 905
      ((code p L g w ent).facts ⟨.arrive .prime true, v, 0⟩) 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v (addi (blocks p L g v) (-2)))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_auto using load_seg

private theorem arr_prime_seg2_down (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (r56 : BitVec 64)
    (h1 : scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : (not14 w || !(scmpi .gt .s (blocks p L g v) 10 && scmpi .lt .s v.su.r29 0)) = true)
    (h3 : scmp .ge .s (warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 })
      v.su.r31 = true)
    (h4 : scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.down .second).pc
      ((code p L g w ent).facts (D.mk' (.down .second) ({ v with
        slot := i32 2, par := i32 1, r56 := r56,
        rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 },
        sc := { v.sc with w := i32 0 } }))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_word (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (r56 : BitVec 64)
    (h1 : scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : (not14 w || !(scmpi .gt .s (blocks p L g v) 10 && scmpi .lt .s v.su.r29 0)) = true)
    (h3 : scmp .ge .s (warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 })
      v.su.r31 = true)
    (h4 : ¬scmp .gt .s (laneW L g) (paramW p.batch) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.word .second).pc
      ((code p L g w ent).facts (D.mk' (.word .second) ({ v with
        slot := i32 2, par := i32 1, r56 := r56,
        rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 } }))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_to1401 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) (r56 : BitVec 64)
    (h1 : scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : (not14 w || !(scmpi .gt .s (blocks p L g v) 10 && scmpi .lt .s v.su.r29 0)) = true)
    (h3 : ¬scmp .ge .s (warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 })
      v.su.r31 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56)) 1401
      (Flow.factsFrom (Flow.live 1401) (fun r => if r = 778 then .pred true else
        valueOf p L g w ent (D.mk' (.pgLd .steady 0) ({ v with
          slot := i32 2, par := i32 1, r56 := r56,
          rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 } })) r)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_steadyPgSt (hp : Pre p L m) (hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) (r56 : BitVec 64)
    (h1 : scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : (not14 w || !(scmpi .gt .s (blocks p L g v) 10 && scmpi .lt .s v.su.r29 0)) = true)
    (h3 : ¬scmp .ge .s (warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 })
      v.su.r31 = true)
    (h4 : geW (row0 p L g ({ v with
      slot := i32 2, par := i32 1, r56 := r56,
      rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 } }) .steady 0)
      v.ukw = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.pgSt .steady 0).pc
      ((code p L g w ent).facts (D.mk' (.pgSt .steady 0) ({ v with
        slot := i32 2, par := i32 1, r56 := r56,
        rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 },
        pw := i32 0 }))) := by
  refine Seg.comp_ex (arr_prime_seg2_to1401 hp hg hw v r56 h1 h2 h3) ?_
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_steadyPgLd (hp : Pre p L m) (hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) (r56 : BitVec 64)
    (h1 : scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : (not14 w || !(scmpi .gt .s (blocks p L g v) 10 && scmpi .lt .s v.su.r29 0)) = true)
    (h3 : ¬scmp .ge .s (warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 })
      v.su.r31 = true)
    (h4 : ¬geW (row0 p L g ({ v with
      slot := i32 2, par := i32 1, r56 := r56,
      rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 } }) .steady 0)
      v.ukw = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.pgLd .steady 0).pc
      ((code p L g w ent).facts (D.mk' (.pgLd .steady 0) ({ v with
        slot := i32 2, par := i32 1, r56 := r56,
        rnd := warmRounds { v with slot := i32 2, par := i32 1, r56 := r56 } }))) := by
  refine Seg.comp_ex (arr_prime_seg2_to1401 hp hg hw v r56 h1 h2 h3) ?_
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_tw6 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (r56 : BitVec 64)
    (h1 : scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : ¬(not14 w || !(scmpi .gt .s (blocks p L g v) 10 && scmpi .lt .s v.su.r29 0)) = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.tw 6).pc
      ((code p L g w ent).facts (D.mk' (.tw 6)
        { v with slot := i32 2, par := i32 1, r56 := r56 })) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_to921 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) (r56 : BitVec 64)
    (h1 : ¬scmpi .lt .s (blocks p L g v) 2 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56)) 921
      (Flow.factsFrom (Flow.live 921) (fun r => if r = 775 then .pred true else
        valueOf p L g w ent (D.mk' (.pgLd .warm 0) ({ v with
          slot := i32 2, par := i32 1, r56 := r56, rnd := i32 0, bq1 := v.bq0 })) r)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_warmPgSt (hp : Pre p L m) (hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) (r56 : BitVec 64)
    (h1 : ¬scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : geW (row0 p L g ({ v with
      slot := i32 2, par := i32 1, r56 := r56, rnd := i32 0, bq1 := v.bq0 }) .warm 0)
      v.ukw = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.pgSt .warm 0).pc
      ((code p L g w ent).facts (D.mk' (.pgSt .warm 0) ({ v with
        slot := i32 2, par := i32 1, r56 := r56, rnd := i32 0, bq1 := v.bq0,
        pw := i32 0 }))) := by
  refine Seg.comp_ex (arr_prime_seg2_to921 hp hg hw v r56 h1) ?_
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem arr_prime_seg2_warmPgLd (hp : Pre p L m) (hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) (r56 : BitVec 64)
    (h1 : ¬scmpi .lt .s (blocks p L g v) 2 = true)
    (h2 : ¬geW (row0 p L g ({ v with
      slot := i32 2, par := i32 1, r56 := r56, rnd := i32 0, bq1 := v.bq0 }) .warm 0)
      v.ukw = true) :
    ∃ n, Seg kernel Assumptions.all L g n 909
      (Flow.factsFrom (Flow.live 909) (valCut p L g w ent v r56))
      (Site.pgLd .warm 0).pc
      ((code p L g w ent).facts (D.mk' (.pgLd .warm 0) ({ v with
        slot := i32 2, par := i32 1, r56 := r56, rnd := i32 0, bq1 := v.bq0 }))) := by
  refine Seg.comp_ex (arr_prime_seg2_to921 hp hg hw v r56 h1) ?_
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

set_option hygiene false in
/-- **The first block's V arrival.** The segment to pc 909 by `seg_auto`, the rest by `seg_sym`
with `%r56` generalized to a free word. -/
theorem stepAt_arr_prime (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0) (hs : d.site = .arrive .prime true) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  subst hs
  refine PTX.Flow.Code.StepAt.of ?site ?_
  case site => site_event (trivial)
  refine' (PTX.Flow.Code.step_issue (dn := ?dn) ?hc ?hadv ?hn ?hs ?ha ?hl)
  case hc => code_lookup
  case hadv => advances
  case hs => rfl
  case ha => rfl
  case hn => intro e; next_simp [succ, D.mk', afterArrive]
  case hl =>
    intros
    refine ⟨?seg, ?sub, ?acc, ?inv⟩
    case sub => rfl
    case acc => rfl
    case inv => site_norm; load_inv
    case seg =>
      intro _
      refine Seg.comp_ex (q := 909)
        (H := Flow.factsFrom (Flow.live 909) (valCut p L g w ent v (addi (blocks p L g v) (-2))))
        (arr_prime_seg1 hp hg hw v) ?_
      simp only [afterPrime, afterWarm, afterTail, passStart, pgEnter, rowCond, scAt, D.iteS,
        D.ite, D.mk', reduceCtorEq, ↓reduceIte]
      generalize addi (blocks p L g v) (-2) = r56
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact arr_prime_seg2_down hp hg hw v r56 h1 h2 h3 h4
      · exact arr_prime_seg2_word hp hg hw v r56 h1 h2 h3 h4
      · exact arr_prime_seg2_steadyPgSt hp hg hw v r56 h1 h2 h3 h5
      · exact arr_prime_seg2_steadyPgLd hp hg hw v r56 h1 h2 h3 h5
      · exact arr_prime_seg2_tw6 hp hg hw v r56 h1 h2
      · exact arr_prime_seg2_warmPgSt hp hg hw v r56 h1 h6
      · exact arr_prime_seg2_warmPgLd hp hg hw v r56 h1 h6

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

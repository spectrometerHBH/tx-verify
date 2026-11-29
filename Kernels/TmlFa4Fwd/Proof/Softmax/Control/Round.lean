-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Control.Machine
import Lemmas.Flow.Havoc
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsPwE
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBiasTail
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsNarrBA
import Kernels.TmlFa4Fwd.Proof.Common.Havoc
import Lemmas.Flow.SegCtl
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
import Kernels.TmlFa4Fwd.Proof.Ref.StepSoftmax
import Lemmas.Flow.BranchU
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Lemmas.Flow.SegJump
import Lemmas.Flow.WaitU
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBiasTailLoop
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsPwE2

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
set_option maxRecDepth 100000

section Entry
open PTX.Flow PTX.Proof
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

private noncomputable abbrev entryFacts (p : Params) (L : Launch) (g : Nat) (pc : Nat)
    (s : Site) (v : V) :=
  factsFrom (ctlLive pc) (valueOf p L g (Softmax.D.mk' s v.scheduler))

private theorem ofStrict {a b F G} (h : ∃ n, Seg kernel Assumptions.all L g n a F b G) :
    SegU kernel Assumptions.all L g a F b G := h.elim fun _ hs => SegU.of_seg hs

private theorem enterPlain (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 6661 (entryFacts p L g 6661 (.ws .plain) v)
      6676 (entryFacts p L g 6676 (.ws .plain) v) := by
  have hparams := params hp
  apply ofStrict
  unfold entryFacts
  seg_sym using (soft_seg)

private theorem enterFinal (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 7605 (entryFacts p L g 7605 (.fin 0) v)
      7614 (entryFacts p L g 7614 (.fin 0) v) := by
  have hparams := params hp
  apply ofStrict
  unfold entryFacts
  seg_sym using (soft_seg)
end Entry

section NextPlain
open PTX.Flow PTX.Proof KernelHavoc
open Epilogue (scmpi)
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

private def nextPlain (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  if scmpi .lt .s (r431 p L g v.scheduler) 1 then ⟨.fin 0,v,0,[]⟩
  else ⟨.ws .plain,{v with pl := Mma.neg32 (r431 p L g v.scheduler)},0,[]⟩

private noncomputable abbrev before (p : Params) (L : Launch) (g : Nat) (v : V) :=
  entryFacts p L g 6654 (.pwend .bias) v

private theorem toFinal (hp : Pre p L m) (v : V)
    (hc : scmpi .lt .s (r431 p L g v.scheduler) 1 = true) :
    SegU kernel Assumptions.all L g 6654 (before p L g v) 7614
      (entryFacts p L g 7614 (.fin 0) v) := by
  refine SegU.comp ?_ (enterFinal hp v)
  refine SegU.comp ?_ (SegU.branch (target := 7605) true Flow.code_6656
    (fun t => braFree t.pc _ _ t rfl) (Epilogue.segFree (by decide)))
  rw [← hc]
  unfold before entryFacts
  seg_ctl rules_frame, hooks_ok

private theorem toPlain (hp : Pre p L m) (v : V)
    (hc : scmpi .lt .s (r431 p L g v.scheduler) 1 = false) :
    let u := {v with pl := Mma.neg32 (r431 p L g v.scheduler)}
    SegU kernel Assumptions.all L g 6654 (before p L g v) 6676
      (entryFacts p L g 6676 (.ws .plain) u) := by
  dsimp only
  let u := {v with pl := Mma.neg32 (r431 p L g v.scheduler)}
  have hparams := params hp
  let F := (1491,Value.bits 32 (r431 p L g v.scheduler)) ::
    entryFacts p L g 6654 (.pwend .bias) v
  refine SegU.comp (b := 6656) (G := (643,.pred false) :: F) ?_ ?_
  · rw [← hc]
    unfold F before entryFacts
    seg_ctl rules_frame, hooks_ok
  · refine (SegU.branch false Flow.code_6656 (fun t => braFree t.pc _ _ t rfl)
      (Epilogue.segFree (by decide))).comp ?_
    refine SegU.comp ?_ (enterPlain hp u)
    refine SegU.comp (b := 6660) (G := entryFacts p L g 6661 (.ws .plain) u) ?_ ?_
    · suffices h : ∃ n, Seg kernel Assumptions.all L g n 6657 F 6660
          (entryFacts p L g 6661 (.ws .plain) u) from h.elim fun _ h => SegU.of_seg h
      unfold F entryFacts u
      dsimp only [Softmax.D.mk',V.scheduler]
      seg_sym using (soft_seg)
    · unfold entryFacts
      seg_ctl rules_frame, hooks_ok

private theorem nextPlainSpan (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 6654 (entryFacts p L g 6654 (.pwend .bias) v)
      (nextPlain p L g v).site.pc (Softmax.facts p L g (nextPlain p L g v).scheduler) := by
  unfold nextPlain
  split
  · exact toFinal hp v ‹_›
  · exact toPlain hp v (Bool.eq_false_iff.mpr ‹_›)
end NextPlain

section CloseRound
open PTX.Proof PTX.Flow

private theorem closeRound {p L g} (r : Rd) (v : V) (dst : D)
    {reg base : Nat} {off : Int} {par : Opnd} {entry : Nat}
    (hc : kernel.code[(Site.pwend r).pc]? = some ⟨none,.mbarWait reg base off par true .cta⟩)
    (hb : kernel.code[(Site.pwend r).pc+1]? = some ⟨some (reg,false),.bra entry true⟩)
    (hj : kernel.code[(Site.pwend r).pc+2]? = some ⟨none,.bra (Site.pwend r).pc true⟩)
    (hfree : Assumption.SegFreePc Assumptions.all ((Site.pwend r).pc+1))
    (jfree : Assumption.SegFreePc Assumptions.all ((Site.pwend r).pc+2))
    (hr : reg ∉ ctlLive (Site.pwend r).pc)
    (hn : ∀ m q s, succ p L g ⟨.pwend r,v,0,[]⟩ ⟨(Site.pwend r).pc,.wait m q true true s⟩ =
        some (some dst))
    (hk : dst.k = 0) (ha : dst.acc = []) (hi : Inv dst)
    (tail : SegU kernel Assumptions.all L g entry (Softmax.facts p L g ⟨.pwend r,v.scheduler,0,[]⟩)
      dst.site.pc (Softmax.facts p L g dst.scheduler)) :
    (code p L g).StepAtU ⟨.pwend r,v,0,[]⟩ := by
  refine Code.waitU (dst := fun ok => if ok then dst else ⟨.pwend r,v,0,[]⟩) hc ?_ ?_
    rfl rfl (fun ok => by cases ok <;> first | rfl | exact congrArg Fin.val hk)
    (fun ok => by cases ok <;> first | rfl | exact ha) ?_ ?_
  · change reg ∉ (factsFrom (ctlLive (Site.pwend r).pc) _).map Prod.fst
    simp only [factsFrom,List.map_map,Function.comp_def]
    exact (List.map_id _ : (ctlLive (Site.pwend r).pc).map (fun x => x) = _).symm ▸ hr
  · intro m q ok s
    cases ok
    · rfl
    · exact hn m q s
  · intro ok
    cases ok
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact hi
  · intro ok
    refine (SegU.branch ok hb (fun t => braFree t.pc _ _ t rfl) hfree).comp ?_
    cases ok
    · exact SegU.of_seg (seg_jmp hj (braFree _ _ _) jfree)
    · exact tail
end CloseRound

section FirstBoundTest
open PTX.Flow PTX.Proof KernelHavoc
open Epilogue (i32 sub32 addi scmpi)
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

namespace FirstRound

private def fbt_bump (v : V) : V :=
  { v with ppar := i32 1, spar := i32 1 }

private def loopV (p : Params) (L : Launch) (g : Nat) (v : V) : V :=
  { fbt_bump v with
    nb := sub32 (r299 p L g v.scheduler) (r166 p L g v.scheduler),
    bt := r169 p L g v.scheduler, bpar := i32 1 }

private abbrev skipBias (p : Params) (L : Launch) (g : Nat) (v : V) :=
  scmpi .lt .s (sub32 (r169 p L g v.scheduler) (r299 p L g v.scheduler)) 1

private theorem fbt_ofStrict {a b F G} (h : ∃ n, Seg kernel Assumptions.all L g n a F b G) :
    SegU kernel Assumptions.all L g a F b G := h.elim fun _ hs => SegU.of_seg hs

private noncomputable def mid (p : Params) (L : Launch) (g : Nat) (v : V) (W : Nat → Value) :=
  (7253,Mma.w32 (i32 1)) :: (7258,Mma.w32 (i32 1)) ::
  (1360,Value.bits 32 (r300 p L g v.scheduler)) ::
  (1359,Value.bits 32 (r299 p L g v.scheduler)) ::
    [(441,W 441), (1062,W 1062), (1069,W 1069), (1215,W 1215),
     (1226,W 1226), (1229,W 1229), (2390,W 2390), (2535,W 2535),
     (5127,W 5127), (6495,W 6495), (6497,W 6497), (7132,W 7132),
     (7500,W 7500), (7501,W 7501), (7502,W 7502), (7503,W 7503),
     (7506,W 7506), (7896,W 7896)]

private theorem testBound (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 5006 (entryFacts p L g 5006 (.pwend .first) v) 5024
      ((630,.pred (skipBias p L g v)) ::
       mid p L g v (valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler))) := by
  have hparams := params hp
  unfold mid entryFacts
  apply fbt_ofStrict
  seg_sym using (soft_seg)

end FirstRound
end FirstBoundTest

section FirstBiasEntry
open PTX.Flow PTX.Proof KernelHavoc
open Epilogue (i32 sub32 addi scmpi)
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

namespace FirstRound

private theorem lookup_none_of_not_mem {β} {l : List (Nat × β)} {a : Nat}
    (h : a ∉ l.map Prod.fst) : l.lookup a = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (a == hd.1) = false := beq_eq_false_iff_ne.mpr h.1
    simp only [List.lookup, hne, ih h.2]

private theorem valuesTile_loopV (v : V) :
    valuesTile p L g (loopV p L g v).scheduler = valuesTile p L g v.scheduler := by
  have h1 : (loopV p L g v).scheduler.sc = v.scheduler.sc := rfl
  have h2 : (loopV p L g v).scheduler.ukw = v.scheduler.ukw := rfl
  simp only [valuesTile, r169, r166, r168, r165, r1808, h1, h2]

private theorem mid_w_eq_none (v : V) (r : Nat)
    (h1 : r ∉ (valuesP1 p L g).map Prod.fst)
    (h2 : r ∉ (valuesBias p L g (loopV p L g v).scheduler).map Prod.fst) :
    valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler) r =
      valueOf p L g (pwB (loopV p L g v).scheduler) r := by
  have ht := valuesTile_loopV (p := p) (L := L) (g := g) v
  have hl1 := lookup_none_of_not_mem h1
  have hl2 := lookup_none_of_not_mem h2
  simp only [valueOf, values, List.lookup_append, hl1, hl2, ht, Option.none_or]

private theorem mid_w_eq_7132 (v : V) :
    valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler) 7132 =
      valueOf p L g (pwB (loopV p L g v).scheduler) 7132 := by
  have h1 : (valuesP1 p L g).lookup 7132 = none :=
    lookup_none_of_not_mem (by simp only [valuesP1, List.map_cons, List.map_nil]; decide)
  have h2 : (valuesTile p L g v.scheduler).lookup 7132 =
      some (.bits 32 (Epilogue.paramW p.scaleLog2Bits)) := by
    unfold valuesTile; rfl
  have h3 : (valuesBias p L g (loopV p L g v).scheduler).lookup 7132 =
      some (.bits 32 (Epilogue.paramW p.scaleLog2Bits)) := by
    unfold valuesBias; rfl
  simp only [valueOf, values, List.lookup_append, h1, h2, h3,
    Option.none_or, Option.some_or, Option.getD_some]

private theorem mid_w_eq_7896 (v : V) :
    valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler) 7896 =
      valueOf p L g (pwB (loopV p L g v).scheduler) 7896 := by
  have h1 : (valuesP1 p L g).lookup 7896 =
      some (joinValue (.bits 32 (Epilogue.paramW p.invScaleBits))
        (.bits 32 (Epilogue.paramW p.invScaleBits))) := by
    unfold valuesP1; rfl
  have h3 : (valuesBias p L g (loopV p L g v).scheduler).lookup 7896 =
      some (joinValue (.bits 32 (Epilogue.paramW p.invScaleBits))
        (.bits 32 (Epilogue.paramW p.invScaleBits))) := by
    unfold valuesBias; rfl
  simp only [valueOf, values, List.lookup_append, h1, h3,
    Option.some_or, Option.getD_some]

private theorem prepareBias_1 (v : V) :
    let u := loopV p L g v
    SegU kernel Assumptions.all L g 5025
      (mid p L g v (valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler)))
      5025 (mid p L g v (valueOf p L g (pwB u.scheduler))) := by
  dsimp only
  have hw : ∀ r ∈ [441, 1062, 1069, 1215, 1226, 1229, 2390, 2535, 5127, 6495, 6497,
      7500, 7501, 7502, 7503, 7506],
      valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler) r =
        valueOf p L g (pwB (loopV p L g v).scheduler) r := by
    intro r hr
    refine mid_w_eq_none v r ?_ ?_
    · unfold valuesP1
      simp only [List.map_cons, List.map_nil]
      revert r hr; decide
    · unfold valuesBias
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
      revert r hr; decide
  have heq : mid p L g v (valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler)) =
      mid p L g v (valueOf p L g (pwB (loopV p L g v).scheduler)) := by
    unfold mid
    simp only [hw 441 (by decide), hw 1062 (by decide), hw 1069 (by decide),
      hw 1215 (by decide), hw 1226 (by decide), hw 1229 (by decide),
      hw 2390 (by decide), hw 2535 (by decide), hw 5127 (by decide),
      hw 6495 (by decide), hw 6497 (by decide), mid_w_eq_7132 v,
      hw 7500 (by decide), hw 7501 (by decide), hw 7502 (by decide),
      hw 7503 (by decide), hw 7506 (by decide), mid_w_eq_7896 v]
  rw [heq]
  exact SegU.of_seg (n := 0) fun t h => ⟨t, rfl, h⟩

private theorem prepareBias_2a (hp : Pre p L m) (v : V) :
    let u := loopV p L g v
    let U := valueOf p L g (pwB u.scheduler)
    SegU kernel Assumptions.all L g 5025 (mid p L g v U) 5027
      ((7248, U 7248) :: (1361, U 1361) :: mid p L g v U) := by
  have hparams := params hp
  dsimp only
  unfold mid
  apply ofStrict
  seg_sym using (soft_seg)

private theorem prepareBias_2b (hp : Pre p L m) (v : V) :
    let u := loopV p L g v
    let U := valueOf p L g (pwB u.scheduler)
    SegU kernel Assumptions.all L g 5027
      ((7248, U 7248) :: (1361, U 1361) :: mid p L g v U) 5031 (factsFrom ctlBE U) := by
  have hparams := params hp
  dsimp only
  unfold mid
  apply ofStrict
  seg_sym using (soft_seg)

private theorem prepareBias_3 (v : V) :
    let u := loopV p L g v
    let U := valueOf p L g (pwB u.scheduler)
    SegU kernel Assumptions.all L g 5031 (factsFrom ctlBE U) 5032 (factsFrom ctlBE U) := by
  dsimp only
  seg_ctl rules_frame, hooks_ok

private theorem prepareBias (hp : Pre p L m) (v : V) :
    let u := loopV p L g v
    SegU kernel Assumptions.all L g 5025
      (mid p L g v (valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler)))
      5032 (factsFrom ctlBE (valueOf p L g (pwB u.scheduler))) :=
  (prepareBias_1 v).comp ((prepareBias_2a hp v).comp ((prepareBias_2b hp v).comp (prepareBias_3 v)))

end FirstRound
end FirstBiasEntry

section FirstBounds
open PTX.Flow PTX.Proof KernelHavoc
open Epilogue (i32 sub32 addi scmpi)
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

namespace FirstRound

private theorem skipToPlain (v : V) : SegU kernel Assumptions.all L g 6654
    (mid p L g v (valueOf p L g (Softmax.D.mk' (.pwend .first) v.scheduler)))
    6654 (entryFacts p L g 6654 (.pwend .bias) (fbt_bump v)) := by
  unfold mid entryFacts
  seg_ctl rules_frame, hooks_ok

end FirstRound
end FirstBounds

section RoundFirst
open PTX.Flow PTX.Proof KernelHavoc
open Epilogue (i32 sub32 addi scmpi)
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

open FirstRound

private def rf_dest (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  if skipBias p L g v then nextPlain p L g (fbt_bump v)
  else ⟨.ws .bias,{loopV p L g v with bt := addi (r169 p L g v.scheduler) (-1)},0,[]⟩

private theorem rf_advance (v : V) (m q s) :
    succ p L g ⟨.pwend .first,v,0,[]⟩ ⟨4874,.wait m q true true s⟩ =
      some (some (rf_dest p L g v)) := by
  let w := v.scheduler
  let a := {w with
    ppar := i32 1, spar := i32 1, mf := finE (foldF p L g w), mr := (foldF p L g w).toReal,
    rs := rs1 p L g w}
  let b := Softmax.D.mk' (.ws .bias) {a with
    nb := sub32 (r299 p L g w) (r166 p L g w), bt := addi (r169 p L g w) (-1), bpar := i32 1}
  simp only [succ,D.scheduler,Softmax.succ,↓reduceIte,Option.map_some,afterRound,afterFirst,
    Softmax.D.ite]
  change some (some (erase (if skipBias p L g v then plainEntry p L g a else b))) = _
  have ha : r431 p L g a = r431 p L g w := r431_eq_of rfl rfl
  have hu : r431 p L g (fbt_bump v).scheduler = r431 p L g w := r431_eq_of rfl rfl
  unfold rf_dest
  cases h : skipBias p L g v
  · rfl
  · simp only [↓reduceIte,plainEntry,Softmax.D.ite,nextPlain,ha,hu]
    split <;> rfl

private theorem rf_tail (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 4877 (Softmax.facts p L g ⟨.pwend .first,v.scheduler,0,[]⟩)
      (rf_dest p L g v).site.pc (Softmax.facts p L g (rf_dest p L g v).scheduler) := by
  refine SegU.comp (b := 5006) (G := entryFacts p L g 5006 (.pwend .first) v) ?_ ?_
  · dsimp only [Softmax.facts,entryFacts]
    seg_ctl rules_frame, hooks_ok
  refine (testBound hp v).comp ?_
  refine (SegU.branch (skipBias p L g v) Flow.code_5024 (fun t => braFree t.pc _ _ t rfl)
    (Epilogue.segFree (by decide))).comp ?_
  unfold rf_dest
  cases hc : skipBias p L g v <;> simp only [Bool.false_eq_true,↓reduceIte]
  · obtain ⟨_,loop⟩ := biasLoopControl (p := p) (L := L) (g := g) (loopV p L g v).scheduler
    exact (prepareBias hp v).comp (SegU.of_seg loop)
  · exact (skipToPlain v).comp (nextPlainSpan hp (fbt_bump v))

theorem stepAt_pwend_firstU (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.pwend .first,v,0,[]⟩ := by
  refine closeRound .first v (rf_dest p L g v) Flow.code_4874 Flow.code_4875 Flow.code_4876
    (Epilogue.segFree (by decide)) (Epilogue.segFree (by decide)) (by decide +kernel)
    (rf_advance v) ?_ ?_ ?_ (rf_tail hp v)
  all_goals unfold rf_dest nextPlain
  all_goals split <;> try split
  all_goals first | rfl | exact .inl ⟨rfl,rfl,rfl⟩
end RoundFirst

section RoundBias
open PTX.Flow PTX.Proof KernelHavoc
open Epilogue (i32 xor32 addi scmpi)
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

private def rb_bump (v : V) : V :=
  { v with
    ppar := xor32 v.ppar (i32 1), bpar := xor32 v.bpar (i32 1),
    spar := xor32 v.spar (i32 1), nb := addi v.nb 1 }

private abbrev repeats (v : V) := scmpi .ne .b (addi v.nb 1) (-1)

private def rb_dest (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  if repeats v then ⟨.ws .bias,{rb_bump v with bt := addi v.bt (-1)},0,[]⟩
  else nextPlain p L g (rb_bump v)

private theorem rb_advance (v : V) (m q s) :
    succ p L g ⟨.pwend .bias,v,0,[]⟩ ⟨6558,.wait m q true true s⟩ =
      some (some (rb_dest p L g v)) := by
  simp only [succ,D.scheduler,Softmax.succ,afterRound,afterBias,Softmax.D.ite,plainEntry,
    rb_dest,nextPlain,↓reduceIte]
  cases h₁ : repeats v <;> unfold repeats at h₁ <;>
    simp only [V.scheduler,h₁,↓reduceIte,Bool.false_eq_true]
  · cases h₂ : scmpi .lt .s (r431 p L g v.scheduler) 1 <;>
      simp only [rb_bump,r431,r169,r299,r166,r168,r165,r1808,V.scheduler] at h₂ ⊢ <;>
      simp only [h₂,↓reduceIte,Bool.false_eq_true] <;> rfl
  · rfl

private theorem rb_tail_false (hp : Pre p L m) (v : V) (hc : repeats v = false) :
    SegU kernel Assumptions.all L g 6561 (Softmax.facts p L g ⟨.pwend .bias,v.scheduler,0,[]⟩)
      (nextPlain p L g (rb_bump v)).site.pc
      (Softmax.facts p L g (nextPlain p L g (rb_bump v)).scheduler) := by
  refine SegU.comp ?_ (nextPlainSpan hp (rb_bump v))
  refine SegU.comp ?_ (SegU.branch (target := 5032) false Flow.code_6653
    (fun t => braFree t.pc _ _ t rfl) (Epilogue.segFree (by decide)))
  rw [← hc]
  dsimp only [Softmax.facts,entryFacts]
  seg_ctl rules_frame, hooks_ok

private theorem rb_tail_true (v : V) (hc : repeats v = true) :
    SegU kernel Assumptions.all L g 6561 (Softmax.facts p L g ⟨.pwend .bias,v.scheduler,0,[]⟩)
      (⟨.ws .bias,{rb_bump v with bt := addi v.bt (-1)},0,[]⟩ : D).site.pc
      (Softmax.facts p L g
        (⟨.ws .bias,{rb_bump v with bt := addi v.bt (-1)},0,[]⟩ : D).scheduler) := by
  obtain ⟨_,loop⟩ := biasLoopControl (p := p) (L := L) (g := g) (rb_bump v).scheduler
  refine SegU.comp ?_ (SegU.of_seg loop)
  refine SegU.comp ?_ (SegU.branch (target := 5032) true Flow.code_6653
    (fun t => braFree t.pc _ _ t rfl) (Epilogue.segFree (by decide)))
  rw [← hc]
  dsimp only [Softmax.facts]
  seg_ctl rules_frame, hooks_ok

private theorem rb_tail (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 6561 (Softmax.facts p L g ⟨.pwend .bias,v.scheduler,0,[]⟩)
      (rb_dest p L g v).site.pc (Softmax.facts p L g (rb_dest p L g v).scheduler) := by
  unfold rb_dest
  cases hc : repeats v <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact rb_tail_false hp v hc
  · exact rb_tail_true v hc

theorem stepAt_pwend_biasU (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.pwend .bias,v,0,[]⟩ := by
  refine closeRound .bias v (rb_dest p L g v) Flow.code_6558 Flow.code_6559 Flow.code_6560
    (Epilogue.segFree (by decide)) (Epilogue.segFree (by decide)) (by decide +kernel)
    (rb_advance v) ?_ ?_ ?_ (rb_tail hp v)
  all_goals unfold rb_dest nextPlain
  all_goals split <;> try split
  all_goals first | rfl | exact .inl ⟨rfl,rfl,rfl⟩
end RoundBias

section RoundPlainGuard
open PTX.Flow PTX.Proof KernelHavoc

set_option maxRecDepth 100000
namespace PlainWait

private theorem keys {v : Nat → Value} {rs : List Nat} :
    (factsFrom rs v).map Prod.fst = rs := by
  simp only [factsFrom, List.map_map, Function.comp_def]
  exact List.map_id _

open Epilogue (addi scmpi xor32 i32)
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

private abbrev cond (v : V) := scmpi .ne .b (addi v.pl 1) 0
private def rp_dest (v : V) : D :=
  ⟨if cond v then .ws .plain else .fin 0,
   {v with spar := xor32 v.spar (i32 1), ppar := xor32 v.ppar (i32 1), pl := addi v.pl 1},0,[]⟩

private theorem rp_advance (v : V) {e : Event} {m q a s} (h : e.kind = .wait m q true a s) :
    succ p L g ⟨.pwend .plain,v,0,[]⟩ e = some (some (rp_dest v)) := by
  simp only [succ,D.scheduler,Softmax.succ,h,afterRound,afterPlain,Softmax.D.ite]
  cases hc : cond v <;> unfold cond at hc <;>
    simp only [rp_dest,cond,V.scheduler,hc,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem rpg_ofStrict {a b F G} (h : ∃ n, Seg kernel Assumptions.all L g n a F b G) :
    SegU kernel Assumptions.all L g a F b G := h.elim fun _ hs => SegU.of_seg hs

private theorem toGuard (v : V) : SegU kernel Assumptions.all L g 7466
    (Softmax.facts p L g ⟨.pwend .plain,v.scheduler,0,[]⟩) 7599
    (factsFrom (ctlLive 7599) (valueOf p L g ⟨.pwend .plain,v.scheduler,0,[]⟩)) := by
  dsimp only [Softmax.facts]
  seg_ctl rules_frame, hooks_ok

end PlainWait
end RoundPlainGuard

section RoundPlainTail
open PTX.Flow PTX.Proof KernelHavoc

set_option maxRecDepth 100000

namespace PlainWait
open Epilogue (addi scmpi xor32 i32)
variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

private theorem rp_tail_pre (v : V) :
    let F := factsFrom ((ctlLive 7604).erase 651)
      (valueOf p L g ⟨.pwend .plain,(rp_dest v).v.scheduler,0,[]⟩)
    SegU kernel Assumptions.all L g 7599 (factsFrom (ctlLive 7599)
        (valueOf p L g ⟨.pwend .plain,v.scheduler,0,[]⟩))
      7604 ((651,.pred (cond v)) :: F) := by
  dsimp only
  seg_ctl rules_frame, hooks_ok

private theorem rp_tail_false (hp : Pre p L m) (v : V) (hc : cond v = false) :
    let F := factsFrom ((ctlLive 7604).erase 651)
      (valueOf p L g ⟨.pwend .plain,(rp_dest v).v.scheduler,0,[]⟩)
    SegU kernel Assumptions.all L g 7605 F (rp_dest v).site.pc
      (Softmax.facts p L g (rp_dest v).scheduler) := by
  have hparams := params hp
  dsimp only
  simp only [rp_dest,hc,Bool.false_eq_true,↓reduceIte]
  apply rpg_ofStrict
  seg_sym using (soft_seg)

private theorem rp_tail_true (hp : Pre p L m) (v : V) (hc : cond v = true) :
    let F := factsFrom ((ctlLive 7604).erase 651)
      (valueOf p L g ⟨.pwend .plain,(rp_dest v).v.scheduler,0,[]⟩)
    SegU kernel Assumptions.all L g 6661 F (rp_dest v).site.pc
      (Softmax.facts p L g (rp_dest v).scheduler) := by
  have hparams := params hp
  dsimp only
  simp only [rp_dest,hc,↓reduceIte]
  apply rpg_ofStrict
  seg_sym using (soft_seg)

private theorem rp_tail (hp : Pre p L m) (v : V) :
    SegU kernel Assumptions.all L g 7466
      (Softmax.facts p L g ⟨.pwend .plain,v.scheduler,0,[]⟩) (rp_dest v).site.pc
      (Softmax.facts p L g (rp_dest v).scheduler) := by
  refine (toGuard v).comp ((rp_tail_pre v).comp ?_)
  refine (SegU.branch (cond v) Flow.code_7604 (fun t => braFree t.pc _ _ t rfl)
    (Epilogue.segFree (by decide))).comp ?_
  cases hc : cond v
  · exact rp_tail_false hp v hc
  · exact rp_tail_true hp v hc

end PlainWait
end RoundPlainTail

section RoundPlain
open PTX.Flow PTX.Proof KernelHavoc

set_option maxRecDepth 100000
open PlainWait in
theorem stepAt_pwend_plainU (hp : Pre p L m) (v : V) :
    (code p L g).StepAtU ⟨.pwend .plain,v,0,[]⟩ := by
  refine Code.waitU (dst := fun ok => if ok then rp_dest v else ⟨.pwend .plain,v,0,[]⟩)
    Flow.code_7463 ?_ ?_ rfl rfl (fun ok => by cases ok <;> rfl)
    (fun ok => by cases ok <;> rfl) ?_ ?_
  · change _ ∉ (factsFrom _ _).map Prod.fst
    rw [keys]
    dsimp only [D.scheduler,livePc]
    decide +kernel
  · intro m q ok s
    cases ok
    · rfl
    · exact rp_advance v (e := ⟨7463,.wait m q true true s⟩) rfl
  · intro ok
    cases ok
    · exact .inl ⟨rfl,rfl,rfl⟩
    · cases h : cond v <;> simp only [rp_dest,h,Bool.false_eq_true,↓reduceIte] <;>
        exact .inl ⟨rfl,rfl,rfl⟩
  · intro ok
    refine (SegU.branch ok Flow.code_7464 (fun t => braFree t.pc _ _ t rfl)
      (Epilogue.segFree (by decide))).comp ?_
    cases ok
    · exact SegU.of_seg (seg_jmp Flow.code_7465 (braFree _ _ _) (Epilogue.segFree (by decide)))
    · exact rp_tail hp v
end RoundPlain

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control

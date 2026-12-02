-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5LoadWait
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose


public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5ArithCommon

public section

/-! # Score-load waits and exponential runs -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

namespace Arith

/-! ## 6. The waits of the first three loads of a tile -/

/-- The decidable facts of the wait of load `c` (`c < 3`) and the packs after it, to load
`c'`. -/
@[expose] def ldwCheck (lp : Bool) (c c' : Fin 4) : Bool :=
  oReadsB (ldRegs lp c.val) (packItems (ldPacks lp c.val)) &&
  oLocalB (packItems (ldPacks lp c.val)) &&
  (List.range (packItems (ldPacks lp c.val)).length).all
    (fun k => !Correction.segPcs.contains ((Site.ldW lp c).pc + 1 + k)) &&
  packsDisj (ldPacks lp c.val) && decide ((ldPacks lp c.val).map Prod.fst).Nodup &&
  (ldPacks lp c.val).length == 16 &&
  (List.finRange 4).all (fun c'' => !decide (c''.val < c.val) ||
    ((ldPacks lp c''.val).map Prod.fst).all fun r =>
      !(oWrites (packItems (ldPacks lp c.val))).contains r) &&
  (Site.ld lp c').pc == (Site.ldW lp c).pc + 1 + 16 && c'.val == c.val + 1

theorem ldwCheck_spec {lp : Bool} {c c' : Fin 4} (h : ldwCheck lp c c' = true) :
    oReadsB (ldRegs lp c.val) (packItems (ldPacks lp c.val)) = true ∧
    oLocalB (packItems (ldPacks lp c.val)) = true ∧
    (List.range (packItems (ldPacks lp c.val)).length).all
      (fun k => !Correction.segPcs.contains ((Site.ldW lp c).pc + 1 + k)) = true ∧
    packsDisj (ldPacks lp c.val) = true ∧ ((ldPacks lp c.val).map Prod.fst).Nodup ∧
    (ldPacks lp c.val).length = 16 ∧
    (∀ c'' : Fin 4, c''.val < c.val → ∀ i < 16,
      rPack lp c'' i ∉ oWrites (packItems (ldPacks lp c.val))) ∧
    (Site.ld lp c').pc = (Site.ldW lp c).pc + 1 + 16 ∧ c'.val = c.val + 1 := by
  simp only [ldwCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun c'' hc i hi => ?_, h8, h9⟩
  have := List.all_eq_true.mp h7 c'' (List.mem_finRange _)
  simp only [hc, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_map, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at this
  exact this _ ⟨_, ldPacks_mem hi, rfl⟩

/-- The table of a load site's registers. -/
theorem regTbl_ld (lp : Bool) (c : Fin 4) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ld lp c, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ ++
        ((if lp then tripLdTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ else []) ++
          ldAddrTbl L g lp c.val ++ stAddrTbl L g lp 0) := by
  cases lp <;> simp [regTbl, siteTbl, loopTbl, tileIdx, statsIdx, Site.tile0, tripLdTbl]

theorem regTbl_ldW (lp : Bool) (c : Fin 4) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.ldW lp c, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ ++
        ((if lp then tripLdTbl L g ⟨.ld lp 0, i, tt, w, m, l⟩ else []) ++
          ldAddrTbl L g lp c.val ++ stAddrTbl L g lp 0) := by
  cases lp <;> simp [regTbl, siteTbl, loopTbl, tileIdx, statsIdx, Site.tile0, tripLdTbl]

theorem ldAddrTbl_mono {lp : Bool} {c c' : Nat} (h : c ≤ c') {x : Nat × Value}
    (hx : x ∈ ldAddrTbl L g lp c') : x ∈ ldAddrTbl L g lp c := by
  simp only [ldAddrTbl, List.mem_filterMap, List.mem_finRange, true_and,
    Option.ite_none_right_eq_some, Option.some.injEq] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by omega, rfl⟩

theorem regTbl_ld_sub {lp : Bool} {c c' : Fin 4} (h : c.val ≤ c'.val) {i tt : Nat}
    {w : Nat → Value} {m l : Value} :
    ∀ x ∈ regTbl L g ⟨.ld lp c', i, tt, w, m, l⟩,
      x ∈ regTbl L g ⟨.ldW lp c, i, tt, w, m, l⟩ := by
  intro x hx
  rw [regTbl_ld] at hx
  rw [regTbl_ldW]
  simp only [List.mem_append] at hx ⊢
  rcases hx with hx | (hx | hx) | hx
  · exact .inl hx
  · exact .inr (.inl (.inl hx))
  · exact .inr (.inl (.inr (ldAddrTbl_mono h hx)))
  · exact .inr (.inr hx)

/-- **The wait of load `c < 3`**: the packs of its words reach load `c'` when the words have
four bytes (`WaitOk`); otherwise the thread is dead. -/
theorem step_ldW_lt (lp : Bool) (c c' : Fin 4) (hc : c.val < 3) (hk : ldwCheck lp c c' = true)
    (hcode : (List.range (packItems (ldPacks lp c.val)).length).map
      (fun k => alook ((Site.ldW lp c).pc + 1 + k)) =
        (packItems (ldPacks lp c.val)).map (fun it => some ⟨none, it.op⟩))
    (haf : ∀ d, afterLoad lp c d = { d with site := .ld lp c' })
    (hval : ∀ d : D, (List.range 32).map (fun j => valueOf L g d ((ldRegs lp c.val).getD j 0)) =
      (List.range 32).map (fun j => d.w (32 * c.val + j)))
    (hkeys : ∀ d : D, ((regTbl L g { d with site := .ld lp c' }).map Prod.fst).all
      (fun r => !(oWrites (packItems (ldPacks lp c.val))).contains r) = true)
    (d : D) (hs : d.site = .ldW lp c) : (machine L g).StepAt d := by
  obtain ⟨hor, hol, hfree, hdisj, hnd, hlen, hfr, hpc', hc'⟩ := ldwCheck_spec hk
  have hpc : d.site.pc = (Site.ld lp c).pc := by rw [hs]; cases lp <;> rfl
  have hval' : ∀ j < 32, valueOf L g d (rWord lp c j) = d.w (32 * c.val + j) := by
    intro j hj
    have := congrArg (fun l => l.getD j (b32 0)) (hval d)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some] at this
    rw [rWord_eq hj, List.getD_eq_getElem?_getD]
    exact this
  refine stepAt_ldWait (by rw [hpc]; exact code_ld lp c) (by rw [hpc]; exact wait_ld lp c)
    (by rw [hs]; simp [Site.sub]) ?_
  intro t hat hi
  have hfam := atD_fam hat
  rw [FamRegs, hs] at hfam
  obtain ⟨hpack, hword⟩ := hfam
  refine postR_of_stepsTo (d' := { d with site := .ld lp c' })
    (stepsTo_orun (L := L) (g := g) (pc := (Site.ldW lp c).pc + 1) (dom := ldRegs lp c.val)
      (V := valueOf L g d) (oCodeB_of hcode) hor (oReq_packs _ _) hol
      (orules_asms _ _ hfree))
    (by simp [PTX.next, atD_pc hat, hpc]; cases lp <;> rfl) rfl
    (by simpa [PTX.next] using atD_acc hat)
    (by simpa [PTX.next] using atD_fault hat) ?_ ?_ ?_ ?_
  · intro r hr
    rw [← (regs_ld lp c).1] at hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj' := List.mem_range.mp hj
    rw [hval' j hj']
    exact hword ⟨j, hj'⟩
  · have hiff : WaitOk L g lp c d ↔ oCond (valueOf L g d) (packItems (ldPacks lp c.val)) := by
      rw [waitOk_lt hc, valueEx_nil, oCond_packs _ _ hdisj]
    simp only [next, hs, haf]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _ hiff
      rfl rfl
  · intro t' h1 h2 h3 h4 hfr' hdom _
    obtain ⟨s, i, tt, w, m, l⟩ := d
    simp only at hs; subst hs
    refine ⟨by rw [h1, hpc']; simp [packItems, hlen], h2, h3, h4, ?_, ?_⟩
    · exact regsHold_frame (atD_regs hat) (regTbl_ld_sub (by omega))
        (keys_frame (hkeys _) fun r hr => hfr' r hr)
    · show PackRegs lp c'.val _ t'
      intro c'' hc'' k
      rcases Nat.lt_or_ge c''.val c.val with hlt | hge
      · rw [hfr' _ (hfr c'' hlt k.val k.isLt)]
        exact hpack c'' hlt k
      · obtain rfl : c'' = c := Fin.ext (by omega)
        have hmem := ldPacks_mem (lp := lp) (c := c'') k.isLt
        have hw' : rPack lp c'' k.val ∈ oWrites (packItems (ldPacks lp c''.val)) := by
          simp only [oWrites, packItems, List.flatMap_map, List.mem_flatMap, OItem.writes,
            List.mem_singleton]
          exact ⟨_, hmem, rfl⟩
        rw [hdom _ (List.mem_append_left _ hw'), oFinal_packs _ _ hdisj hnd _ hmem,
          hval' _ (by omega), hval' _ (by omega)]
        simp only [packV]
        congr 3 <;> omega
  · intro _
    exact inv_site hi rfl rfl rfl (by rw [hs]; cases lp <;> rfl) (by rw [hs]; cases lp <;> rfl)
      (by rw [hs]; cases lp <;> rfl) (by simp) (by simp) (by simp)

/-- The waits of the first three loads of each tile. -/
theorem step_ldW_lt_all (lp : Bool) (c : Fin 4) (hc : c.val < 3) (d : D)
    (hs : d.site = .ldW lp c) : (machine L g).StepAt d := by
  cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact step_ldW_lt false 0 1 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt false 1 2 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt false 2 3 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact absurd hc (by decide)
  · exact step_ldW_lt true 0 1 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt true 1 2 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact step_ldW_lt true 2 3 hc (by decide +kernel) (by kernel_rfl) (fun _ => rfl)
      (fun _ => by kernel_rfl) (fun d => by ar_keys [regTbl_ld, loopTbl, tripLdTbl]) d hs
  · exact absurd hc (by decide)

/-! ## 9. The first tile's exponentials -/

/-- The registers the first tile's exponentials read. -/
@[expose] def exp0Dom : List Nat := [3901, 1682, 4109] ++ halfRegs

theorem exp0A_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 1863 exp0Dom V exp0A :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem sw_match_list : Assumption.cuteExp2.matchAt kernel 2121 = some m2121 ∧
    Assumption.cuteExp2.matchAt kernel 2152 = some m2152 ∧
    Assumption.cuteExp2.matchAt kernel 2179 = some m2179 ∧
    Assumption.cuteExp2.matchAt kernel 2200 = some m2200 ∧
    Assumption.cuteExp2.matchAt kernel 2227 = some m2227 ∧
    Assumption.cuteExp2.matchAt kernel 2248 = some m2248 ∧
    Assumption.cuteExp2.matchAt kernel 2301 = some m2301 ∧
    Assumption.cuteExp2.matchAt kernel 2322 = some m2322 ∧
    Assumption.cuteExp2.matchAt kernel 2349 = some m2349 ∧
    Assumption.cuteExp2.matchAt kernel 2370 = some m2370 ∧
    Assumption.cuteExp2.matchAt kernel 2397 = some m2397 ∧
    Assumption.cuteExp2.matchAt kernel 2418 = some m2418 ∧
    Assumption.cuteExp2.matchAt kernel 3136 = some m3136 ∧
    Assumption.cuteExp2.matchAt kernel 3167 = some m3167 ∧
    Assumption.cuteExp2.matchAt kernel 3194 = some m3194 ∧
    Assumption.cuteExp2.matchAt kernel 3215 = some m3215 ∧
    Assumption.cuteExp2.matchAt kernel 3242 = some m3242 ∧
    Assumption.cuteExp2.matchAt kernel 3263 = some m3263 ∧
    Assumption.cuteExp2.matchAt kernel 3316 = some m3316 ∧
    Assumption.cuteExp2.matchAt kernel 3337 = some m3337 ∧
    Assumption.cuteExp2.matchAt kernel 3364 = some m3364 ∧
    Assumption.cuteExp2.matchAt kernel 3385 = some m3385 ∧
    Assumption.cuteExp2.matchAt kernel 3412 = some m3412 ∧
    Assumption.cuteExp2.matchAt kernel 3433 = some m3433 := by
  have h := sw_matches
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact h

theorem exp0B_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop 1863 exp0A) (pspec.chainDom exp0Dom exp0A) (pspec.chainV V exp0A) exp0B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := sw_match_list
  exact ⟨sw_ok h1 (by decide +kernel) (.inl rfl),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp0C1_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B)
    (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B)
    (pspec.chainV (pspec.chainV V exp0A) exp0B) (exp0C.take 4) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := sw_match_list
  exact ⟨run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h1 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp0C2_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B) (exp0C.take 4))
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B) (exp0C.take 4))
    (pspec.chainV (pspec.chainV (pspec.chainV V exp0A) exp0B) (exp0C.take 4))
    (exp0C.drop 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, h3, h4, h5, h6, -⟩ := sw_match_list
  exact ⟨sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp0C_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B)
    (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B)
    (pspec.chainV (pspec.chainV V exp0A) exp0B) exp0C := by
  rw [← List.take_append_drop 4 exp0C]
  exact pspec.chainOk_append _ _ _ _ _ (exp0C1_ok V) (exp0C2_ok V)

theorem exp0D_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 1863 exp0A) exp0B) exp0C)
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp0Dom exp0A) exp0B) exp0C)
    (pspec.chainV (pspec.chainV (pspec.chainV V exp0A) exp0B) exp0C) exp0D :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp0_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 1863 exp0Dom V exp0Pieces :=
  pspec.chainOk_append _ _ _ _ _ (exp0A_ok V) (pspec.chainOk_append _ _ _ _ _ (exp0B_ok _)
    (pspec.chainOk_append _ _ _ _ _ (exp0C_ok _) (exp0D_ok _)))

theorem exp0_probs (d : D) : (probRegs false).map (chainV (valueOf L g d) exp0Pieces) =
    (List.range 128).map (p0V L d) := by
  kernel_rfl

theorem exp0_st (d : D) : (stRegs false 0).map (chainV (valueOf L g d) exp0Pieces) =
    (List.range 16).map (stV L false d 0) := by
  kernel_rfl

theorem exp0_cvt (d : D) :
    (cvtRegs false 1).map (chainV (valueOf L g d) exp0Pieces) =
      (List.range 8).map (fun m => cvtPackV L false d (8 * 1 + m)) ∧
    (cvtRegs false 2).map (chainV (valueOf L g d) exp0Pieces) =
      (List.range 8).map (fun m => cvtPackV L false d (8 * 2 + m)) ∧
    (cvtRegs false 3).map (chainV (valueOf L g d) exp0Pieces) =
      (List.range 8).map (fun m => cvtPackV L false d (8 * 3 + m)) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem exp0_in (d : D) : halfRegs.map (valueOf L g d) = (List.range 128).map d.w ∧
    valueOf L g d 3901 = scaleV L ∧ valueOf L g d 1682 = mSel d.m ∧
    valueOf L g d 4109 = joinValue (scaleV L) (scaleV L) :=
  ⟨by kernel_rfl, rfl, rfl, rfl⟩

/-- The decidable facts of the end of the first tile's exponentials. -/
theorem exp0_end : pspec.chainStop 1863 exp0Pieces = (Site.pst false 0).pc ∧
    (probRegs false).all ((pspec.chainDom exp0Dom exp0Pieces).contains ·) = true ∧
    (stRegs false 0).all ((pspec.chainDom exp0Dom exp0Pieces).contains ·) = true ∧
    (cvtRegs false 1 ++ cvtRegs false 2 ++ cvtRegs false 3).all
      ((pspec.chainDom exp0Dom exp0Pieces).contains ·) = true := by
  decide +kernel

theorem cvt_sub {l1 l2 l3 dom : List Nat}
    (h : (l1 ++ l2 ++ l3).all (dom.contains ·) = true) :
    l1.all (dom.contains ·) = true ∧ l2.all (dom.contains ·) = true ∧
      l3.all (dom.contains ·) = true := by
  simp only [List.all_append, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩


/-! ## 9b. A loop tile's exponentials -/

/-- The registers a loop tile's exponentials read. -/
@[expose] def exp1Dom : List Nat :=
  [3902, 2391] ++ (ldPacks true 0).map Prod.fst ++ (ldPacks true 1).map Prod.fst ++
    (ldPacks true 2).map Prod.fst ++ (ldPacks true 3).map Prod.fst

theorem exp1A_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 2941 exp1Dom V exp1A :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp1B_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop 2941 exp1A) (pspec.chainDom exp1Dom exp1A) (pspec.chainV V exp1A) exp1B := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, -⟩ := sw_match_list
  exact ⟨sw_ok h1 (by decide +kernel) (.inl rfl),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp1C1_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B)
    (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B)
    (pspec.chainV (pspec.chainV V exp1A) exp1B) (exp1C.take 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := sw_match_list
  exact ⟨run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h1 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h2 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp1C2_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B) (exp1C.take 4))
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B) (exp1C.take 4))
    (pspec.chainV (pspec.chainV (pspec.chainV V exp1A) exp1B) (exp1C.take 4))
    (exp1C.drop 4) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h3, h4, h5, h6⟩ :=
    sw_match_list
  exact ⟨sw_ok h3 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h4 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    run_ok (by kernel_rfl) (by decide +kernel),
    sw_ok h5 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩),
    sw_ok h6 (by decide +kernel) (.inr ⟨by decide +kernel, by kernel_rfl⟩), trivial⟩

theorem exp1C_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B)
    (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B)
    (pspec.chainV (pspec.chainV V exp1A) exp1B) exp1C := by
  rw [← List.take_append_drop 4 exp1C]
  exact pspec.chainOk_append _ _ _ _ _ (exp1C1_ok V) (exp1C2_ok V)

theorem exp1D_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g
    (pspec.chainStop (pspec.chainStop (pspec.chainStop 2941 exp1A) exp1B) exp1C)
    (pspec.chainDom (pspec.chainDom (pspec.chainDom exp1Dom exp1A) exp1B) exp1C)
    (pspec.chainV (pspec.chainV (pspec.chainV V exp1A) exp1B) exp1C) exp1D :=
  ⟨run_ok (by kernel_rfl) (by decide +kernel), trivial⟩

theorem exp1_ok (V : Nat → Value) : pspec.ChainOk kernel asms L g 2941 exp1Dom V exp1Pieces :=
  pspec.chainOk_append _ _ _ _ _ (exp1A_ok V) (pspec.chainOk_append _ _ _ _ _ (exp1B_ok _)
    (pspec.chainOk_append _ _ _ _ _ (exp1C_ok _) (exp1D_ok _)))

theorem exp1_probs (d : D) : (probRegs true).map (chainV (valueOf L g d) exp1Pieces) =
    (List.range 128).map (p1V L d) := by
  kernel_rfl

theorem exp1_st (d : D) : (stRegs true 0).map (chainV (valueOf L g d) exp1Pieces) =
    (List.range 16).map (stV L true d 0) := by
  kernel_rfl

theorem exp1_cvt (d : D) :
    (cvtRegs true 1).map (chainV (valueOf L g d) exp1Pieces) =
      (List.range 8).map (fun m => cvtPackV L true d (8 * 1 + m)) ∧
    (cvtRegs true 2).map (chainV (valueOf L g d) exp1Pieces) =
      (List.range 8).map (fun m => cvtPackV L true d (8 * 2 + m)) ∧
    (cvtRegs true 3).map (chainV (valueOf L g d) exp1Pieces) =
      (List.range 8).map (fun m => cvtPackV L true d (8 * 3 + m)) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem exp1_in (d : D) :
    ((ldPacks true 0).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 0) ∧
    ((ldPacks true 1).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 1) ∧
    ((ldPacks true 2).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 2) ∧
    ((ldPacks true 3).map Prod.fst).map (valueOf L g d) = (List.range 16).map (packV d.w 3) ∧
    valueOf L g d 3902 = scaleV L ∧ valueOf L g d 2391 = mExpV L d :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, rfl, rfl⟩

/-- The decidable facts of the end of a loop tile's exponentials. -/
theorem exp1_end : pspec.chainStop 2941 exp1Pieces = (Site.pst true 0).pc ∧
    (probRegs true).all ((pspec.chainDom exp1Dom exp1Pieces).contains ·) = true ∧
    (stRegs true 0).all ((pspec.chainDom exp1Dom exp1Pieces).contains ·) = true ∧
    (cvtRegs true 1 ++ cvtRegs true 2 ++ cvtRegs true 3).all
      ((pspec.chainDom exp1Dom exp1Pieces).contains ·) = true := by
  decide +kernel

end Arith

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

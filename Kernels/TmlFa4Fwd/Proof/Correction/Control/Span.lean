-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Control.Machine
public import Kernels.TmlFa4Fwd.Proof.Correction.Havoc
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Ref.StepCorrection
import Lemmas.Flow.LandsU
import Lemmas.Flow.SegCtl
import Lemmas.Flow.Step.Combinators
import Lemmas.Flow.Step.TcSteps
import Tactics.KernelRfl

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX.Flow PTX.Proof

set_option maxRecDepth 100000

/-- The suffix containing every rescale and output pack. -/
@[expose] def tailCode : List Instr :=
    Decoded.code250 ++ (Decoded.code251 ++ (Decoded.code252 ++ (Decoded.code253 ++ (
    Decoded.code254 ++ (Decoded.code255 ++ (Decoded.code256 ++ (Decoded.code257 ++ (
    Decoded.code258 ++ (Decoded.code259 ++ (Decoded.code260 ++ (Decoded.code261 ++ (
    Decoded.code262 ++ (Decoded.code263 ++ (Decoded.code264 ++ (Decoded.code265 ++ (
    Decoded.code266 ++ (Decoded.code267 ++ (Decoded.code268 ++ (Decoded.code269 ++ (
    Decoded.code270 ++ (Decoded.code271 ++ (Decoded.code272 ++ (Decoded.code273 ++ (
    Decoded.code274 ++ (Decoded.code275 ++ (Decoded.code276 ++ (Decoded.code277 ++ (
    Decoded.code278 ++ (Decoded.code279 ++ (Decoded.code280 ++ (Decoded.code281 ++ (
    Decoded.code282 ++ (Decoded.code283 ++ (Decoded.code284 ++ (Decoded.code285 ++ (
    Decoded.code286 ++ (Decoded.code287)))))))))))))))))))))))))))))))))))))

theorem tailCode_eq : kernel.code.drop 8000 = tailCode := by kernel_rfl

@[expose] noncomputable def spanOk (s dst : Site) : Bool :=
  let a := s.pc + 1
  let b := dst.pc
  8000 ≤ a && a ≤ b && b ≤ 9206 &&
    Havoc.check hooks (liveAt dst) a b ((tailCode.drop (a - 8000)).take (b - a))

private theorem codeLength : 9206 ≤ kernel.code.length := by decide +kernel

theorem cross_span {s dst : Site} (h : spanOk s dst = true) (val : Nat → Value) :
    SegU kernel Assumptions.all L g (s.pc + 1) (factsFrom (liveAt dst) val)
      dst.pc (factsFrom (liveAt dst) val) := by
  simp only [spanOk, Bool.and_eq_true, decide_eq_true_eq] at h
  apply SegU.of_havoc rules_frame hooks_ok h.1.1.2 (h.1.2.trans codeLength) _ (fun _ hp => hp)
  have keys : (factsFrom (liveAt dst) val).map Prod.fst = liveAt dst := by
    simp only [factsFrom, List.map_map, Function.comp_def]
    exact List.map_id _
  rw [keys]
  have hc := h.2
  simpa only [← tailCode_eq, List.drop_drop, Nat.add_sub_of_le h.1.1.1,
    Nat.sub_add_cancel h.1.1.1] using hc

theorem fld_span (st : Fin 2) (j : Fin 16) :
    spanOk (.fld st j) (.fwl st j) = true := by
  revert st j
  decide +kernel

theorem rldw_span (st : Fin 2) (c : Fin 8) :
    spanOk (.rldw st c) (.rst st c) = true ∧
    (liveAt (.rst st c)).all (liveAt (.rldw st c)).contains = true := by
  revert st c
  decide +kernel

theorem fwl_span (st : Fin 2) (j : Fin 16) :
    spanOk (.fwl st j) (.fst st j 0) = true ∧
    (liveAt (.fst st j 0)).all (liveAt (.fwl st j)).contains = true := by
  revert st j
  decide +kernel

@[expose] def afterStoreSite (st : Fin 2) (j : Fin 16) (h : Fin 2) : Site :=
  if h.val = 0 then .fst st j 1 else if j.val = 15 then .fence st else .fld st (j + 1)

abbrev StoreSpan (p : Params) (L : Launch) (g : Nat) (v : V) (st : Fin 2) (j : Fin 16)
    (h : Fin 2) := SegU kernel Assumptions.all L g ((Site.fst st j h).pc + 1)
      (facts p L g ⟨.fst st j h, v, 3⟩) (afterStoreSite st j h).pc
      (facts p L g ⟨afterStoreSite st j h, v, 0⟩)

theorem copy_span {s dst : Site} {p L g v k}
    (hsp : spanOk s dst = true) (hsub : (liveAt dst).all (liveAt s).contains = true)
    (hv : ∀ r ∈ liveAt dst, valueOf p L g ⟨s, v, k⟩ r = valueOf p L g ⟨dst, v, 0⟩ r) :
    SegU kernel Assumptions.all L g (s.pc + 1) (facts p L g ⟨s, v, k⟩) dst.pc
      (facts p L g ⟨dst, v, 0⟩) := by
  intro t ht
  apply cross_span hsp _ t
  apply ht.mono
  apply holds_of_pointwise
  intro r hr
  rw [← hv r hr]
  obtain ⟨_, _, _, _, hregsAt⟩ := ht
  exact holds_mem hregsAt (mem_factsFrom
    (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr)))

theorem store_span_copy {p L g v st j} (hj : 4 ≤ j.val) : StoreSpan p L g v st j 0 := by
  have table : ∀ (st : Fin 2) (j : Fin 16), 4 ≤ j.val →
      spanOk (.fst st j 0) (.fst st j 1) = true ∧
      (liveAt (.fst st j 1)).all (liveAt (.fst st j 0)).contains = true := by decide +kernel
  obtain ⟨hs, hr⟩ := table st j hj
  exact copy_span hs hr (fun _ _ => rfl)

private theorem store_fence_span {p L g v} (st : Fin 2) : StoreSpan p L g v st 15 1 := by
  have table : ∀ st, spanOk (.fst st 15 1) (.fence st) = true ∧
      (liveAt (.fence st)).all (liveAt (.fst st 15 1)).contains = true := by decide +kernel
  exact copy_span (s := .fst st 15 1) (dst := .fence st) (p := p) (L := L) (g := g)
    (v := v) (k := 3) (table st).1 (table st).2 (fun _ _ => rfl)

section StoreRows
variable {p : Params} {L : Launch} {g : Nat} {v : V}

private theorem store_0_0_0 : StoreSpan p L g v 0 0 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_1_0 : StoreSpan p L g v 0 1 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_2_0 : StoreSpan p L g v 0 2 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_3_0 : StoreSpan p L g v 0 3 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_0_1 : StoreSpan p L g v 0 0 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_1_1 : StoreSpan p L g v 0 1 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_2_1 : StoreSpan p L g v 0 2 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_3_1 : StoreSpan p L g v 0 3 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_4_1 : StoreSpan p L g v 0 4 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_5_1 : StoreSpan p L g v 0 5 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_6_1 : StoreSpan p L g v 0 6 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_7_1 : StoreSpan p L g v 0 7 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_8_1 : StoreSpan p L g v 0 8 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_9_1 : StoreSpan p L g v 0 9 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_10_1 : StoreSpan p L g v 0 10 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_11_1 : StoreSpan p L g v 0 11 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_12_1 : StoreSpan p L g v 0 12 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_13_1 : StoreSpan p L g v 0 13 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_0_14_1 : StoreSpan p L g v 0 14 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_0_0 : StoreSpan p L g v 1 0 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_1_0 : StoreSpan p L g v 1 1 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_2_0 : StoreSpan p L g v 1 2 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_3_0 : StoreSpan p L g v 1 3 0 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_0_1 : StoreSpan p L g v 1 0 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_1_1 : StoreSpan p L g v 1 1 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_2_1 : StoreSpan p L g v 1 2 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_3_1 : StoreSpan p L g v 1 3 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_4_1 : StoreSpan p L g v 1 4 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_5_1 : StoreSpan p L g v 1 5 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_6_1 : StoreSpan p L g v 1 6 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_7_1 : StoreSpan p L g v 1 7 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_8_1 : StoreSpan p L g v 1 8 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_9_1 : StoreSpan p L g v 1 9 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_10_1 : StoreSpan p L g v 1 10 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_11_1 : StoreSpan p L g v 1 11 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_12_1 : StoreSpan p L g v 1 12 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_13_1 : StoreSpan p L g v 1 13 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
private theorem store_1_14_1 : StoreSpan p L g v 1 14 1 := by
  unfold StoreSpan; seg_ctl rules_frame, hooks_ok
end StoreRows

theorem vector_store (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    ∃ a, kernel.code[(Site.fst st j h).pc]? = some ⟨none, .mem a⟩ ∧ a.kind = .store ∧
      a.srcs.length = 4 ∧ (Op.mem a).isLocal = false := by
  have table : ∀ st j h, 8000 ≤ (Site.fst st j h).pc ∧
      (match tailCode[(Site.fst st j h).pc - 8000]? with
       | some ⟨none, .mem a⟩ => a.kind == .store && a.srcs.length == 4 && !(Op.mem a).isLocal
       | _ => false) = true := by decide +kernel
  obtain ⟨hb, hc⟩ := table st j h
  rw [← tailCode_eq, List.getElem?_drop, Nat.add_sub_of_le hb] at hc
  split at hc
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    exact ⟨_, ‹_›, hc.1.1, hc.1.2, hc.2⟩
  · cases hc

/-- The first three vector elements each advance one substep regardless of the stored word. -/
theorem stepAt_fst_midU {p L g} (st : Fin 2) (j : Fin 16) (h : Fin 2) (k : Fin 4)
    (hk : k.val < 3) (v : V) : (code p L g).StepAtU ⟨.fst st j h, v, k⟩ := by
  obtain ⟨a, hc, hs, hn, hl⟩ := vector_store st j h
  apply Code.StepAt.toStepAtU
  refine ⟨fun _ => ⟨_, hc, hl, trivial⟩, ?_⟩
  intro t e u
  refine (Code.step_vec_mid (d := ⟨.fst st j h, v, k⟩) (C := code p L g)
    (dn := ⟨.fst st j h, v, k + 1⟩) hc hs ?_ ?_ rfl ?_
    rfl rfl (fun _ => .inr trivial)).step
  · change k.val + 1 < _
    omega
  · intro e
    simp only [code, succ, Correction.succ, D.scheduler, hk, ↓reduceIte, Option.map_some,
      erase, V.scheduler]
  · change (k.val + 1) % 4 = k.val + 1
    exact Nat.mod_eq_of_lt (by omega)

private theorem store_span {p L g v} (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    StoreSpan p L g v st j h := by
  by_cases hj : 4 ≤ j.val ∧ h = 0
  · obtain ⟨hj, rfl⟩ := hj
    exact store_span_copy hj
  fin_cases st <;> fin_cases h <;> fin_cases j
  all_goals first
    | exact (hj ⟨by decide, rfl⟩).elim
    | exact store_fence_span _
    | exact store_0_0_0 | exact store_0_1_0 | exact store_0_2_0 | exact store_0_3_0
    | exact store_0_0_1 | exact store_0_1_1 | exact store_0_2_1 | exact store_0_3_1
    | exact store_0_4_1 | exact store_0_5_1 | exact store_0_6_1 | exact store_0_7_1
    | exact store_0_8_1 | exact store_0_9_1 | exact store_0_10_1 | exact store_0_11_1
    | exact store_0_12_1 | exact store_0_13_1 | exact store_0_14_1
    | exact store_1_0_0 | exact store_1_1_0 | exact store_1_2_0 | exact store_1_3_0
    | exact store_1_0_1 | exact store_1_1_1 | exact store_1_2_1 | exact store_1_3_1
    | exact store_1_4_1 | exact store_1_5_1 | exact store_1_6_1 | exact store_1_7_1
    | exact store_1_8_1 | exact store_1_9_1 | exact store_1_10_1 | exact store_1_11_1
    | exact store_1_12_1 | exact store_1_13_1 | exact store_1_14_1

theorem stepAt_fstU {p L g} (st : Fin 2) (j : Fin 16) (h : Fin 2) (k : Fin 4) (v : V) :
    (code p L g).StepAtU ⟨.fst st j h, v, k⟩ := by
  by_cases hk : k.val < 3
  · exact stepAt_fst_midU st j h k hk v
  have hk3 : k = 3 := by apply Fin.ext; change k.val = 3; omega
  subst k
  obtain ⟨a, hc, hs, hn, hl⟩ := vector_store st j h
  refine ⟨fun _ => ⟨_, hc, hl, trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain ⟨hpcAt, hsubAt, haccAt, hfaultAt, hregsAt⟩ := hat
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨_, _, rfl, rfl⟩ := fires_st hs hf
  rw [afterStore_last (by rw [hsubAt, hn]; change ¬ 3 + 1 < 4; decide)]
  obtain ⟨u, ht, hu⟩ := Code.landsU (C := code p L g) (d := ⟨afterStoreSite st j h, v, 0⟩)
    (u := { t with pc := t.pc + 1, sub := 0 })
    ⟨congrArg (· + 1) hpcAt, rfl, haccAt, hfaultAt, hregsAt⟩
    (store_span st j h) (.inl rfl) rfl rfl
  refine .inl (.inr ⟨_, u, ?_, ht, hu⟩)
  fin_cases h <;> by_cases hj : j.val = 15 <;>
    simp only [code, succ, Correction.succ, D.scheduler, afterStoreSite, hj, ↓reduceIte,
      V.scheduler, Correction.D.mk'] <;> rfl

private def rstDst (st : Fin 2) (c : Fin 8) : Site :=
  if c.val = 7 then .rwait st else .rld st (c + 1)

private theorem store_row (st : Fin 2) (c : Fin 8) :
    ∃ ta ss, kernel.code[(Site.rst st c).pc]? = some ⟨none, .tcSt ta ss .s32x32b⟩ ∧
      Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc) = false ∧
      (Site.rst st c).pc + 1 = (rstDst st c).pc ∧
      (liveAt (rstDst st c)).all (liveAt (.rst st c)).contains = true := by
  have table : ∀ st c, 8000 ≤ (Site.rst st c).pc ∧
      (match tailCode[(Site.rst st c).pc - 8000]? with
       | some ⟨none, .tcSt _ _ .s32x32b⟩ => true | _ => false) = true ∧
      Assumptions.delayedTmemSites.contains (Site.rst st c).pc = false ∧
      (Site.rst st c).pc + 1 = (rstDst st c).pc ∧
      (liveAt (rstDst st c)).all (liveAt (.rst st c)).contains = true := by decide +kernel
  obtain ⟨hb, hc, hw, h⟩ := table st c
  rw [← tailCode_eq, List.getElem?_drop, Nat.add_sub_of_le hb] at hc
  split at hc
  · exact ⟨_, _, ‹_›, (Assumptions.all_tcStWaitLd _).trans hw, h⟩
  · cases hc

theorem store_code (st : Fin 2) (c : Fin 8) :
    ∃ ta ss, kernel.code[(Site.rst st c).pc]? = some ⟨none, .tcSt ta ss .s32x32b⟩ ∧
      Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc) = false := by
  obtain ⟨ta, ss, hc, hw, _⟩ := store_row st c
  exact ⟨ta, ss, hc, hw⟩

theorem stepAt_rstU {p L g} (st : Fin 2) (c : Fin 8) (v : V) :
    (code p L g).StepAtU ⟨.rst st c, v, 0⟩ := by
  obtain ⟨ta, ss, hc, hw, hpc, hsub⟩ := store_row st c
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain ⟨hpcAt, hsubAt, haccAt, hfaultAt, hregsAt⟩ := hat
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain rfl := fires_tcSt_next (hpcAt ▸ hw) hf
  have hregs := holds_factsFrom_mono hregsAt (fun r hp =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hp))
  refine .inl (.inr ⟨⟨rstDst st c, v, 0⟩, PTX.next t, ?_, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  · by_cases h : c.val = 7 <;> simp only [succ, Correction.succ, D.scheduler, rstDst, h,
      ↓reduceIte, Option.map_some, erase, V.scheduler, Correction.D.mk']
  · refine ⟨(congrArg (· + 1) hpcAt).trans hpc, hsubAt, haccAt, hfaultAt, ?_⟩
    unfold rstDst at hregs ⊢
    split at hregs <;> rename_i h <;> simp only [h, ↓reduceIte] <;> exact hregs

end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

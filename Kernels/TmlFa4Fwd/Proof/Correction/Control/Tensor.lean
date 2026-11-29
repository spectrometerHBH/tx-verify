-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Control.Machine
import Kernels.TmlFa4Fwd.Proof.Correction.Control.Span
import Kernels.TmlFa4Fwd.Proof.Common.LdWait
import Kernels.TmlFa4Fwd.Flow.Code.Part125
import Kernels.TmlFa4Fwd.Flow.Code.Part126
import Kernels.TmlFa4Fwd.Flow.Code.Part127
import Kernels.TmlFa4Fwd.Flow.Code.Part128
import Kernels.TmlFa4Fwd.Flow.Code.Part129
import Kernels.TmlFa4Fwd.Flow.Code.Part130
import Kernels.TmlFa4Fwd.Flow.Code.Part131
import Kernels.TmlFa4Fwd.Flow.Code.Part132
import Kernels.TmlFa4Fwd.Flow.Code.Part133
import Kernels.TmlFa4Fwd.Flow.Code.Part134
import Kernels.TmlFa4Fwd.Flow.Code.Part135
import Kernels.TmlFa4Fwd.Flow.Code.Part136
import Kernels.TmlFa4Fwd.Flow.Code.Part137
import Kernels.TmlFa4Fwd.Flow.Code.Part138
import Kernels.TmlFa4Fwd.Flow.Code.Part139
import Kernels.TmlFa4Fwd.Flow.Code.Part140
import Kernels.TmlFa4Fwd.Flow.Code.Part141
import Lemmas.Flow.LoadFrameU

@[expose] public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX.Proof PTX.Flow

set_option maxRecDepth 100000

/-- The Tensor Memory load has no reduction or packing. Its successors keep only control
registers already present before the load, all outside the returned register vector. -/
noncomputable def loadOk (before after : Site) (hook : Bool) : Bool :=
  Assumptions.tcLdDataflowSites.contains before.pc == hook &&
    match kernel.code[before.pc]? with
    | some ⟨none, .tcLd ds _ .s32x32b none⟩ =>
      (liveAt after).all (fun r => !ds.contains r && (liveAt before).contains r)
    | _ => false

theorem load_of_ok {s dst : Site} {hook : Bool} (h : loadOk s dst hook = true) :
    ∃ ds ta, kernel.code[s.pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait s.pc) = hook ∧
      (liveAt dst).all (fun r => !ds.contains r && (liveAt s).contains r) = true := by
  simp only [loadOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, hf⟩ := h
  split at hf
  · exact ⟨_, _, ‹_›, (Assumptions.tcLdWait_iff _).trans hw, hf⟩
  · cases hf

local macro "load_row " src:term " via " lookup:term : tactic =>
  `(tactic| (
    change loadOk $src _ _ = true
    unfold loadOk
    have h : kernel.code[Site.pc $src]? = _ := $lookup
    rw [h]
    decide +kernel))

theorem rld_table0 (c : Fin 8) : loadOk (.rld 0 c) (.rldw 0 c) true = true := by
  fin_cases c
  · load_row (.rld 0 0) via Flow.code_8012
  · load_row (.rld 0 1) via Flow.code_8039
  · load_row (.rld 0 2) via Flow.code_8065
  · load_row (.rld 0 3) via Flow.code_8091
  · load_row (.rld 0 4) via Flow.code_8117
  · load_row (.rld 0 5) via Flow.code_8143
  · load_row (.rld 0 6) via Flow.code_8169
  · load_row (.rld 0 7) via Flow.code_8195

theorem rld_table1 (c : Fin 8) : loadOk (.rld 1 c) (.rldw 1 c) true = true := by
  fin_cases c
  · load_row (.rld 1 0) via Flow.code_8231
  · load_row (.rld 1 1) via Flow.code_8258
  · load_row (.rld 1 2) via Flow.code_8284
  · load_row (.rld 1 3) via Flow.code_8310
  · load_row (.rld 1 4) via Flow.code_8336
  · load_row (.rld 1 5) via Flow.code_8362
  · load_row (.rld 1 6) via Flow.code_8388
  · load_row (.rld 1 7) via Flow.code_8414

theorem fld_table0 (c : Fin 16) : loadOk (.fld 0 c) (.fwl 0 c) false = true := by
  fin_cases c
  · load_row (.fld 0 0) via Flow.code_8480
  · load_row (.fld 0 1) via Flow.code_8499
  · load_row (.fld 0 2) via Flow.code_8518
  · load_row (.fld 0 3) via Flow.code_8537
  · load_row (.fld 0 4) via Flow.code_8555
  · load_row (.fld 0 5) via Flow.code_8572
  · load_row (.fld 0 6) via Flow.code_8589
  · load_row (.fld 0 7) via Flow.code_8606
  · load_row (.fld 0 8) via Flow.code_8623
  · load_row (.fld 0 9) via Flow.code_8640
  · load_row (.fld 0 10) via Flow.code_8657
  · load_row (.fld 0 11) via Flow.code_8674
  · load_row (.fld 0 12) via Flow.code_8691
  · load_row (.fld 0 13) via Flow.code_8708
  · load_row (.fld 0 14) via Flow.code_8725
  · load_row (.fld 0 15) via Flow.code_8742

theorem fld_table1 (c : Fin 16) : loadOk (.fld 1 c) (.fwl 1 c) false = true := by
  fin_cases c
  · load_row (.fld 1 0) via Flow.code_8776
  · load_row (.fld 1 1) via Flow.code_8795
  · load_row (.fld 1 2) via Flow.code_8814
  · load_row (.fld 1 3) via Flow.code_8833
  · load_row (.fld 1 4) via Flow.code_8851
  · load_row (.fld 1 5) via Flow.code_8868
  · load_row (.fld 1 6) via Flow.code_8885
  · load_row (.fld 1 7) via Flow.code_8902
  · load_row (.fld 1 8) via Flow.code_8919
  · load_row (.fld 1 9) via Flow.code_8936
  · load_row (.fld 1 10) via Flow.code_8953
  · load_row (.fld 1 11) via Flow.code_8970
  · load_row (.fld 1 12) via Flow.code_8987
  · load_row (.fld 1 13) via Flow.code_9004
  · load_row (.fld 1 14) via Flow.code_9021
  · load_row (.fld 1 15) via Flow.code_9038

variable {p : Params} {L : Launch} {g : Nat}

/-- Every rescale load issues its implicit wait with the shape and control registers intact. -/
theorem stepAt_rldU (st : Fin 2) (c : Fin 8) (v : V) :
    (code p L g).StepAtU ⟨.rld st c, v, 0⟩ := by
  have h : loadOk (.rld st c) (.rldw st c) true = true := by
    fin_cases st
    · exact rld_table0 c
    · exact rld_table1 c
  obtain ⟨ds, ta, hc, hw, hframe⟩ := load_of_ok h
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain ⟨hpcAt, hsubAt, haccAt, hfaultAt, hregsAt⟩ := hat
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨a, vals, rfl, rfl⟩ := fires_tcLd_loadU (fun s he => by cases he)
    (hpcAt ▸ hw) hsubAt hf
  obtain ⟨hpcSet, hsubSet, haccSet, hfaultSet⟩ := setRegs_skel (PTX.next t) ds vals
  refine .inl (.inr ⟨⟨.rldw st c, v, 1⟩, _, rfl, .refl, .inl ⟨?_, .inr rfl⟩⟩)
  exact ⟨hpcAt, rfl, haccSet.trans haccAt, hfaultSet.trans hfaultAt,
    holds_after_tcLd (t := t) (vs := vals) hregsAt hframe⟩

theorem stepAt_fldU (st : Fin 2) (j : Fin 16) (v : V) :
    (code p L g).StepAtU ⟨.fld st j, v, 0⟩ := by
  have h : loadOk (.fld st j) (.fwl st j) false = true := by
    fin_cases st
    · exact fld_table0 j
    · exact fld_table1 j
  obtain ⟨ds, ta, hc, hw, hframe⟩ := load_of_ok h
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain ⟨hpcAt, hsubAt, haccAt, hfaultAt, hregsAt⟩ := hat
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨a, vals, _, rfl, rfl⟩ := fires_tcLd (fun s he => by cases he) hf (hpcAt ▸ hw)
  obtain ⟨hpcSet, hsubSet, haccSet, hfaultSet⟩ := setRegs_skel (PTX.next t) ds vals
  refine .inl (.inr ⟨⟨.fwl st j, v, 0⟩, ?_⟩)
  obtain ⟨u, ht, hu⟩ := Code.landsU (C := code p L g) (d := ⟨.fwl st j, v, 0⟩)
    (u := setRegs (PTX.next t) ds vals) (by
      exact ⟨hpcSet.trans (congrArg (· + 1) hpcAt), hsubSet.trans hsubAt,
      haccSet.trans haccAt, hfaultSet.trans hfaultAt,
      holds_after_tcLd (t := t) (vs := vals) hregsAt hframe⟩)
    (cross_span (fld_span st j) _) (.inl rfl) rfl rfl
  exact ⟨u, rfl, ht, hu⟩

private theorem holds_subset {before after : Site} {val : Nat → Value} {regs : Nat → Option Value}
    (h : (liveAt after).all (liveAt before).contains = true)
    (hr : Holds regs (factsFrom (liveAt before) val)) : Holds regs (factsFrom (liveAt after) val) :=
  holds_factsFrom_mono hr fun r hp => List.contains_iff_mem.mp (List.all_eq_true.mp h r hp)

theorem stepAt_rldwU (st : Fin 2) (c : Fin 8) (v : V) :
    (code p L g).StepAtU ⟨.rldw st c, v, 1⟩ := by
  have h : loadOk (.rld st c) (.rldw st c) true = true := by
    fin_cases st
    · exact rld_table0 c
    · exact rld_table1 c
  obtain ⟨ds, ta, hc, hw, _⟩ := load_of_ok h
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain ⟨hpcAt, hsubAt, haccAt, hfaultAt, hregsAt⟩ := hat
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain ⟨rfl, rfl⟩ := fires_tcLd_wait (hpcAt ▸ hw) (hsubAt ▸ Nat.one_ne_zero) hf
  obtain ⟨hsp, hsub⟩ := rldw_span st c
  refine .inl (.inr ⟨⟨.rst st c, v, 0⟩, ?_⟩)
  obtain ⟨u, ht, hu⟩ := Code.landsU (C := code p L g) (d := ⟨.rst st c, v, 0⟩)
    (u := { PTX.next t with sub := 0 }) (by
      exact ⟨congrArg (· + 1) hpcAt, rfl, haccAt, hfaultAt, holds_subset hsub hregsAt⟩)
    (cross_span hsp _) (.inl rfl) rfl rfl
  exact ⟨u, rfl, ht, hu⟩

theorem wait_code (st : Fin 2) (j : Fin 16) :
    kernel.code[(Site.fwl st j).pc]? = some ⟨none, .tcWaitLd⟩ := by
  have table : ∀ st j, 8000 ≤ (Site.fwl st j).pc ∧
      (match tailCode[(Site.fwl st j).pc - 8000]? with
        | some ⟨none, .tcWaitLd⟩ => true | _ => false) = true := by decide +kernel
  obtain ⟨hb, hc⟩ := table st j
  rw [← tailCode_eq, List.getElem?_drop, Nat.add_sub_of_le hb] at hc
  split at hc
  · assumption
  · cases hc

theorem stepAt_fwlU (st : Fin 2) (j : Fin 16) (v : V) :
    (code p L g).StepAtU ⟨.fwl st j, v, 0⟩ := by
  have hc := wait_code st j
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins hat _ hins hf
  obtain ⟨hpcAt, hsubAt, haccAt, hfaultAt, hregsAt⟩ := hat
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  obtain rfl := fires_async_next (op := .tcWaitLd) trivial hf
  obtain ⟨hsp, hsub⟩ := fwl_span st j
  obtain ⟨u, ht, hu⟩ := Code.landsU (C := code p L g) (d := ⟨.fst st j 0, v, 0⟩)
    (u := PTX.next t) (by exact ⟨congrArg (· + 1) hpcAt, hsubAt, haccAt,
      hfaultAt, holds_subset hsub hregsAt⟩)
    (cross_span hsp _) (.inl rfl) rfl rfl
  exact .inl (.inr ⟨_, u, rfl, ht, hu⟩)

end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

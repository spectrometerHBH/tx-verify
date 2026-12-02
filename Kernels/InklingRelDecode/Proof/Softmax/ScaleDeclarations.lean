-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.DataStart
public import Kernels.InklingRelDecode.Proof.Common.Staged.LateThread
public import Kernels.InklingRelDecode.Proof.Lib.WindowTraceEvents
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ArithDecline
public import Kernels.InklingRelDecode.Proof.Softmax.Data.DerivedProof

/-! ## Softmax.Export.ScaleDecl -/

section

/-! # The scale multiplication of pc 601 is not declined

`mul.f32` of the scale register (525, the launch's scale parameter) by a constant. The register is
a datum of the launch (`scaleVal_float`), kept from the state before the setup's first barrier to
pc 601, and the constant is a number. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Step (readERealOpnd_reg readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption Data Lib

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private def scWin : List (Nat × Nat) := [(576, 601)]

private theorem sc_keep : keepOk scWin [525] = true := by decide +kernel
private theorem sc_enter : enterOk scWin 0 = true := by decide +kernel
private theorem sc_zero : inS scWin 0 = false := by decide +kernel
private theorem sc_events : ∀ q ∈ entryEvents scWin, q = 575 := by decide +kernel
private theorem sc_ev : (match kernel.code[575]? with
    | some ins => [525].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
    | none => true) = true := by decide +kernel
private theorem sc_code : (match kernel.code[601]? with
    | some ins => match ins.op with
      | .float f => arith2 .mul 1 f (.reg 525) (.f32imm 1069066811)
      | _ => false
    | none => false) = true := by decide +kernel

private theorem sc_site (s : Site) (h : s.pc = 575) : s = .setMaxReg ∨ s = .bar0 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The scale multiplication of pc 601 is not declined.** -/
public theorem scale_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : Iface.LaneState L X g t) (hpc : t.pc = 601) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) : execIdealFloat L g t i.op ≠ none := by
  have hin : inS scWin t.pc = true := by simp [inS, scWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, hkeep⟩ :=
    lane_set_keep sc_keep sc_enter sc_zero hl hin
  have h75 := sc_events e.pc (by simpa [entryEvents] using hev)
  have clean : ∀ f, e.kind ≠ .ub f := by
    intro f h
    obtain ⟨_, _, _, fire⟩ := EventFrame.estep_event_source hes
    exact fires_some_not_ub fire e.pc f (by cases e; simp_all)
  obtain ⟨w, ent, d, n, hs, hsite⟩ := at_site hp hX hk clean (by omega) (by omega)
  obtain ⟨y, hyc, hy⟩ := lateSoft_of_control hs
  obtain ⟨sp, _, hat, _, _, hes'⟩ :=
    Frame5.post_event (fun g hg => lateThread_sound hp hg) hX hk hr1 hy
  have h75' : y.c.site.pc = 575 := by rw [hyc, ← hsite, h75]
  have hsp : sp.regs 525 = some (scaleVal L) := by
    have hm : entryFact L ∈ Ref.SoftmaxVals.dF L y := by
      rcases sc_site _ h75' with hy | hy <;>
        simp [Ref.SoftmaxVals.dF, Ref.SoftmaxVals.dFS, hy]
    exact softVal_dataAt hat _ hm
  have ht : t.regs 525 = some (scaleVal L) := by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
    have spc := EventFrame.estep_source_pc hes'
    have hkp : (match kernel.code[e.pc]? with
        | some ins => [525].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
        | none => true) = true := by rw [h75]; exact sc_ev
    rw [spc, hci] at hkp
    rw [hkeep 525 (by simp), estep_keeps hes' ins hci 525
      (by simpa using List.all_eq_true.mp hkp 525 (by simp))]
    exact hsp
  rw [hpc] at hc
  have hcc := sc_code
  rw [hc] at hcc
  simp only at hcc
  cases hop : i.op with
  | float f =>
    rw [hop] at hcc
    refine ideal_mul1 (x := (Q.scale : EReal)) (y := (log2eF32 : EReal)) hcc ?_ ?_
      (mulEReal_real _ _)
    · rw [readERealOpnd_reg ht]; exact readEReal_of_valFloat (scaleVal_float hp)
    · exact readEReal_of_valFloat valFloat_log2e
  | _ => rw [hop] at hcc; simp at hcc

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

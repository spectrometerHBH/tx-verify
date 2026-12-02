-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.ExecRun
import Mathlib.Tactic.IntervalCases
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheckSetup
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheckBias
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheckWindow
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheckTail
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheck

/-! ## Ref.SoftmaxValsV5Adr -/

section

public section

/-! # The address words over the softmax value machine (`Ref/SoftmaxValsV5Adr.lean`)

The table `adAt` of the address atoms (`Ref/SoftmaxValsAdr.lean`) holds at every pc of the
softmax code (`ad_run`, `Ref/SoftmaxValsV5AdrRun.lean`): every instruction keeps the atoms of
its successor whose registers it does not write (`AdOk`), and the writers `adW` establish the
fresh ones (`adNew`, `AdWr`); the writers of the address words are proved here, those of the bias
addresses in `Ref/SoftmaxValsV5AdrBias.lean`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt hooks u32 slook
  spath reduceSPath)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The table -/

theorem aa_congr {a : AA} {R R' : Nat → Option Value} (hk : ∀ r ∈ a.regs, R' r = R r)
    (h : a.holds e L g R) : a.holds e L g R' := by
  cases a <;>
    simp only [AA.regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hk <;>
    simp only [AA.holds, hk] at h ⊢ <;> exact h

theorem adOk : AdOk = true := by
  have head : checkRange adIns 576 1755 = true :=
    checkRange_append (left := 424) (right := 1331) (by decide +kernel) adCheckSetup
      (checkRange_append (left := 300) (right := 1031) (by decide +kernel) adCheckBias
        (checkRange_append (left := 500) (right := 531) (by decide +kernel)
          adCheckWindow adCheckTail))
  simp only [AdOk, bkIvs, List.all_cons, List.all_nil, head, adCheckExit, Bool.and_self]

theorem ad_at {pc : Nat} {ins : Instr} (hi : inIvs bkIvs pc = true)
    (hcode : kernel.code[pc]? = some ins) : adIns pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp adOk _ hm
  unfold checkRange at hall
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

/-- A step that keeps the atoms keeps the table. -/
theorem ad_keep {pc : Nat} {w : List Nat} {s s' : TState}
    (hok : adStepOk pc s'.pc w = true) (hpc : s.pc = pc) (hT : AdT e L g s)
    (hreg : ∀ r, r ∉ w → s'.regs r = s.regs r) :
    okPc bkIvs s'.pc = true ∧ AdT e L g s' := by
  simp only [adStepOk, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  refine ⟨h1, fun a ha => ?_⟩
  have hx := List.all_eq_true.mp h2 a ha
  simp only [Bool.and_eq_true] at hx
  obtain ⟨hm, hr⟩ := hx
  refine aa_congr (fun r hr' => hreg r ?_) (hT a ?_)
  · intro hw
    have := List.all_eq_true.mp hr r hr'
    rw [List.contains_iff_mem.mpr hw] at this
    cases this
  · rw [hpc]; exact List.contains_iff_mem.mp hm

/-! ## The writers -/

/-- The outcome of a writer at `p` on the states of its atoms: its fresh atoms hold. -/
@[expose] def AdWr (e : Entry) (L : Launch) (g p : Nat) : Prop :=
  ∀ s : TState, s.pc = p → s.sub = 0 → s.acc = [] → s.fault = none →
    (∀ a ∈ adAt p, a.holds e L g s.regs) →
    ∃ u, execPath [] L g (spath [p]) s = some u ∧ u.pc = p + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧
      u.fault = none ∧ ∀ a ∈ adNew p, a.holds e L g u.regs

/-- A writer's step keeps the table. -/
theorem adWr_tau {p : Nat} (hw : AdWr e L g p) {s s' : TState} (hpc : s.pc = p)
    (hP : PlainS s) (hT : AdT e L g s) (hsl : (slook p).isSome = true)
    (hg : (insAt p).guard = none) (hl : (insAt p).op.isLocal = true)
    (hhk : (hooks p).isNone = true)
    (hemu : Assumptions.emuSites.contains p = false)
    (hop : Ref.Softmax.plainOp (insAt p).op = true)
    (ht : Tau kernel Assumptions.all L g s s') :
    s'.pc = p + 1 ∧ PlainS s' ∧ AdT e L g s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := hw s hpc hs ha hf (hpc ▸ hT)
  have hcode : kernel.code[s.pc]? = some (insAt p) := by
    rw [hpc]; exact Ref.Softmax.code_at hsl
  have hx' : execInstr [] L g (insAt p) s = some u := by
    change execPath [] L g [(p, insAt p)] s = some u at hx
    simpa [execPath, hpc] using hx
  have hex : execLocalA Assumptions.all L g s (insAt p).op = .ok u := by
    rw [Ref.Softmax.execLocalA_plain (hpc ▸ hemu) hop, ← execLocalA_nil]
    revert hg hl hx'
    generalize insAt p = ins
    obtain ⟨gd, op⟩ := ins
    intro hg hl hx'
    simp only at hg hl hx' ⊢
    subst hg
    cases h : execLocalA [] L g s op with
    | error f => simp [execInstr, hf, guardHolds, hl, h, pure, Except.pure] at hx'
    | ok v => simp [execInstr, hf, guardHolds, hl, h, pure, Except.pure] at hx'; rw [hx']
  have hu : s' = u := by
    unfold Tau out at ht
    simp [hf, hcode, hg, guardHolds, hl, hex, pure, Except.pure] at ht
    exact ht.symm
  subst hu
  have hfr : ∀ r, r ∉ Proof.writesRegs (insAt p).op → s'.regs r = s.regs r := by
    have hex2 := hex
    unfold execLocalA at hex2
    split at hex2
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, -⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex2 ▸ hr)
      rw [hpc] at htab
      rw [htab] at hhk
      cases hhk
    · exact (Ref.Softmax.localFrameOfRule hex2).regs
  refine ⟨h1, ⟨h2, h3, h4⟩, fun a ha' => ?_⟩
  rw [h1] at ha'
  by_cases hn : a ∈ adNew p
  · exact h5 a hn
  · have hk : ((adAt p).contains a &&
        a.regs.all (fun r => !(Proof.writesRegs (insAt p).op).contains r)) = true := by
      cases hb : ((adAt p).contains a &&
          a.regs.all (fun r => !(Proof.writesRegs (insAt p).op).contains r))
      · exact absurd (List.mem_filter.mpr ⟨ha', by rw [hb]; rfl⟩) hn
      · rfl
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hc, hall⟩ := hk
    refine aa_congr (fun r hr => hfr r ?_) (hT a ?_)
    · intro hw
      have := List.all_eq_true.mp hall r hr
      rw [List.contains_iff_mem.mpr hw] at this
      cases this
    · rw [hpc]; exact List.contains_iff_mem.mp hc

/-! ### The setup's words -/

set_option hygiene false in
/-- A word of the thread index alone, checked for each of the 256 threads. -/
local macro "tid_check'" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, b32, u32, true_and]
  clear * - ht
  revert ht
  generalize g % L.block = m
  revert m
  apply Ref.Softmax.forall_tid
  decide +kernel))

theorem ad577 : AdWr e L g 577 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, -, -⟩ := hT .base (by decide +kernel)
  simp only [show adNew 577 = [.w794] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval []
    tid_check'

theorem ad587 : AdWr e L g 587 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := h462
  simp only [show adNew 587 = [.w797] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    tid_check'

theorem ad808 : AdWr e L g 808 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w794 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 808 = [.w808] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    tid_check'

open Ref.Softmax in
theorem ad809 : AdWr e L g 809 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w808 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 809 = [.a1533] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    nf_close []

theorem ad810 : AdWr e L g 810 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w797 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 810 = [.w809] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    tid_check'

open Ref.Softmax in
theorem ad811 : AdWr e L g 811 := by
  intro s hpc hs ha hf hT
  obtain ⟨ht, h462, h666, h792⟩ := hT .base (by decide +kernel)
  have hr := hT .w809 (by decide +kernel)
  simp only [AA.holds] at hr
  simp only [show adNew 811 = [.a500] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h462, h666, h792, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, ?_⟩
    pcc_read_eval [h462, h666, h792, hr]
    nf_close []

/-! ### The round's words -/

open Ref.Softmax in
theorem ad946 : AdWr e L g 946 := by
  intro s hpc hs ha hf hT
  simp only [show adNew 946 = [.k2446] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [hpc]
  · refine ⟨rfl, hs, ha, rfl, 0, by decide, ?_⟩
    pcc_read_eval []

open Ref.Softmax in
theorem ad1053 : AdWr e L g 1053 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, hx, h2446⟩ := hT .k2446 (by decide +kernel)
  simp only [show adNew 1053 = [.k1993] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2446, hpc]
  · refine ⟨rfl, hs, ha, rfl, (x + 1) % 2 ^ 64, Nat.mod_lt _ (by decide), ?_⟩
    pcc_read_eval [h2446]
    nf_close []

open Ref.Softmax in
theorem ad1048 : AdWr e L g 1048 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, hx, h1993⟩ := hT .k1993 (by decide +kernel)
  simp only [show adNew 1048 = [.k2446] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h1993, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_⟩
    pcc_read_eval [h1993]

open Ref.Softmax in
theorem ad1251 : AdWr e L g 1251 := by
  intro s hpc hs ha hf hT
  obtain ⟨x, hx, h2446⟩ := hT .k2446 (by decide +kernel)
  simp only [show adNew 1251 = [.c940] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h2446, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h2446]
      nf_close []

open Ref.Softmax in
theorem ad1252 : AdWr e L g 1252 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c940 (by decide +kernel)
  simp only [show adNew 1252 = [.c504] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h666, h2446, hr]
      simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofInt 64 (Int.ofNat 1)).toNat = 1 := rfl
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, truncBits, h1]
      norm_num [Nat.and_one_is_mod]
      omega

open Ref.Softmax in
theorem ad1253 : AdWr e L g 1253 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c504 (by decide +kernel)
  simp only [show adNew 1253 = [.c941] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h666, h2446, hr]
      simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
      apply BitVec.eq_of_toNat_eq
      have h3 : (BitVec.ofInt 64 (Int.ofNat 3)).toNat = 3 := rfl
      simp only [truncBits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h3]
      norm_num
      omega

set_option maxRecDepth 100000 in
open Ref.Softmax in
theorem ad1254 : AdWr e L g 1254 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c941 (by decide +kernel)
  simp only [show adNew 1254 = [.c505] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · pcc_read_eval [h666, h2446, hr]
      nf_close []

set_option maxRecDepth 100000 in
open Ref.Softmax in
theorem ad1011 : AdWr e L g 1011 := by
  intro s hpc hs ha hf hT
  obtain ⟨-, -, h666, -⟩ := hT .base (by decide +kernel)
  obtain ⟨x, hx, h2446, hr⟩ := hT .c505 (by decide +kernel)
  simp only [show adNew 1011 = [.c1709] by decide +kernel, List.mem_singleton, forall_eq,
    AA.holds, reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h666, h2446, hr, hpc]
  · refine ⟨rfl, hs, ha, rfl, x, hx, ?_, ?_⟩
    · pcc_read_eval [h2446]
    · simp only [PTX.V5.Tactics.reduceToRegsOver, u32, b32, Option.some.injEq,
        Value.bits.injEq, true_and]
      apply BitVec.eq_of_toNat_eq
      simp [truncBits, BitVec.toNat_add]

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.ExecRun
import Mathlib.Tactic.FinCases
import Tactics.KernelRfl
import Lemmas.V5.Step.OutRun
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

/-! ## Ref.SoftmaxValsV5Blk -/

section

public section

/-! # The round's key column over the softmax value machine (`Ref/SoftmaxValsV5Blk.lean`)

The round's key column `%r1912` (`block e i * 128`) with the words that compute it: the column
stride `%r501` (`splits * 128`, pc 943), the next column `%r503` (pc 1057), the key block `%r1913`
and the next key block `%r502`. Six instructions write them (`bkW`): pc 943, the first round's
block at pc 947, the round increment at pcs 1046 and 1047, and the next round's words at pcs 1051
and 1057. A table of relations between the words (`bkAt`, the atoms `BA`) holds at every pc of
the softmax code (`bk_run`); the facts `BlkAt` of a state are the table's at its site's pc, and
`blkStep` proves that they hold after every step of the value machine. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt hooks u32 block slook
  spath reduceSPath)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The table -/

/-- The registers of the atoms. -/
@[expose] def bkRegs : List Nat := [1912, 1913, 501, 502, 503, 532, 478]

theorem holds_congr {a : BA} {R R' : Nat → Option Value} (hk : ∀ r ∈ bkRegs, R' r = R r)
    (h : a.holds e R) : a.holds e R' := by
  have k : ∀ r ∈ bkRegs, R' r = R r := hk
  simp only [bkRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  cases a <;> simp only [BA.holds, k1, k2, k3, k4, k5, k6, k7] at h ⊢ <;> exact h

/-- **The table holds at a state.** -/
@[expose] def BkT (e : Entry) (t : TState) : Prop := ∀ a ∈ bkAt t.pc, a.holds e t.regs

/-- The pcs of the softmax code. -/
@[expose] def bkIvs : List (Nat × Nat) := [(576, 1755), (2560, 6)]

/-- The writers of the words. -/
@[expose] def bkW : List Nat := [943, 947, 1046, 1047, 1051, 1057]

/-- A step from `pc` to `a` writing `w`: `a` lands well, its atoms are `pc`'s and `w` writes no
word. -/
@[expose] def bkStepOk (pc a : Nat) (w : List Nat) : Bool :=
  okPc bkIvs a && (bkAt a).all (bkAt pc).contains && bkRegs.all (fun r => !w.contains r)

/-- The check of an instruction of the softmax code. -/
@[expose] def bkIns (pc : Nat) (ins : Instr) : Bool :=
  if bkW.contains pc then
    ins.guard.isNone && ins.op.isLocal && (hooks pc).isNone &&
      !Assumptions.emuSites.contains pc && Ref.Softmax.plainOp ins.op &&
      okPc bkIvs (pc + 1)
  else
    (ins.guard.isNone || bkStepOk pc (pc + 1) []) &&
    (!ins.op.isLocal ||
      (match ins.op with
        | .bra target _ => bkStepOk pc target (Proof.writesRegs ins.op)
        | .brx .. => false
        | _ => bkStepOk pc (pc + 1) (Proof.writesRegs ins.op)) &&
      match hooks pc with
      | none => true
      | some h => bkStepOk pc h.stop h.writes)

/-- **The check of the softmax code**, interval by interval. -/
@[expose] def BkOk : Bool :=
  bkIvs.all fun x => (((kernel.code.drop x.1).take x.2).zipIdx x.1).all fun p =>
    bkIns p.2 p.1

theorem bkOk : BkOk = true := by decide +kernel

private theorem bk_at {pc : Nat} {ins : Instr} (hi : inIvs bkIvs pc = true)
    (hcode : kernel.code[pc]? = some ins) : bkIns pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp bkOk _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

/-- A step that keeps the words keeps the table. -/
private theorem bk_keep {pc : Nat} {w : List Nat} {s s' : TState}
    (hok : bkStepOk pc s'.pc w = true) (hpc : s.pc = pc) (hT : BkT e s)
    (hreg : ∀ r, r ∉ w → s'.regs r = s.regs r) :
    okPc bkIvs s'.pc = true ∧ BkT e s' := by
  simp only [bkStepOk, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  refine ⟨h1, fun a ha => holds_congr (fun r hr => hreg r ?_) (hT a ?_)⟩
  · intro hm
    have := List.all_eq_true.mp h3 r hr
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    rw [List.contains_iff_mem.mpr hm] at this
    cases this
  · rw [hpc]; exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 a ha)

/-! ## The writers -/

/-- The outcome of a writer at `p` on the states of its atoms. -/
@[expose] def WrOk (e : Entry) (L : Launch) (g p : Nat) : Prop :=
  ∀ s : TState, s.pc = p → s.sub = 0 → s.acc = [] → s.fault = none →
    (∀ a ∈ bkAt p, a.holds e s.regs) →
    ∃ u, execPath [] L g (spath [p]) s = some u ∧ u.pc = p + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧
      u.fault = none ∧ ∀ a ∈ bkAt (p + 1), a.holds e u.regs

open Ref.Softmax in
theorem wr943 (ok : e.Ok) : WrOk e L g 943 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 943 = [.k0] from rfl, show bkAt (943 + 1) = [.k0, .s] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨h478, h532, h1912⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals pcc_read_eval [h478, h532, h1912]
    simp only [Option.some.injEq, Value.bits.injEq, u32, b32, true_and]
    split_ifs with h7
    · simp [truncBits] at h7
    · apply BitVec.eq_of_toNat_eq
      simp [truncBits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

open Ref.Softmax in
theorem wr947 (ok : e.Ok) : WrOk e L g 947 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 947 = [.k0, .s] from rfl, show bkAt (947 + 1) = [.s, .kn] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h478, h532, h1912⟩, -, h501⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h478, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, e.split, ?_, ?_⟩
    all_goals pcc_read_eval [h478, h532, h1912, h501]
    nf_close []

open Ref.Softmax in
theorem wr1046 : WrOk e L g 1046 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1046 = [.s, .kn, .kn1] from rfl,
    show bkAt (1046 + 1) = [.s, .kn1, .eq] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, -, x, h502, h503⟩ := hT
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h502, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_⟩, ?_⟩
    all_goals pcc_read_eval [h532, h501, h502, h503]

open Ref.Softmax in
theorem wr1047 : WrOk e L g 1047 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1047 = [.s, .kn1, .eq] from rfl,
    show bkAt (1047 + 1) = [.s, .kn, .kn1] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, ⟨x, h502, h503⟩, heq⟩ := hT
  rw [h502] at heq
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h503, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_⟩, ⟨x, ?_, ?_⟩⟩
    all_goals pcc_read_eval [h532, h501, h502, h503, heq]

open Ref.Softmax in
theorem wr1051 (ok : e.Ok) : WrOk e L g 1051 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1051 = [.s, .kn] from rfl, show bkAt (1051 + 1) = [.s, .n1] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, x, h1913, h1912⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h532, h1913, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_, ?_⟩⟩
    all_goals pcc_read_eval [h532, h501, h1913, h1912]
    all_goals nf_close []

open Ref.Softmax in
theorem wr1057 (ok : e.Ok) : WrOk e L g 1057 := by
  intro s hpc hs ha hf hT
  simp only [show bkAt 1057 = [.s, .n1] from rfl,
    show bkAt (1057 + 1) = [.s, .kn, .kn1] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BA.holds] at hT ⊢
  obtain ⟨⟨h532, h501⟩, x, h1913, h1912, h502⟩ := hT
  have hk := ok.keyRange
  simp only [reduceSPath]
  apply Exists.intro; constructor
  · pcc_unroll_run [h501, h1912, hpc]
  · refine ⟨rfl, hs, ha, rfl, ⟨?_, ?_⟩, ⟨x, ?_, ?_⟩, ⟨e.splits + x, ?_, ?_⟩⟩
    all_goals pcc_read_eval [h532, h501, h1913, h1912, h502]
    all_goals nf_close []

/-! ## Runs -/

theorem wr_tau {p : Nat} (hw : WrOk e L g p) {s s' : TState} (hpc : s.pc = p) (hP : PlainS s)
    (hT : ∀ a ∈ bkAt p, a.holds e s.regs) (hsl : (slook p).isSome = true)
    (hg : (insAt p).guard = none) (hl : (insAt p).op.isLocal = true)
    (hemu : Assumptions.emuSites.contains p = false)
    (hop : Ref.Softmax.plainOp (insAt p).op = true)
    (ht : Tau kernel Assumptions.all L g s s') :
    s'.pc = p + 1 ∧ PlainS s' ∧ ∀ a ∈ bkAt (p + 1), a.holds e s'.regs := by
  obtain ⟨hs, ha, hf⟩ := hP
  obtain ⟨u, hx, h1, h2, h3, h4, h5⟩ := hw s hpc hs ha hf hT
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
  exact ⟨h1, ⟨h2, h3, h4⟩, h5⟩

theorem wrOk_all (ok : e.Ok) {p : Nat} (h : bkW.contains p = true) :
    WrOk e L g p ∧ (slook p).isSome = true := by
  simp only [bkW, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨wr943 ok, by decide +kernel⟩
  · exact ⟨wr947 ok, by decide +kernel⟩
  · exact ⟨wr1046, by decide +kernel⟩
  · exact ⟨wr1047, by decide +kernel⟩
  · exact ⟨wr1051 ok, by decide +kernel⟩
  · exact ⟨wr1057 ok, by decide +kernel⟩

/-- **One local step of the softmax code keeps the table.** -/
theorem bk_tau (ok : e.Ok) {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : BkT e s) (ht : Tau kernel Assumptions.all L g s s') :
    okPc bkIvs s'.pc = true ∧ PlainS s' ∧ BkT e s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  have ht0 := ht
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs bkIvs s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := bk_at hin hcode
  by_cases hw : bkW.contains s.pc = true
  · simp only [bkIns, hw, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hk
    obtain ⟨⟨⟨⟨⟨hg, hl⟩, -⟩, hemu⟩, hop⟩, hnx⟩ := hk
    obtain ⟨hW, hsl⟩ := wrOk_all ok hw
    have hins : insAt s.pc = ins :=
      Option.some.inj ((Ref.Softmax.code_at hsl).symm.trans hcode)
    obtain ⟨h1, h2, h3⟩ := wr_tau hW rfl ⟨hs, ha, hf⟩ hT hsl (hins ▸ hg) (hins ▸ hl) hemu
      (hins ▸ hop) ht0
    refine ⟨h1 ▸ hnx, h2, fun a ha => ?_⟩
    rw [h1] at ha
    exact h3 a ha
  simp only [bkIns, hw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
  obtain ⟨hgd, hloc⟩ := hk
  simp only [hf, hcode] at ht
  cases hg : guardHolds s ins.guard with
  | error f => simp [hg] at ht
  | ok b =>
  cases b with
  | false =>
    simp only [hg, Out.tau.injEq] at ht
    subst ht
    rcases hgd with h | h
    · simp [h, guardHolds, pure, Except.pure] at hg
    · obtain ⟨h1, h2⟩ := bk_keep (s := s) (s' := skip s) (by simpa [skip] using h) rfl
        hT (fun _ _ => rfl)
      exact ⟨h1, ⟨rfl, rfl, hf⟩, h2⟩
  | true =>
  simp only [hg] at ht
  by_cases hl : ins.op.isLocal = true
  · simp only [hl, ↓reduceIte] at ht
    rcases hloc with h | hloc
    · rw [hl] at h; cases h
    cases hex : execLocalA Assumptions.all L g s ins.op with
    | error f => simp [hex] at ht
    | ok u =>
    simp only [hex, Out.tau.injEq] at ht
    subst ht
    obtain ⟨hsucc, hhook⟩ := hloc
    unfold execLocalA at hex
    split at hex
    · rename_i v hv
      obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
      obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
        Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
      simp only [htab] at hhook
      obtain ⟨h1, h2⟩ := bk_keep (s := s) (s' := u) (by rw [hpc]; exact hhook) rfl hT hreg
      exact ⟨h1, ⟨hsub, hacc, hfu.trans hf⟩, h2⟩
    · have fr := Ref.Softmax.localFrameOfRule hex
      have hst : bkStepOk s.pc u.pc (Proof.writesRegs ins.op) = true := by
        rcases fr.pc with h | h
        · rw [h]
          revert hsucc
          cases ins.op <;> simp [Proof.nextPc]
        · revert hsucc h
          cases ins.op <;> simp [Proof.BrxTarget]
      obtain ⟨h1, h2⟩ := bk_keep hst rfl hT fr.regs
      exact ⟨h1, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩, h2⟩
  · simp [hl] at ht

/-- **Every local run of the softmax code keeps the table.** -/
theorem bk_run (ok : e.Ok) {s s' : TState} (hp : okPc bkIvs s.pc = true) (hP : PlainS s)
    (hT : BkT e s) (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') :
    BkT e s' := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact hT
  | head h1 _ ih =>
    obtain ⟨hp', hP', hT'⟩ := bk_tau ok hp hP hT h1
    exact ih hp' hP' hT'

/-! ## The steps of the value machine -/

/-- **The key column's step** of a state: from a state with its facts, every stop of the
successor holds the successor's facts, or the run after the event is dead. -/
@[expose] def BlkStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d'⦄ (ins : Instr), (machine e L g R0).AtD d t →
    Control.Inv e (g % L.block) d.c → Ref.Softmax.EntryRegs e L g R0 → BlkAt e d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → BlkAt e d' t'.regs) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

/-- The checks of a site: its event writes no word and its successor lands well with the
site's atoms. -/
@[expose] def blkOk (pc : Nat) : Bool :=
  (slook pc).isSome && evB (insAt pc).op && okPc bkIvs (pc + 1) &&
    (bkAt (pc + 1)).all (bkAt pc).contains &&
    bkRegs.all (fun r => !(writesOf (insAt pc).op).contains r)

/-- The pcs of the sites but the epilogue. -/
@[expose] def blkPcs : List Nat :=
  [574, 575, 1257, 1261, 1265, 1298, 1838, 2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251,
    2252, 2253, 2255, 2260, 2261, 2326, 2328, 2329, 999, 1009, 1010, 1012, 1013] ++
    (List.range 64).map (680 + 2 * ·) ++ (List.range 64).map (1124 + 2 * ·)

private theorem blk_oks : blkPcs.all blkOk = true := by decide +kernel

private theorem site_mem {s : Site} (h : s ≠ .epilogue) : Ref.Softmax.Site.pc s ∈ blkPcs := by
  cases s with
  | pre j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨j.val, j.isLt, rfl⟩)
  | nxt j =>
    simp only [blkPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
    exact .inr ⟨j.val, j.isLt, rfl⟩
  | epilogue => exact absurd rfl h
  | _ => simp [blkPcs, Ref.Softmax.Site.pc]

/-- **The key column's step of every state.** -/
theorem blkStep (d : D) : BlkStep e L g R0 d := by
  intro t ev u d' ins hat hi hE hB hc hf hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hne : d.c.site ≠ .epilogue := by
    intro h
    simp [Control.next, h] at hnc
  have hok := List.all_eq_true.mp blk_oks _ (site_mem hne)
  simp only [blkOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have hcode := Ref.Softmax.code_at h1
  have hc0 := hc
  have hf0 := hf
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := id hat
  have hev' : EvPost t (writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op) u :=
    callbackFrame_fires (ev_of h2 ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  have hstop := control_stop_pc hE hat.1 hi hc0 hf0 hnc hr hst hgood
  have hu : BkT e u := by
    intro a ha
    rw [hupc, hpc] at ha
    refine holds_congr (fun r hr' => hreg r ?_) (hB a ?_)
    · have := List.all_eq_true.mp h5 r hr'
      simpa using this
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp h4 a ha)
  have hT := bk_run hi.entry (by rw [hupc, hpc]; exact h3) ⟨hus, hua, hfu⟩ hu hr
  intro a ha
  have := hT a
  rw [hstop] at this
  exact this ha

/-- **The round's key column** at the wait of the score load, from the round's key block. -/
theorem blk_waitLd {d : D} {R : Nat → Option Value} (hs : d.c.site = .waitLd)
    (hB : BlkAt e d R) (h1913 : R 1913 = some (u32 (block e d.c.i))) :
    R 1912 = some (u32 (block e d.c.i * 128)) := by
  have hkn := hB .kn (by rw [hs]; decide)
  obtain ⟨x, hx, h1912⟩ := hkn
  rw [h1912]
  rw [hx] at h1913
  simp only [Option.some.injEq, u32, b32, Value.bits.injEq, true_and] at h1913 ⊢
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h1913
  simp only [BitVec.toNat_ofNat] at this ⊢
  omega

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.FinCases
import Tactics.KernelRfl
import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsCheck
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsCheckSetup
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsCheckRound

/-! ## Ref.SoftmaxValsV5Words -/

section

public section

/-! # The bias words over the softmax value machine (`Ref/SoftmaxValsV5Words.lean`)

The bias words' facts `wF` (`Ref/SoftmaxVals.lean`): the preloads' words (registers 263 to 326),
the loop's words (332, 334 to 396) and the 32 packs of the words of the round before (1916 to
1947). `wordsStep` proves that they hold after every step of the value machine.

The paths that move the words (`wIvs`): after the entry barrier (pc 575) and after the last
preload (pc 806) the thread sets the preloads' defaults (pcs 679 + 2k), packs the preloads'
words (816 to 847) and sets the loop's defaults (1122, 1123 + 2k); after the round's barrier
(1012) or arrival (1013) it packs the loop's words (1014 to 1045). A table (`wKeys`, `wV1`,
`wV2`) gives the facts at each position of such a path (`tab_run`); the other sites keep the
words (closed sets of pcs). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt hooks)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-! ## The moves -/

/-- **A move** writes its outcome on the values of its sources. -/
theorem wsp_exec {t : TState} {sp : WSp} (V : Nat → Value)
    (hemu : Assumptions.emuSites.contains t.pc = false)
    (hs : ∀ r ∈ sp.srcs, t.regs r = some (V r)) :
    execLocalA Assumptions.all L g t sp.op =
      (sp.out V).map fun v => PTX.next (setReg t sp.dst v) := by
  rw [Ref.Softmax.execLocalA_plain hemu (by cases sp <;> rfl)]
  cases sp with
  | mv d s =>
    have h := hs s (by simp [WSp.srcs])
    simp only [WSp.op, WSp.out, WSp.dst, mv16Op, execLocal, Op.rule, MoveInstr.rule, execMove,
      readValue, mv16E]
    by_cases hb : (V s).bytes = 2 <;>
      simp [hb, Except.map, DType.width, readReg, h, bind, Except.bind, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw]
  | mi d =>
    simp only [WSp.op, WSp.out, WSp.dst, mi16Op, execLocal, Op.rule, MoveInstr.rule, execMove,
      readValue]
    simp [Except.map, dflt, readBits, truncBits, DType.width, pure, Except.pure, Value.bytes,
      bind, Except.bind]
  | pk d a b =>
    have ha := hs a (by simp [WSp.srcs])
    have hb := hs b (by simp [WSp.srcs])
    simp only [WSp.op, WSp.out, WSp.dst, pack32Op, execLocal, Op.rule, MoveInstr.rule, execMove,
      readValue, pack32E, List.getD_cons_zero, List.getD_cons_succ]
    by_cases h : (V a).bytes = 2 ∧ (V b).bytes = 2 <;>
      simp [h, Except.map, DType.width, readReg, ha, hb, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]

theorem tabOk (k : WK) : TabOk k = true := by
  cases k
  exacts [tabOk_a, tabOk_p, tabOk_b]

private theorem tab_at {k : WK} {pc : Nat} {ins : Instr} (hi : inIvs (wIvs k) pc = true)
    (hcode : kernel.code[pc]? = some ins) : tabIns k pc ins = true := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨a, n⟩, hm, h1, h2⟩ := hi
  have hall := List.all_eq_true.mp (tabOk k) _ hm
  refine List.all_eq_true.mp hall (ins, pc) ?_
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  refine ⟨h1, ?_⟩
  simp only at h2
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le h1]
  exact hcode

private theorem not_mem_of_all {keep l : List Nat} (h : keep.all (fun r => !l.contains r) = true)
    {r : Nat} (hr : r ∈ keep) : r ∉ l := by
  intro hm
  have := List.all_eq_true.mp h r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rw [List.contains_iff_mem.mpr hm] at this
  cases this

/-- A step of the table keeps it. -/
private theorem step_keep {k : WK} {ws : Nat → Value} {pc : Nat} {w : List Nat} {s s' : TState}
    (hok : stepOk k pc s'.pc w = true) (hpc : s.pc = pc) (hT : TabW k ws s)
    (hreg : ∀ r, r ∉ w → s'.regs r = s.regs r) :
    okPc (wIvs k) s'.pc = true ∧ TabW k ws s' := by
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  refine ⟨h1, fun r hr => ?_⟩
  have hr' : r ∈ wKeys k s.pc := by
    rw [hpc]; exact List.contains_iff_mem.mp (List.all_eq_true.mp h2 r hr)
  rw [hreg r (not_mem_of_all h3 hr), hT r hr', hpc]
  simp only [wVal, h4]

set_option maxRecDepth 100000 in
/-- **The values of the table after a move**. -/
theorem wval5 {k : WK} {ws : Nat → Value} {pc : Nat} {sp : WSp} (h : wSpec pc = some sp)
    (hws : 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    (hin : inIvs (wIvs k) pc = true) (hp : pc = 1122 ∨ wPost (pc + 1) = wPost pc)
    (hn : pc ≠ 1122 ∨ ∀ r ∈ wKeys k 1123, ¬(r = 332 ∨ 334 ≤ r ∧ r < 397)) {v : Value}
    (hv : sp.out (wVal ws pc) = .ok v) :
    ∀ r ∈ wKeys k (pc + 1), wVal ws (pc + 1) r = if r = sp.dst then v else wVal ws pc r := by
  intro r hr
  unfold wSpec at h
  split_ifs at h with h1 h2 h3 h4 h5
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, Bool.false_eq_true, ↓reduceIte, wV1_199, mv16E,
      dflt_bytes] at hv
    split_ifs with hd
    · have : r = 263 + (pc - 679) / 2 := hd
      subst this
      rw [wV1_pre ws (by omega), hws h1.1 h1.2.1 hin]
      simpa using hv
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, Bool.false_eq_true, ↓reduceIte] at hv
    split_ifs with hd
    · have : r = 1916 + (pc - 816) := hd
      subst this
      rw [wV1_pack ws (by omega), ← wV1_pre ws (show 2 * (pc - 816) < 64 by omega),
        ← wV1_pre ws (show 2 * (pc - 816) + 1 < 64 by omega),
        show 263 + (2 * (pc - 816) + 1) = 264 + 2 * (pc - 816) by omega]
      simp [packV, hv, Ref.Vals.okVal]
    · rfl
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = false := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = false := by simp [wPost]; omega
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, Bool.false_eq_true, ↓reduceIte] at hv
    split_ifs with hd
    · have hm : 1947 - (pc - 1014) = 1916 + (31 - (pc - 1014)) := by omega
      rw [hm] at hd
      subst hd
      rw [wV1_pack ws (by omega), ← wV1_nxt ws (show 2 * (31 - (pc - 1014)) < 64 by omega),
        ← wV1_nxt ws (show 2 * (31 - (pc - 1014)) + 1 < 64 by omega)]
      simp [packV, hv, Ref.Vals.okVal]
    · rfl
  · obtain rfl := Option.some.inj h
    subst h4
    have e0 : wPost 1122 = false := by decide
    have e1 : wPost (1122 + 1) = true := by decide
    simp only [wVal, e0, e1, Bool.false_eq_true, ↓reduceIte, WSp.dst]
    simp only [WSp.out] at hv
    obtain rfl := (Except.ok.inj hv).symm
    split_ifs with hd
    · subst hd
      rw [wV2_333]
    · rcases hn with hn | hn
      · exact absurd rfl hn
      · exact wV2_of ws (hn r hr)
  · obtain rfl := Option.some.inj h
    have e0 : wPost pc = true := by simp [wPost]; omega
    have e1 : wPost (pc + 1) = true := by simp [wPost]; omega
    simp only [wVal, e0, e1, ↓reduceIte, WSp.dst]
    simp only [WSp.out, wVal, e0, ↓reduceIte, wV2_333, mv16E, dflt_bytes] at hv
    split_ifs with hd
    · have : r = nxtReg ((pc - 1123) / 2) := hd
      subst this
      rw [wV2_nxt ws (by omega)]
      simpa using hv
    · rfl

/-- **One local step of a path keeps the table.** -/
theorem tab_tau {k : WK} {ws : Nat → Value}
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    {s s' : TState} (hp : okPc (wIvs k) s.pc = true) (hP : PlainS s) (hT : TabW k ws s)
    (ht : Tau kernel Assumptions.all L g s s') :
    okPc (wIvs k) s'.pc = true ∧ PlainS s' ∧ TabW k ws s' := by
  obtain ⟨hs, ha, hf⟩ := hP
  unfold Tau out at ht
  cases hcode : kernel.code[s.pc]? with
  | none => simp [hf, hcode] at ht
  | some ins =>
  have hin : inIvs (wIvs k) s.pc = true := by
    simp only [okPc, Bool.or_eq_true] at hp
    rcases hp with hp | hp
    · exact hp
    · exfalso
      simp only [evAt, hcode, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      simp [hf, hcode, hp.1, guardHolds, pure, Except.pure, hp.2] at ht
  have hk := tab_at hin hcode
  simp only [tabIns, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hk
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
    · obtain ⟨h1, h2⟩ := step_keep (s := s) (s' := skip s) (by simpa [skip] using h) rfl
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
    cases hsp : wSpec s.pc with
    | some sp =>
      rw [hsp] at hloc
      simp only [moveOk, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
        Bool.not_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hloc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hop⟩, -⟩, hemu⟩, hnx⟩, hcov⟩, hsrc⟩, hph⟩, hzero⟩ := hloc
      have hop' := spOk_eq hop
      rw [hop', wsp_exec (wVal ws s.pc) hemu (fun r hr => hT r
        (List.contains_iff_mem.mp (List.all_eq_true.mp hsrc r hr)))] at hex
      cases hv : sp.out (wVal ws s.pc) with
      | error f => rw [hv] at hex; cases hex
      | ok v =>
      rw [hv] at hex
      obtain rfl := (Except.ok.inj hex).symm
      have hpc' : (PTX.next (setReg s sp.dst v)).pc = s.pc + 1 := rfl
      refine ⟨by rw [hpc']; exact hnx, ⟨hs, ha, hf⟩, fun r hr => ?_⟩
      rw [hpc'] at hr ⊢
      have hval := wval5 hsp (hws s.pc) hin hph (by
        rcases hzero with h | h
        · exact .inl h
        · refine .inr fun r hr => ?_
          have := List.all_eq_true.mp h r hr
          simp at this
          omega) hv r hr
      rw [hval]
      by_cases hd : r = sp.dst
      · subst hd
        simp [PTX.next, setReg]
      · simp only [hd, ↓reduceIte, PTX.next, setReg, Function.update_of_ne hd]
        have := List.all_eq_true.mp hcov r hr
        simp only [Bool.or_eq_true, beq_iff_eq, hd, false_or] at this
        exact hT r (List.contains_iff_mem.mp this)
    | none =>
      rw [hsp] at hloc
      simp only [Bool.and_eq_true] at hloc
      obtain ⟨hsucc, hhook⟩ := hloc
      unfold execLocalA at hex
      split at hex
      · rename_i v hv
        obtain ⟨asmp, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
        obtain ⟨h, htab, hpc, hsub, hacc, hfu, hreg⟩ :=
          Ref.Softmax.hooks_ok (L := L) (g := g) s asmp _ hs ha ham (hex ▸ hr)
        simp only [htab] at hhook
        obtain ⟨h1, h2⟩ := step_keep (s := s) (s' := u) (by rw [hpc]; exact hhook) rfl hT hreg
        exact ⟨h1, ⟨hsub, hacc, hfu.trans hf⟩, h2⟩
      · have fr := Ref.Softmax.localFrameOfRule hex
        have hst : stepOk k s.pc u.pc (Proof.writesRegs ins.op) = true := by
          rcases fr.pc with h | h
          · rw [h]
            revert hsucc
            cases ins.op <;> simp [Proof.nextPc]
          · revert hsucc h
            cases ins.op <;> simp [Proof.BrxTarget]
        obtain ⟨h1, h2⟩ := step_keep hst rfl hT fr.regs
        exact ⟨h1, ⟨fr.sub.trans hs, fr.acc.trans ha, fr.fault.trans hf⟩, h2⟩
  · simp [hl] at ht

/-- **Every local run of a path keeps the table.** -/
theorem tab_run {k : WK} {ws : Nat → Value}
    (hws : ∀ pc, 679 ≤ pc → pc < 807 → inIvs (wIvs k) pc = true → ∀ i, ws i = dflt)
    {s s' : TState} (hp : okPc (wIvs k) s.pc = true) (hP : PlainS s) (hT : TabW k ws s)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s s') : TabW k ws s' := by
  induction ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact hT
  | head h1 _ ih =>
    obtain ⟨hp', hP', hT'⟩ := tab_tau hws hp hP hT h1
    exact ih hp' hP' hT'

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end

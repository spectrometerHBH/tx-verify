-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.OutRun
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Seg

public section

/-! The score window and probability pack, checked against the instruction shards. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Gen
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.InklingRelDecode.Proof.Ref.Vals (okVal)

noncomputable section

@[expose] def word32 : Value → Exec (BitVec 64)
  | .bits _ x => .ok (truncBits 32 x)
  | .ptr .. | .policy => .error .noRule
  | v => match v.bitPattern with
    | some n => .ok (truncBits 32 (BitVec.ofNat 64 n))
    | none => .error .typeMismatch

/-- The comparison selects whether this key block has a relative bias. -/
@[expose] def biasPredicate (block first : Value) : Exec Value := do
  let a ← word32 block
  let b ← word32 first
  pure (.pred (compare .lt .s 32 a b))

@[expose] def copyPredicate : Value → Exec Value
  | .pred q => .ok (.pred q)
  | _ => .error .typeMismatch

@[expose] def w1p_v1299 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (biasPredicate (V 1913) (V 483))

@[expose] def w1p_v1300 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (copyPredicate (V 1))

@[expose] def w1p_v1301 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (copyPredicate (V 2))

@[expose] def w1p_facts0 (V : Nat → Value) : List (Nat × Value) :=
  [1, 2, 483, 1913].map fun r => (r, V r)

@[expose] def w1p_facts1 (V : Nat → Value) : List (Nat × Value) :=
  [(96, w1p_v1299 V), (179, w1p_v1300 V), (180, w1p_v1301 V)]

@[expose] def Succeeds (result : Exec Value) : Prop := ∃ v, result = .ok v

/-- All three predicate writes succeed on the incoming values. -/
@[expose] def w1p_cond (V : Nat → Value) : Prop :=
  Succeeds (biasPredicate (V 1913) (V 483)) ∧
    Succeeds (copyPredicate (V 1)) ∧
    Succeeds (copyPredicate (V 2))

variable {L : Launch} {g : Nat} {t : TState}

private theorem readBits_input {r : Nat} {v : Value} (h : t.regs r = some v) :
    readBits L g t 32 (.reg r) = word32 v := by
  simp only [readBits, readReg, h, pure, Except.pure, bind, Except.bind]
  cases v <;> rfl

private theorem readPred_input {r : Nat} {v : Value} (h : t.regs r = some v) :
    (readPred L g t (.reg r)).map Value.pred = copyPredicate v := by
  simp only [readPred, readReg, h, pure, Except.pure, bind, Except.bind]
  cases v <;> rfl

private theorem plainWrite {pc d : Nat} {op : Op} {result : Exec Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : execLocalA Assumptions.all L g t op = result.map (fun v => next (setReg t d v))) :
    (∀ v, result = .ok v → Tau kernel Assumptions.all L g t (next (setReg t d v))) ∧
      (¬ Succeeds result → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L)
        (g := g) t) := by
  have hc' : kernel.code[t.pc]? = some ⟨none, op⟩ := hpc ▸ hc
  constructor
  · intro v hv
    exact out_tau hf hc' rfl hl (h.trans (by rw [hv]; rfl))
  · intro hn
    cases hr : result with
    | ok v => exact (hn ⟨v, hr⟩).elim
    | error f => exact Machine.dead_of_ub (out_ub hf hc' rfl hl (h.trans (by rw [hr]; rfl)))

private theorem biasStep {V : Nat → Value} (hpc : t.pc = 1299) (hf : t.fault = none)
    (hN : t.regs 1913 = some (V 1913)) (hB : t.regs 483 = some (V 483)) :
    (∀ v, biasPredicate (V 1913) (V 483) = .ok v →
      Tau kernel Assumptions.all L g t (next (setReg t 96 v))) ∧
    (¬ Succeeds (biasPredicate (V 1913) (V 483)) →
      Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) := by
  apply plainWrite hpc hf (code_at% 1299) rfl
  have he : Assumptions.emuSites.contains 1299 = false := by decide
  rw [Ref.Softmax.execLocalA_plain (hpc ▸ he) rfl]
  change (do
    let a ← readBits L g t 32 (.reg 1913)
    let b ← readBits L g t 32 (.reg 483)
    pure (next (setReg t 96 (.pred (compare .lt .s 32 a b))))) = _
  rw [readBits_input hN, readBits_input hB]
  unfold biasPredicate
  cases word32 (V 1913) <;> cases word32 (V 483) <;> rfl

private theorem copyStep {pc d r : Nat} {V : Nat → Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (hc : kernel.code[pc]? = some ⟨none, .move ⟨.scalar, .pred, [some d], [.reg r]⟩⟩)
    (he : Assumptions.emuSites.contains pc = false) (hr : t.regs r = some (V r)) :
    (∀ v, copyPredicate (V r) = .ok v →
      Tau kernel Assumptions.all L g t (next (setReg t d v))) ∧
    (¬ Succeeds (copyPredicate (V r)) →
      Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) := by
  apply plainWrite hpc hf hc rfl
  rw [Ref.Softmax.execLocalA_plain (hpc ▸ he) rfl, ← readPred_input hr (L := L) (g := g)]
  change (do
    let b ← readPred L g t (.reg r)
    pure (next (setReg t d (.pred b)))) = _
  cases readPred L g t (.reg r) <;> rfl

private theorem prependDead {u : TState} (h : Tau kernel Assumptions.all L g t u)
    (hd : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u) :
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  obtain ⟨w, f, hrun, hstop⟩ := hd
  exact ⟨w, f, .head h hrun, hstop⟩

/-- The shard-certified local path at pcs 1299–1301 computes the branch inputs. -/
theorem w1p_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1299 (w1p_facts0 V)) :
    (w1p_cond V → ∃ u, Core.run kernel Assumptions.all L g 3 t = some u ∧
      At u 1302 (w1p_facts1 V)) ∧
    (¬ w1p_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) := by
  obtain ⟨hpc, hs, ha, hf, h1, h2, hB, hN, -⟩ := ht
  have hstep := biasStep (L := L) (g := g) hpc hf hN hB
  by_cases hB' : Succeeds (biasPredicate (V 1913) (V 483))
  · obtain ⟨b, hb⟩ := hB'
    let t1 := next (setReg t 96 b)
    have hst1 : Tau kernel Assumptions.all L g t t1 := hstep.1 b hb
    have hpc1 : t1.pc = 1300 := congrArg (· + 1) hpc
    have hstep1 := copyStep (L := L) (g := g) (d := 179) hpc1 hf (code_at% 1300)
      (by decide) (show t1.regs 1 = some (V 1) from h1)
    by_cases h1' : Succeeds (copyPredicate (V 1))
    · obtain ⟨p, hp⟩ := h1'
      let t2 := next (setReg t1 179 p)
      have hst2 : Tau kernel Assumptions.all L g t1 t2 := hstep1.1 p hp
      have hpc2 : t2.pc = 1301 := congrArg (· + 1) hpc1
      have hstep2 := copyStep (L := L) (g := g) (d := 180) hpc2 hf (code_at% 1301)
        (by decide) (show t2.regs 2 = some (V 2) from h2)
      by_cases h2' : Succeeds (copyPredicate (V 2))
      · obtain ⟨q, hq⟩ := h2'
        let t3 := next (setReg t2 180 q)
        have hst3 : Tau kernel Assumptions.all L g t2 t3 := hstep2.1 q hq
        have hcond : w1p_cond V := ⟨⟨b, hb⟩, ⟨p, hp⟩, ⟨q, hq⟩⟩
        refine ⟨fun _ => ⟨t3, ?_, ?_⟩, fun hn => (hn hcond).elim⟩
        · simp only [Core.run, Core.tauStep_iff.mpr hst1, Core.tauStep_iff.mpr hst2,
            Core.tauStep_iff.mpr hst3, Option.bind_some]
        · refine ⟨congrArg (· + 1) hpc2, hs, ha, hf, ?_⟩
          change some b = some (w1p_v1299 V) ∧ some p = some (w1p_v1300 V) ∧
            some q = some (w1p_v1301 V) ∧ True
          simp [w1p_v1299, w1p_v1300, w1p_v1301, hb, hp, hq, okVal]
      · exact ⟨fun h => (h2' h.2.2).elim, fun _ => prependDead hst1
          (prependDead hst2 (hstep2.2 h2'))⟩
    · exact ⟨fun h => (h1' h.2.1).elim, fun _ => prependDead hst1 (hstep1.2 h1')⟩
  · exact ⟨fun h => (hB' h.1).elim, fun _ => hstep.2 hB'⟩

theorem w1p_bias_word (V : Nat → Value) (a b : BitVec 64)
    (ha : V 1913 = .bits 32 a) (hb : V 483 = .bits 32 b) :
    w1p_v1299 V = .pred (compare .lt .s 32 (truncBits 32 a) (truncBits 32 b)) := by
  rw [w1p_v1299, ha, hb]
  rfl

theorem w1p_copy_left (V : Nat → Value) (q : Bool) (h : V 1 = .pred q) :
    w1p_v1300 V = .pred q := by
  rw [w1p_v1300, h]
  rfl

theorem w1p_copy_right (V : Nat → Value) (q : Bool) (h : V 2 = .pred q) :
    w1p_v1301 V = .pred q := by
  rw [w1p_v1301, h]
  rfl

/-! ## The mask predicates at pcs 1756–1763 -/

@[expose] def compareWords (cmp : Cmp) (kind : IType) (a b : Value) : Exec Value := do
  let x ← word32 a
  let y ← word32 b
  pure (.pred (compare cmp kind 32 x y))

@[expose] def shiftTile (v : Value) : Exec Value := do
  let x ← word32 v
  pure (.bits 32 (truncBits 32 (BitVec.ofInt 64 (toSigned 32 x / 2 ^ 7))))

@[expose] def andPredicates (a b : Value) : Exec Value :=
  match a, b with
  | .pred x, .pred y => .ok (.pred (x && y))
  | _, _ => .error .typeMismatch

abbrev valOrZero (r : Exec Value) := okVal (.bits 32 0) r
abbrev immWord (n : Int) := Value.bits 32 (BitVec.ofInt 64 n)

@[expose] def w1t_v1756 (V : Nat → Value) : Value :=
  valOrZero (compareWords .eq .b (V 1901) (immWord 0))

@[expose] def w1t_v1757 (V : Nat → Value) : Value :=
  valOrZero (compareWords .ne .b (V 1901) (immWord 0))

@[expose] def w1t_v1758 (V : Nat → Value) : Value := valOrZero (shiftTile (V 1912))

@[expose] def w1t_v1759 (V : Nat → Value) : Value :=
  valOrZero (compareWords .lt .s (w1t_v1758 V) (V 484))

@[expose] def w1t_v1760 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1t_v1758 V) (immWord (-1)))

@[expose] def w1t_v1761 (V : Nat → Value) : Value :=
  valOrZero (andPredicates (w1t_v1759 V) (w1t_v1760 V))

@[expose] def w1t_v1762 (V : Nat → Value) : Value :=
  valOrZero (andPredicates (w1t_v1757 V) (w1t_v1761 V))

@[expose] def w1t_v1763 (V : Nat → Value) : Value :=
  valOrZero (andPredicates (w1t_v1756 V) (w1t_v1761 V))

@[expose] def w1t_facts0 (V : Nat → Value) : List (Nat × Value) :=
  [484, 1901, 1912].map fun r => (r, V r)

@[expose] def w1t_facts1 (V : Nat → Value) : List (Nat × Value) :=
  [(179, w1t_v1762 V), (180, w1t_v1763 V)]

@[expose] def w1t_cond (V : Nat → Value) : Prop :=
  Succeeds (compareWords .eq .b (V 1901) (immWord 0)) ∧
  Succeeds (compareWords .ne .b (V 1901) (immWord 0)) ∧
  Succeeds (shiftTile (V 1912)) ∧
  Succeeds (compareWords .lt .s (w1t_v1758 V) (V 484)) ∧
  Succeeds (compareWords .gt .s (w1t_v1758 V) (immWord (-1))) ∧
  Succeeds (andPredicates (w1t_v1759 V) (w1t_v1760 V)) ∧
  Succeeds (andPredicates (w1t_v1757 V) (w1t_v1761 V)) ∧
  Succeeds (andPredicates (w1t_v1756 V) (w1t_v1761 V))

private theorem readFact {R : Nat → Option Value} {r : Nat} {v : Value}
    {F : List (Nat × Value)} (h : Holds R F) (hv : (r, v) ∈ F) : R r = some v := by
  induction F with
  | nil => cases hv
  | cons p F ih =>
    obtain ⟨d, a⟩ := p
    rcases List.mem_cons.mp hv with eq | hv
    · cases eq
      exact h.1
    · exact ih h.2 hv

private theorem keepFacts {R : Nat → Option Value} {d : Nat} {v : Value}
    {F : List (Nat × Value)} (h : Holds R F)
    (fresh : (F.map Prod.fst).contains d = false) :
    Holds (Function.update R d (some v)) F := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    obtain ⟨r, a⟩ := p
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at fresh
    exact ⟨(Function.update_of_ne fresh.1.symm _ _).trans h.1, ih h.2 fresh.2⟩

private abbrev WindowRun (L : Launch) (g n pc : Nat) (F : List (Nat × Value))
    (G : List (Nat × Value)) (C : Prop) : Prop :=
  ∀ t, At t pc F →
    (C → ∃ u, Core.run kernel Assumptions.all L g n t = some u ∧ At u (pc + n) G) ∧
    (¬ C → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t)

private theorem runWrite {pc d : Nat} {op : Op} {F : List (Nat × Value)} {e : Exec Value}
    (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (fresh : (F.map Prod.fst).contains d = false)
    (eval : ∀ t : TState, t.pc = pc → Holds t.regs F →
      execLocalA Assumptions.all L g t op = e.map (fun v => next (setReg t d v))) :
    WindowRun L g 1 pc F ((d, valOrZero e) :: F) (Succeeds e) := by
  intro t ht
  obtain ⟨hp, hs, ha, hf, hR⟩ := ht
  obtain ⟨step, dead⟩ := plainWrite hp hf hc hl (eval t hp hR)
  refine ⟨?_, dead⟩
  rintro ⟨v, hv⟩
  refine ⟨next (setReg t d v), ?_, congrArg (· + 1) hp, hs, ha, hf, ?_⟩
  · simp only [Core.run, Core.tauStep_iff.mpr (step v hv), Option.bind_some]
  · refine ⟨?_, keepFacts hR fresh⟩
    simp [next, setReg, hv, okVal]

private theorem windowRun_comp {m n pc : Nat} {F G H : List (Nat × Value)} {C D : Prop}
    (h1 : WindowRun L g m pc F G C) (h2 : WindowRun L g n (pc + m) G H D) :
    WindowRun L g (m + n) pc F H (C ∧ D) := by
  intro t ht
  obtain ⟨run₁, fault₁⟩ := h1 t ht
  constructor
  · rintro ⟨hc, hd⟩
    obtain ⟨u, hu, hgu⟩ := run₁ hc
    obtain ⟨w, hw, hhw⟩ := (h2 u hgu).1 hd
    exact ⟨w, Core.run_comp hu hw, Nat.add_assoc pc m n ▸ hhw⟩
  · intro h
    by_cases hc : C
    · obtain ⟨u, hu, hgu⟩ := run₁ hc
      obtain ⟨w, f, hr, hstop⟩ := (h2 u hgu).2 (fun hd => h ⟨hc, hd⟩)
      exact ⟨w, f, (Core.run_rtg hu).trans hr, hstop⟩
    · exact fault₁ hc

private abbrev setpWord (cmp : Cmp) (kind : IType) (d : Nat) (a b : Opnd) : Op :=
  .int ⟨.setp cmp none, .int kind 32, false, [some d], [a, b]⟩

private theorem execCompare {cmp : Cmp} {kind : IType} {d : Nat} {a b : Opnd} {x y : Value}
    (hplain : Assumptions.emuSites.contains t.pc = false)
    (hrule : (setpWord cmp kind d a b).rule = some .threadInt)
    (hx : readBits L g t 32 a = word32 x) (hy : readBits L g t 32 b = word32 y) :
    execLocalA Assumptions.all L g t (setpWord cmp kind d a b) =
      (compareWords cmp kind x y).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  simp only [execLocal, hrule]
  change (do
    let u ← readBits L g t 32 a
    let v ← readBits L g t 32 b
    pure (next (setReg t d (.pred (compare cmp kind 32 u v))))) = _
  rw [hx, hy]
  unfold compareWords
  cases word32 x <;> cases word32 y <;> rfl

private theorem execShift (hplain : Assumptions.emuSites.contains t.pc = false)
    {v : Value} (hv : t.regs 1912 = some v) :
    execLocalA Assumptions.all L g t
      (.int ⟨.shr, .int .s 32, false, [some 1268], [.reg 1912, .imm 7]⟩) =
      (shiftTile v).map fun x => next (setReg t 1268 x) := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  change (do
    let x ← readBits L g t 32 (.reg 1912)
    pure (next (setReg t 1268 (.bits 32 (truncBits 32
      (BitVec.ofInt 64 (toSigned 32 x / 2 ^ 7))))))) = _
  rw [readBits_input hv]
  unfold shiftTile
  cases word32 v <;> rfl

private theorem execAnd {d a b : Nat} {x y : Value}
    (hplain : Assumptions.emuSites.contains t.pc = false)
    (hx : t.regs a = some x) (hy : t.regs b = some y) :
    execLocalA Assumptions.all L g t
      (.int ⟨.and, .pred, false, [some d], [.reg a, .reg b]⟩) =
      (andPredicates x y).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  change (do
    let p ← readPred L g t (.reg a)
    let q ← readPred L g t (.reg b)
    pure (next (setReg t d (.pred (p && q))))) = _
  simp only [readPred, readReg, hx, hy, pure, Except.pure, bind, Except.bind]
  cases x <;> cases y <;> rfl

/-- The local path computes the two predicates passed to the exponential window. -/
theorem w1t_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1756 (w1t_facts0 V)) :
    (w1t_cond V → ∃ u, Core.run kernel Assumptions.all L g 8 t = some u ∧
      At u 1764 (w1t_facts1 V)) ∧
    (¬ w1t_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) := by
  let F0 := w1t_facts0 V
  let F1 := (162, w1t_v1756 V) :: F0
  let F2 := (163, w1t_v1757 V) :: F1
  let F3 := (1268, w1t_v1758 V) :: F2
  let F4 := (164, w1t_v1759 V) :: F3
  let F5 := (165, w1t_v1760 V) :: F4
  let F6 := (166, w1t_v1761 V) :: F5
  let F7 := (179, w1t_v1762 V) :: F6
  let F8 := (180, w1t_v1763 V) :: F7
  have h1 : WindowRun L g 1 1756 F0 F1
      (Succeeds (compareWords .eq .b (V 1901) (immWord 0))) := by
    refine runWrite (d := 162) (F := F0) (code_at% 1756) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 1901 = some (V 1901) :=
      readFact hF (by simp [F0, w1t_facts0])
    exact execCompare hp rfl (readBits_input hx) rfl
  have h2 : WindowRun L g 1 1757 F1 F2
      (Succeeds (compareWords .ne .b (V 1901) (immWord 0))) := by
    refine runWrite (d := 163) (F := F1) (code_at% 1757) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 1901 = some (V 1901) :=
      readFact hF (by simp [F1, F0, w1t_facts0])
    exact execCompare hp rfl (readBits_input hx) rfl
  have h3 : WindowRun L g 1 1758 F2 F3
      (Succeeds (shiftTile (V 1912))) := by
    refine runWrite (d := 1268) (F := F2) (code_at% 1758) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hv : s.regs 1912 = some (V 1912) :=
      readFact hF (by simp [F2, F1, F0, w1t_facts0])
    exact execShift hp hv
  have h4 : WindowRun L g 1 1759 F3 F4
      (Succeeds (compareWords .lt .s (w1t_v1758 V) (V 484))) := by
    refine runWrite (d := 164) (F := F3) (code_at% 1759) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 1268 = some (w1t_v1758 V) :=
      readFact hF (by simp [F3, F2, F1, F0, w1t_facts0])
    have hy : s.regs 484 = some (V 484) :=
      readFact hF (by simp [F3, F2, F1, F0, w1t_facts0])
    exact execCompare hp rfl (readBits_input hx) (readBits_input hy)
  have h5 : WindowRun L g 1 1760 F4 F5
      (Succeeds (compareWords .gt .s (w1t_v1758 V) (immWord (-1)))) := by
    refine runWrite (d := 165) (F := F4) (code_at% 1760) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 1268 = some (w1t_v1758 V) :=
      readFact hF (by simp [F4, F3, F2, F1, F0, w1t_facts0])
    exact execCompare hp rfl (readBits_input hx) rfl
  have h6 : WindowRun L g 1 1761 F5 F6
      (Succeeds (andPredicates (w1t_v1759 V) (w1t_v1760 V))) := by
    refine runWrite (d := 166) (F := F5) (code_at% 1761) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 164 = some (w1t_v1759 V) :=
      readFact hF (by simp [F5, F4, F3, F2, F1, F0, w1t_facts0])
    have hy : s.regs 165 = some (w1t_v1760 V) :=
      readFact hF (by simp [F5, F4, F3, F2, F1, F0, w1t_facts0])
    exact execAnd hp hx hy
  have h7 : WindowRun L g 1 1762 F6 F7
      (Succeeds (andPredicates (w1t_v1757 V) (w1t_v1761 V))) := by
    refine runWrite (d := 179) (F := F6) (code_at% 1762) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 163 = some (w1t_v1757 V) :=
      readFact hF (by simp [F6, F5, F4, F3, F2, F1, F0, w1t_facts0])
    have hy : s.regs 166 = some (w1t_v1761 V) :=
      readFact hF (by simp [F6, F5, F4, F3, F2, F1, F0, w1t_facts0])
    exact execAnd hp hx hy
  have h8 : WindowRun L g 1 1763 F7 F8
      (Succeeds (andPredicates (w1t_v1756 V) (w1t_v1761 V))) := by
    refine runWrite (d := 180) (F := F7) (code_at% 1763) rfl rfl ?_
    intro s hpc hF
    have hp : Assumptions.emuSites.contains s.pc = false := by rw [hpc]; decide
    have hx : s.regs 162 = some (w1t_v1756 V) :=
      readFact hF (by simp [F7, F6, F5, F4, F3, F2, F1, F0, w1t_facts0])
    have hy : s.regs 166 = some (w1t_v1761 V) :=
      readFact hF (by simp [F7, F6, F5, F4, F3, F2, F1, F0, w1t_facts0])
    exact execAnd hp hx hy
  have chain := windowRun_comp h1 (windowRun_comp h2 (windowRun_comp h3 (windowRun_comp h4
    (windowRun_comp h5 (windowRun_comp h6 (windowRun_comp h7 h8)))))) t ht
  refine ⟨?_, chain.2⟩
  intro hc
  obtain ⟨u, hr, hpc, hs, ha, hf, hR⟩ := chain.1 hc
  exact ⟨u, hr, hpc, hs, ha, hf, hR.2.1, hR.1, trivial⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Gen

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Gen
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Assumption
open PTX.Kernels.InklingRelDecode.Proof.Ref.Vals
  (okVal coreFloat idealMax maxE maxI fmaI mulI addI idealVal floatE ex2I ex2Val finiteVal ex2E ty1)

noncomputable section

/-! ## The score maximum at pcs 1764–1837 -/

private abbrev scoreMaxInstr (d : Nat) (args : List Opnd) : FloatInstr :=
  { op := .max, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := args }

variable {L : Launch} {g : Nat} {t : TState}

private theorem exponentSites (h₁ : 949 ≤ t.pc)
    (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234) :
    Assumptions.emuSites.contains t.pc = false ∧ t.pc ∉ Assumptions.lg2Sites ∧
      t.pc ∉ Assumptions.divFullSites ∧ t.pc ∉ Assumptions.negSites := by
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    simp only [List.contains_iff_mem, Assumptions.emuSites, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, he⟩ := h
    omega
  · simp only [Assumptions.lg2Sites, Assumptions.divFullSites, Assumptions.negSites,
      List.mem_singleton]
    omega

private abbrev fmadd (d a b c : Nat) : FloatInstr :=
  { fmaI .rn false with dsts := [some d], srcs := [.reg a, .reg b, .reg c] }

private theorem execIdeal_expFma {d a b c : Nat} {x y z : Value}
    (ha : t.regs a = some x) (hb : t.regs b = some y) (hc : t.regs c = some z) :
    execIdealFloat L g t (.float (fmadd d a b c)) =
      (idealVal (fmaI .rn false) [x,y,z]).map
        (Except.map fun v => next (setReg t d v)) := by
  simp only [execIdealFloat, idealVal, Step.readERealOpnd_reg ha, Step.readERealOpnd_reg hb,
    Step.readERealOpnd_reg hc, Step.bindRead_map]
  congr 1
  funext u
  congr 1
  funext v
  congr 1
  funext w
  rcases (mulEReal u v).bind (addEReal · w) with _ | r <;> rfl

private theorem exec_expFma {d a b c : Nat} {x y z : Value}
    (h₁ : 949 ≤ t.pc) (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) (hc : t.regs c = some z) :
    execLocalA Assumptions.all L g t (.float (fmadd d a b c)) =
      (floatE (fmaI .rn false) [x, y, z]).map fun v => next (setReg t d v) := by
  obtain ⟨hsite, hL, hD, hN⟩ := exponentSites h₁ h₂
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI := execIdeal_expFma (L := L) (g := g) (d := d) ha hb hc
  have hop : FloatForm.ofOp (.float (fmadd d a b c)) = some (.fma .f32) := rfl
  have hA : ApproxForm.ofOp (.float (fmadd d a b c)) = none := rfl
  unfold execLocalRule floatE
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hop, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, hL, hD, hN]
  cases idealVal (fmaI .rn false) [x, y, z] with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (fmadd d a b c)) = _
    have hl : (fmadd d a b c).lane = (fmaI .rn false).lane := rfl
    cases hxa : classify .f32 x <;> cases hxb : classify .f32 y <;>
      cases hxc : classify .f32 z <;>
      simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
        FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *]
    rename_i xa xb xc
    cases (fmaI .rn false).lane [xa, xb, xc] with
    | none => rfl
    | some o => cases o <;> rfl

private abbrev mulSrc (d a b : Nat) : FloatInstr :=
  { mulI false with dsts := [some d], srcs := [.reg a, .reg b] }

@[expose] def exponentMul (x y : Value) : Exec Value :=
  Step.idealOr (Step.idealBin mulEReal x y) (coreFloat (mulI false) [x, y])

private theorem exec_expMul {d a b : Nat} {x y : Value}
    (h₁ : 949 ≤ t.pc) (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) :
    execLocalA Assumptions.all L g t (.float (mulSrc d a b)) =
      (exponentMul x y).map fun v => next (setReg t d v) := by
  obtain ⟨hsite, hL, hD, hN⟩ := exponentSites h₁ h₂
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI := Step.execIdeal_mul (L := L) (g := g) (f := mulSrc d a b) rfl rfl rfl rfl ha hb
  have hop : FloatForm.ofOp (.float (mulSrc d a b)) = some (.mul .f32) := rfl
  have hA : ApproxForm.ofOp (.float (mulSrc d a b)) = none := rfl
  unfold execLocalRule exponentMul Step.idealOr
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hop, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, hL, hD, hN]
  cases (Step.idealBin mulEReal x y) with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (mulSrc d a b)) = _
    have hl : (mulSrc d a b).lane = (mulI false).lane := rfl
    cases hxa : classify .f32 x <;> cases hxb : classify .f32 y <;>
      simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
        FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *]
    rename_i xa xb
    cases (mulI false).lane [xa, xb] with
    | none => rfl
    | some o => cases o <;> rfl

private abbrev addSrc (d a b : Nat) : FloatInstr :=
  { addI false with dsts := [some d], srcs := [.reg a, .reg b] }

private theorem exec_expAdd {d a b : Nat} {x y : Value}
    (h₁ : 949 ≤ t.pc) (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) :
    execLocalA Assumptions.all L g t (.float (addSrc d a b)) =
      (floatE (addI false) [x, y]).map fun v => next (setReg t d v) := by
  obtain ⟨hsite, hL, hD, hN⟩ := exponentSites h₁ h₂
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI := Step.execIdeal_add (L := L) (g := g) (f := addSrc d a b) rfl rfl rfl rfl ha hb
  have hval : idealVal (addI false) [x, y] = Step.idealBin addEReal x y := rfl
  have hop : FloatForm.ofOp (.float (addSrc d a b)) = some (.add .f32) := rfl
  have hA : ApproxForm.ofOp (.float (addSrc d a b)) = none := rfl
  unfold execLocalRule floatE
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hop, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, hL, hD, hN, hval]
  cases (Step.idealBin addEReal x y) with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (addSrc d a b)) = _
    have hl : (addSrc d a b).lane = (addI false).lane := rfl
    cases hxa : classify .f32 x <;> cases hxb : classify .f32 y <;>
      simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
        FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *]
    rename_i xa xb
    cases (addI false).lane [xa, xb] with
    | none => rfl
    | some o => cases o <;> rfl

private abbrev ex2Src (d a : Nat) : FloatInstr :=
  { ex2I true with dsts := [some d], srcs := [.reg a] }

private theorem exec_exp2 {d a : Nat} {x : Value}
    (h₁ : 949 ≤ t.pc) (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) :
    execLocalA Assumptions.all L g t (.float (ex2Src d a)) =
      (ex2E true x).map fun v => next (setReg t d v) := by
  obtain ⟨hsite, hL, hD, hN⟩ := exponentSites h₁ h₂
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI : FloatForm.ofOp (.float (ex2Src d a)) = none := rfl
  have hA : ApproxForm.ofOp (.float (ex2Src d a)) = some (.ex2 .f32) := rfl
  have hApprox : execApproxExact t (.float (ex2Src d a)) =
      (ex2Val x).map (Except.map fun v => next (setReg t d v)) := by
    simp only [execApproxExact, readFinite, ex2Val, finiteVal, Step.readERealOpnd_reg ha,
      Step.bindRead_map, Option.map_some]
    rfl
  unfold execLocalRule ex2E
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hI,
    Assumptions.approx, approxExact, hA, hApprox, Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, hL, hD, hN]
  cases ex2Val x with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (ex2Src d a)) = _
    have hl : (ex2Src d a).lane = (ex2I true).lane := rfl
    cases hxa : classify .f32 x <;>
      simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, ty1,
        FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *]
    rename_i xa
    cases (ex2I true).lane [xa] with
    | none => rfl
    | some o => cases o <;> rfl

private abbrev selectFloatOp (d a b p : Nat) : Op :=
  .int ⟨.selp, .float .f32, false, [some d], [.reg a, .reg b, .reg p]⟩

@[expose] def selectFloat (a b p : Value) : Exec Value := do
  let .pred pick := p | throw .typeMismatch
  let v := if pick then a else b
  unless v.bytes = 4 do throw .typeMismatch
  pure v

private theorem exec_expSelect {d a b p : Nat} {x y pred : Value}
    (h₁ : 949 ≤ t.pc) (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) (hp : t.regs p = some pred) :
    execLocalA Assumptions.all L g t (selectFloatOp d a b p) =
      (selectFloat x y pred).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain (exponentSites h₁ h₂).1 rfl]
  rw [execLocal_selp rfl]
  cases pred <;> try simp [selectFloat, execMove, hp, readReg, readValue, bind, Except.bind,
    Except.map, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  case pred pick =>
    cases pick <;> by_cases h : x.bytes = 4 <;> by_cases h' : y.bytes = 4 <;>
      simp [ha, hb, DType.width, h, h']

/-- The selection of the value multiplied at the first exponent instruction. -/
theorem exponentSelect_exec {L : Launch} {g : Nat} {t : TState} {x y p : Value}
    (ht : t.pc = 1847) (hx : t.regs 1914 = some x) (hy : t.regs 1523 = some y)
    (hp : t.regs 168 = some p) :
    execLocalA Assumptions.all L g t
        (.int ⟨.selp, .float .f32, false, [some 1525], [.reg 1914, .reg 1523, .reg 168]⟩) =
      (selectFloat x y p).map fun v => next (setReg t 1525 v) :=
  exec_expSelect (by omega) (.inl (by omega)) hx hy hp

abbrev addPairI : FloatInstr :=
  { op := .add, ty := ⟨.f32, 2⟩, dsts := [], srcs := [] }

private abbrev addPairSrc (d a b : Nat) : FloatInstr :=
  { addPairI with dsts := [some d], srcs := [.reg a, .reg b] }

@[expose] def exponentPairAdd (x y : Value) : Exec Value :=
  Step.idealOr (Step.idealPair addEReal x y) (coreFloat addPairI [x, y])

set_option hygiene false in
local macro "exponent_core" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *])

private theorem exec_expPairAdd {d a b : Nat} {x y : Value}
    (h₁ : 949 ≤ t.pc) (h₂ : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) :
    execLocalA Assumptions.all L g t (.float (addPairSrc d a b)) =
      (exponentPairAdd x y).map fun v => next (setReg t d v) := by
  obtain ⟨hsite, hL, hD, hN⟩ := exponentSites h₁ h₂
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI := Step.execIdeal_add2 (L := L) (g := g) (f := addPairSrc d a b) rfl rfl rfl rfl ha hb
  have hop : FloatForm.ofOp (.float (addPairSrc d a b)) = some (.addRnF32x2) := rfl
  have hA : ApproxForm.ofOp (.float (addPairSrc d a b)) = none := rfl
  unfold execLocalRule exponentPairAdd Step.idealOr
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hop, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, hL, hD, hN]
  cases (Step.idealPair addEReal x y) with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (addPairSrc d a b)) = _
    have hl : (addPairSrc d a b).lane = addPairI.lane := rfl
    have h2 : List.range 2 = [0, 1] := rfl
    cases hxa : classify .f32 (splitValue 64 x).1 with
    | error e => exponent_core
    | ok xa =>
      cases hya : classify .f32 (splitValue 64 y).1 with
      | error e => exponent_core
      | ok ya =>
        cases h0 : addPairI.lane [xa, ya] with
        | none => exponent_core
        | some o =>
          cases hxb : classify .f32 (splitValue 64 x).2 with
          | error e => exponent_core
          | ok xb =>
            cases hyb : classify .f32 (splitValue 64 y).2 with
            | error e => exponent_core
            | ok yb =>
              cases h1 : addPairI.lane [xb, yb] with
              | none => exponent_core
              | some o' => cases o <;> cases o' <;> exponent_core

private theorem execFloatReading {f : FloatInstr} (hlo : 949 ≤ t.pc)
    (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (hform : FloatForm.ofOp (.float f) = some (.max .f32) ∨
      FloatForm.ofOp (.float f) = some .fmaRnF32x2)
    (happ : ApproxForm.ofOp (.float f) = none) :
    execLocalA Assumptions.all L g t (.float f) =
      (execIdealFloat L g t (.float f)).getD (execLocal L g t (.float f)) := by
  have hn : t.pc ∉ Assumptions.lg2Sites ∧ t.pc ∉ Assumptions.divFullSites ∧
      t.pc ∉ Assumptions.negSites := (exponentSites hlo hhi).2
  obtain ⟨h1, h2, h3⟩ := hn
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all ((exponentSites hlo hhi).1))]
  unfold execLocalRule
  rcases hform with hf | hf <;>
  · cases h : execIdealFloat L g t (.float f) with
    | none =>
      simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hf, h,
        Assumptions.approx, approxExact, happ, Assumptions.lg2Exact, Assumptions.divFullExact,
        Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, h1, h2, h3]
      rfl
    | some r =>
      simp [Assumptions.all, Assumptions.idealArith, idealReal, hf, h]

set_option hygiene false in
local macro "score_core" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat, Ref.Vals.ty1,
    FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *])

private theorem execMax2 {d r s : Nat} {a b : Value}
    (hlo : 949 ≤ t.pc) (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (hr : t.regs r = some a) (hs : t.regs s = some b) :
    execLocalA Assumptions.all L g t (.float (scoreMaxInstr d [.reg r, .reg s])) =
      (maxE [a, b]).map fun v => next (setReg t d v) := by
  have hI : execIdealFloat L g t (.float (scoreMaxInstr d [.reg r, .reg s])) =
      (idealMax [a, b]).map (Except.map fun v => next (setReg t d v)) := by
    simp only [execIdealFloat, idealMax, Step.readERealOpnd_reg hr, Step.readERealOpnd_reg hs,
      Step.bindRead_map, Option.map_some, Except.map, pure, Except.pure, beq_self_eq_true,
      ↓reduceIte]
  rw [execFloatReading (by omega) hhi (.inl rfl) rfl, hI]
  unfold maxE
  cases (idealMax [a, b]) with
  | some e => rfl
  | none =>
    have lane_eq : ∀ xs, (scoreMaxInstr d [.reg r, .reg s]).lane xs =
        maxI.lane xs := fun _ => rfl
    cases ha : classify .f32 a with
    | error e => score_core
    | ok x =>
      cases hb : classify .f32 b with
      | error e => score_core
      | ok y =>
        cases hxy : maxI.lane [x, y] with
        | none => score_core
        | some o => cases o <;> score_core

private theorem execMax3 {d r s u : Nat} {a b c : Value}
    (hlo : 949 ≤ t.pc) (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (hr : t.regs r = some a) (hs : t.regs s = some b) (hu : t.regs u = some c) :
    execLocalA Assumptions.all L g t (.float (scoreMaxInstr d [.reg r, .reg s, .reg u])) =
      (maxE [a, b, c]).map fun v => next (setReg t d v) := by
  have hI : execIdealFloat L g t (.float (scoreMaxInstr d [.reg r, .reg s, .reg u])) =
      (idealMax [a, b, c]).map (Except.map fun v => next (setReg t d v)) := by
    simp only [execIdealFloat, idealMax, Step.readERealOpnd_reg hr, Step.readERealOpnd_reg hs,
      Step.readERealOpnd_reg hu, Step.bindRead_map, Option.map_some, Except.map, pure, Except.pure,
      beq_self_eq_true, ↓reduceIte]
  rw [execFloatReading (by omega) hhi (.inl rfl) rfl, hI]
  unfold maxE
  cases (idealMax [a, b, c]) with
  | some e => rfl
  | none =>
    have lane_eq : ∀ xs, (scoreMaxInstr d [.reg r, .reg s, .reg u]).lane xs =
        maxI.lane xs := fun _ => rfl
    cases ha : classify .f32 a with
    | error e => score_core
    | ok x =>
      cases hb : classify .f32 b with
      | error e => score_core
      | ok y =>
        cases hc : classify .f32 c with
        | error e => score_core
        | ok z =>
          cases hxyz : maxI.lane [x, y, z] with
          | none => score_core
          | some o => cases o <;> score_core


abbrev widenBiasInstr (d r : Nat) : CvtInstr :=
  { dst := .float .f32, src := .float .bf16, d := d, srcs := [.reg r] }

@[expose] def coreWidenBias (v : Value) : Exec Value := do
  let x ← classify .bf16 v
  let y ← widenElem (widenBiasInstr 0 0) .f32 FloatFmt.f32.layout false x
  pure (y.toValue .f32)

/-- The bias half widens exactly where the kernel's BF16 assumption reads its value. -/
@[expose] def widenBias (v : Value) : Exec Value :=
  match readEReal .bf16 v with
  | some (.error f) => .error f
  | some (.ok x) => .ok (erealValue .f32 x)
  | none => coreWidenBias v

private theorem execWidenBias {d r : Nat} {v : Value} (hlo : 949 ≤ t.pc)
    (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234) (hr : t.regs r = some v) :
    execLocalA Assumptions.all L g t (.cvt (widenBiasInstr d r)) =
      (widenBias v).map fun x => next (setReg t d x) := by
  have hpc : t.pc ∉ Assumptions.lg2Sites ∧ t.pc ∉ Assumptions.divFullSites ∧
      t.pc ∉ Assumptions.negSites := (exponentSites hlo hhi).2
  obtain ⟨h1, h2, h3⟩ := hpc
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all ((exponentSites hlo hhi).1))]
  unfold execLocalRule
  have hrule : (Op.cvt (widenBiasInstr d r)).rule = some .threadCvt := rfl
  have hw : widenElem (widenBiasInstr d r) = widenElem (widenBiasInstr 0 0) := rfl
  have hI : FloatForm.ofOp (.cvt (widenBiasInstr d r)) = none := rfl
  have hA : ApproxForm.ofOp (.cvt (widenBiasInstr d r)) = none := rfl
  have hf : readERealOpnd t .bf16 (.reg r) = readEReal .bf16 v := Step.readERealOpnd_reg hr
  cases h : readEReal .bf16 v with
  | none =>
    simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hI,
      Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
      Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, h1, h2, h3, hf,
      bindRead, CvtInstr.plain, widenBias, h]
    simp only [execLocal, hrule]
    simp [execCvt, readCvtFloat, readReg, hr, FType.fmt?, hw, coreWidenBias, bind, Except.bind,
      Except.map, pure, Except.pure]
    cases classify .bf16 v with
    | error e => rfl
    | ok x =>
      dsimp only
      cases widenElem (widenBiasInstr 0 0) .f32 FloatFmt.f32.layout false x <;> rfl
  | some x =>
    cases x <;>
      simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hI,
        Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
        Assumptions.negExact, Assumptions.bf16Exact, Assumptions.swExp2, h1, h2, h3, hf,
        bindRead, CvtInstr.plain,
        widenBias, h, pure, Except.pure, Except.map]

private abbrev biasFmaInstr (d : Nat) (srcs : List Opnd) : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [some d], srcs := srcs }

abbrev biasFmaTemplate : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [], srcs := [] }

@[expose] def idealBiasFma (a b c : Value) : Option (Exec Value) :=
  bindRead (Step.readPairV a) fun (x0, x1) => bindRead (Step.readPairV b) fun (y0, y1) =>
    bindRead (Step.readPairV c) fun (z0, z1) =>
      match (mulEReal x0 y0).bind (addEReal · z0), (mulEReal x1 y1).bind (addEReal · z1) with
      | some r0, some r1 => some (.ok (.pair (erealValue .f32 r0) (erealValue .f32 r1)))
      | _, _ => none

/-- The exact two-lane bias fused multiply-add, with Core's reading on declines. -/
@[expose] def biasFma (a b c : Value) : Exec Value :=
  Step.idealOr (idealBiasFma a b c) (coreFloat biasFmaTemplate [a, b, c])

private theorem execBiasFma {d a b c : Nat} {x y z : Value}
    (hlo : 949 ≤ t.pc) (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) (hc : t.regs c = some z) :
    execLocalA Assumptions.all L g t (.float (biasFmaInstr d [.reg a, .reg b, .reg c])) =
      (biasFma x y z).map fun v => next (setReg t d v) := by
  have hop : FloatForm.ofOp (.float (biasFmaInstr d [.reg a, .reg b, .reg c])) =
      some .fmaRnF32x2 := rfl
  have hi : execIdealFloat L g t (.float (biasFmaInstr d [.reg a, .reg b, .reg c])) =
      (idealBiasFma x y z).map (Except.map fun v => next (setReg t d v)) := by
    simp only [execIdealFloat, idealBiasFma, Step.readERealPair_reg ha, Step.readERealPair_reg hb,
      Step.readERealPair_reg hc, Step.bindRead_map]
    congr 1
    funext u
    congr 1
    funext v
    congr 1
    funext w
    rcases (mulEReal u.1 v.1).bind (addEReal · w.1) with _ | r0 <;>
      rcases (mulEReal u.2 v.2).bind (addEReal · w.2) with _ | r1 <;> rfl
  rw [execFloatReading hlo hhi (.inr hop) rfl, hi]
  unfold biasFma Step.idealOr
  cases idealBiasFma x y z with
  | some e => rfl
  | none =>
    have hl : (biasFmaInstr d [.reg a, .reg b, .reg c]).lane = biasFmaTemplate.lane := rfl
    have hl2 : List.range 2 = [0, 1] := rfl
    cases hxa : classify .f32 (splitValue 64 x).1 with
    | error e => score_core
    | ok xa =>
      cases hxb : classify .f32 (splitValue 64 y).1 with
      | error e => score_core
      | ok xb =>
        cases hxc : classify .f32 (splitValue 64 z).1 with
        | error e => score_core
        | ok xc =>
          cases hl0 : biasFmaTemplate.lane [xa, xb, xc] with
          | none => score_core
          | some o =>
            cases hya : classify .f32 (splitValue 64 x).2 with
            | error e => score_core
            | ok ya =>
              cases hyb : classify .f32 (splitValue 64 y).2 with
              | error e => score_core
              | ok yb =>
                cases hyc : classify .f32 (splitValue 64 z).2 with
                | error e => score_core
                | ok yc =>
                  cases hl1 : biasFmaTemplate.lane [ya, yb, yc] with
                  | none => score_core
                  | some o' => cases o <;> cases o' <;> score_core

/-- Select the score when its predicate holds, or the negative-infinity mask otherwise. -/
@[expose] def maskScore (v p : Value) : Exec Value := do
  let .pred pick := p | throw .typeMismatch
  let value := if pick then v else Value.bits 32 (BitVec.ofNat 64 4286578688)
  unless value.bytes = 4 do throw .typeMismatch
  pure value

private abbrev maskOp (d a p : Nat) : Op :=
  .int ⟨.selp, .float .f32, false, [some d], [.reg a, .f32imm 4286578688, .reg p]⟩

private inductive MaskTest where
  | nonnegative
  | negative

private def MaskTest.cmp : MaskTest → Cmp
  | .nonnegative => .gt
  | .negative => .lt

private def MaskTest.threshold : MaskTest → Int
  | .nonnegative => -1
  | .negative => 0

/-- The value of a 32-bit signed add, including Core's symbolic address arithmetic. -/
@[expose] def addColumns (a b : Value) : Exec Value :=
  match a, b with
  | .ptr _ _ (.shared ..) _, .bits _ _ | .ptr _ _ (.local _) _, .bits _ _
  | .ptr _ _ .const _, .bits _ _ => do
    let y ← word32 b
    offsetPointer 32 a (toSigned 32 y)
  | .bits _ _, .ptr _ _ (.shared ..) _ | .bits _ _, .ptr _ _ (.local _) _
  | .bits _ _, .ptr _ _ .const _ => do
    let x ← word32 a
    offsetPointer 32 b (toSigned 32 x)
  | _, _ => do
    let x ← word32 a
    let y ← word32 b
    pure (.bits 32 (truncBits 32 (x + y)))

/-- The value of a 32-bit signed subtraction. -/
@[expose] def subColumns (a b : Value) : Exec Value :=
  match a with
  | .ptr _ _ (.shared ..) _ | .ptr _ _ (.local _) _ | .ptr _ _ .const _ => do
    let y ← word32 b
    offsetPointer 32 a (-(toSigned 32 y))
  | _ => do
    let x ← word32 a
    let y ← word32 b
    pure (.bits 32 (truncBits 32 (x - y)))

private abbrev columnOp (op : IntOp) (d a b : Nat) : Op :=
  .int ⟨op, .int .s 32, false, [some d], [.reg a, .reg b]⟩

private abbrev tailAddOp (d a : Nat) : Op :=
  .int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm 127]⟩

private abbrev narrowIndexInstr (d r : Nat) : CvtInstr :=
  { dst := .int .u 32, src := .int .u 64, d := d, srcs := [.reg r] }

@[expose] def word64 : Value → Exec (BitVec 64)
  | .bits _ x => .ok (truncBits 64 x)
  | .ptr .. | .policy => .error .noRule
  | v => match v.bitPattern with
    | some n => .ok (truncBits 64 (BitVec.ofNat 64 n))
    | none => .error .typeMismatch

/-- Narrow the window's column offset to its low word. -/
@[expose] def narrowIndex (x : Value) : Exec Value :=
  match x with
  | .ptr w generic (.shared issuer cta) off =>
    if w = 64 ∧ generic = false then .ok (.ptr 32 generic (.shared issuer cta) off)
    else .error .noRule
  | .ptr .. => .error .noRule
  | _ => (word64 x).map fun w => .bits 32 (truncBits 32 w)

private theorem execNarrowIndex {d r : Nat} {x : Value}
    (hp : Assumptions.emuSites.contains t.pc = false) (hx : t.regs r = some x) :
    execLocalA Assumptions.all L g t (.cvt (narrowIndexInstr d r)) =
      (narrowIndex x).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain hp rfl]
  have hR : (Op.cvt (narrowIndexInstr d r)).rule = some .threadCvt := rfl
  have hB : readBits L g t 64 (.reg r) = word64 x := by
    simp only [readBits, readReg, hx, pure, Except.pure, bind, Except.bind]
    cases x <;> rfl
  simp only [execLocal, hR, execCvt, readValue, readReg, hx, pure, Except.pure, bind, Except.bind]
  rw [hB]
  unfold narrowIndex
  cases x <;> try (cases word64 _ <;> rfl)
  case ptr w gen sp off =>
    cases sp <;> simp [Except.map, throw, throwThe, MonadExceptOf.throw]
    split_ifs <;> rfl


/-- Exact BF16 packing places the second real operand in the low half. -/
theorem packProbability_of {a b : Value} {x y : ℝ}
    (ha : readEReal .f32 a = some (.ok (x : EReal)))
    (hb : readEReal .f32 b = some (.ok (y : EReal))) :
    Step.bf2E a b = .ok (.pair (.float .bf16 y) (.float .bf16 x)) := by
  simp only [Step.bf2E, ha, hb, Step.erealValue_bf16_coe]

private theorem execProbability {d a b : Nat} {x y : Value} (hlo : 949 ≤ t.pc)
    (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (ha : t.regs a = some x) (hb : t.regs b = some y) :
    execLocalA Assumptions.all L g t (.cvt (Step.bf2Instr d a b)) =
      (Step.bf2E x y).map fun v => next (setReg t d v) := by
  have hpc : t.pc ∉ Assumptions.lg2Sites ∧ t.pc ∉ Assumptions.divFullSites ∧
      t.pc ∉ Assumptions.negSites := (exponentSites hlo hhi).2
  obtain ⟨h1, h2, h3⟩ := hpc
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all ((exponentSites hlo hhi).1))]
  unfold execLocalRule
  have hI : FloatForm.ofOp (.cvt (Step.bf2Instr d a b)) = none := rfl
  have hA : ApproxForm.ofOp (.cvt (Step.bf2Instr d a b)) = none := rfl
  have hE : Assumptions.bf16Exact.localRule L g t (.cvt (Step.bf2Instr d a b)) =
      (bindRead (readEReal .f32 x) fun u => bindRead (readEReal .f32 y) fun v =>
        some (.ok (.pair (erealValue .bf16 v) (erealValue .bf16 u)))).map
          (Except.map fun v => next (setReg t d v)) := by
    simp only [Assumptions.bf16Exact, Step.readERealOpnd_reg ha, Step.readERealOpnd_reg hb,
      Step.bindRead_map, Option.map_some, Except.map, pure, Except.pure]
    rfl
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact, Assumptions.swExp2, h1, h2, h3, hE]
  rw [Step.execLocal_bf2 ha hb]
  unfold Step.bf2E
  cases readEReal .f32 x with
  | none => rfl
  | some a =>
    cases a with
    | error _ => rfl
    | ok _ =>
      cases readEReal .f32 y with
      | none => rfl
      | some b => cases b <;> rfl

/-- The low bits used by the unsigned and signed scalar integer rules. -/
@[expose] def entryWord (w : Nat) : Value → Exec (BitVec 64)
  | .bits _ x => .ok (truncBits w x)
  | .ptr .. | .policy => .error .noRule
  | v => match v.bitPattern with
    | some n => .ok (truncBits w (BitVec.ofNat 64 n))
    | none => .error .typeMismatch

private theorem readEntryWord {w r : Nat} {v : Value} (h : t.regs r = some v) :
    readBits L g t w (.reg r) = entryWord w v := by
  simp only [readBits, readReg, h, pure, Except.pure, bind, Except.bind]
  cases v <;> rfl

inductive EntryBin where
  | and32 | or32 | shl32 | shr16 | shr32 | mul16

@[expose] def EntryBin.ty : EntryBin → DType
  | .and32 | .or32 | .shl32 => .int .b 32
  | .shr16 => .int .u 16
  | .shr32 => .int .u 32
  | .mul16 => .int .s 16

@[expose] def EntryBin.kind : EntryBin → IntOp
  | .and32 => .and
  | .or32 => .or
  | .shl32 => .shl
  | .shr16 | .shr32 => .shr
  | .mul16 => .mul .lo

@[expose] def EntryBin.rightWidth (k : EntryBin) : Nat :=
  match k with
  | .mul16 => 16
  | _ => 32

private def EntryBin.op (k : EntryBin) (d a : Nat) (b : Opnd) : Op :=
  .int ⟨k.kind, k.ty, false, [some d], [.reg a, b]⟩

@[expose] def EntryBin.out (k : EntryBin) (x y : Value) : Exec Value := do
  let w := k.ty.width
  let a ← entryWord w x
  let b ← entryWord k.rightWidth y
  let r := match k with
    | .and32 => a &&& b
    | .or32 => a ||| b
    | .shl32 => if b.toNat ≥ w then 0 else truncBits w (a <<< b.toNat)
    | .shr16 | .shr32 => if b.toNat ≥ w then 0 else a >>> b.toNat
    | .mul16 => truncBits w (a * b)
  pure (.bits w r)

private theorem exec_EntryBin {k : EntryBin} {d a : Nat} {b : Opnd} {x y : Value}
    (hsite : Assumptions.emuSites.contains t.pc = false) (ha : t.regs a = some x)
    (hb : readBits L g t k.rightWidth b = entryWord k.rightWidth y) :
    execLocalA Assumptions.all L g t (k.op d a b) =
      (k.out x y).map fun v => next (setReg t d v) := by
  have hplain : Ref.Softmax.plainOp (k.op d a b) = true := by cases k <;> rfl
  rw [Ref.Softmax.execLocalA_plain hsite hplain]
  have hc : (k.op d a b).rule = some .threadInt := by cases k <;> rfl
  simp only [execLocal, hc]
  cases k <;> simp only [EntryBin.op, EntryBin.kind, EntryBin.ty, EntryBin.rightWidth,
    execInt, DType.width, readEntryWord ha, EntryBin.out, pure, Except.pure, bind, Except.bind]
  all_goals
    simp only [EntryBin.rightWidth] at hb
    rw [hb]
  all_goals
    generalize entryWord _ x = a'
    generalize entryWord _ y = b'
    cases a' <;> cases b' <;> rfl

/-- The unsigned conversion used at the entry's three index widths. -/
@[expose] def resizeIndex (dw sw : Nat) (v : Value) : Exec Value :=
  match v with
  | .ptr w gen sp off =>
    let narrows : Bool := match sp with | .shared .. => true | _ => false
    if w = sw ∧
        (dw = sw ∨ (gen = false ∧ (dw = 32 ∨ dw = 64) ∧ (sw ≤ dw ∨ narrows))) then
      .ok (.ptr dw gen sp off)
    else .error .noRule
  | _ => (entryWord sw v).map (Value.bits dw ∘ truncBits dw)

private abbrev entryCvt (dw sw d a : Nat) : CvtInstr :=
  { dst := .int .u dw, src := .int .u sw, d := d, srcs := [.reg a] }

private theorem exec_entryCvt {dw sw d a : Nat} {v : Value}
    (hsite : Assumptions.emuSites.contains t.pc = false) (ha : t.regs a = some v)
    (hc : (Op.cvt (entryCvt dw sw d a)).rule = some .threadCvt) :
    execLocalA Assumptions.all L g t (.cvt (entryCvt dw sw d a)) =
      (resizeIndex dw sw v).map fun w => next (setReg t d w) := by
  rw [Ref.Softmax.execLocalA_plain hsite rfl]
  simp only [execLocal, hc, execCvt, readValue, readReg, ha, pure, Except.pure, bind, Except.bind]
  rw [readEntryWord ha]
  unfold resizeIndex
  cases v <;> try (cases entryWord _ _ <;> rfl)
  case ptr w gen sp off =>
    cases sp <;> simp [Except.map, throw, throwThe, MonadExceptOf.throw]
    all_goals split_ifs <;> rfl

/-- The 16-bit subtraction, including the symbolic-pointer cases of the instruction. -/
@[expose] def entrySub16 (a b : Value) : Exec Value :=
  match a with
  | .ptr _ _ (.shared ..) _ | .ptr _ _ (.local _) _ | .ptr _ _ .const _ => do
    let y ← entryWord 16 b
    offsetPointer 16 a (-(toSigned 16 y))
  | _ => do
    let x ← entryWord 16 a
    let y ← entryWord 16 b
    pure (.bits 16 (truncBits 16 (x - y)))

private abbrev sub16Op (d a b : Nat) : Op :=
  .int ⟨.sub, .int .s 16, false, [some d], [.reg a, .reg b]⟩

private theorem exec_sub16 {d a b : Nat} {x y : Value}
    (hsite : Assumptions.emuSites.contains t.pc = false)
    (ha : t.regs a = some x) (hb : t.regs b = some y) :
    execLocalA Assumptions.all L g t (sub16Op d a b) =
      (entrySub16 x y).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain hsite rfl]
  simp only [execLocal, show (sub16Op d a b).rule = some .threadInt from rfl,
    execInt, DType.width, readValue, readReg, ha, pure, Except.pure, bind, Except.bind]
  rw [readEntryWord ha, readEntryWord hb]
  unfold entrySub16
  cases entryWord 16 x <;> cases entryWord 16 y <;>
    simp_all only [bind, Except.bind, Except.map, pure, Except.pure] <;>
    repeat' (split <;> simp_all only [])

private abbrev entryMoveImm (d n : Nat) : Op :=
  .move ⟨.scalar, .int .b 32, [some d], [.f32imm n]⟩

@[expose] def entryImm (w : Nat) (x : Int) : Value :=
  .bits w (truncBits w (BitVec.ofInt 64 x))

private theorem exec_entryMoveImm {d n : Nat}
    (hsite : Assumptions.emuSites.contains t.pc = false) :
    execLocalA Assumptions.all L g t (entryMoveImm d n) =
      .ok (next (setReg t d (.bits 32 (BitVec.ofNat 64 n)))) := by
  rw [Ref.Softmax.execLocalA_plain hsite rfl]
  simp [entryMoveImm, execLocal, Op.rule, MoveInstr.rule, execMove, readValue,
    readBits, DType.width, Value.bytes, bind, Except.bind, pure, Except.pure]

private abbrev divEntryInstr (d a b : Nat) : FloatInstr :=
  { op := .div, ty := ⟨.f32, 1⟩, mode := .full, dsts := [some d], srcs := [.reg a, .reg b] }

@[expose] def divEntryVal (x y : Value) : Option (Exec Value) :=
  bindRead (finiteVal x) fun u =>
    bindRead (finiteVal y) fun v =>
      some (if v = 0 then .error .badValue else .ok (.float .f32 (u / v)))

@[expose] def divideEntry (x y : Value) : Exec Value :=
  (divEntryVal x y).getD (.error .noRule)

private theorem exec_entryDiv {d a b : Nat} {x y : Value}
    (hsite : Assumptions.emuSites.contains t.pc = false) (hpc : t.pc = 600)
    (ha : t.regs a = some x) (hb : t.regs b = some y) :
    execLocalA Assumptions.all L g t (.float (divEntryInstr d a b)) =
      (divideEntry x y).map fun v => next (setReg t d v) := by
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI : FloatForm.ofOp (.float (divEntryInstr d a b)) = none := rfl
  have hA : ApproxForm.ofOp (.float (divEntryInstr d a b)) = none := rfl
  have hD : Assumptions.divFullExact.localRule L g t (.float (divEntryInstr d a b)) =
      (divEntryVal x y).map (Except.map fun v => next (setReg t d v)) := by
    simp only [Assumptions.divFullExact, Assumptions.divFullSites, hpc,
      show ([600] : List Nat).contains 600 = true from rfl, ↓reduceIte, readFinite,
      Step.readERealOpnd_reg ha, Step.readERealOpnd_reg hb, divEntryVal, finiteVal,
      Step.bindRead_map, Option.map_some]
    congr 1
    funext u
    congr 1
    funext v
    by_cases he : v = 0 <;> simp [he, pure, Except.pure, Except.map, throw, throwThe,
      MonadExceptOf.throw]
  unfold execLocalRule divideEntry
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.lg2Sites,
    Assumptions.negExact, Assumptions.negSites, Assumptions.bf16Exact, Assumptions.swExp2, hpc, hD]
  cases divEntryVal x y <;> rfl

abbrev negEntryI : FloatInstr :=
  { op := .neg, ty := ⟨.f32, 1⟩, dsts := [], srcs := [] }

abbrev negEntryInstr (d : Nat) (a : Opnd) : FloatInstr :=
  { negEntryI with dsts := [some d], srcs := [a] }

@[expose] def negEntryVal (x : Value) : Option (Exec Value) :=
  bindRead (readEReal .f32 x) fun v => some (.ok (erealValue .f32 (-v)))

@[expose] def negateEntry (x : Value) : Exec Value :=
  Step.idealOr (negEntryVal x) (coreFloat negEntryI [x])

theorem exec_entryNeg {d : Nat} {a : Opnd} {x : Value}
    (hsite : Assumptions.emuSites.contains t.pc = false) (hpc : t.pc = 807)
    (ha : readValue L g t 32 a = .ok x)
    (hr : readERealOpnd t .f32 a = readEReal .f32 x) :
    execLocalA Assumptions.all L g t (.float (negEntryInstr d a)) =
      (negateEntry x).map fun v => next (setReg t d v) := by
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  have hI : FloatForm.ofOp (.float (negEntryInstr d a)) = some (.neg .f32) := rfl
  have hA : ApproxForm.ofOp (.float (negEntryInstr d a)) = none := rfl
  have hN : Assumptions.negExact.localRule L g t (.float (negEntryInstr d a)) =
      (negEntryVal x).map (Except.map fun v => next (setReg t d v)) := by
    simp only [Assumptions.negExact, Assumptions.negSites, hpc,
      hr, negEntryVal, Step.bindRead_map, Option.map_some]
    rfl
  unfold execLocalRule negateEntry Step.idealOr
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hI,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.lg2Sites,
    Assumptions.divFullExact, Assumptions.divFullSites, Assumptions.bf16Exact,
    Assumptions.swExp2, hpc, hN]
  cases negEntryVal x with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (negEntryInstr d a)) = _
    have hl : (negEntryInstr d a).lane = negEntryI.lane := rfl
    cases hxa : classify .f32 x <;>
      simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
        FloatFmt.bytes, floatLane, bind, Except.bind, Except.map,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *]
    rename_i xa
    cases negEntryI.lane [xa] with
    | none => rfl
    | some o => cases o <;> rfl

private abbrev entryMulInstr (d a b : Nat) : FloatInstr :=
  { mulI false with dsts := [some d], srcs := [.reg a, .f32imm b] }

@[expose] def entryMul (x y : Value) : Exec Value :=
  Step.idealOr (Step.idealBin mulEReal x y) (coreFloat (mulI false) [x, y])

set_option hygiene false in
local macro "entryFloatCore" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, readBits, bind, Except.bind, Except.map,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *])

private theorem exec_entryMul {d a b : Nat} {x : Value}
    (hsite : Assumptions.emuSites.contains t.pc = false) (hpc : t.pc = 601)
    (ha : t.regs a = some x) :
    execLocalA Assumptions.all L g t (.float (entryMulInstr d a b)) =
      (entryMul x (.bits 32 (BitVec.ofNat 64 b))).map fun v => next (setReg t d v) := by
  rw [execLocalA_noSegment (Ref.Softmax.segFree_all hsite)]
  let y := Value.bits 32 (BitVec.ofNat 64 b)
  have hop : FloatForm.ofOp (.float (entryMulInstr d a b)) = some (.mul .f32) := rfl
  have hA : ApproxForm.ofOp (.float (entryMulInstr d a b)) = none := rfl
  have hy : readERealOpnd t .f32 (.f32imm b) = readEReal .f32 y := rfl
  have hi : execIdealFloat L g t (.float (entryMulInstr d a b)) =
      (Step.idealBin mulEReal x y).map (Except.map fun v => next (setReg t d v)) := by
    simp only [execIdealFloat, Step.idealBin, Step.readERealOpnd_reg ha, hy,
      Step.bindRead_map, Option.map_map]
    rfl
  change _ = (entryMul x y).map _
  unfold execLocalRule entryMul Step.idealOr
  simp [Assumptions.all, List.findSome?, Assumptions.idealArith, idealReal, hop, hi,
    Assumptions.approx, approxExact, hA, Assumptions.lg2Exact, Assumptions.lg2Sites,
    Assumptions.divFullExact, Assumptions.divFullSites, Assumptions.negExact, Assumptions.negSites,
    Assumptions.bf16Exact, Assumptions.swExp2, hpc]
  cases (Step.idealBin mulEReal x y) with
  | some e => rfl
  | none =>
    change execLocal L g t (.float (entryMulInstr d a b)) = _
    dsimp only [y]
    have hl : (entryMulInstr d a b).lane = (mulI false).lane := rfl
    have hb : readValue L g t 32 (.f32imm b) = .ok y := rfl
    cases hxa : classify .f32 x with
    | error e => entryFloatCore
    | ok xa =>
      cases hxb : classify .f32 (.bits 32 (BitVec.ofNat 64 b)) with
      | error e => entryFloatCore
      | ok xb =>
        cases hlane : (mulI false).lane [xa, xb] with
        | none => entryFloatCore
        | some o => cases o <;> entryFloatCore

private abbrev entryAddImmOp (d a : Nat) (n : Int) : Op :=
  .int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm n]⟩

private abbrev entryCompareOp (c : Cmp) (k : IType) (d a : Nat) (b : Opnd) : Op :=
  .int ⟨.setp c none, .int k 32, false, [some d], [.reg a, b]⟩

private inductive EntryStep where
  | binaryReg (k : EntryBin) (d a b : Nat)
  | binaryImm (k : EntryBin) (d a : Nat) (b : Int)
  | compareReg (c : Cmp) (k : IType) (d a b : Nat)
  | compareImm (c : Cmp) (k : IType) (d a : Nat) (b : Int)
  | andPred (d a b : Nat)
  | sub16 (d a b : Nat)
  | addImm (d a : Nat) (b : Int)
  | cvt (dw sw d a : Nat)
  | movImm (d b : Nat)
  | divExact (d a b : Nat)
  | negExact (d a : Nat)
  | mulLiteral (d a b : Nat)

private def EntryStep.dst : EntryStep → Nat
  | .binaryReg _ d .. | .binaryImm _ d .. | .compareReg _ _ d .. | .compareImm _ _ d ..
  | .andPred d .. | .sub16 d .. | .addImm d .. | .cvt _ _ d .. | .movImm d ..
  | .divExact d .. | .negExact d .. | .mulLiteral d .. => d

private def EntryStep.op : EntryStep → Op
  | .binaryReg k d a b => k.op d a (.reg b)
  | .binaryImm k d a b => k.op d a (.imm b)
  | .compareReg c k d a b => entryCompareOp c k d a (.reg b)
  | .compareImm c k d a b => entryCompareOp c k d a (.imm b)
  | .andPred d a b => .int ⟨.and, .pred, false, [some d], [.reg a, .reg b]⟩
  | .sub16 d a b => sub16Op d a b
  | .addImm d a b => entryAddImmOp d a b
  | .cvt dw sw d a => .cvt (entryCvt dw sw d a)
  | .movImm d b => entryMoveImm d b
  | .divExact d a b => .float (divEntryInstr d a b)
  | .negExact d a => .float (negEntryInstr d (.reg a))
  | .mulLiteral d a b => .float (entryMulInstr d a b)

private def EntryStep.reads : EntryStep → List Nat
  | .binaryReg _ _ a b | .compareReg _ _ _ a b | .andPred _ a b | .sub16 _ a b
  | .divExact _ a b => [a, b]
  | .binaryImm _ _ a _ | .compareImm _ _ _ a _ | .addImm _ a _ | .cvt _ _ _ a
  | .negExact _ a | .mulLiteral _ a _ => [a]
  | .movImm .. => []

private def EntryStep.pcOk (pc : Nat) : EntryStep → Bool
  | .divExact .. => pc == 600
  | .negExact .. => pc == 807
  | .mulLiteral .. => pc == 601
  | .compareReg c k d a b => decide ((entryCompareOp c k d a (.reg b)).rule = some .threadInt)
  | .compareImm c k d a b => decide ((entryCompareOp c k d a (.imm b)).rule = some .threadInt)
  | .cvt dw sw d a => decide ((Op.cvt (entryCvt dw sw d a)).rule = some .threadCvt)
  | _ => true

private def EntryStep.outcome (R : Nat → Value) : EntryStep → Exec Value
  | .binaryReg k _ a b => k.out (R a) (R b)
  | .binaryImm k _ a b => k.out (R a) (entryImm k.rightWidth b)
  | .compareReg c k _ a b => compareWords c k (R a) (R b)
  | .compareImm c k _ a b => compareWords c k (R a) (entryImm 32 b)
  | .andPred _ a b => andPredicates (R a) (R b)
  | .sub16 _ a b => entrySub16 (R a) (R b)
  | .addImm _ a b => addColumns (R a) (entryImm 32 b)
  | .cvt dw sw _ a => resizeIndex dw sw (R a)
  | .movImm _ b => .ok (.bits 32 (BitVec.ofNat 64 b))
  | .divExact _ a b => divideEntry (R a) (R b)
  | .negExact _ a => negateEntry (R a)
  | .mulLiteral _ a b => entryMul (R a) (.bits 32 (BitVec.ofNat 64 b))

private theorem entryBitsImm {w : Nat} {n : Int} :
    readBits L g t w (.imm n) = entryWord w (entryImm w n) := by
  simp [readBits, entryWord, entryImm, PTX.V5.Core.truncBits_idem, pure, Except.pure]

private inductive ScoreStep where
  | unpack (lo hi src : Nat)
  | max2 (d a b : Nat)
  | max3 (d a b c : Nat)
  | test (k : MaskTest) (d a : Nat)
  | mask (d a p : Nat)
  | pack (d lo hi : Nat)
  | add (d a b : Nat)
  | sub (d a b : Nat)
  | unpackBf (lo hi r : Nat)
  | widenBf (d r : Nat)
  | fmaPair (d a b c : Nat)
  | addTail (d a : Nat)
  | compareTail (d a b : Nat)
  | narrow (d r : Nat)
  | probability (d a b : Nat)
  | entry (inst : EntryStep)

  | expFma (d a b c : Nat)

  | expMul (d a b : Nat)

  | expAdd (d a b : Nat)

  | exp2 (d a : Nat)

  | expSelect (d a b p : Nat)

  | expPairAdd (d a b : Nat)

private def ScoreStep.op : ScoreStep → Op
  | .unpack lo hi src => .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg src]⟩
  | .max2 d a b => .float (scoreMaxInstr d [.reg a, .reg b])
  | .max3 d a b c => .float (scoreMaxInstr d [.reg a, .reg b, .reg c])
  | .test k d a => setpWord k.cmp .s d (.reg a) (.imm k.threshold)
  | .mask d a p => maskOp d a p
  | .pack d lo hi => .move ⟨.pack, .int .b 64, [some d], [.reg lo, .reg hi]⟩
  | .add d a b => columnOp .add d a b
  | .sub d a b => columnOp .sub d a b
  | .unpackBf lo hi r => .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg r]⟩
  | .widenBf d r => .cvt (widenBiasInstr d r)
  | .fmaPair d a b c => .float (biasFmaInstr d [.reg a, .reg b, .reg c])
  | .addTail d a => tailAddOp d a
  | .compareTail d a b => setpWord .le .s d (.reg a) (.reg b)
  | .narrow d r => .cvt (narrowIndexInstr d r)
  | .probability d a b => .cvt (Step.bf2Instr d a b)

  | .expFma d a b c => .float (fmadd d a b c)

  | .expMul d a b => .float (mulSrc d a b)

  | .expAdd d a b => .float (addSrc d a b)

  | .exp2 d a => .float (ex2Src d a)

  | .expSelect d a b p => selectFloatOp d a b p

  | .expPairAdd d a b => .float (addPairSrc d a b)

  | .entry e => e.op

private def ScoreStep.reads : ScoreStep → List Nat
  | .unpack _ _ src => [src]
  | .max2 _ a b => [a, b]
  | .max3 _ a b c => [a, b, c]
  | .test _ _ a => [a]
  | .mask _ a p => [a, p]
  | .pack _ lo hi => [lo, hi]
  | .add _ a b | .sub _ a b | .compareTail _ a b | .probability _ a b => [a, b]
  | .unpackBf _ _ r | .widenBf _ r | .addTail _ r | .narrow _ r => [r]
  | .fmaPair _ a b c => [a, b, c]

  | .expFma _ a b c => [a, b, c]

  | .expMul _ a b => [a, b]

  | .expAdd _ a b => [a, b]

  | .exp2 _ a => [a]

  | .expSelect _ a b p => [a, b, p]

  | .expPairAdd _ a b => [a, b]

  | .entry e => e.reads

private def ScoreStep.writes : ScoreStep → List Nat
  | .unpack lo hi _ | .unpackBf lo hi _ => [lo, hi]
  | .max2 d .. | .max3 d .. | .test _ d .. | .mask d .. | .pack d ..
  | .add d .. | .sub d .. | .widenBf d .. | .fmaPair d .. | .addTail d ..
  | .compareTail d .. | .narrow d .. | .probability d .. => [d]

  | .expFma d .. => [d]

  | .expMul d .. => [d]

  | .expAdd d .. => [d]

  | .exp2 d .. => [d]

  | .expSelect d .. => [d]

  | .expPairAdd d .. => [d]

  | .entry e => [e.dst]

private abbrev Facts := List (Nat × Value)

private def factValue (F : Facts) (r : Nat) : Value :=
  (F.lookup r).getD (.bits 32 0)

private abbrev canUnpack (w : Nat) (v : Value) : Prop :=
  v.bytes = w / 8 ∧ (splitValue w v).1.bytes = w / 16 ∧ (splitValue w v).2.bytes = w / 16

private def ScoreStep.accepts (F : Facts) : ScoreStep → Prop
  | .unpack _ _ r => canUnpack 64 (factValue F r)
  | .max2 _ a b => Succeeds (maxE [factValue F a, factValue F b])
  | .max3 _ a b c => Succeeds (maxE [factValue F a, factValue F b, factValue F c])
  | .test k _ a => Succeeds (compareWords k.cmp .s (factValue F a) (immWord k.threshold))
  | .mask _ a p => Succeeds (maskScore (factValue F a) (factValue F p))
  | .pack _ lo hi => (factValue F lo).bytes = 4 ∧ (factValue F hi).bytes = 4
  | .add _ a b => Succeeds (addColumns (factValue F a) (factValue F b))
  | .sub _ a b => Succeeds (subColumns (factValue F a) (factValue F b))
  | .unpackBf _ _ r => canUnpack 32 (factValue F r)
  | .widenBf _ r => Succeeds (widenBias (factValue F r))
  | .fmaPair _ a b c => Succeeds (biasFma (factValue F a) (factValue F b) (factValue F c))
  | .addTail _ a => Succeeds (addColumns (factValue F a) (immWord 127))
  | .compareTail _ a b => Succeeds (compareWords .le .s (factValue F a) (factValue F b))
  | .narrow _ r => Succeeds (narrowIndex (factValue F r))
  | .probability _ a b => Succeeds (Step.bf2E (factValue F a) (factValue F b))

  | .expFma _ a b c =>
      Succeeds (floatE (fmaI .rn false) [factValue F a, factValue F b, factValue F c])

  | .expMul _ a b =>
      Succeeds (exponentMul (factValue F a) (factValue F b))

  | .expAdd _ a b =>
      Succeeds (floatE (addI false) [factValue F a, factValue F b])

  | .exp2 _ a =>
      Succeeds (ex2E true (factValue F a))

  | .expSelect _ a b p =>
      Succeeds (selectFloat (factValue F a) (factValue F b) (factValue F p))

  | .expPairAdd _ a b =>
      Succeeds (exponentPairAdd (factValue F a) (factValue F b))

  | .entry e => Succeeds (e.outcome (factValue F))

private def ScoreStep.outputs (F : Facts) : ScoreStep → Facts
  | .unpack lo hi r => [(lo, (splitValue 64 (factValue F r)).1),
      (hi, (splitValue 64 (factValue F r)).2)]
  | .max2 d a b => [(d, valOrZero (maxE [factValue F a, factValue F b]))]
  | .max3 d a b c => [(d, valOrZero (maxE [factValue F a, factValue F b, factValue F c]))]
  | .test k d a => [(d, valOrZero (compareWords k.cmp .s (factValue F a) (immWord k.threshold)))]
  | .mask d a p => [(d, valOrZero (maskScore (factValue F a) (factValue F p)))]
  | .pack d lo hi => [(d, joinValue (factValue F lo) (factValue F hi))]
  | .add d a b => [(d, valOrZero (addColumns (factValue F a) (factValue F b)))]
  | .sub d a b => [(d, valOrZero (subColumns (factValue F a) (factValue F b)))]
  | .unpackBf lo hi r => [(lo, (splitValue 32 (factValue F r)).1),
      (hi, (splitValue 32 (factValue F r)).2)]
  | .widenBf d r => [(d, valOrZero (widenBias (factValue F r)))]
  | .fmaPair d a b c =>
    [(d, okVal (.bits 64 0) (biasFma (factValue F a) (factValue F b) (factValue F c)))]
  | .addTail d a => [(d, valOrZero (addColumns (factValue F a) (immWord 127)))]
  | .compareTail d a b => [(d, valOrZero (compareWords .le .s (factValue F a) (factValue F b)))]
  | .narrow d r => [(d, valOrZero (narrowIndex (factValue F r)))]
  | .probability d a b => [(d, valOrZero (Step.bf2E (factValue F a) (factValue F b)))]

  | .expFma d a b c =>
      let v := floatE (fmaI .rn false) [factValue F a, factValue F b, factValue F c]
      [(d, okVal (.bits 32 0) v)]

  | .expMul d a b => [(d, okVal (.bits 32 0) (exponentMul (factValue F a) (factValue F b)))]

  | .expAdd d a b => [(d, okVal (.bits 32 0) (floatE (addI false) [factValue F a, factValue F b]))]

  | .exp2 d a => [(d, okVal (.bits 32 0) (ex2E true (factValue F a)))]

  | .expSelect d a b p =>
      [(d, okVal (.bits 32 0) (selectFloat (factValue F a) (factValue F b) (factValue F p)))]

  | .expPairAdd d a b => [(d, okVal (.bits 32 0) (exponentPairAdd (factValue F a) (factValue F b)))]

  | .entry e => [(e.dst, valOrZero (e.outcome (factValue F)))]

private theorem ScoreStep.local_op (m : ScoreStep) : m.op.isLocal = true := by
  cases m <;> try rfl
  case entry e => cases e <;> rfl

private theorem ScoreStep.output_keys (m : ScoreStep) (F : Facts) :
    (m.outputs F).map Prod.fst = m.writes := by
  cases m <;> rfl

private theorem knownValue {R : Nat → Option Value} {F : Facts} (h : Holds R F)
    {r : Nat} (hr : r ∈ F.map Prod.fst) : R r = some (factValue F r) := by
  induction F with
  | nil => cases hr
  | cons x F ih =>
    obtain ⟨q, v⟩ := x
    simp only [List.map_cons, List.mem_cons] at hr
    by_cases e : r = q
    · subst r
      simpa only [factValue, List.lookup, beq_self_eq_true, Option.getD_some] using h.1
    · rw [factValue, List.lookup, beq_false_of_ne e]
      exact ih h.2 (hr.resolve_left e)

private theorem readKnown {m : ScoreStep} {F : Facts}
    (hread : m.reads.all (fun r => (F.map Prod.fst).contains r) = true)
    (h : Holds t.regs F) {r : Nat} (hr : r ∈ m.reads) :
    t.regs r = some (factValue F r) :=
  knownValue h (List.contains_iff_mem.mp (List.all_eq_true.mp hread _ hr))

private def writeOutputs (t : TState) (F : Facts) : TState :=
  F.foldl (fun u (r, v) => setReg u r v) t

private def ScoreStep.keep (m : ScoreStep) (F : Facts) : Facts :=
  F.filter (fun p => !m.writes.contains p.1)

private theorem holdsFilter {R : Nat → Option Value} {F : Facts}
    (h : Holds R F) (p : (Nat × Value) → Bool) : Holds R (F.filter p) := by
  induction F with
  | nil => trivial
  | cons v F ih =>
    simp only [List.filter_cons]
    split
    · exact ⟨h.1, ih h.2⟩
    · exact ih h.2

private theorem ScoreStep.result {m : ScoreStep} {F : Facts} (hw : m.writes.Nodup)
    (hF : Holds t.regs F) :
    Holds (writeOutputs t (m.outputs F)).regs (m.outputs F ++ m.keep F) := by
  have fresh : ∀ r ∈ m.writes, ((m.keep F).map Prod.fst).contains r = false := by
    intro r hr
    rw [Bool.eq_false_iff]
    intro hm
    obtain ⟨v, hv, hvr⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
    have h := (List.mem_filter.mp hv).2
    rw [hvr, List.contains_iff_mem.mpr hr] at h
    cases h
  have keep : Holds t.regs (m.keep F) := holdsFilter hF _
  cases m with
  | unpack lo hi src | unpackBf lo hi src =>
    simp only [ScoreStep.writes, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hw
    refine ⟨?_, by simp [writeOutputs, ScoreStep.outputs, setReg], ?_⟩
    · simp [writeOutputs, ScoreStep.outputs, setReg, Function.update_of_ne hw.1]
    · exact keepFacts (keepFacts keep (fresh lo (by simp [ScoreStep.writes])))
        (fresh hi (by simp [ScoreStep.writes]))
  | max2 d _ _ | max3 d _ _ _ | test _ d _ | mask d _ _ | pack d _ _
  | add d _ _ | sub d _ _ | widenBf d _ | fmaPair d _ _ _ | addTail d _
  | compareTail d _ _ | narrow d _ | probability d _ _
  | expFma d _ _ _ | expMul d _ _ | expAdd d _ _ | exp2 d _ | expSelect d _ _ _
  | expPairAdd d _ _ =>
    exact ⟨by simp [writeOutputs, ScoreStep.outputs, setReg],
      keepFacts keep (fresh d (by simp [ScoreStep.writes]))⟩

  | entry e =>
    exact ⟨by simp [writeOutputs, ScoreStep.outputs, setReg],
      keepFacts keep (fresh e.dst (by simp [ScoreStep.writes]))⟩

private theorem execAdd32 {d : Nat} {a b : Opnd} {x y : Value}
    (hp : Assumptions.emuSites.contains t.pc = false)
    (hR : (Op.int ⟨.add, .int .s 32, false, [some d], [a, b]⟩).rule = some .threadInt)
    (hVa : readValue L g t 32 a = .ok x) (hVb : readValue L g t 32 b = .ok y)
    (hBa : readBits L g t 32 a = word32 x) (hBb : readBits L g t 32 b = word32 y) :
    execLocalA Assumptions.all L g t (.int ⟨.add, .int .s 32, false, [some d], [a, b]⟩) =
      (addColumns x y).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain hp rfl]
  simp only [execLocal, hR, execInt, DType.width, hVa, hVb, hBa, hBb, pure, Except.pure,
    bind, Except.bind]
  unfold addColumns
  cases word32 x <;> cases word32 y <;>
    simp_all only [bind, Except.bind, Except.map, pure, Except.pure] <;>
    repeat' (split <;> simp_all only [])

private theorem execAddColumns {d a b : Nat} {x y : Value}
    (hp : Assumptions.emuSites.contains t.pc = false)
    (hx : t.regs a = some x) (hy : t.regs b = some y) :
    execLocalA Assumptions.all L g t (columnOp .add d a b) =
      (addColumns x y).map fun v => next (setReg t d v) :=
  execAdd32 hp rfl (by simp [readValue, readReg, hx, pure, Except.pure])
    (by simp [readValue, readReg, hy, pure, Except.pure]) (readBits_input hx) (readBits_input hy)

private theorem execSubColumns {d a b : Nat} {x y : Value}
    (hplain : Assumptions.emuSites.contains t.pc = false)
    (hx : t.regs a = some x) (hy : t.regs b = some y) :
    execLocalA Assumptions.all L g t (columnOp .sub d a b) =
      (subColumns x y).map fun v => next (setReg t d v) := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  simp only [execLocal, show (columnOp .sub d a b).rule = some .threadInt from rfl, execInt,
    DType.width, readValue, readReg, hx, pure, Except.pure, bind, Except.bind]
  rw [readBits_input hx, readBits_input hy]
  unfold subColumns
  cases word32 x <;> cases word32 y <;>
    simp_all only [bind, Except.bind, Except.map, pure, Except.pure] <;>
    repeat' (split <;> simp_all only [])

private theorem execTailAdd {d a : Nat} {x : Value}
    (hp : Assumptions.emuSites.contains t.pc = false) (ha : t.regs a = some x) :
    execLocalA Assumptions.all L g t (tailAddOp d a) =
      (addColumns x (immWord 127)).map fun v => next (setReg t d v) :=
  execAdd32 hp rfl (by simp [readValue, readReg, ha, pure, Except.pure]) rfl
    (readBits_input ha) rfl

private theorem execMask {d a p : Nat} {x y : Value}
    (hplain : Assumptions.emuSites.contains t.pc = false)
    (hx : t.regs a = some x) (hy : t.regs p = some y) :
    execLocalA Assumptions.all L g t (maskOp d a p) =
      (maskScore x y).map (fun v => next (setReg t d v)) := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  have hm : (maskOp d a p).rule = some .threadMove := rfl
  simp only [execLocal, hm, execMove, readReg, hy, maskScore, pure, Except.pure, bind, Except.bind,
    show (DType.float .f32).width = 32 from rfl]
  cases y <;> try rfl
  rename_i pick
  cases pick
  · rfl
  · by_cases h : x.bytes = 4 <;>
      simp [readValue, readReg, hx, h, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, Except.map]

private theorem execPack {d a b : Nat} {x y : Value}
    (hplain : Assumptions.emuSites.contains t.pc = false)
    (hx : t.regs a = some x) (hy : t.regs b = some y) :
    execLocalA Assumptions.all L g t (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      if x.bytes = 4 ∧ y.bytes = 4 then .ok (next (setReg t d (joinValue x y)))
      else .error .typeMismatch := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  by_cases h : x.bytes = 4 ∧ y.bytes = 4 <;>
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue, readReg,
      hx, hy, h, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem execUnpack {w lo hi r : Nat} {v : Value}
    (hplain : Assumptions.emuSites.contains t.pc = false)
    (hRule : (Op.move ⟨.unpack, .int .b w, [some lo, some hi], [.reg r]⟩).rule =
      some .threadMove) (hr : t.regs r = some v) :
    execLocalA Assumptions.all L g t
        (.move ⟨.unpack, .int .b w, [some lo, some hi], [.reg r]⟩) =
      if canUnpack w v then
        .ok (next (setReg (setReg t lo (splitValue w v).1) hi (splitValue w v).2))
      else .error .typeMismatch := by
  rw [Ref.Softmax.execLocalA_plain hplain rfl]
  exact execLocal_unpack hRule hr

/-- Unpacking a pair of probabilities places its two halves in the named registers. -/
theorem unpackProbability_tau {L : Launch} {g : Nat} {t : TState} {lo hi src : Nat}
    {v : Value} (hplain : Assumptions.emuSites.contains t.pc = false)
    (hc : kernel.code[t.pc]? =
      some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg src]⟩⟩)
    (hf : t.fault = none) (hr : t.regs src = some v)
    (hv : v.bytes = 8 ∧ (splitValue 64 v).1.bytes = 4 ∧ (splitValue 64 v).2.bytes = 4) :
    Tau kernel Assumptions.all L g t
      (next (setReg (setReg t lo (splitValue 64 v).1) hi (splitValue 64 v).2)) := by
  apply out_tau hf hc rfl rfl
  rw [execUnpack hplain rfl hr]
  exact ite_eq_left hv

private theorem outcome_write {e : Exec Value} {fallback : Value} {d : Nat} {op : Op} {xs : Facts}
    (h : execLocalA Assumptions.all L g t op = e.map (fun v => next (setReg t d v)))
    (hxs : xs = [(d, okVal fallback e)]) :
    (Succeeds e → execLocalA Assumptions.all L g t op = .ok (next (writeOutputs t xs))) ∧
    (¬ Succeeds e → ∃ f, execLocalA Assumptions.all L g t op = .error f) := by
  subst xs
  rw [h]
  cases e with
  | ok v => exact ⟨fun _ => rfl, fun hn => (hn ⟨v, rfl⟩).elim⟩
  | error f =>
    refine ⟨?_, fun _ => ⟨f, rfl⟩⟩
    rintro ⟨v, hv⟩
    cases hv

private theorem EntryStep.exec {e : EntryStep} {R : Nat → Value}
    (hpc : e.pcOk t.pc = true) (hplain : Assumptions.emuSites.contains t.pc = false)
    (hr : ∀ r ∈ e.reads, t.regs r = some (R r)) :
    execLocalA Assumptions.all L g t e.op =
      (e.outcome R).map fun v => next (setReg t e.dst v) := by
  cases e with
  | binaryReg k d a b =>
    have ha := hr a (by simp [EntryStep.reads])
    have hb := hr b (by simp [EntryStep.reads])
    exact exec_EntryBin hplain ha (readEntryWord hb)
  | binaryImm k d a n =>
    have ha := hr a (by simp [EntryStep.reads])
    exact exec_EntryBin hplain ha entryBitsImm
  | compareReg c k d a b =>
    have ha := hr a (by simp [EntryStep.reads])
    have hb := hr b (by simp [EntryStep.reads])
    exact execCompare hplain (of_decide_eq_true hpc) (readBits_input ha) (readBits_input hb)
  | compareImm c k d a n =>
    have ha := hr a (by simp [EntryStep.reads])
    exact execCompare hplain (of_decide_eq_true hpc) (readBits_input ha) entryBitsImm
  | andPred d a b =>
    have ha := hr a (by simp [EntryStep.reads])
    have hb := hr b (by simp [EntryStep.reads])
    exact execAnd hplain ha hb
  | sub16 d a b =>
    have ha := hr a (by simp [EntryStep.reads])
    have hb := hr b (by simp [EntryStep.reads])
    exact exec_sub16 hplain ha hb
  | addImm d a n =>
    have ha := hr a (by simp [EntryStep.reads])
    exact execAdd32 hplain rfl (Step.readValue_reg ha) rfl (readBits_input ha) entryBitsImm
  | cvt dw sw d a =>
    have ha := hr a (by simp [EntryStep.reads])
    exact exec_entryCvt hplain ha (of_decide_eq_true hpc)
  | movImm d b =>
    exact exec_entryMoveImm hplain
  | divExact d a b =>
    have ha := hr a (by simp [EntryStep.reads])
    have hb := hr b (by simp [EntryStep.reads])
    exact exec_entryDiv hplain (by simpa [EntryStep.pcOk] using hpc) ha hb
  | negExact d a =>
    have ha := hr a (by simp [EntryStep.reads])
    exact exec_entryNeg hplain (by simpa [EntryStep.pcOk] using hpc)
      (Step.readValue_reg ha) (Step.readERealOpnd_reg ha)
  | mulLiteral d a b =>
    have ha := hr a (by simp [EntryStep.reads])
    exact exec_entryMul hplain (by simpa [EntryStep.pcOk] using hpc) ha

private def ScoreStep.pcOk (pc : Nat) : ScoreStep → Bool
  | .entry e => e.pcOk pc
  | .pack .. | .add .. | .sub .. => true
  | _ => decide (949 ≤ pc)

private theorem scoreNoExpansion (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234) :
    Assumptions.emuSites.contains t.pc = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [List.contains_iff_mem, Assumptions.emuSites, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, he⟩ := h
  omega

private theorem ScoreStep.exec {m : ScoreStep} {F : Facts} (hq : m.pcOk t.pc = true)
    (hhi : t.pc < 1913 ∨ 2089 ≤ t.pc ∧ t.pc < 2234)
    (hR : m.reads.all (fun r => (F.map Prod.fst).contains r) = true)
    (hF : Holds t.regs F) :
    (m.accepts F →
      execLocalA Assumptions.all L g t m.op = .ok (next (writeOutputs t (m.outputs F)))) ∧
    (¬ m.accepts F → ∃ f, execLocalA Assumptions.all L g t m.op = .error f) := by
  have hplain := scoreNoExpansion hhi
  cases m with
  | unpack lo hi r =>
    have hr := readKnown hR hF (r := r) (by simp [ScoreStep.reads])
    rw [ScoreStep.op, execUnpack (hplain) rfl hr, ScoreStep.accepts]
    exact ⟨fun hu => by rw [ite_eq_left hu]; rfl,
      fun hu => ⟨.typeMismatch, by rw [ite_eq_right hu]⟩⟩
  | max2 d a b =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (execMax2 hlo hhi ha hb) rfl
  | max3 d a b c =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    have hc := readKnown hR hF (r := c) (by simp [ScoreStep.reads])
    exact outcome_write (execMax3 hlo hhi ha hb hc) rfl

  | test k d a =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    exact outcome_write
      (execCompare (hplain) (by cases k <;> rfl) (readBits_input ha)
        rfl) rfl
  | mask d a p =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hp := readKnown hR hF (r := p) (by simp [ScoreStep.reads])
    exact outcome_write (execMask (hplain) ha hp) rfl
  | pack d a b =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    rw [ScoreStep.op, execPack (hplain) ha hb, ScoreStep.accepts]
    exact ⟨fun h => by rw [ite_eq_left h]; rfl,
      fun h => ⟨.typeMismatch, by rw [ite_eq_right h]⟩⟩

  | add d a b =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (execAddColumns (hplain) ha hb) rfl
  | sub d a b =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (execSubColumns (hplain) ha hb) rfl

  | unpackBf lo hi r =>
    have hr := readKnown hR hF (r := r) (by simp [ScoreStep.reads])
    rw [ScoreStep.op, execUnpack (hplain) rfl hr, ScoreStep.accepts]
    exact ⟨fun hu => by rw [ite_eq_left hu]; rfl,
      fun hu => ⟨.typeMismatch, by rw [ite_eq_right hu]⟩⟩
  | widenBf d r =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have hr := readKnown hR hF (r := r) (by simp [ScoreStep.reads])
    exact outcome_write (execWidenBias hlo hhi hr) rfl
  | fmaPair d a b c =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    have hc := readKnown hR hF (r := c) (by simp [ScoreStep.reads])
    exact outcome_write (fallback := .bits 64 0) (execBiasFma hlo hhi ha hb hc) rfl
  | addTail d a =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    exact outcome_write (execTailAdd (hplain) ha) rfl
  | compareTail d a b =>
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (execCompare (hplain) rfl
      (readBits_input ha) (readBits_input hb)) rfl
  | narrow d r =>
    have hr := readKnown hR hF (r := r) (by simp [ScoreStep.reads])
    exact outcome_write (execNarrowIndex (hplain) hr) rfl

  | probability d a b =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (execProbability hlo hhi ha hb) rfl

  | expFma d a b c =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    have hc := readKnown hR hF (r := c) (by simp [ScoreStep.reads])
    exact outcome_write (exec_expFma hlo hhi ha hb hc) rfl

  | expMul d a b =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (exec_expMul hlo hhi ha hb) rfl

  | expAdd d a b =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (exec_expAdd hlo hhi ha hb) rfl

  | exp2 d a =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    exact outcome_write (exec_exp2 hlo hhi ha) rfl

  | expSelect d a b p =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    have hp := readKnown hR hF (r := p) (by simp [ScoreStep.reads])
    exact outcome_write (exec_expSelect hlo hhi ha hb hp) rfl

  | expPairAdd d a b =>
    have hlo : 949 ≤ t.pc := of_decide_eq_true hq
    have ha := readKnown hR hF (r := a) (by simp [ScoreStep.reads])
    have hb := readKnown hR hF (r := b) (by simp [ScoreStep.reads])
    exact outcome_write (exec_expPairAdd hlo hhi ha hb) rfl

  | entry e =>
    exact outcome_write
      (EntryStep.exec (R := factValue F) hq hplain (fun r hr => readKnown hR hF hr)) rfl

private def scoreCode : Nat → List ScoreStep → List (Nat × Instr)
  | _, [] => []
  | pc, m :: ms => (pc, ⟨none, m.op⟩) :: scoreCode (pc + 1) ms

private def checkScoreSteps : Nat → List Nat → List ScoreStep → Bool
  | _, _, [] => true
  | pc, ks, m :: ms =>
    m.pcOk pc && m.reads.all ks.contains && decide m.writes.Nodup &&
      checkScoreSteps (pc + 1) (m.writes ++ ks.filter (fun r => !m.writes.contains r)) ms

private def scoreCondition : Facts → List ScoreStep → Prop
  | _, [] => True
  | F, m :: ms => m.accepts F ∧ scoreCondition (m.outputs F ++ m.keep F) ms

private def scoreFinal : Facts → List ScoreStep → Facts
  | F, [] => F
  | F, m :: ms => scoreFinal (m.outputs F ++ m.keep F) ms

/-- A state before a certified window's endpoint has the values of its executed prefix. -/
private theorem scorePrefix {F : Facts} {pc : Nat} {ms : List ScoreStep} {v : TState}
    (hc : checkCodeTable kernel (scoreCode pc ms))
    (hw : checkScoreSteps pc (F.map Prod.fst) ms = true)
    (hlo : 574 ≤ pc)
    (hhi : pc + ms.length ≤ 1913 ∨ 2089 ≤ pc ∧ pc + ms.length ≤ 2234)
    (ht : At t pc F) (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t v)
    (hstop : ∀ u, At u (pc + ms.length) (scoreFinal F ms) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v → pc + ms.length ≤ v.pc)
    (hv : v.pc < pc + ms.length) :
    ∃ j < ms.length, At v (pc + j) (scoreFinal F (ms.take j)) := by
  induction ms generalizing F pc t with
  | nil =>
    exact (Nat.not_le_of_gt hv (hstop t ht hr)).elim
  | cons m ms ih =>
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨u, htu, huv⟩
    · exact ⟨0, by simp, ht⟩
    simp only [checkScoreSteps, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hm, hread⟩, hd⟩, hnext⟩ := hw
    obtain ⟨hpc, hsub, hacc, hft, hF⟩ := ht
    have hCode : kernel.code[t.pc]? = some ⟨none, m.op⟩ := by
      rw [hpc]
      exact codeTable_getElem? hc (by simp [scoreCode])
    have hCodeNext : checkCodeTable kernel (scoreCode (pc + 1) ms) := by
      simp only [checkCodeTable, scoreCode, List.map_cons, List.cons.injEq] at hc
      exact hc.2
    have he := m.exec (L := L) (g := g) (by rwa [hpc])
      (by simp only [List.length_cons] at hhi; omega) hread hF
    have ha : m.accepts F := by
      by_contra hn
      obtain ⟨f, hef⟩ := he.2 hn
      unfold Tau at htu
      rw [out_ub hft hCode rfl m.local_op hef] at htu
      cases htu
    obtain rfl := Core.tau_det htu (out_tau hft hCode rfl m.local_op (he.1 ha))
    let G := m.outputs F ++ m.keep F
    have hu : At (next (writeOutputs t (m.outputs F))) (pc + 1) G := by
      refine ⟨?_, ?_, ?_, ?_, m.result hd hF⟩
      all_goals cases m <;> simpa [writeOutputs, ScoreStep.outputs, next, setReg]
    have hsize : pc + 1 + ms.length ≤ 1913 ∨
        2089 ≤ pc + 1 ∧ pc + 1 + ms.length ≤ 2234 := by
      simp only [List.length_cons] at hhi
      omega
    have hnext' : checkScoreSteps (pc + 1) (G.map Prod.fst) ms = true := by
      simpa only [G, List.map_append, ScoreStep.output_keys, ScoreStep.keep, List.filter_map,
        Function.comp_def] using hnext
    have hstop' : ∀ u, At u (pc + 1 + ms.length) (scoreFinal G ms) →
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v →
        pc + 1 + ms.length ≤ v.pc := by
      intro u hu hreach
      simpa only [Nat.add_assoc, Nat.add_comm 1, List.length_cons] using
        hstop u (by simpa only [Nat.add_assoc, Nat.add_comm 1, List.length_cons, scoreFinal, G]
          using hu) hreach
    obtain ⟨j, hj, hav⟩ := ih hCodeNext hnext' (by omega) hsize hu huv hstop'
      (by simp only [List.length_cons] at hv; omega)
    exact ⟨j + 1, by simp only [List.length_cons]; omega, by
      simpa only [List.take_succ_cons, scoreFinal, Nat.add_assoc, Nat.add_comm 1, G] using hav⟩

private abbrev WindowPath (L : Launch) (g n pc : Nat) (F G : Facts) (C : Prop) : Prop :=
  ∀ t, At t pc F → ∀ t',
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' → pc + n ≤ t'.pc →
    C ∧ ∃ u, Core.run kernel Assumptions.all L g n t = some u ∧ At u (pc + n) G ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t'

private theorem scoreRun {F : Facts} {pc : Nat} {ms : List ScoreStep}
    (hc : checkCodeTable kernel (scoreCode pc ms))
    (hw : checkScoreSteps pc (F.map Prod.fst) ms = true)
    (hlo : 574 ≤ pc)
    (hhi : pc + ms.length ≤ 1913 ∨ 2089 ≤ pc ∧ pc + ms.length ≤ 2234) (ht : At t pc F) :
    (scoreCondition F ms →
      ∃ u, Core.run kernel Assumptions.all L g ms.length t = some u ∧
        At u (pc + ms.length) (scoreFinal F ms)) ∧
    (¬ scoreCondition F ms →
      Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) ∧
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' →
      pc + ms.length ≤ t'.pc →
      scoreCondition F ms ∧ ∃ u, Core.run kernel Assumptions.all L g ms.length t = some u ∧
        At u (pc + ms.length) (scoreFinal F ms) ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') := by
  induction ms generalizing F pc t with
  | nil =>
    exact ⟨fun _ => ⟨t, rfl, ht⟩, fun h => (h trivial).elim,
      fun _ hr _ => ⟨trivial, t, rfl, ht, hr⟩⟩
  | cons m ms ih =>
    simp only [checkScoreSteps, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hm, hr⟩, hd⟩, hnext⟩ := hw
    obtain ⟨hpc, hsub, hacc, hft, hF⟩ := ht
    have hCode : kernel.code[t.pc]? = some ⟨none, m.op⟩ := by
      rw [hpc]
      exact codeTable_getElem? hc (by simp [scoreCode])
    have hCodeNext : checkCodeTable kernel (scoreCode (pc + 1) ms) := by
      simp only [checkCodeTable, scoreCode, List.map_cons, List.cons.injEq] at hc
      exact hc.2
    have he := m.exec (L := L) (g := g) (by rwa [hpc])
      (by simp only [List.length_cons] at hhi; omega) hr hF
    let u := next (writeOutputs t (m.outputs F))
    have hat : At u (pc + 1) (m.outputs F ++ m.keep F) := by
      refine ⟨?_, ?_, ?_, ?_, m.result hd hF⟩
      all_goals cases m <;> simpa [u, writeOutputs, ScoreStep.outputs, next, setReg]
    have hsize : pc + 1 + ms.length ≤ 1913 ∨
        2089 ≤ pc + 1 ∧ pc + 1 + ms.length ≤ 2234 := by
      simp only [List.length_cons] at hhi
      omega
    have hnext' : checkScoreSteps (pc + 1) ((m.outputs F ++ m.keep F).map Prod.fst) ms = true := by
      simpa only [List.map_append, ScoreStep.output_keys, ScoreStep.keep, List.filter_map,
        Function.comp_def] using hnext
    have rest := ih hCodeNext hnext' (by omega) hsize hat
    have step (h : m.accepts F) : Tau kernel Assumptions.all L g t u :=
      out_tau hft hCode rfl m.local_op (he.1 h)
    have run1 (h : m.accepts F) : Core.run kernel Assumptions.all L g 1 t = some u := by
      simp only [Core.run, Core.tauStep_iff.mpr (step h), Option.bind_some]
    constructor
    · rintro ⟨h, hs⟩
      obtain ⟨x, hx, hx'⟩ := rest.1 hs
      refine ⟨x, ?_, ?_⟩
      · simpa only [List.length_cons, Nat.add_comm 1] using Core.run_comp (run1 h) hx
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1, scoreFinal] using hx'
    · constructor
      · intro h
        by_cases hs : m.accepts F
        · obtain ⟨w, f, hr, hu⟩ := rest.2.1 fun hh => h ⟨hs, hh⟩
          exact ⟨w, f, .head (step hs) hr, hu⟩
        · obtain ⟨f, hef⟩ := he.2 hs
          exact Machine.dead_of_ub (out_ub hft hCode rfl m.local_op hef)
      · intro t' hr hb
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, ht, hc⟩
        · simp only [List.length_cons] at hb
          omega
        have hs : m.accepts F := by
          by_contra hn
          obtain ⟨f, hef⟩ := he.2 hn
          have hu := out_ub hft hCode rfl m.local_op hef
          change out kernel Assumptions.all L g t = .tau c at ht
          rw [hu] at ht
          cases ht
        have e : c = u := tau_det ht (step hs)
        rw [e] at hc
        obtain ⟨ok, w, hrun, hw, hwt⟩ := rest.2.2 t' hc (by
          simp only [List.length_cons] at hb
          omega)
        refine ⟨⟨hs, ok⟩, w, ?_, ?_, hwt⟩
        · simpa only [List.length_cons, Nat.add_comm 1] using Core.run_comp (run1 hs) hrun
        · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1, scoreFinal] using hw

private theorem scoreCode_cons {pc : Nat} {m : ScoreStep} {ms : List ScoreStep}
    (h : kernel.code[pc]? = some ⟨none, m.op⟩)
    (ht : checkCodeTable kernel (scoreCode (pc + 1) ms)) :
    checkCodeTable kernel (scoreCode pc (m :: ms)) := by
  simp only [checkCodeTable, scoreCode, List.map_cons, List.cons.injEq]
  exact ⟨h, ht⟩

private theorem chooseFacts {F G : Facts} {R : Nat → Option Value} (hF : Holds R F)
    (hG : (G.map Prod.fst).all (fun r => (F.map Prod.fst).contains r) = true)
    (hval : (G.map Prod.fst).map (fun r => (r, factValue F r)) = G) :
    Holds R G := by
  rw [← hval]
  generalize G.map Prod.fst = rs at hG ⊢
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.contains_iff_mem] at hG
    exact ⟨knownValue hF hG.1, ih (by simpa using hG.2)⟩

private theorem scorePiece {F G : Facts} {pc : Nat} {ms : List ScoreStep}
    (hc : checkCodeTable kernel (scoreCode pc ms))
    (hw : checkScoreSteps pc (F.map Prod.fst) ms = true)
    (hlo : 574 ≤ pc)
    (hhi : pc + ms.length ≤ 1913 ∨ 2089 ≤ pc ∧ pc + ms.length ≤ 2234)
    (hG : (G.map Prod.fst).all (fun r => ((scoreFinal F ms).map Prod.fst).contains r) = true)
    (hval : (G.map Prod.fst).map (fun r => (r, factValue (scoreFinal F ms) r)) = G) :
    WindowRun L g ms.length pc F G (scoreCondition F ms) := by
  intro t ht
  have h := scoreRun (L := L) (g := g) hc hw hlo hhi ht
  refine ⟨?_, h.2.1⟩
  intro hcond
  obtain ⟨u, hr, hp, hs, ha, hf, hF⟩ := h.1 hcond
  exact ⟨u, hr, hp, hs, ha, hf, chooseFacts hF hG hval⟩

private theorem scorePiecePath {F G : Facts} {pc : Nat} {ms : List ScoreStep}
    (hc : checkCodeTable kernel (scoreCode pc ms))
    (hw : checkScoreSteps pc (F.map Prod.fst) ms = true)
    (hlo : 574 ≤ pc)
    (hhi : pc + ms.length ≤ 1913 ∨ 2089 ≤ pc ∧ pc + ms.length ≤ 2234)
    (hG : (G.map Prod.fst).all (fun r => ((scoreFinal F ms).map Prod.fst).contains r) = true)
    (hval : (G.map Prod.fst).map (fun r => (r, factValue (scoreFinal F ms) r)) = G) :
    WindowPath L g ms.length pc F G (scoreCondition F ms) := by
  intro t ht t' hr hp
  obtain ⟨ok, u, hrun, ⟨hpc, hsub, hacc, hft, hF⟩, htail⟩ :=
    (scoreRun (L := L) (g := g) hc hw hlo hhi ht).2.2 t' hr hp
  exact ⟨ok, u, hrun, ⟨hpc, hsub, hacc, hft, chooseFacts hF hG hval⟩, htail⟩

private theorem windowPath_comp {m n pc : Nat} {F G H : Facts} {C D : Prop}
    (p : WindowPath L g m pc F G C) (q : WindowPath L g n (pc + m) G H D) :
    WindowPath L g (m + n) pc F H (C ∧ D) := by
  intro t ht t' hr hp
  obtain ⟨hC, u, hrun, hu, hut'⟩ := p t ht t' hr (by omega)
  obtain ⟨hD, v, hrun', hv, hvt'⟩ := q u hu t' hut' (by omega)
  refine ⟨⟨hC, hD⟩, v, Core.run_comp hrun hrun', ?_, hvt'⟩
  simpa only [Nat.add_assoc] using hv

/-! ## Values at the window checkpoints -/

@[expose] def w1m_v1764_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2447)).1
@[expose] def w1m_v1764_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2447)).2
@[expose] def w1m_v1765_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2448)).1
@[expose] def w1m_v1765_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2448)).2
@[expose] def w1m_v1766 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1765_0 V, w1m_v1765_1 V])
@[expose] def w1m_v1767_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2449)).1
@[expose] def w1m_v1767_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2449)).2
@[expose] def w1m_v1768_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2450)).1
@[expose] def w1m_v1768_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2450)).2
@[expose] def w1m_v1769 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1768_0 V, w1m_v1768_1 V])
@[expose] def w1m_v1770_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2451)).1
@[expose] def w1m_v1770_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2451)).2
@[expose] def w1m_v1771 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1770_0 V, w1m_v1770_1 V])
@[expose] def w1m_v1772_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2452)).1
@[expose] def w1m_v1772_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2452)).2
@[expose] def w1m_v1773 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1772_0 V, w1m_v1772_1 V])
@[expose] def w1m_v1774_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2453)).1
@[expose] def w1m_v1774_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2453)).2
@[expose] def w1m_v1775_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2454)).1
@[expose] def w1m_v1775_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2454)).2
@[expose] def w1m_v1776 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1775_0 V, w1m_v1775_1 V])
@[expose] def w1m_v1777_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2455)).1
@[expose] def w1m_v1777_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2455)).2
@[expose] def w1m_v1778_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2456)).1
@[expose] def w1m_v1778_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2456)).2
@[expose] def w1m_v1779 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1778_0 V, w1m_v1778_1 V])
@[expose] def w1m_v1780_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2457)).1
@[expose] def w1m_v1780_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2457)).2
@[expose] def w1m_v1781_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2458)).1
@[expose] def w1m_v1781_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2458)).2
@[expose] def w1m_v1782 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1781_0 V, w1m_v1781_1 V])
@[expose] def w1m_v1783_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2459)).1
@[expose] def w1m_v1783_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2459)).2
@[expose] def w1m_v1784 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1783_0 V, w1m_v1783_1 V])
@[expose] def w1m_v1785_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2460)).1
@[expose] def w1m_v1785_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2460)).2
@[expose] def w1m_v1786 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1785_0 V, w1m_v1785_1 V])
@[expose] def w1m_v1787_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2461)).1
@[expose] def w1m_v1787_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2461)).2
@[expose] def w1m_v1788_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2462)).1
@[expose] def w1m_v1788_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2462)).2
@[expose] def w1m_v1789 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1788_0 V, w1m_v1788_1 V])
@[expose] def w1m_v1790_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2463)).1
@[expose] def w1m_v1790_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2463)).2
@[expose] def w1m_v1791 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1790_0 V, w1m_v1790_1 V])
@[expose] def w1m_v1792_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2464)).1
@[expose] def w1m_v1792_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2464)).2
@[expose] def w1m_v1793 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1792_0 V, w1m_v1792_1 V])
@[expose] def w1m_v1794_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2465)).1
@[expose] def w1m_v1794_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2465)).2
@[expose] def w1m_v1795_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2466)).1
@[expose] def w1m_v1795_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2466)).2
@[expose] def w1m_v1796 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1795_0 V, w1m_v1795_1 V])
@[expose] def w1m_v1797_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2467)).1
@[expose] def w1m_v1797_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2467)).2
@[expose] def w1m_v1798 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1797_0 V, w1m_v1797_1 V])
@[expose] def w1m_v1799_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2468)).1
@[expose] def w1m_v1799_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2468)).2
@[expose] def w1m_v1800 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1799_0 V, w1m_v1799_1 V])
@[expose] def w1m_v1801_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2469)).1
@[expose] def w1m_v1801_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2469)).2
@[expose] def w1m_v1802_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2470)).1
@[expose] def w1m_v1802_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2470)).2
@[expose] def w1m_v1803 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1802_0 V, w1m_v1802_1 V])
@[expose] def w1m_v1804_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2471)).1
@[expose] def w1m_v1804_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2471)).2
@[expose] def w1m_v1805_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2472)).1
@[expose] def w1m_v1805_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2472)).2
@[expose] def w1m_v1806 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1805_0 V, w1m_v1805_1 V])
@[expose] def w1m_v1807_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2473)).1
@[expose] def w1m_v1807_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2473)).2
@[expose] def w1m_v1808_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2474)).1
@[expose] def w1m_v1808_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2474)).2
@[expose] def w1m_v1809 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1808_0 V, w1m_v1808_1 V])
@[expose] def w1m_v1810_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2475)).1
@[expose] def w1m_v1810_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2475)).2
@[expose] def w1m_v1811 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1810_0 V, w1m_v1810_1 V])
@[expose] def w1m_v1812_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2476)).1
@[expose] def w1m_v1812_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2476)).2
@[expose] def w1m_v1813 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1812_0 V, w1m_v1812_1 V])
@[expose] def w1m_v1814_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2477)).1
@[expose] def w1m_v1814_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2477)).2
@[expose] def w1m_v1815_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2478)).1
@[expose] def w1m_v1815_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2478)).2
@[expose] def w1m_v1816 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1815_0 V, w1m_v1815_1 V])
@[expose] def w1m_v1817 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1764_0 V, w1m_v1764_1 V, w1m_v1766 V])
@[expose] def w1m_v1818 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1767_0 V, w1m_v1767_1 V, w1m_v1769 V])
@[expose] def w1m_v1819 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1774_0 V, w1m_v1774_1 V, w1m_v1776 V])
@[expose] def w1m_v1820 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1777_0 V, w1m_v1777_1 V, w1m_v1779 V])
@[expose] def w1m_v1821 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1780_0 V, w1m_v1780_1 V, w1m_v1782 V])
@[expose] def w1m_v1822 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1787_0 V, w1m_v1787_1 V, w1m_v1789 V])
@[expose] def w1m_v1823 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1794_0 V, w1m_v1794_1 V, w1m_v1796 V])
@[expose] def w1m_v1824 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1801_0 V, w1m_v1801_1 V, w1m_v1803 V])
@[expose] def w1m_v1825 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1804_0 V, w1m_v1804_1 V, w1m_v1806 V])
@[expose] def w1m_v1826 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1807_0 V, w1m_v1807_1 V, w1m_v1809 V])
@[expose] def w1m_v1827 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1814_0 V, w1m_v1814_1 V, w1m_v1816 V])
@[expose] def w1m_v1828 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1771 V, w1m_v1773 V, w1m_v1819 V])
@[expose] def w1m_v1829 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1784 V, w1m_v1786 V, w1m_v1822 V])
@[expose] def w1m_v1830 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1791 V, w1m_v1793 V, w1m_v1823 V])
@[expose] def w1m_v1831 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1798 V, w1m_v1800 V, w1m_v1824 V])
@[expose] def w1m_v1832 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1811 V, w1m_v1813 V, w1m_v1827 V])
@[expose] def w1m_v1833 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1817 V, w1m_v1818 V, w1m_v1828 V])
@[expose] def w1m_v1834 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1820 V, w1m_v1821 V, w1m_v1829 V])
@[expose] def w1m_v1835 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1825 V, w1m_v1826 V, w1m_v1832 V])
@[expose] def w1m_v1836 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1830 V, w1m_v1831 V, w1m_v1835 V])
@[expose] def w1m_v1837 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (maxE [w1m_v1833 V, w1m_v1834 V, w1m_v1836 V])

/-- The facts at pc 1764. -/
@[expose] def w1m_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1796. -/
@[expose] def w1m_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1415, w1m_v1764_0 V),
  (1416, w1m_v1764_1 V),
  (1417, w1m_v1765_0 V),
  (1418, w1m_v1765_1 V),
  (1419, w1m_v1766 V),
  (1420, w1m_v1767_0 V),
  (1421, w1m_v1767_1 V),
  (1422, w1m_v1768_0 V),
  (1423, w1m_v1768_1 V),
  (1424, w1m_v1769 V),
  (1425, w1m_v1770_0 V),
  (1426, w1m_v1770_1 V),
  (1427, w1m_v1771 V),
  (1428, w1m_v1772_0 V),
  (1429, w1m_v1772_1 V),
  (1430, w1m_v1773 V),
  (1431, w1m_v1774_0 V),
  (1432, w1m_v1774_1 V),
  (1433, w1m_v1775_0 V),
  (1434, w1m_v1775_1 V),
  (1435, w1m_v1776 V),
  (1436, w1m_v1777_0 V),
  (1437, w1m_v1777_1 V),
  (1438, w1m_v1778_0 V),
  (1439, w1m_v1778_1 V),
  (1440, w1m_v1779 V),
  (1441, w1m_v1780_0 V),
  (1442, w1m_v1780_1 V),
  (1443, w1m_v1781_0 V),
  (1444, w1m_v1781_1 V),
  (1445, w1m_v1782 V),
  (1446, w1m_v1783_0 V),
  (1447, w1m_v1783_1 V),
  (1448, w1m_v1784 V),
  (1449, w1m_v1785_0 V),
  (1450, w1m_v1785_1 V),
  (1451, w1m_v1786 V),
  (1452, w1m_v1787_0 V),
  (1453, w1m_v1787_1 V),
  (1454, w1m_v1788_0 V),
  (1455, w1m_v1788_1 V),
  (1456, w1m_v1789 V),
  (1457, w1m_v1790_0 V),
  (1458, w1m_v1790_1 V),
  (1459, w1m_v1791 V),
  (1460, w1m_v1792_0 V),
  (1461, w1m_v1792_1 V),
  (1462, w1m_v1793 V),
  (1463, w1m_v1794_0 V),
  (1464, w1m_v1794_1 V),
  (1465, w1m_v1795_0 V),
  (1466, w1m_v1795_1 V),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1828. -/
@[expose] def w1m_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1415, w1m_v1764_0 V),
  (1416, w1m_v1764_1 V),
  (1417, w1m_v1765_0 V),
  (1418, w1m_v1765_1 V),
  (1420, w1m_v1767_0 V),
  (1421, w1m_v1767_1 V),
  (1422, w1m_v1768_0 V),
  (1423, w1m_v1768_1 V),
  (1425, w1m_v1770_0 V),
  (1426, w1m_v1770_1 V),
  (1427, w1m_v1771 V),
  (1428, w1m_v1772_0 V),
  (1429, w1m_v1772_1 V),
  (1430, w1m_v1773 V),
  (1431, w1m_v1774_0 V),
  (1432, w1m_v1774_1 V),
  (1433, w1m_v1775_0 V),
  (1434, w1m_v1775_1 V),
  (1436, w1m_v1777_0 V),
  (1437, w1m_v1777_1 V),
  (1438, w1m_v1778_0 V),
  (1439, w1m_v1778_1 V),
  (1441, w1m_v1780_0 V),
  (1442, w1m_v1780_1 V),
  (1443, w1m_v1781_0 V),
  (1444, w1m_v1781_1 V),
  (1446, w1m_v1783_0 V),
  (1447, w1m_v1783_1 V),
  (1448, w1m_v1784 V),
  (1449, w1m_v1785_0 V),
  (1450, w1m_v1785_1 V),
  (1451, w1m_v1786 V),
  (1452, w1m_v1787_0 V),
  (1453, w1m_v1787_1 V),
  (1454, w1m_v1788_0 V),
  (1455, w1m_v1788_1 V),
  (1457, w1m_v1790_0 V),
  (1458, w1m_v1790_1 V),
  (1459, w1m_v1791 V),
  (1460, w1m_v1792_0 V),
  (1461, w1m_v1792_1 V),
  (1462, w1m_v1793 V),
  (1463, w1m_v1794_0 V),
  (1464, w1m_v1794_1 V),
  (1465, w1m_v1795_0 V),
  (1466, w1m_v1795_1 V),
  (1468, w1m_v1797_0 V),
  (1469, w1m_v1797_1 V),
  (1470, w1m_v1798 V),
  (1471, w1m_v1799_0 V),
  (1472, w1m_v1799_1 V),
  (1473, w1m_v1800 V),
  (1474, w1m_v1801_0 V),
  (1475, w1m_v1801_1 V),
  (1476, w1m_v1802_0 V),
  (1477, w1m_v1802_1 V),
  (1479, w1m_v1804_0 V),
  (1480, w1m_v1804_1 V),
  (1481, w1m_v1805_0 V),
  (1482, w1m_v1805_1 V),
  (1484, w1m_v1807_0 V),
  (1485, w1m_v1807_1 V),
  (1486, w1m_v1808_0 V),
  (1487, w1m_v1808_1 V),
  (1489, w1m_v1810_0 V),
  (1490, w1m_v1810_1 V),
  (1491, w1m_v1811 V),
  (1492, w1m_v1812_0 V),
  (1493, w1m_v1812_1 V),
  (1494, w1m_v1813 V),
  (1495, w1m_v1814_0 V),
  (1496, w1m_v1814_1 V),
  (1497, w1m_v1815_0 V),
  (1498, w1m_v1815_1 V),
  (1500, w1m_v1817 V),
  (1501, w1m_v1818 V),
  (1502, w1m_v1819 V),
  (1503, w1m_v1820 V),
  (1504, w1m_v1821 V),
  (1505, w1m_v1822 V),
  (1506, w1m_v1823 V),
  (1507, w1m_v1824 V),
  (1508, w1m_v1825 V),
  (1509, w1m_v1826 V),
  (1510, w1m_v1827 V)
]

/-- The facts at pc 1838. -/
@[expose] def w1m_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (1415, w1m_v1764_0 V),
  (1416, w1m_v1764_1 V),
  (1417, w1m_v1765_0 V),
  (1418, w1m_v1765_1 V),
  (1420, w1m_v1767_0 V),
  (1421, w1m_v1767_1 V),
  (1422, w1m_v1768_0 V),
  (1423, w1m_v1768_1 V),
  (1425, w1m_v1770_0 V),
  (1426, w1m_v1770_1 V),
  (1428, w1m_v1772_0 V),
  (1429, w1m_v1772_1 V),
  (1431, w1m_v1774_0 V),
  (1432, w1m_v1774_1 V),
  (1433, w1m_v1775_0 V),
  (1434, w1m_v1775_1 V),
  (1436, w1m_v1777_0 V),
  (1437, w1m_v1777_1 V),
  (1438, w1m_v1778_0 V),
  (1439, w1m_v1778_1 V),
  (1441, w1m_v1780_0 V),
  (1442, w1m_v1780_1 V),
  (1443, w1m_v1781_0 V),
  (1444, w1m_v1781_1 V),
  (1446, w1m_v1783_0 V),
  (1447, w1m_v1783_1 V),
  (1449, w1m_v1785_0 V),
  (1450, w1m_v1785_1 V),
  (1452, w1m_v1787_0 V),
  (1453, w1m_v1787_1 V),
  (1454, w1m_v1788_0 V),
  (1455, w1m_v1788_1 V),
  (1457, w1m_v1790_0 V),
  (1458, w1m_v1790_1 V),
  (1460, w1m_v1792_0 V),
  (1461, w1m_v1792_1 V),
  (1463, w1m_v1794_0 V),
  (1464, w1m_v1794_1 V),
  (1465, w1m_v1795_0 V),
  (1466, w1m_v1795_1 V),
  (1468, w1m_v1797_0 V),
  (1469, w1m_v1797_1 V),
  (1471, w1m_v1799_0 V),
  (1472, w1m_v1799_1 V),
  (1474, w1m_v1801_0 V),
  (1475, w1m_v1801_1 V),
  (1476, w1m_v1802_0 V),
  (1477, w1m_v1802_1 V),
  (1479, w1m_v1804_0 V),
  (1480, w1m_v1804_1 V),
  (1481, w1m_v1805_0 V),
  (1482, w1m_v1805_1 V),
  (1484, w1m_v1807_0 V),
  (1485, w1m_v1807_1 V),
  (1486, w1m_v1808_0 V),
  (1487, w1m_v1808_1 V),
  (1489, w1m_v1810_0 V),
  (1490, w1m_v1810_1 V),
  (1492, w1m_v1812_0 V),
  (1493, w1m_v1812_1 V),
  (1495, w1m_v1814_0 V),
  (1496, w1m_v1814_1 V),
  (1497, w1m_v1815_0 V),
  (1498, w1m_v1815_1 V),
  (1520, w1m_v1837 V)
]

private def maximumSteps0 : List ScoreStep := [
  .unpack 1415 1416 2447,
  .unpack 1417 1418 2448,
  .max2 1419 1417 1418,
  .unpack 1420 1421 2449,
  .unpack 1422 1423 2450,
  .max2 1424 1422 1423,
  .unpack 1425 1426 2451,
  .max2 1427 1425 1426,
  .unpack 1428 1429 2452,
  .max2 1430 1428 1429,
  .unpack 1431 1432 2453,
  .unpack 1433 1434 2454,
  .max2 1435 1433 1434,
  .unpack 1436 1437 2455,
  .unpack 1438 1439 2456,
  .max2 1440 1438 1439,
  .unpack 1441 1442 2457,
  .unpack 1443 1444 2458,
  .max2 1445 1443 1444,
  .unpack 1446 1447 2459,
  .max2 1448 1446 1447,
  .unpack 1449 1450 2460,
  .max2 1451 1449 1450,
  .unpack 1452 1453 2461,
  .unpack 1454 1455 2462,
  .max2 1456 1454 1455,
  .unpack 1457 1458 2463,
  .max2 1459 1457 1458,
  .unpack 1460 1461 2464,
  .max2 1462 1460 1461,
  .unpack 1463 1464 2465,
  .unpack 1465 1466 2466
]

private theorem maximumCode0 : checkCodeTable kernel (scoreCode 1764 maximumSteps0) := by
  refine
    scoreCode_cons (code_at% 1764) (scoreCode_cons (code_at% 1765)
      (scoreCode_cons (code_at% 1766) (scoreCode_cons (code_at% 1767)
      (scoreCode_cons (code_at% 1768) (scoreCode_cons (code_at% 1769)
      (scoreCode_cons (code_at% 1770) (scoreCode_cons (code_at% 1771)
      (scoreCode_cons (code_at% 1772) (scoreCode_cons (code_at% 1773)
      (scoreCode_cons (code_at% 1774) (scoreCode_cons (code_at% 1775)
      (scoreCode_cons (code_at% 1776) (scoreCode_cons (code_at% 1777)
      (scoreCode_cons (code_at% 1778) (scoreCode_cons (code_at% 1779)
      (scoreCode_cons (code_at% 1780) (scoreCode_cons (code_at% 1781)
      (scoreCode_cons (code_at% 1782) (scoreCode_cons (code_at% 1783)
      (scoreCode_cons (code_at% 1784) (scoreCode_cons (code_at% 1785)
      (scoreCode_cons (code_at% 1786) (scoreCode_cons (code_at% 1787)
      (scoreCode_cons (code_at% 1788) (scoreCode_cons (code_at% 1789)
      (scoreCode_cons (code_at% 1790) (scoreCode_cons (code_at% 1791)
      (scoreCode_cons (code_at% 1792) (scoreCode_cons (code_at% 1793)
      (scoreCode_cons (code_at% 1794) (scoreCode_cons (code_at% 1795)
        rfl)))))))))))))))))))))))))))))))

private theorem maximumPiece0 (V : Nat → Value) :
    WindowRun L g 32 1764 (w1m_facts0 V) (w1m_facts1 V)
      (scoreCondition (w1m_facts0 V) maximumSteps0) :=
  scorePiece maximumCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def maximumSteps1 : List ScoreStep := [
  .max2 1467 1465 1466,
  .unpack 1468 1469 2467,
  .max2 1470 1468 1469,
  .unpack 1471 1472 2468,
  .max2 1473 1471 1472,
  .unpack 1474 1475 2469,
  .unpack 1476 1477 2470,
  .max2 1478 1476 1477,
  .unpack 1479 1480 2471,
  .unpack 1481 1482 2472,
  .max2 1483 1481 1482,
  .unpack 1484 1485 2473,
  .unpack 1486 1487 2474,
  .max2 1488 1486 1487,
  .unpack 1489 1490 2475,
  .max2 1491 1489 1490,
  .unpack 1492 1493 2476,
  .max2 1494 1492 1493,
  .unpack 1495 1496 2477,
  .unpack 1497 1498 2478,
  .max2 1499 1497 1498,
  .max3 1500 1415 1416 1419,
  .max3 1501 1420 1421 1424,
  .max3 1502 1431 1432 1435,
  .max3 1503 1436 1437 1440,
  .max3 1504 1441 1442 1445,
  .max3 1505 1452 1453 1456,
  .max3 1506 1463 1464 1467,
  .max3 1507 1474 1475 1478,
  .max3 1508 1479 1480 1483,
  .max3 1509 1484 1485 1488,
  .max3 1510 1495 1496 1499
]

private theorem maximumCode1 : checkCodeTable kernel (scoreCode 1796 maximumSteps1) := by
  refine
    scoreCode_cons (code_at% 1796) (scoreCode_cons (code_at% 1797)
      (scoreCode_cons (code_at% 1798) (scoreCode_cons (code_at% 1799)
      (scoreCode_cons (code_at% 1800) (scoreCode_cons (code_at% 1801)
      (scoreCode_cons (code_at% 1802) (scoreCode_cons (code_at% 1803)
      (scoreCode_cons (code_at% 1804) (scoreCode_cons (code_at% 1805)
      (scoreCode_cons (code_at% 1806) (scoreCode_cons (code_at% 1807)
      (scoreCode_cons (code_at% 1808) (scoreCode_cons (code_at% 1809)
      (scoreCode_cons (code_at% 1810) (scoreCode_cons (code_at% 1811)
      (scoreCode_cons (code_at% 1812) (scoreCode_cons (code_at% 1813)
      (scoreCode_cons (code_at% 1814) (scoreCode_cons (code_at% 1815)
      (scoreCode_cons (code_at% 1816) (scoreCode_cons (code_at% 1817)
      (scoreCode_cons (code_at% 1818) (scoreCode_cons (code_at% 1819)
      (scoreCode_cons (code_at% 1820) (scoreCode_cons (code_at% 1821)
      (scoreCode_cons (code_at% 1822) (scoreCode_cons (code_at% 1823)
      (scoreCode_cons (code_at% 1824) (scoreCode_cons (code_at% 1825)
      (scoreCode_cons (code_at% 1826) (scoreCode_cons (code_at% 1827)
        rfl)))))))))))))))))))))))))))))))

private theorem maximumPiece1 (V : Nat → Value) :
    WindowRun L g 32 1796 (w1m_facts1 V) (w1m_facts2 V)
      (scoreCondition (w1m_facts1 V) maximumSteps1) :=
  scorePiece maximumCode1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def maximumSteps2 : List ScoreStep := [
  .max3 1511 1427 1430 1502,
  .max3 1512 1448 1451 1505,
  .max3 1513 1459 1462 1506,
  .max3 1514 1470 1473 1507,
  .max3 1515 1491 1494 1510,
  .max3 1516 1500 1501 1511,
  .max3 1517 1503 1504 1512,
  .max3 1518 1508 1509 1515,
  .max3 1519 1513 1514 1518,
  .max3 1520 1516 1517 1519
]

private theorem maximumCode2 : checkCodeTable kernel (scoreCode 1828 maximumSteps2) := by
  refine
    scoreCode_cons (code_at% 1828) (scoreCode_cons (code_at% 1829)
      (scoreCode_cons (code_at% 1830) (scoreCode_cons (code_at% 1831)
      (scoreCode_cons (code_at% 1832) (scoreCode_cons (code_at% 1833)
      (scoreCode_cons (code_at% 1834) (scoreCode_cons (code_at% 1835)
      (scoreCode_cons (code_at% 1836) (scoreCode_cons (code_at% 1837)
        rfl)))))))))

private theorem maximumPiece2 (V : Nat → Value) :
    WindowRun L g 10 1828 (w1m_facts2 V) (w1m_facts3 V)
      (scoreCondition (w1m_facts2 V) maximumSteps2) :=
  scorePiece maximumCode2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)


/-- Every split and maximum in the score window has a value. -/
def w1m_cond (V : Nat → Value) : Prop :=
  (scoreCondition (w1m_facts0 V) maximumSteps0 ∧
    scoreCondition (w1m_facts1 V) maximumSteps1) ∧
    scoreCondition (w1m_facts2 V) maximumSteps2

/-- The decoded score window either computes the checkpoint values or reaches a local fault. -/
theorem w1m_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1764 (w1m_facts0 V)) :
    (w1m_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 74 t = some u ∧ At u 1838 (w1m_facts3 V)) ∧
    (¬ w1m_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp (windowRun_comp (maximumPiece0 V) (maximumPiece1 V)) (maximumPiece2 V) t ht

/-! ## The masked score window at pcs 1600–1755 -/

@[expose] def w1c_v1600 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1066) (immWord (-1)))
@[expose] def w1c_v1601 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1065) (immWord (-1)))
@[expose] def w1c_v1602 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1062) (immWord (-1)))
@[expose] def w1c_v1603 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1061) (immWord (-1)))
@[expose] def w1c_v1604 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1058) (immWord (-1)))
@[expose] def w1c_v1605 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1057) (immWord (-1)))
@[expose] def w1c_v1606 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1054) (immWord (-1)))
@[expose] def w1c_v1607 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1053) (immWord (-1)))
@[expose] def w1c_v1608 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1050) (immWord (-1)))
@[expose] def w1c_v1609 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1049) (immWord (-1)))
@[expose] def w1c_v1610 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1046) (immWord (-1)))
@[expose] def w1c_v1611 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1045) (immWord (-1)))
@[expose] def w1c_v1612 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1042) (immWord (-1)))
@[expose] def w1c_v1613 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1041) (immWord (-1)))
@[expose] def w1c_v1614 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1038) (immWord (-1)))
@[expose] def w1c_v1615 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1037) (immWord (-1)))
@[expose] def w1c_v1616 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1034) (immWord (-1)))
@[expose] def w1c_v1617 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1033) (immWord (-1)))
@[expose] def w1c_v1618 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1030) (immWord (-1)))
@[expose] def w1c_v1619 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1029) (immWord (-1)))
@[expose] def w1c_v1620 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1026) (immWord (-1)))
@[expose] def w1c_v1621 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1025) (immWord (-1)))
@[expose] def w1c_v1622 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1022) (immWord (-1)))
@[expose] def w1c_v1623 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1021) (immWord (-1)))
@[expose] def w1c_v1624 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1018) (immWord (-1)))
@[expose] def w1c_v1625 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1015) (immWord (-1)))
@[expose] def w1c_v1626 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (V 1014) (immWord (-1)))
@[expose] def w1c_v1627 (V : Nat → Value) : Value :=
  valOrZero (compareWords .lt .s (V 1139) (immWord 0))
@[expose] def w1c_v1628_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2448)).1
@[expose] def w1c_v1628_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2448)).2
@[expose] def w1c_v1629 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1628_1 V) (w1c_v1626 V))
@[expose] def w1c_v1630 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1628_0 V) (w1c_v1625 V))
@[expose] def w1c_v1631 (V : Nat → Value) : Value :=
  joinValue (w1c_v1630 V) (w1c_v1629 V)
@[expose] def w1c_v1632_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2447)).1
@[expose] def w1c_v1632_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2447)).2
@[expose] def w1c_v1633 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1632_1 V) (w1c_v1627 V))
@[expose] def w1c_v1634 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1632_0 V) (w1c_v1624 V))
@[expose] def w1c_v1635 (V : Nat → Value) : Value :=
  joinValue (w1c_v1634 V) (w1c_v1633 V)
@[expose] def w1c_v1636_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2449)).1
@[expose] def w1c_v1636_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2449)).2
@[expose] def w1c_v1637 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1636_1 V) (w1c_v1623 V))
@[expose] def w1c_v1638 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1636_0 V) (w1c_v1622 V))
@[expose] def w1c_v1639 (V : Nat → Value) : Value :=
  joinValue (w1c_v1638 V) (w1c_v1637 V)
@[expose] def w1c_v1640_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2450)).1
@[expose] def w1c_v1640_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2450)).2
@[expose] def w1c_v1641 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1640_1 V) (w1c_v1621 V))
@[expose] def w1c_v1642 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1640_0 V) (w1c_v1620 V))
@[expose] def w1c_v1643 (V : Nat → Value) : Value :=
  joinValue (w1c_v1642 V) (w1c_v1641 V)
@[expose] def w1c_v1644_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2451)).1
@[expose] def w1c_v1644_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2451)).2
@[expose] def w1c_v1645 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1644_1 V) (w1c_v1619 V))
@[expose] def w1c_v1646 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1644_0 V) (w1c_v1618 V))
@[expose] def w1c_v1647 (V : Nat → Value) : Value :=
  joinValue (w1c_v1646 V) (w1c_v1645 V)
@[expose] def w1c_v1648_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2452)).1
@[expose] def w1c_v1648_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2452)).2
@[expose] def w1c_v1649 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1648_1 V) (w1c_v1617 V))
@[expose] def w1c_v1650 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1648_0 V) (w1c_v1616 V))
@[expose] def w1c_v1651 (V : Nat → Value) : Value :=
  joinValue (w1c_v1650 V) (w1c_v1649 V)
@[expose] def w1c_v1652_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2453)).1
@[expose] def w1c_v1652_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2453)).2
@[expose] def w1c_v1653 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1652_1 V) (w1c_v1615 V))
@[expose] def w1c_v1654 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1652_0 V) (w1c_v1614 V))
@[expose] def w1c_v1655 (V : Nat → Value) : Value :=
  joinValue (w1c_v1654 V) (w1c_v1653 V)
@[expose] def w1c_v1656_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2454)).1
@[expose] def w1c_v1656_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2454)).2
@[expose] def w1c_v1657 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1656_1 V) (w1c_v1613 V))
@[expose] def w1c_v1658 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1656_0 V) (w1c_v1612 V))
@[expose] def w1c_v1659 (V : Nat → Value) : Value :=
  joinValue (w1c_v1658 V) (w1c_v1657 V)
@[expose] def w1c_v1660_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2455)).1
@[expose] def w1c_v1660_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2455)).2
@[expose] def w1c_v1661 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1660_1 V) (w1c_v1611 V))
@[expose] def w1c_v1662 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1660_0 V) (w1c_v1610 V))
@[expose] def w1c_v1663 (V : Nat → Value) : Value :=
  joinValue (w1c_v1662 V) (w1c_v1661 V)
@[expose] def w1c_v1664_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2456)).1
@[expose] def w1c_v1664_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2456)).2
@[expose] def w1c_v1665 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1664_1 V) (w1c_v1609 V))
@[expose] def w1c_v1666 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1664_0 V) (w1c_v1608 V))
@[expose] def w1c_v1667 (V : Nat → Value) : Value :=
  joinValue (w1c_v1666 V) (w1c_v1665 V)
@[expose] def w1c_v1668_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2457)).1
@[expose] def w1c_v1668_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2457)).2
@[expose] def w1c_v1669 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1668_1 V) (w1c_v1607 V))
@[expose] def w1c_v1670 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1668_0 V) (w1c_v1606 V))
@[expose] def w1c_v1671 (V : Nat → Value) : Value :=
  joinValue (w1c_v1670 V) (w1c_v1669 V)
@[expose] def w1c_v1672_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2458)).1
@[expose] def w1c_v1672_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2458)).2
@[expose] def w1c_v1673 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1672_1 V) (w1c_v1605 V))
@[expose] def w1c_v1674 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1672_0 V) (w1c_v1604 V))
@[expose] def w1c_v1675 (V : Nat → Value) : Value :=
  joinValue (w1c_v1674 V) (w1c_v1673 V)
@[expose] def w1c_v1676_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2459)).1
@[expose] def w1c_v1676_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2459)).2
@[expose] def w1c_v1677 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1676_1 V) (w1c_v1603 V))
@[expose] def w1c_v1678 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1676_0 V) (w1c_v1602 V))
@[expose] def w1c_v1679 (V : Nat → Value) : Value :=
  joinValue (w1c_v1678 V) (w1c_v1677 V)
@[expose] def w1c_v1680_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2460)).1
@[expose] def w1c_v1680_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2460)).2
@[expose] def w1c_v1681 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1680_1 V) (w1c_v1601 V))
@[expose] def w1c_v1682 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1680_0 V) (w1c_v1600 V))
@[expose] def w1c_v1683 (V : Nat → Value) : Value :=
  joinValue (w1c_v1682 V) (w1c_v1681 V)
@[expose] def w1c_v1684_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2461)).1
@[expose] def w1c_v1684_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2461)).2
@[expose] def w1c_v1685 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1684_1 V) (V 133))
@[expose] def w1c_v1686 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1684_0 V) (V 132))
@[expose] def w1c_v1687 (V : Nat → Value) : Value :=
  joinValue (w1c_v1686 V) (w1c_v1685 V)
@[expose] def w1c_v1688_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2462)).1
@[expose] def w1c_v1688_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2462)).2
@[expose] def w1c_v1689 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1688_1 V) (V 131))
@[expose] def w1c_v1690 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1688_0 V) (V 130))
@[expose] def w1c_v1691 (V : Nat → Value) : Value :=
  joinValue (w1c_v1690 V) (w1c_v1689 V)
@[expose] def w1c_v1692_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2463)).1
@[expose] def w1c_v1692_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2463)).2
@[expose] def w1c_v1693 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1692_1 V) (V 129))
@[expose] def w1c_v1694 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1692_0 V) (V 128))
@[expose] def w1c_v1695 (V : Nat → Value) : Value :=
  joinValue (w1c_v1694 V) (w1c_v1693 V)
@[expose] def w1c_v1696_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2464)).1
@[expose] def w1c_v1696_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2464)).2
@[expose] def w1c_v1697 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1696_1 V) (V 127))
@[expose] def w1c_v1698 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1696_0 V) (V 126))
@[expose] def w1c_v1699 (V : Nat → Value) : Value :=
  joinValue (w1c_v1698 V) (w1c_v1697 V)
@[expose] def w1c_v1700_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2465)).1
@[expose] def w1c_v1700_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2465)).2
@[expose] def w1c_v1701 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1700_1 V) (V 125))
@[expose] def w1c_v1702 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1700_0 V) (V 124))
@[expose] def w1c_v1703 (V : Nat → Value) : Value :=
  joinValue (w1c_v1702 V) (w1c_v1701 V)
@[expose] def w1c_v1704_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2466)).1
@[expose] def w1c_v1704_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2466)).2
@[expose] def w1c_v1705 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1704_1 V) (V 123))
@[expose] def w1c_v1706 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1704_0 V) (V 122))
@[expose] def w1c_v1707 (V : Nat → Value) : Value :=
  joinValue (w1c_v1706 V) (w1c_v1705 V)
@[expose] def w1c_v1708_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2467)).1
@[expose] def w1c_v1708_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2467)).2
@[expose] def w1c_v1709 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1708_1 V) (V 121))
@[expose] def w1c_v1710 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1708_0 V) (V 120))
@[expose] def w1c_v1711 (V : Nat → Value) : Value :=
  joinValue (w1c_v1710 V) (w1c_v1709 V)
@[expose] def w1c_v1712_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2468)).1
@[expose] def w1c_v1712_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2468)).2
@[expose] def w1c_v1713 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1712_1 V) (V 119))
@[expose] def w1c_v1714 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1712_0 V) (V 118))
@[expose] def w1c_v1715 (V : Nat → Value) : Value :=
  joinValue (w1c_v1714 V) (w1c_v1713 V)
@[expose] def w1c_v1716_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2469)).1
@[expose] def w1c_v1716_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2469)).2
@[expose] def w1c_v1717 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1716_1 V) (V 117))
@[expose] def w1c_v1718 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1716_0 V) (V 116))
@[expose] def w1c_v1719 (V : Nat → Value) : Value :=
  joinValue (w1c_v1718 V) (w1c_v1717 V)
@[expose] def w1c_v1720_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2470)).1
@[expose] def w1c_v1720_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2470)).2
@[expose] def w1c_v1721 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1720_1 V) (V 115))
@[expose] def w1c_v1722 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1720_0 V) (V 114))
@[expose] def w1c_v1723 (V : Nat → Value) : Value :=
  joinValue (w1c_v1722 V) (w1c_v1721 V)
@[expose] def w1c_v1724_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2471)).1
@[expose] def w1c_v1724_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2471)).2
@[expose] def w1c_v1725 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1724_1 V) (V 113))
@[expose] def w1c_v1726 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1724_0 V) (V 112))
@[expose] def w1c_v1727 (V : Nat → Value) : Value :=
  joinValue (w1c_v1726 V) (w1c_v1725 V)
@[expose] def w1c_v1728_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2472)).1
@[expose] def w1c_v1728_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2472)).2
@[expose] def w1c_v1729 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1728_1 V) (V 111))
@[expose] def w1c_v1730 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1728_0 V) (V 110))
@[expose] def w1c_v1731 (V : Nat → Value) : Value :=
  joinValue (w1c_v1730 V) (w1c_v1729 V)
@[expose] def w1c_v1732_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2473)).1
@[expose] def w1c_v1732_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2473)).2
@[expose] def w1c_v1733 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1732_1 V) (V 109))
@[expose] def w1c_v1734 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1732_0 V) (V 108))
@[expose] def w1c_v1735 (V : Nat → Value) : Value :=
  joinValue (w1c_v1734 V) (w1c_v1733 V)
@[expose] def w1c_v1736_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2474)).1
@[expose] def w1c_v1736_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2474)).2
@[expose] def w1c_v1737 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1736_1 V) (V 107))
@[expose] def w1c_v1738 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1736_0 V) (V 106))
@[expose] def w1c_v1739 (V : Nat → Value) : Value :=
  joinValue (w1c_v1738 V) (w1c_v1737 V)
@[expose] def w1c_v1740_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2475)).1
@[expose] def w1c_v1740_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2475)).2
@[expose] def w1c_v1741 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1740_1 V) (V 105))
@[expose] def w1c_v1742 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1740_0 V) (V 104))
@[expose] def w1c_v1743 (V : Nat → Value) : Value :=
  joinValue (w1c_v1742 V) (w1c_v1741 V)
@[expose] def w1c_v1744_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2476)).1
@[expose] def w1c_v1744_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2476)).2
@[expose] def w1c_v1745 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1744_1 V) (V 103))
@[expose] def w1c_v1746 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1744_0 V) (V 102))
@[expose] def w1c_v1747 (V : Nat → Value) : Value :=
  joinValue (w1c_v1746 V) (w1c_v1745 V)
@[expose] def w1c_v1748_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2477)).1
@[expose] def w1c_v1748_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2477)).2
@[expose] def w1c_v1749 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1748_1 V) (V 101))
@[expose] def w1c_v1750 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1748_0 V) (V 100))
@[expose] def w1c_v1751 (V : Nat → Value) : Value :=
  joinValue (w1c_v1750 V) (w1c_v1749 V)
@[expose] def w1c_v1752_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2478)).1
@[expose] def w1c_v1752_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2478)).2
@[expose] def w1c_v1753 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1752_1 V) (V 99))
@[expose] def w1c_v1754 (V : Nat → Value) : Value :=
  valOrZero (maskScore (w1c_v1752_0 V) (V 98))
@[expose] def w1c_v1755 (V : Nat → Value) : Value :=
  joinValue (w1c_v1754 V) (w1c_v1753 V)

/-- The facts at pc 1600. -/
@[expose] def w1c_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (98, V 98),
  (99, V 99),
  (100, V 100),
  (101, V 101),
  (102, V 102),
  (103, V 103),
  (104, V 104),
  (105, V 105),
  (106, V 106),
  (107, V 107),
  (108, V 108),
  (109, V 109),
  (110, V 110),
  (111, V 111),
  (112, V 112),
  (113, V 113),
  (114, V 114),
  (115, V 115),
  (116, V 116),
  (117, V 117),
  (118, V 118),
  (119, V 119),
  (120, V 120),
  (121, V 121),
  (122, V 122),
  (123, V 123),
  (124, V 124),
  (125, V 125),
  (126, V 126),
  (127, V 127),
  (128, V 128),
  (129, V 129),
  (130, V 130),
  (131, V 131),
  (132, V 132),
  (133, V 133),
  (1014, V 1014),
  (1015, V 1015),
  (1018, V 1018),
  (1021, V 1021),
  (1022, V 1022),
  (1025, V 1025),
  (1026, V 1026),
  (1029, V 1029),
  (1030, V 1030),
  (1033, V 1033),
  (1034, V 1034),
  (1037, V 1037),
  (1038, V 1038),
  (1041, V 1041),
  (1042, V 1042),
  (1045, V 1045),
  (1046, V 1046),
  (1049, V 1049),
  (1050, V 1050),
  (1053, V 1053),
  (1054, V 1054),
  (1057, V 1057),
  (1058, V 1058),
  (1061, V 1061),
  (1062, V 1062),
  (1065, V 1065),
  (1066, V 1066),
  (1139, V 1139),
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1632. -/
@[expose] def w1c_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (98, V 98),
  (99, V 99),
  (100, V 100),
  (101, V 101),
  (102, V 102),
  (103, V 103),
  (104, V 104),
  (105, V 105),
  (106, V 106),
  (107, V 107),
  (108, V 108),
  (109, V 109),
  (110, V 110),
  (111, V 111),
  (112, V 112),
  (113, V 113),
  (114, V 114),
  (115, V 115),
  (116, V 116),
  (117, V 117),
  (118, V 118),
  (119, V 119),
  (120, V 120),
  (121, V 121),
  (122, V 122),
  (123, V 123),
  (124, V 124),
  (125, V 125),
  (126, V 126),
  (127, V 127),
  (128, V 128),
  (129, V 129),
  (130, V 130),
  (131, V 131),
  (132, V 132),
  (133, V 133),
  (134, w1c_v1600 V),
  (135, w1c_v1601 V),
  (136, w1c_v1602 V),
  (137, w1c_v1603 V),
  (138, w1c_v1604 V),
  (139, w1c_v1605 V),
  (140, w1c_v1606 V),
  (141, w1c_v1607 V),
  (142, w1c_v1608 V),
  (143, w1c_v1609 V),
  (144, w1c_v1610 V),
  (145, w1c_v1611 V),
  (146, w1c_v1612 V),
  (147, w1c_v1613 V),
  (148, w1c_v1614 V),
  (149, w1c_v1615 V),
  (150, w1c_v1616 V),
  (151, w1c_v1617 V),
  (152, w1c_v1618 V),
  (153, w1c_v1619 V),
  (154, w1c_v1620 V),
  (155, w1c_v1621 V),
  (156, w1c_v1622 V),
  (157, w1c_v1623 V),
  (158, w1c_v1624 V),
  (161, w1c_v1627 V),
  (2447, V 2447),
  (2448, w1c_v1631 V),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1664. -/
@[expose] def w1c_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (98, V 98),
  (99, V 99),
  (100, V 100),
  (101, V 101),
  (102, V 102),
  (103, V 103),
  (104, V 104),
  (105, V 105),
  (106, V 106),
  (107, V 107),
  (108, V 108),
  (109, V 109),
  (110, V 110),
  (111, V 111),
  (112, V 112),
  (113, V 113),
  (114, V 114),
  (115, V 115),
  (116, V 116),
  (117, V 117),
  (118, V 118),
  (119, V 119),
  (120, V 120),
  (121, V 121),
  (122, V 122),
  (123, V 123),
  (124, V 124),
  (125, V 125),
  (126, V 126),
  (127, V 127),
  (128, V 128),
  (129, V 129),
  (130, V 130),
  (131, V 131),
  (132, V 132),
  (133, V 133),
  (134, w1c_v1600 V),
  (135, w1c_v1601 V),
  (136, w1c_v1602 V),
  (137, w1c_v1603 V),
  (138, w1c_v1604 V),
  (139, w1c_v1605 V),
  (140, w1c_v1606 V),
  (141, w1c_v1607 V),
  (142, w1c_v1608 V),
  (143, w1c_v1609 V),
  (2447, w1c_v1635 V),
  (2448, w1c_v1631 V),
  (2449, w1c_v1639 V),
  (2450, w1c_v1643 V),
  (2451, w1c_v1647 V),
  (2452, w1c_v1651 V),
  (2453, w1c_v1655 V),
  (2454, w1c_v1659 V),
  (2455, w1c_v1663 V),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1696. -/
@[expose] def w1c_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (98, V 98),
  (99, V 99),
  (100, V 100),
  (101, V 101),
  (102, V 102),
  (103, V 103),
  (104, V 104),
  (105, V 105),
  (106, V 106),
  (107, V 107),
  (108, V 108),
  (109, V 109),
  (110, V 110),
  (111, V 111),
  (112, V 112),
  (113, V 113),
  (114, V 114),
  (115, V 115),
  (116, V 116),
  (117, V 117),
  (118, V 118),
  (119, V 119),
  (120, V 120),
  (121, V 121),
  (122, V 122),
  (123, V 123),
  (124, V 124),
  (125, V 125),
  (126, V 126),
  (127, V 127),
  (2447, w1c_v1635 V),
  (2448, w1c_v1631 V),
  (2449, w1c_v1639 V),
  (2450, w1c_v1643 V),
  (2451, w1c_v1647 V),
  (2452, w1c_v1651 V),
  (2453, w1c_v1655 V),
  (2454, w1c_v1659 V),
  (2455, w1c_v1663 V),
  (2456, w1c_v1667 V),
  (2457, w1c_v1671 V),
  (2458, w1c_v1675 V),
  (2459, w1c_v1679 V),
  (2460, w1c_v1683 V),
  (2461, w1c_v1687 V),
  (2462, w1c_v1691 V),
  (2463, w1c_v1695 V),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1728. -/
@[expose] def w1c_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (98, V 98),
  (99, V 99),
  (100, V 100),
  (101, V 101),
  (102, V 102),
  (103, V 103),
  (104, V 104),
  (105, V 105),
  (106, V 106),
  (107, V 107),
  (108, V 108),
  (109, V 109),
  (110, V 110),
  (111, V 111),
  (2447, w1c_v1635 V),
  (2448, w1c_v1631 V),
  (2449, w1c_v1639 V),
  (2450, w1c_v1643 V),
  (2451, w1c_v1647 V),
  (2452, w1c_v1651 V),
  (2453, w1c_v1655 V),
  (2454, w1c_v1659 V),
  (2455, w1c_v1663 V),
  (2456, w1c_v1667 V),
  (2457, w1c_v1671 V),
  (2458, w1c_v1675 V),
  (2459, w1c_v1679 V),
  (2460, w1c_v1683 V),
  (2461, w1c_v1687 V),
  (2462, w1c_v1691 V),
  (2463, w1c_v1695 V),
  (2464, w1c_v1699 V),
  (2465, w1c_v1703 V),
  (2466, w1c_v1707 V),
  (2467, w1c_v1711 V),
  (2468, w1c_v1715 V),
  (2469, w1c_v1719 V),
  (2470, w1c_v1723 V),
  (2471, w1c_v1727 V),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1756. -/
@[expose] def w1c_facts5 (V : Nat → Value) : List (Nat × Value) := [
  (2447, w1c_v1635 V),
  (2448, w1c_v1631 V),
  (2449, w1c_v1639 V),
  (2450, w1c_v1643 V),
  (2451, w1c_v1647 V),
  (2452, w1c_v1651 V),
  (2453, w1c_v1655 V),
  (2454, w1c_v1659 V),
  (2455, w1c_v1663 V),
  (2456, w1c_v1667 V),
  (2457, w1c_v1671 V),
  (2458, w1c_v1675 V),
  (2459, w1c_v1679 V),
  (2460, w1c_v1683 V),
  (2461, w1c_v1687 V),
  (2462, w1c_v1691 V),
  (2463, w1c_v1695 V),
  (2464, w1c_v1699 V),
  (2465, w1c_v1703 V),
  (2466, w1c_v1707 V),
  (2467, w1c_v1711 V),
  (2468, w1c_v1715 V),
  (2469, w1c_v1719 V),
  (2470, w1c_v1723 V),
  (2471, w1c_v1727 V),
  (2472, w1c_v1731 V),
  (2473, w1c_v1735 V),
  (2474, w1c_v1739 V),
  (2475, w1c_v1743 V),
  (2476, w1c_v1747 V),
  (2477, w1c_v1751 V),
  (2478, w1c_v1755 V)
]

private def maskSteps0 : List ScoreStep := [
  .test .nonnegative 134 1066,
  .test .nonnegative 135 1065,
  .test .nonnegative 136 1062,
  .test .nonnegative 137 1061,
  .test .nonnegative 138 1058,
  .test .nonnegative 139 1057,
  .test .nonnegative 140 1054,
  .test .nonnegative 141 1053,
  .test .nonnegative 142 1050,
  .test .nonnegative 143 1049,
  .test .nonnegative 144 1046,
  .test .nonnegative 145 1045,
  .test .nonnegative 146 1042,
  .test .nonnegative 147 1041,
  .test .nonnegative 148 1038,
  .test .nonnegative 149 1037,
  .test .nonnegative 150 1034,
  .test .nonnegative 151 1033,
  .test .nonnegative 152 1030,
  .test .nonnegative 153 1029,
  .test .nonnegative 154 1026,
  .test .nonnegative 155 1025,
  .test .nonnegative 156 1022,
  .test .nonnegative 157 1021,
  .test .nonnegative 158 1018,
  .test .nonnegative 159 1015,
  .test .nonnegative 160 1014,
  .test .negative 161 1139,
  .unpack 1140 1141 2448,
  .mask 1142 1141 160,
  .mask 1143 1140 159,
  .pack 2448 1143 1142
]

private theorem maskCode0 : checkCodeTable kernel (scoreCode 1600 maskSteps0) := by
  refine
    scoreCode_cons (code_at% 1600) (scoreCode_cons (code_at% 1601)
      (scoreCode_cons (code_at% 1602) (scoreCode_cons (code_at% 1603)
      (scoreCode_cons (code_at% 1604) (scoreCode_cons (code_at% 1605)
      (scoreCode_cons (code_at% 1606) (scoreCode_cons (code_at% 1607)
      (scoreCode_cons (code_at% 1608) (scoreCode_cons (code_at% 1609)
      (scoreCode_cons (code_at% 1610) (scoreCode_cons (code_at% 1611)
      (scoreCode_cons (code_at% 1612) (scoreCode_cons (code_at% 1613)
      (scoreCode_cons (code_at% 1614) (scoreCode_cons (code_at% 1615)
      (scoreCode_cons (code_at% 1616) (scoreCode_cons (code_at% 1617)
      (scoreCode_cons (code_at% 1618) (scoreCode_cons (code_at% 1619)
      (scoreCode_cons (code_at% 1620) (scoreCode_cons (code_at% 1621)
      (scoreCode_cons (code_at% 1622) (scoreCode_cons (code_at% 1623)
      (scoreCode_cons (code_at% 1624) (scoreCode_cons (code_at% 1625)
      (scoreCode_cons (code_at% 1626) (scoreCode_cons (code_at% 1627)
      (scoreCode_cons (code_at% 1628) (scoreCode_cons (code_at% 1629)
      (scoreCode_cons (code_at% 1630) (scoreCode_cons (code_at% 1631)
        rfl)))))))))))))))))))))))))))))))

private theorem maskPiece0 (V : Nat → Value) :
    WindowRun L g 32 1600 (w1c_facts0 V) (w1c_facts1 V)
      (scoreCondition (w1c_facts0 V) maskSteps0) :=
  scorePiece maskCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def maskSteps1 : List ScoreStep := [
  .unpack 1144 1145 2447,
  .mask 1146 1145 161,
  .mask 1147 1144 158,
  .pack 2447 1147 1146,
  .unpack 1148 1149 2449,
  .mask 1150 1149 157,
  .mask 1151 1148 156,
  .pack 2449 1151 1150,
  .unpack 1152 1153 2450,
  .mask 1154 1153 155,
  .mask 1155 1152 154,
  .pack 2450 1155 1154,
  .unpack 1156 1157 2451,
  .mask 1158 1157 153,
  .mask 1159 1156 152,
  .pack 2451 1159 1158,
  .unpack 1160 1161 2452,
  .mask 1162 1161 151,
  .mask 1163 1160 150,
  .pack 2452 1163 1162,
  .unpack 1164 1165 2453,
  .mask 1166 1165 149,
  .mask 1167 1164 148,
  .pack 2453 1167 1166,
  .unpack 1168 1169 2454,
  .mask 1170 1169 147,
  .mask 1171 1168 146,
  .pack 2454 1171 1170,
  .unpack 1172 1173 2455,
  .mask 1174 1173 145,
  .mask 1175 1172 144,
  .pack 2455 1175 1174
]

private theorem maskCode1 : checkCodeTable kernel (scoreCode 1632 maskSteps1) := by
  refine
    scoreCode_cons (code_at% 1632) (scoreCode_cons (code_at% 1633)
      (scoreCode_cons (code_at% 1634) (scoreCode_cons (code_at% 1635)
      (scoreCode_cons (code_at% 1636) (scoreCode_cons (code_at% 1637)
      (scoreCode_cons (code_at% 1638) (scoreCode_cons (code_at% 1639)
      (scoreCode_cons (code_at% 1640) (scoreCode_cons (code_at% 1641)
      (scoreCode_cons (code_at% 1642) (scoreCode_cons (code_at% 1643)
      (scoreCode_cons (code_at% 1644) (scoreCode_cons (code_at% 1645)
      (scoreCode_cons (code_at% 1646) (scoreCode_cons (code_at% 1647)
      (scoreCode_cons (code_at% 1648) (scoreCode_cons (code_at% 1649)
      (scoreCode_cons (code_at% 1650) (scoreCode_cons (code_at% 1651)
      (scoreCode_cons (code_at% 1652) (scoreCode_cons (code_at% 1653)
      (scoreCode_cons (code_at% 1654) (scoreCode_cons (code_at% 1655)
      (scoreCode_cons (code_at% 1656) (scoreCode_cons (code_at% 1657)
      (scoreCode_cons (code_at% 1658) (scoreCode_cons (code_at% 1659)
      (scoreCode_cons (code_at% 1660) (scoreCode_cons (code_at% 1661)
      (scoreCode_cons (code_at% 1662) (scoreCode_cons (code_at% 1663)
        rfl)))))))))))))))))))))))))))))))

private theorem maskPiece1 (V : Nat → Value) :
    WindowRun L g 32 1632 (w1c_facts1 V) (w1c_facts2 V)
      (scoreCondition (w1c_facts1 V) maskSteps1) :=
  scorePiece maskCode1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def maskSteps2 : List ScoreStep := [
  .unpack 1176 1177 2456,
  .mask 1178 1177 143,
  .mask 1179 1176 142,
  .pack 2456 1179 1178,
  .unpack 1180 1181 2457,
  .mask 1182 1181 141,
  .mask 1183 1180 140,
  .pack 2457 1183 1182,
  .unpack 1184 1185 2458,
  .mask 1186 1185 139,
  .mask 1187 1184 138,
  .pack 2458 1187 1186,
  .unpack 1188 1189 2459,
  .mask 1190 1189 137,
  .mask 1191 1188 136,
  .pack 2459 1191 1190,
  .unpack 1192 1193 2460,
  .mask 1194 1193 135,
  .mask 1195 1192 134,
  .pack 2460 1195 1194,
  .unpack 1196 1197 2461,
  .mask 1198 1197 133,
  .mask 1199 1196 132,
  .pack 2461 1199 1198,
  .unpack 1200 1201 2462,
  .mask 1202 1201 131,
  .mask 1203 1200 130,
  .pack 2462 1203 1202,
  .unpack 1204 1205 2463,
  .mask 1206 1205 129,
  .mask 1207 1204 128,
  .pack 2463 1207 1206
]

private theorem maskCode2 : checkCodeTable kernel (scoreCode 1664 maskSteps2) := by
  refine
    scoreCode_cons (code_at% 1664) (scoreCode_cons (code_at% 1665)
      (scoreCode_cons (code_at% 1666) (scoreCode_cons (code_at% 1667)
      (scoreCode_cons (code_at% 1668) (scoreCode_cons (code_at% 1669)
      (scoreCode_cons (code_at% 1670) (scoreCode_cons (code_at% 1671)
      (scoreCode_cons (code_at% 1672) (scoreCode_cons (code_at% 1673)
      (scoreCode_cons (code_at% 1674) (scoreCode_cons (code_at% 1675)
      (scoreCode_cons (code_at% 1676) (scoreCode_cons (code_at% 1677)
      (scoreCode_cons (code_at% 1678) (scoreCode_cons (code_at% 1679)
      (scoreCode_cons (code_at% 1680) (scoreCode_cons (code_at% 1681)
      (scoreCode_cons (code_at% 1682) (scoreCode_cons (code_at% 1683)
      (scoreCode_cons (code_at% 1684) (scoreCode_cons (code_at% 1685)
      (scoreCode_cons (code_at% 1686) (scoreCode_cons (code_at% 1687)
      (scoreCode_cons (code_at% 1688) (scoreCode_cons (code_at% 1689)
      (scoreCode_cons (code_at% 1690) (scoreCode_cons (code_at% 1691)
      (scoreCode_cons (code_at% 1692) (scoreCode_cons (code_at% 1693)
      (scoreCode_cons (code_at% 1694) (scoreCode_cons (code_at% 1695)
        rfl)))))))))))))))))))))))))))))))

private theorem maskPiece2 (V : Nat → Value) :
    WindowRun L g 32 1664 (w1c_facts2 V) (w1c_facts3 V)
      (scoreCondition (w1c_facts2 V) maskSteps2) :=
  scorePiece maskCode2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def maskSteps3 : List ScoreStep := [
  .unpack 1208 1209 2464,
  .mask 1210 1209 127,
  .mask 1211 1208 126,
  .pack 2464 1211 1210,
  .unpack 1212 1213 2465,
  .mask 1214 1213 125,
  .mask 1215 1212 124,
  .pack 2465 1215 1214,
  .unpack 1216 1217 2466,
  .mask 1218 1217 123,
  .mask 1219 1216 122,
  .pack 2466 1219 1218,
  .unpack 1220 1221 2467,
  .mask 1222 1221 121,
  .mask 1223 1220 120,
  .pack 2467 1223 1222,
  .unpack 1224 1225 2468,
  .mask 1226 1225 119,
  .mask 1227 1224 118,
  .pack 2468 1227 1226,
  .unpack 1228 1229 2469,
  .mask 1230 1229 117,
  .mask 1231 1228 116,
  .pack 2469 1231 1230,
  .unpack 1232 1233 2470,
  .mask 1234 1233 115,
  .mask 1235 1232 114,
  .pack 2470 1235 1234,
  .unpack 1236 1237 2471,
  .mask 1238 1237 113,
  .mask 1239 1236 112,
  .pack 2471 1239 1238
]

private theorem maskCode3 : checkCodeTable kernel (scoreCode 1696 maskSteps3) := by
  refine
    scoreCode_cons (code_at% 1696) (scoreCode_cons (code_at% 1697)
      (scoreCode_cons (code_at% 1698) (scoreCode_cons (code_at% 1699)
      (scoreCode_cons (code_at% 1700) (scoreCode_cons (code_at% 1701)
      (scoreCode_cons (code_at% 1702) (scoreCode_cons (code_at% 1703)
      (scoreCode_cons (code_at% 1704) (scoreCode_cons (code_at% 1705)
      (scoreCode_cons (code_at% 1706) (scoreCode_cons (code_at% 1707)
      (scoreCode_cons (code_at% 1708) (scoreCode_cons (code_at% 1709)
      (scoreCode_cons (code_at% 1710) (scoreCode_cons (code_at% 1711)
      (scoreCode_cons (code_at% 1712) (scoreCode_cons (code_at% 1713)
      (scoreCode_cons (code_at% 1714) (scoreCode_cons (code_at% 1715)
      (scoreCode_cons (code_at% 1716) (scoreCode_cons (code_at% 1717)
      (scoreCode_cons (code_at% 1718) (scoreCode_cons (code_at% 1719)
      (scoreCode_cons (code_at% 1720) (scoreCode_cons (code_at% 1721)
      (scoreCode_cons (code_at% 1722) (scoreCode_cons (code_at% 1723)
      (scoreCode_cons (code_at% 1724) (scoreCode_cons (code_at% 1725)
      (scoreCode_cons (code_at% 1726) (scoreCode_cons (code_at% 1727)
        rfl)))))))))))))))))))))))))))))))

private theorem maskPiece3 (V : Nat → Value) :
    WindowRun L g 32 1696 (w1c_facts3 V) (w1c_facts4 V)
      (scoreCondition (w1c_facts3 V) maskSteps3) :=
  scorePiece maskCode3 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def maskSteps4 : List ScoreStep := [
  .unpack 1240 1241 2472,
  .mask 1242 1241 111,
  .mask 1243 1240 110,
  .pack 2472 1243 1242,
  .unpack 1244 1245 2473,
  .mask 1246 1245 109,
  .mask 1247 1244 108,
  .pack 2473 1247 1246,
  .unpack 1248 1249 2474,
  .mask 1250 1249 107,
  .mask 1251 1248 106,
  .pack 2474 1251 1250,
  .unpack 1252 1253 2475,
  .mask 1254 1253 105,
  .mask 1255 1252 104,
  .pack 2475 1255 1254,
  .unpack 1256 1257 2476,
  .mask 1258 1257 103,
  .mask 1259 1256 102,
  .pack 2476 1259 1258,
  .unpack 1260 1261 2477,
  .mask 1262 1261 101,
  .mask 1263 1260 100,
  .pack 2477 1263 1262,
  .unpack 1264 1265 2478,
  .mask 1266 1265 99,
  .mask 1267 1264 98,
  .pack 2478 1267 1266
]

private theorem maskCode4 : checkCodeTable kernel (scoreCode 1728 maskSteps4) := by
  refine
    scoreCode_cons (code_at% 1728) (scoreCode_cons (code_at% 1729)
      (scoreCode_cons (code_at% 1730) (scoreCode_cons (code_at% 1731)
      (scoreCode_cons (code_at% 1732) (scoreCode_cons (code_at% 1733)
      (scoreCode_cons (code_at% 1734) (scoreCode_cons (code_at% 1735)
      (scoreCode_cons (code_at% 1736) (scoreCode_cons (code_at% 1737)
      (scoreCode_cons (code_at% 1738) (scoreCode_cons (code_at% 1739)
      (scoreCode_cons (code_at% 1740) (scoreCode_cons (code_at% 1741)
      (scoreCode_cons (code_at% 1742) (scoreCode_cons (code_at% 1743)
      (scoreCode_cons (code_at% 1744) (scoreCode_cons (code_at% 1745)
      (scoreCode_cons (code_at% 1746) (scoreCode_cons (code_at% 1747)
      (scoreCode_cons (code_at% 1748) (scoreCode_cons (code_at% 1749)
      (scoreCode_cons (code_at% 1750) (scoreCode_cons (code_at% 1751)
      (scoreCode_cons (code_at% 1752) (scoreCode_cons (code_at% 1753)
      (scoreCode_cons (code_at% 1754) (scoreCode_cons (code_at% 1755)
        rfl)))))))))))))))))))))))))))

private theorem maskPiece4 (V : Nat → Value) :
    WindowRun L g 28 1728 (w1c_facts4 V) (w1c_facts5 V)
      (scoreCondition (w1c_facts4 V) maskSteps4) :=
  scorePiece maskCode4 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)


/-- Every signed comparison, unpack, selection and repack in the window has a value. -/
def w1c_cond (V : Nat → Value) : Prop :=
  (((scoreCondition (w1c_facts0 V) maskSteps0 ∧
    scoreCondition (w1c_facts1 V) maskSteps1) ∧
    scoreCondition (w1c_facts2 V) maskSteps2) ∧
    scoreCondition (w1c_facts3 V) maskSteps3) ∧
    scoreCondition (w1c_facts4 V) maskSteps4

/-- The masked score window either computes the checkpoint values or reaches a local fault. -/
theorem w1c_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1600 (w1c_facts0 V)) :
    (w1c_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 156 t = some u ∧ At u 1756 (w1c_facts5 V)) ∧
    (¬ w1c_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp
    (windowRun_comp
      (windowRun_comp (windowRun_comp (maskPiece0 V) (maskPiece1 V)) (maskPiece2 V))
      (maskPiece3 V))
    (maskPiece4 V) t ht

/-! ## The column comparisons at pcs 1467–1599 -/

@[expose] def w1b_v1467 (V : Nat → Value) : Value :=
  valOrZero (addColumns (V 1901) (V 1912))
@[expose] def w1b_v1468_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1962)).1
@[expose] def w1b_v1468_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1962)).2
@[expose] def w1b_v1469 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1468_1 V) (w1b_v1467 V))
@[expose] def w1b_v1470 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1468_0 V) (w1b_v1467 V))
@[expose] def w1b_v1471_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1961)).1
@[expose] def w1b_v1471_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1961)).2
@[expose] def w1b_v1472 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1471_0 V) (w1b_v1467 V))
@[expose] def w1b_v1473_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1963)).1
@[expose] def w1b_v1473_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1963)).2
@[expose] def w1b_v1474 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1473_1 V) (w1b_v1467 V))
@[expose] def w1b_v1475 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1473_0 V) (w1b_v1467 V))
@[expose] def w1b_v1476_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1964)).1
@[expose] def w1b_v1476_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1964)).2
@[expose] def w1b_v1477 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1476_1 V) (w1b_v1467 V))
@[expose] def w1b_v1478 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1476_0 V) (w1b_v1467 V))
@[expose] def w1b_v1479_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1965)).1
@[expose] def w1b_v1479_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1965)).2
@[expose] def w1b_v1480 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1479_1 V) (w1b_v1467 V))
@[expose] def w1b_v1481 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1479_0 V) (w1b_v1467 V))
@[expose] def w1b_v1482_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1966)).1
@[expose] def w1b_v1482_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1966)).2
@[expose] def w1b_v1483 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1482_1 V) (w1b_v1467 V))
@[expose] def w1b_v1484 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1482_0 V) (w1b_v1467 V))
@[expose] def w1b_v1485_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1967)).1
@[expose] def w1b_v1485_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1967)).2
@[expose] def w1b_v1486 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1485_1 V) (w1b_v1467 V))
@[expose] def w1b_v1487 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1485_0 V) (w1b_v1467 V))
@[expose] def w1b_v1488_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1968)).1
@[expose] def w1b_v1488_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1968)).2
@[expose] def w1b_v1489 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1488_1 V) (w1b_v1467 V))
@[expose] def w1b_v1490 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1488_0 V) (w1b_v1467 V))
@[expose] def w1b_v1491_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1969)).1
@[expose] def w1b_v1491_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1969)).2
@[expose] def w1b_v1492 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1491_1 V) (w1b_v1467 V))
@[expose] def w1b_v1493 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1491_0 V) (w1b_v1467 V))
@[expose] def w1b_v1494_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1970)).1
@[expose] def w1b_v1494_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1970)).2
@[expose] def w1b_v1495 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1494_1 V) (w1b_v1467 V))
@[expose] def w1b_v1496 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1494_0 V) (w1b_v1467 V))
@[expose] def w1b_v1497_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1971)).1
@[expose] def w1b_v1497_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1971)).2
@[expose] def w1b_v1498 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1497_1 V) (w1b_v1467 V))
@[expose] def w1b_v1499 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1497_0 V) (w1b_v1467 V))
@[expose] def w1b_v1500_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1972)).1
@[expose] def w1b_v1500_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1972)).2
@[expose] def w1b_v1501 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1500_1 V) (w1b_v1467 V))
@[expose] def w1b_v1502 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1500_0 V) (w1b_v1467 V))
@[expose] def w1b_v1503_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1973)).1
@[expose] def w1b_v1503_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1973)).2
@[expose] def w1b_v1504 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1503_1 V) (w1b_v1467 V))
@[expose] def w1b_v1505 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1503_0 V) (w1b_v1467 V))
@[expose] def w1b_v1506_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1974)).1
@[expose] def w1b_v1506_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1974)).2
@[expose] def w1b_v1507 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1506_1 V) (w1b_v1467 V))
@[expose] def w1b_v1508 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1506_0 V) (w1b_v1467 V))
@[expose] def w1b_v1509_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1975)).1
@[expose] def w1b_v1509_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1975)).2
@[expose] def w1b_v1510 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1509_1 V) (w1b_v1467 V))
@[expose] def w1b_v1511 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1509_0 V) (w1b_v1467 V))
@[expose] def w1b_v1512_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1976)).1
@[expose] def w1b_v1512_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1976)).2
@[expose] def w1b_v1513 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1512_1 V) (w1b_v1467 V))
@[expose] def w1b_v1514 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1512_0 V) (w1b_v1467 V))
@[expose] def w1b_v1515_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1977)).1
@[expose] def w1b_v1515_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1977)).2
@[expose] def w1b_v1516 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1515_1 V) (w1b_v1467 V))
@[expose] def w1b_v1517 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1515_0 V) (w1b_v1467 V))
@[expose] def w1b_v1518_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1978)).1
@[expose] def w1b_v1518_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1978)).2
@[expose] def w1b_v1519 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1518_1 V) (w1b_v1467 V))
@[expose] def w1b_v1520 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1518_0 V) (w1b_v1467 V))
@[expose] def w1b_v1521_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1979)).1
@[expose] def w1b_v1521_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1979)).2
@[expose] def w1b_v1522 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1521_1 V) (w1b_v1467 V))
@[expose] def w1b_v1523 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1521_0 V) (w1b_v1467 V))
@[expose] def w1b_v1524_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1980)).1
@[expose] def w1b_v1524_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1980)).2
@[expose] def w1b_v1525 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1524_1 V) (w1b_v1467 V))
@[expose] def w1b_v1526 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1524_0 V) (w1b_v1467 V))
@[expose] def w1b_v1527_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1981)).1
@[expose] def w1b_v1527_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1981)).2
@[expose] def w1b_v1528 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1527_1 V) (w1b_v1467 V))
@[expose] def w1b_v1529 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1527_0 V) (w1b_v1467 V))
@[expose] def w1b_v1530_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1982)).1
@[expose] def w1b_v1530_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1982)).2
@[expose] def w1b_v1531 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1530_1 V) (w1b_v1467 V))
@[expose] def w1b_v1532 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1530_0 V) (w1b_v1467 V))
@[expose] def w1b_v1533_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1983)).1
@[expose] def w1b_v1533_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1983)).2
@[expose] def w1b_v1534 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1533_1 V) (w1b_v1467 V))
@[expose] def w1b_v1535 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1533_0 V) (w1b_v1467 V))
@[expose] def w1b_v1536_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1984)).1
@[expose] def w1b_v1536_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1984)).2
@[expose] def w1b_v1537 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1536_1 V) (w1b_v1467 V))
@[expose] def w1b_v1538 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1536_0 V) (w1b_v1467 V))
@[expose] def w1b_v1539_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1985)).1
@[expose] def w1b_v1539_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1985)).2
@[expose] def w1b_v1540 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1539_1 V) (w1b_v1467 V))
@[expose] def w1b_v1541 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1539_0 V) (w1b_v1467 V))
@[expose] def w1b_v1542_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1986)).1
@[expose] def w1b_v1542_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1986)).2
@[expose] def w1b_v1543 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1542_1 V) (w1b_v1467 V))
@[expose] def w1b_v1544 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1542_0 V) (w1b_v1467 V))
@[expose] def w1b_v1545_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1987)).1
@[expose] def w1b_v1545_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1987)).2
@[expose] def w1b_v1546 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1545_1 V) (w1b_v1467 V))
@[expose] def w1b_v1547 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1545_0 V) (w1b_v1467 V))
@[expose] def w1b_v1548_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1988)).1
@[expose] def w1b_v1548_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1988)).2
@[expose] def w1b_v1549 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1548_1 V) (w1b_v1467 V))
@[expose] def w1b_v1550 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1548_0 V) (w1b_v1467 V))
@[expose] def w1b_v1551_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1989)).1
@[expose] def w1b_v1551_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1989)).2
@[expose] def w1b_v1552 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1551_1 V) (w1b_v1467 V))
@[expose] def w1b_v1553 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1551_0 V) (w1b_v1467 V))
@[expose] def w1b_v1554_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1990)).1
@[expose] def w1b_v1554_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1990)).2
@[expose] def w1b_v1555 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1554_1 V) (w1b_v1467 V))
@[expose] def w1b_v1556 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1554_0 V) (w1b_v1467 V))
@[expose] def w1b_v1557_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1991)).1
@[expose] def w1b_v1557_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1991)).2
@[expose] def w1b_v1558 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1557_1 V) (w1b_v1467 V))
@[expose] def w1b_v1559 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1557_0 V) (w1b_v1467 V))
@[expose] def w1b_v1560_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1992)).1
@[expose] def w1b_v1560_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1992)).2
@[expose] def w1b_v1561 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1560_1 V) (w1b_v1467 V))
@[expose] def w1b_v1562 (V : Nat → Value) : Value :=
  valOrZero (subColumns (w1b_v1560_0 V) (w1b_v1467 V))
@[expose] def w1b_v1563 (V : Nat → Value) : Value :=
  valOrZero (addColumns (w1b_v1471_1 V) (V 1912))
@[expose] def w1b_v1564 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1562 V) (immWord (-1)))
@[expose] def w1b_v1565 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1561 V) (immWord (-1)))
@[expose] def w1b_v1566 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1559 V) (immWord (-1)))
@[expose] def w1b_v1567 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1558 V) (immWord (-1)))
@[expose] def w1b_v1568 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1556 V) (immWord (-1)))
@[expose] def w1b_v1569 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1555 V) (immWord (-1)))
@[expose] def w1b_v1570 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1553 V) (immWord (-1)))
@[expose] def w1b_v1571 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1552 V) (immWord (-1)))
@[expose] def w1b_v1572 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1550 V) (immWord (-1)))
@[expose] def w1b_v1573 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1549 V) (immWord (-1)))
@[expose] def w1b_v1574 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1547 V) (immWord (-1)))
@[expose] def w1b_v1575 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1546 V) (immWord (-1)))
@[expose] def w1b_v1576 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1544 V) (immWord (-1)))
@[expose] def w1b_v1577 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1543 V) (immWord (-1)))
@[expose] def w1b_v1578 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1541 V) (immWord (-1)))
@[expose] def w1b_v1579 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1540 V) (immWord (-1)))
@[expose] def w1b_v1580 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1538 V) (immWord (-1)))
@[expose] def w1b_v1581 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1537 V) (immWord (-1)))
@[expose] def w1b_v1582 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1535 V) (immWord (-1)))
@[expose] def w1b_v1583 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1534 V) (immWord (-1)))
@[expose] def w1b_v1584 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1532 V) (immWord (-1)))
@[expose] def w1b_v1585 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1531 V) (immWord (-1)))
@[expose] def w1b_v1586 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1529 V) (immWord (-1)))
@[expose] def w1b_v1587 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1528 V) (immWord (-1)))
@[expose] def w1b_v1588 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1526 V) (immWord (-1)))
@[expose] def w1b_v1589 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1525 V) (immWord (-1)))
@[expose] def w1b_v1590 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1523 V) (immWord (-1)))
@[expose] def w1b_v1591 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1522 V) (immWord (-1)))
@[expose] def w1b_v1592 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1520 V) (immWord (-1)))
@[expose] def w1b_v1593 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1519 V) (immWord (-1)))
@[expose] def w1b_v1594 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1517 V) (immWord (-1)))
@[expose] def w1b_v1595 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1516 V) (immWord (-1)))
@[expose] def w1b_v1596 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1514 V) (immWord (-1)))
@[expose] def w1b_v1597 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1513 V) (immWord (-1)))
@[expose] def w1b_v1598 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1511 V) (immWord (-1)))
@[expose] def w1b_v1599 (V : Nat → Value) : Value :=
  valOrZero (compareWords .gt .s (w1b_v1510 V) (immWord (-1)))

/-- The facts at pc 1467. -/
@[expose] def w1b_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1901, V 1901),
  (1912, V 1912),
  (1961, V 1961),
  (1962, V 1962),
  (1963, V 1963),
  (1964, V 1964),
  (1965, V 1965),
  (1966, V 1966),
  (1967, V 1967),
  (1968, V 1968),
  (1969, V 1969),
  (1970, V 1970),
  (1971, V 1971),
  (1972, V 1972),
  (1973, V 1973),
  (1974, V 1974),
  (1975, V 1975),
  (1976, V 1976),
  (1977, V 1977),
  (1978, V 1978),
  (1979, V 1979),
  (1980, V 1980),
  (1981, V 1981),
  (1982, V 1982),
  (1983, V 1983),
  (1984, V 1984),
  (1985, V 1985),
  (1986, V 1986),
  (1987, V 1987),
  (1988, V 1988),
  (1989, V 1989),
  (1990, V 1990),
  (1991, V 1991),
  (1992, V 1992)
]

/-- The facts at pc 1499. -/
@[expose] def w1b_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1011, w1b_v1467 V),
  (1014, w1b_v1469 V),
  (1015, w1b_v1470 V),
  (1017, w1b_v1471_1 V),
  (1018, w1b_v1472 V),
  (1021, w1b_v1474 V),
  (1022, w1b_v1475 V),
  (1025, w1b_v1477 V),
  (1026, w1b_v1478 V),
  (1029, w1b_v1480 V),
  (1030, w1b_v1481 V),
  (1033, w1b_v1483 V),
  (1034, w1b_v1484 V),
  (1037, w1b_v1486 V),
  (1038, w1b_v1487 V),
  (1041, w1b_v1489 V),
  (1042, w1b_v1490 V),
  (1045, w1b_v1492 V),
  (1046, w1b_v1493 V),
  (1049, w1b_v1495 V),
  (1050, w1b_v1496 V),
  (1051, w1b_v1497_0 V),
  (1053, w1b_v1498 V),
  (1912, V 1912),
  (1972, V 1972),
  (1973, V 1973),
  (1974, V 1974),
  (1975, V 1975),
  (1976, V 1976),
  (1977, V 1977),
  (1978, V 1978),
  (1979, V 1979),
  (1980, V 1980),
  (1981, V 1981),
  (1982, V 1982),
  (1983, V 1983),
  (1984, V 1984),
  (1985, V 1985),
  (1986, V 1986),
  (1987, V 1987),
  (1988, V 1988),
  (1989, V 1989),
  (1990, V 1990),
  (1991, V 1991),
  (1992, V 1992)
]

/-- The facts at pc 1531. -/
@[expose] def w1b_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1011, w1b_v1467 V),
  (1014, w1b_v1469 V),
  (1015, w1b_v1470 V),
  (1017, w1b_v1471_1 V),
  (1018, w1b_v1472 V),
  (1021, w1b_v1474 V),
  (1022, w1b_v1475 V),
  (1025, w1b_v1477 V),
  (1026, w1b_v1478 V),
  (1029, w1b_v1480 V),
  (1030, w1b_v1481 V),
  (1033, w1b_v1483 V),
  (1034, w1b_v1484 V),
  (1037, w1b_v1486 V),
  (1038, w1b_v1487 V),
  (1041, w1b_v1489 V),
  (1042, w1b_v1490 V),
  (1045, w1b_v1492 V),
  (1046, w1b_v1493 V),
  (1049, w1b_v1495 V),
  (1050, w1b_v1496 V),
  (1053, w1b_v1498 V),
  (1054, w1b_v1499 V),
  (1057, w1b_v1501 V),
  (1058, w1b_v1502 V),
  (1061, w1b_v1504 V),
  (1062, w1b_v1505 V),
  (1065, w1b_v1507 V),
  (1066, w1b_v1508 V),
  (1069, w1b_v1510 V),
  (1070, w1b_v1511 V),
  (1073, w1b_v1513 V),
  (1074, w1b_v1514 V),
  (1077, w1b_v1516 V),
  (1078, w1b_v1517 V),
  (1081, w1b_v1519 V),
  (1082, w1b_v1520 V),
  (1085, w1b_v1522 V),
  (1086, w1b_v1523 V),
  (1089, w1b_v1525 V),
  (1090, w1b_v1526 V),
  (1093, w1b_v1528 V),
  (1094, w1b_v1529 V),
  (1095, w1b_v1530_0 V),
  (1096, w1b_v1530_1 V),
  (1912, V 1912),
  (1983, V 1983),
  (1984, V 1984),
  (1985, V 1985),
  (1986, V 1986),
  (1987, V 1987),
  (1988, V 1988),
  (1989, V 1989),
  (1990, V 1990),
  (1991, V 1991),
  (1992, V 1992)
]

/-- The facts at pc 1563. -/
@[expose] def w1b_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (1014, w1b_v1469 V),
  (1015, w1b_v1470 V),
  (1017, w1b_v1471_1 V),
  (1018, w1b_v1472 V),
  (1021, w1b_v1474 V),
  (1022, w1b_v1475 V),
  (1025, w1b_v1477 V),
  (1026, w1b_v1478 V),
  (1029, w1b_v1480 V),
  (1030, w1b_v1481 V),
  (1033, w1b_v1483 V),
  (1034, w1b_v1484 V),
  (1037, w1b_v1486 V),
  (1038, w1b_v1487 V),
  (1041, w1b_v1489 V),
  (1042, w1b_v1490 V),
  (1045, w1b_v1492 V),
  (1046, w1b_v1493 V),
  (1049, w1b_v1495 V),
  (1050, w1b_v1496 V),
  (1053, w1b_v1498 V),
  (1054, w1b_v1499 V),
  (1057, w1b_v1501 V),
  (1058, w1b_v1502 V),
  (1061, w1b_v1504 V),
  (1062, w1b_v1505 V),
  (1065, w1b_v1507 V),
  (1066, w1b_v1508 V),
  (1069, w1b_v1510 V),
  (1070, w1b_v1511 V),
  (1073, w1b_v1513 V),
  (1074, w1b_v1514 V),
  (1077, w1b_v1516 V),
  (1078, w1b_v1517 V),
  (1081, w1b_v1519 V),
  (1082, w1b_v1520 V),
  (1085, w1b_v1522 V),
  (1086, w1b_v1523 V),
  (1089, w1b_v1525 V),
  (1090, w1b_v1526 V),
  (1093, w1b_v1528 V),
  (1094, w1b_v1529 V),
  (1097, w1b_v1531 V),
  (1098, w1b_v1532 V),
  (1101, w1b_v1534 V),
  (1102, w1b_v1535 V),
  (1105, w1b_v1537 V),
  (1106, w1b_v1538 V),
  (1109, w1b_v1540 V),
  (1110, w1b_v1541 V),
  (1113, w1b_v1543 V),
  (1114, w1b_v1544 V),
  (1117, w1b_v1546 V),
  (1118, w1b_v1547 V),
  (1121, w1b_v1549 V),
  (1122, w1b_v1550 V),
  (1125, w1b_v1552 V),
  (1126, w1b_v1553 V),
  (1129, w1b_v1555 V),
  (1130, w1b_v1556 V),
  (1133, w1b_v1558 V),
  (1134, w1b_v1559 V),
  (1137, w1b_v1561 V),
  (1138, w1b_v1562 V),
  (1912, V 1912)
]

/-- The facts at pc 1595. -/
@[expose] def w1b_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (98, w1b_v1564 V),
  (99, w1b_v1565 V),
  (100, w1b_v1566 V),
  (101, w1b_v1567 V),
  (102, w1b_v1568 V),
  (103, w1b_v1569 V),
  (104, w1b_v1570 V),
  (105, w1b_v1571 V),
  (106, w1b_v1572 V),
  (107, w1b_v1573 V),
  (108, w1b_v1574 V),
  (109, w1b_v1575 V),
  (110, w1b_v1576 V),
  (111, w1b_v1577 V),
  (112, w1b_v1578 V),
  (113, w1b_v1579 V),
  (114, w1b_v1580 V),
  (115, w1b_v1581 V),
  (116, w1b_v1582 V),
  (117, w1b_v1583 V),
  (118, w1b_v1584 V),
  (119, w1b_v1585 V),
  (120, w1b_v1586 V),
  (121, w1b_v1587 V),
  (122, w1b_v1588 V),
  (123, w1b_v1589 V),
  (124, w1b_v1590 V),
  (125, w1b_v1591 V),
  (126, w1b_v1592 V),
  (127, w1b_v1593 V),
  (128, w1b_v1594 V),
  (1014, w1b_v1469 V),
  (1015, w1b_v1470 V),
  (1018, w1b_v1472 V),
  (1021, w1b_v1474 V),
  (1022, w1b_v1475 V),
  (1025, w1b_v1477 V),
  (1026, w1b_v1478 V),
  (1029, w1b_v1480 V),
  (1030, w1b_v1481 V),
  (1033, w1b_v1483 V),
  (1034, w1b_v1484 V),
  (1037, w1b_v1486 V),
  (1038, w1b_v1487 V),
  (1041, w1b_v1489 V),
  (1042, w1b_v1490 V),
  (1045, w1b_v1492 V),
  (1046, w1b_v1493 V),
  (1049, w1b_v1495 V),
  (1050, w1b_v1496 V),
  (1053, w1b_v1498 V),
  (1054, w1b_v1499 V),
  (1057, w1b_v1501 V),
  (1058, w1b_v1502 V),
  (1061, w1b_v1504 V),
  (1062, w1b_v1505 V),
  (1065, w1b_v1507 V),
  (1066, w1b_v1508 V),
  (1069, w1b_v1510 V),
  (1070, w1b_v1511 V),
  (1073, w1b_v1513 V),
  (1074, w1b_v1514 V),
  (1077, w1b_v1516 V),
  (1139, w1b_v1563 V)
]

/-- The facts at pc 1600. -/
@[expose] def w1b_facts5 (V : Nat → Value) : List (Nat × Value) := [
  (98, w1b_v1564 V),
  (99, w1b_v1565 V),
  (100, w1b_v1566 V),
  (101, w1b_v1567 V),
  (102, w1b_v1568 V),
  (103, w1b_v1569 V),
  (104, w1b_v1570 V),
  (105, w1b_v1571 V),
  (106, w1b_v1572 V),
  (107, w1b_v1573 V),
  (108, w1b_v1574 V),
  (109, w1b_v1575 V),
  (110, w1b_v1576 V),
  (111, w1b_v1577 V),
  (112, w1b_v1578 V),
  (113, w1b_v1579 V),
  (114, w1b_v1580 V),
  (115, w1b_v1581 V),
  (116, w1b_v1582 V),
  (117, w1b_v1583 V),
  (118, w1b_v1584 V),
  (119, w1b_v1585 V),
  (120, w1b_v1586 V),
  (121, w1b_v1587 V),
  (122, w1b_v1588 V),
  (123, w1b_v1589 V),
  (124, w1b_v1590 V),
  (125, w1b_v1591 V),
  (126, w1b_v1592 V),
  (127, w1b_v1593 V),
  (128, w1b_v1594 V),
  (129, w1b_v1595 V),
  (130, w1b_v1596 V),
  (131, w1b_v1597 V),
  (132, w1b_v1598 V),
  (133, w1b_v1599 V),
  (1014, w1b_v1469 V),
  (1015, w1b_v1470 V),
  (1018, w1b_v1472 V),
  (1021, w1b_v1474 V),
  (1022, w1b_v1475 V),
  (1025, w1b_v1477 V),
  (1026, w1b_v1478 V),
  (1029, w1b_v1480 V),
  (1030, w1b_v1481 V),
  (1033, w1b_v1483 V),
  (1034, w1b_v1484 V),
  (1037, w1b_v1486 V),
  (1038, w1b_v1487 V),
  (1041, w1b_v1489 V),
  (1042, w1b_v1490 V),
  (1045, w1b_v1492 V),
  (1046, w1b_v1493 V),
  (1049, w1b_v1495 V),
  (1050, w1b_v1496 V),
  (1053, w1b_v1498 V),
  (1054, w1b_v1499 V),
  (1057, w1b_v1501 V),
  (1058, w1b_v1502 V),
  (1061, w1b_v1504 V),
  (1062, w1b_v1505 V),
  (1065, w1b_v1507 V),
  (1066, w1b_v1508 V),
  (1139, w1b_v1563 V)
]

private def columnSteps0 : List ScoreStep := [
  .add 1011 1901 1912,
  .unpack 1012 1013 1962,
  .sub 1014 1013 1011,
  .sub 1015 1012 1011,
  .unpack 1016 1017 1961,
  .sub 1018 1016 1011,
  .unpack 1019 1020 1963,
  .sub 1021 1020 1011,
  .sub 1022 1019 1011,
  .unpack 1023 1024 1964,
  .sub 1025 1024 1011,
  .sub 1026 1023 1011,
  .unpack 1027 1028 1965,
  .sub 1029 1028 1011,
  .sub 1030 1027 1011,
  .unpack 1031 1032 1966,
  .sub 1033 1032 1011,
  .sub 1034 1031 1011,
  .unpack 1035 1036 1967,
  .sub 1037 1036 1011,
  .sub 1038 1035 1011,
  .unpack 1039 1040 1968,
  .sub 1041 1040 1011,
  .sub 1042 1039 1011,
  .unpack 1043 1044 1969,
  .sub 1045 1044 1011,
  .sub 1046 1043 1011,
  .unpack 1047 1048 1970,
  .sub 1049 1048 1011,
  .sub 1050 1047 1011,
  .unpack 1051 1052 1971,
  .sub 1053 1052 1011
]

private theorem columnCode0 : checkCodeTable kernel (scoreCode 1467 columnSteps0) := by
  refine
    scoreCode_cons (code_at% 1467) (scoreCode_cons (code_at% 1468)
      (scoreCode_cons (code_at% 1469) (scoreCode_cons (code_at% 1470)
      (scoreCode_cons (code_at% 1471) (scoreCode_cons (code_at% 1472)
      (scoreCode_cons (code_at% 1473) (scoreCode_cons (code_at% 1474)
      (scoreCode_cons (code_at% 1475) (scoreCode_cons (code_at% 1476)
      (scoreCode_cons (code_at% 1477) (scoreCode_cons (code_at% 1478)
      (scoreCode_cons (code_at% 1479) (scoreCode_cons (code_at% 1480)
      (scoreCode_cons (code_at% 1481) (scoreCode_cons (code_at% 1482)
      (scoreCode_cons (code_at% 1483) (scoreCode_cons (code_at% 1484)
      (scoreCode_cons (code_at% 1485) (scoreCode_cons (code_at% 1486)
      (scoreCode_cons (code_at% 1487) (scoreCode_cons (code_at% 1488)
      (scoreCode_cons (code_at% 1489) (scoreCode_cons (code_at% 1490)
      (scoreCode_cons (code_at% 1491) (scoreCode_cons (code_at% 1492)
      (scoreCode_cons (code_at% 1493) (scoreCode_cons (code_at% 1494)
      (scoreCode_cons (code_at% 1495) (scoreCode_cons (code_at% 1496)
      (scoreCode_cons (code_at% 1497) (scoreCode_cons (code_at% 1498)
        rfl)))))))))))))))))))))))))))))))

private theorem columnPiece0 (V : Nat → Value) :
    WindowRun L g 32 1467 (w1b_facts0 V) (w1b_facts1 V)
      (scoreCondition (w1b_facts0 V) columnSteps0) :=
  scorePiece columnCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def columnSteps1 : List ScoreStep := [
  .sub 1054 1051 1011,
  .unpack 1055 1056 1972,
  .sub 1057 1056 1011,
  .sub 1058 1055 1011,
  .unpack 1059 1060 1973,
  .sub 1061 1060 1011,
  .sub 1062 1059 1011,
  .unpack 1063 1064 1974,
  .sub 1065 1064 1011,
  .sub 1066 1063 1011,
  .unpack 1067 1068 1975,
  .sub 1069 1068 1011,
  .sub 1070 1067 1011,
  .unpack 1071 1072 1976,
  .sub 1073 1072 1011,
  .sub 1074 1071 1011,
  .unpack 1075 1076 1977,
  .sub 1077 1076 1011,
  .sub 1078 1075 1011,
  .unpack 1079 1080 1978,
  .sub 1081 1080 1011,
  .sub 1082 1079 1011,
  .unpack 1083 1084 1979,
  .sub 1085 1084 1011,
  .sub 1086 1083 1011,
  .unpack 1087 1088 1980,
  .sub 1089 1088 1011,
  .sub 1090 1087 1011,
  .unpack 1091 1092 1981,
  .sub 1093 1092 1011,
  .sub 1094 1091 1011,
  .unpack 1095 1096 1982
]

private theorem columnCode1 : checkCodeTable kernel (scoreCode 1499 columnSteps1) := by
  refine
    scoreCode_cons (code_at% 1499) (scoreCode_cons (code_at% 1500)
      (scoreCode_cons (code_at% 1501) (scoreCode_cons (code_at% 1502)
      (scoreCode_cons (code_at% 1503) (scoreCode_cons (code_at% 1504)
      (scoreCode_cons (code_at% 1505) (scoreCode_cons (code_at% 1506)
      (scoreCode_cons (code_at% 1507) (scoreCode_cons (code_at% 1508)
      (scoreCode_cons (code_at% 1509) (scoreCode_cons (code_at% 1510)
      (scoreCode_cons (code_at% 1511) (scoreCode_cons (code_at% 1512)
      (scoreCode_cons (code_at% 1513) (scoreCode_cons (code_at% 1514)
      (scoreCode_cons (code_at% 1515) (scoreCode_cons (code_at% 1516)
      (scoreCode_cons (code_at% 1517) (scoreCode_cons (code_at% 1518)
      (scoreCode_cons (code_at% 1519) (scoreCode_cons (code_at% 1520)
      (scoreCode_cons (code_at% 1521) (scoreCode_cons (code_at% 1522)
      (scoreCode_cons (code_at% 1523) (scoreCode_cons (code_at% 1524)
      (scoreCode_cons (code_at% 1525) (scoreCode_cons (code_at% 1526)
      (scoreCode_cons (code_at% 1527) (scoreCode_cons (code_at% 1528)
      (scoreCode_cons (code_at% 1529) (scoreCode_cons (code_at% 1530)
        rfl)))))))))))))))))))))))))))))))

private theorem columnPiece1 (V : Nat → Value) :
    WindowRun L g 32 1499 (w1b_facts1 V) (w1b_facts2 V)
      (scoreCondition (w1b_facts1 V) columnSteps1) :=
  scorePiece columnCode1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def columnSteps2 : List ScoreStep := [
  .sub 1097 1096 1011,
  .sub 1098 1095 1011,
  .unpack 1099 1100 1983,
  .sub 1101 1100 1011,
  .sub 1102 1099 1011,
  .unpack 1103 1104 1984,
  .sub 1105 1104 1011,
  .sub 1106 1103 1011,
  .unpack 1107 1108 1985,
  .sub 1109 1108 1011,
  .sub 1110 1107 1011,
  .unpack 1111 1112 1986,
  .sub 1113 1112 1011,
  .sub 1114 1111 1011,
  .unpack 1115 1116 1987,
  .sub 1117 1116 1011,
  .sub 1118 1115 1011,
  .unpack 1119 1120 1988,
  .sub 1121 1120 1011,
  .sub 1122 1119 1011,
  .unpack 1123 1124 1989,
  .sub 1125 1124 1011,
  .sub 1126 1123 1011,
  .unpack 1127 1128 1990,
  .sub 1129 1128 1011,
  .sub 1130 1127 1011,
  .unpack 1131 1132 1991,
  .sub 1133 1132 1011,
  .sub 1134 1131 1011,
  .unpack 1135 1136 1992,
  .sub 1137 1136 1011,
  .sub 1138 1135 1011
]

private theorem columnCode2 : checkCodeTable kernel (scoreCode 1531 columnSteps2) := by
  refine
    scoreCode_cons (code_at% 1531) (scoreCode_cons (code_at% 1532)
      (scoreCode_cons (code_at% 1533) (scoreCode_cons (code_at% 1534)
      (scoreCode_cons (code_at% 1535) (scoreCode_cons (code_at% 1536)
      (scoreCode_cons (code_at% 1537) (scoreCode_cons (code_at% 1538)
      (scoreCode_cons (code_at% 1539) (scoreCode_cons (code_at% 1540)
      (scoreCode_cons (code_at% 1541) (scoreCode_cons (code_at% 1542)
      (scoreCode_cons (code_at% 1543) (scoreCode_cons (code_at% 1544)
      (scoreCode_cons (code_at% 1545) (scoreCode_cons (code_at% 1546)
      (scoreCode_cons (code_at% 1547) (scoreCode_cons (code_at% 1548)
      (scoreCode_cons (code_at% 1549) (scoreCode_cons (code_at% 1550)
      (scoreCode_cons (code_at% 1551) (scoreCode_cons (code_at% 1552)
      (scoreCode_cons (code_at% 1553) (scoreCode_cons (code_at% 1554)
      (scoreCode_cons (code_at% 1555) (scoreCode_cons (code_at% 1556)
      (scoreCode_cons (code_at% 1557) (scoreCode_cons (code_at% 1558)
      (scoreCode_cons (code_at% 1559) (scoreCode_cons (code_at% 1560)
      (scoreCode_cons (code_at% 1561) (scoreCode_cons (code_at% 1562)
        rfl)))))))))))))))))))))))))))))))

private theorem columnPiece2 (V : Nat → Value) :
    WindowRun L g 32 1531 (w1b_facts2 V) (w1b_facts3 V)
      (scoreCondition (w1b_facts2 V) columnSteps2) :=
  scorePiece columnCode2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def columnSteps3 : List ScoreStep := [
  .add 1139 1017 1912,
  .test .nonnegative 98 1138,
  .test .nonnegative 99 1137,
  .test .nonnegative 100 1134,
  .test .nonnegative 101 1133,
  .test .nonnegative 102 1130,
  .test .nonnegative 103 1129,
  .test .nonnegative 104 1126,
  .test .nonnegative 105 1125,
  .test .nonnegative 106 1122,
  .test .nonnegative 107 1121,
  .test .nonnegative 108 1118,
  .test .nonnegative 109 1117,
  .test .nonnegative 110 1114,
  .test .nonnegative 111 1113,
  .test .nonnegative 112 1110,
  .test .nonnegative 113 1109,
  .test .nonnegative 114 1106,
  .test .nonnegative 115 1105,
  .test .nonnegative 116 1102,
  .test .nonnegative 117 1101,
  .test .nonnegative 118 1098,
  .test .nonnegative 119 1097,
  .test .nonnegative 120 1094,
  .test .nonnegative 121 1093,
  .test .nonnegative 122 1090,
  .test .nonnegative 123 1089,
  .test .nonnegative 124 1086,
  .test .nonnegative 125 1085,
  .test .nonnegative 126 1082,
  .test .nonnegative 127 1081,
  .test .nonnegative 128 1078
]

private theorem columnCode3 : checkCodeTable kernel (scoreCode 1563 columnSteps3) := by
  refine
    scoreCode_cons (code_at% 1563) (scoreCode_cons (code_at% 1564)
      (scoreCode_cons (code_at% 1565) (scoreCode_cons (code_at% 1566)
      (scoreCode_cons (code_at% 1567) (scoreCode_cons (code_at% 1568)
      (scoreCode_cons (code_at% 1569) (scoreCode_cons (code_at% 1570)
      (scoreCode_cons (code_at% 1571) (scoreCode_cons (code_at% 1572)
      (scoreCode_cons (code_at% 1573) (scoreCode_cons (code_at% 1574)
      (scoreCode_cons (code_at% 1575) (scoreCode_cons (code_at% 1576)
      (scoreCode_cons (code_at% 1577) (scoreCode_cons (code_at% 1578)
      (scoreCode_cons (code_at% 1579) (scoreCode_cons (code_at% 1580)
      (scoreCode_cons (code_at% 1581) (scoreCode_cons (code_at% 1582)
      (scoreCode_cons (code_at% 1583) (scoreCode_cons (code_at% 1584)
      (scoreCode_cons (code_at% 1585) (scoreCode_cons (code_at% 1586)
      (scoreCode_cons (code_at% 1587) (scoreCode_cons (code_at% 1588)
      (scoreCode_cons (code_at% 1589) (scoreCode_cons (code_at% 1590)
      (scoreCode_cons (code_at% 1591) (scoreCode_cons (code_at% 1592)
      (scoreCode_cons (code_at% 1593) (scoreCode_cons (code_at% 1594)
        rfl)))))))))))))))))))))))))))))))

private theorem columnPiece3 (V : Nat → Value) :
    WindowRun L g 32 1563 (w1b_facts3 V) (w1b_facts4 V)
      (scoreCondition (w1b_facts3 V) columnSteps3) :=
  scorePiece columnCode3 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def columnSteps4 : List ScoreStep := [
  .test .nonnegative 129 1077,
  .test .nonnegative 130 1074,
  .test .nonnegative 131 1073,
  .test .nonnegative 132 1070,
  .test .nonnegative 133 1069
]

private theorem columnCode4 : checkCodeTable kernel (scoreCode 1595 columnSteps4) := by
  refine
    scoreCode_cons (code_at% 1595) (scoreCode_cons (code_at% 1596)
      (scoreCode_cons (code_at% 1597) (scoreCode_cons (code_at% 1598)
      (scoreCode_cons (code_at% 1599)
        rfl))))

private theorem columnPiece4 (V : Nat → Value) :
    WindowRun L g 5 1595 (w1b_facts4 V) (w1b_facts5 V)
      (scoreCondition (w1b_facts4 V) columnSteps4) :=
  scorePiece columnCode4 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)


/-- Every instruction in the column-comparison window reads admissible values. -/
def w1b_cond (V : Nat → Value) : Prop :=
  (((scoreCondition (w1b_facts0 V) columnSteps0 ∧
    scoreCondition (w1b_facts1 V) columnSteps1) ∧
    scoreCondition (w1b_facts2 V) columnSteps2) ∧
    scoreCondition (w1b_facts3 V) columnSteps3) ∧
    scoreCondition (w1b_facts4 V) columnSteps4

/-- The window computes the column differences and predicates used to mask the scores. -/
theorem w1b_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1467 (w1b_facts0 V)) :
    (w1b_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 133 t = some u ∧ At u 1600 (w1b_facts5 V)) ∧
    (¬ w1b_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp
    (windowRun_comp
      (windowRun_comp (windowRun_comp (columnPiece0 V) (columnPiece1 V)) (columnPiece2 V))
      (columnPiece3 V))
    (columnPiece4 V) t ht

/-! ## The relative-bias window at pcs 1303–1465 -/

@[expose] def w1a_v1303_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1947)).1
@[expose] def w1a_v1303_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1947)).2
@[expose] def w1a_v1304 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1303_1 V))
@[expose] def w1a_v1305 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1303_0 V))
@[expose] def w1a_v1306 (V : Nat → Value) : Value :=
  joinValue (w1a_v1305 V) (w1a_v1304 V)
@[expose] def w1a_v1307_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1946)).1
@[expose] def w1a_v1307_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1946)).2
@[expose] def w1a_v1308 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1307_1 V))
@[expose] def w1a_v1309 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1307_0 V))
@[expose] def w1a_v1310 (V : Nat → Value) : Value :=
  joinValue (w1a_v1309 V) (w1a_v1308 V)
@[expose] def w1a_v1311_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1945)).1
@[expose] def w1a_v1311_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1945)).2
@[expose] def w1a_v1312 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1311_1 V))
@[expose] def w1a_v1313 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1311_0 V))
@[expose] def w1a_v1314 (V : Nat → Value) : Value :=
  joinValue (w1a_v1313 V) (w1a_v1312 V)
@[expose] def w1a_v1315_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1944)).1
@[expose] def w1a_v1315_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1944)).2
@[expose] def w1a_v1316 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1315_1 V))
@[expose] def w1a_v1317 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1315_0 V))
@[expose] def w1a_v1318 (V : Nat → Value) : Value :=
  joinValue (w1a_v1317 V) (w1a_v1316 V)
@[expose] def w1a_v1319_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1943)).1
@[expose] def w1a_v1319_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1943)).2
@[expose] def w1a_v1320 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1319_1 V))
@[expose] def w1a_v1321 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1319_0 V))
@[expose] def w1a_v1322 (V : Nat → Value) : Value :=
  joinValue (w1a_v1321 V) (w1a_v1320 V)
@[expose] def w1a_v1323_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1942)).1
@[expose] def w1a_v1323_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1942)).2
@[expose] def w1a_v1324 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1323_1 V))
@[expose] def w1a_v1325 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1323_0 V))
@[expose] def w1a_v1326 (V : Nat → Value) : Value :=
  joinValue (w1a_v1325 V) (w1a_v1324 V)
@[expose] def w1a_v1327_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1941)).1
@[expose] def w1a_v1327_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1941)).2
@[expose] def w1a_v1328 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1327_1 V))
@[expose] def w1a_v1329 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1327_0 V))
@[expose] def w1a_v1330 (V : Nat → Value) : Value :=
  joinValue (w1a_v1329 V) (w1a_v1328 V)
@[expose] def w1a_v1331_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1940)).1
@[expose] def w1a_v1331_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1940)).2
@[expose] def w1a_v1332 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1331_1 V))
@[expose] def w1a_v1333 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1331_0 V))
@[expose] def w1a_v1334 (V : Nat → Value) : Value :=
  joinValue (w1a_v1333 V) (w1a_v1332 V)
@[expose] def w1a_v1335_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1939)).1
@[expose] def w1a_v1335_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1939)).2
@[expose] def w1a_v1336 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1335_1 V))
@[expose] def w1a_v1337 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1335_0 V))
@[expose] def w1a_v1338 (V : Nat → Value) : Value :=
  joinValue (w1a_v1337 V) (w1a_v1336 V)
@[expose] def w1a_v1339_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1938)).1
@[expose] def w1a_v1339_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1938)).2
@[expose] def w1a_v1340 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1339_1 V))
@[expose] def w1a_v1341 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1339_0 V))
@[expose] def w1a_v1342 (V : Nat → Value) : Value :=
  joinValue (w1a_v1341 V) (w1a_v1340 V)
@[expose] def w1a_v1343_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1937)).1
@[expose] def w1a_v1343_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1937)).2
@[expose] def w1a_v1344 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1343_1 V))
@[expose] def w1a_v1345 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1343_0 V))
@[expose] def w1a_v1346 (V : Nat → Value) : Value :=
  joinValue (w1a_v1345 V) (w1a_v1344 V)
@[expose] def w1a_v1347_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1936)).1
@[expose] def w1a_v1347_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1936)).2
@[expose] def w1a_v1348 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1347_1 V))
@[expose] def w1a_v1349 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1347_0 V))
@[expose] def w1a_v1350 (V : Nat → Value) : Value :=
  joinValue (w1a_v1349 V) (w1a_v1348 V)
@[expose] def w1a_v1351_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1935)).1
@[expose] def w1a_v1351_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1935)).2
@[expose] def w1a_v1352 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1351_1 V))
@[expose] def w1a_v1353 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1351_0 V))
@[expose] def w1a_v1354 (V : Nat → Value) : Value :=
  joinValue (w1a_v1353 V) (w1a_v1352 V)
@[expose] def w1a_v1355_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1934)).1
@[expose] def w1a_v1355_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1934)).2
@[expose] def w1a_v1356 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1355_1 V))
@[expose] def w1a_v1357 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1355_0 V))
@[expose] def w1a_v1358 (V : Nat → Value) : Value :=
  joinValue (w1a_v1357 V) (w1a_v1356 V)
@[expose] def w1a_v1359_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1933)).1
@[expose] def w1a_v1359_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1933)).2
@[expose] def w1a_v1360 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1359_1 V))
@[expose] def w1a_v1361 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1359_0 V))
@[expose] def w1a_v1362 (V : Nat → Value) : Value :=
  joinValue (w1a_v1361 V) (w1a_v1360 V)
@[expose] def w1a_v1363_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1932)).1
@[expose] def w1a_v1363_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1932)).2
@[expose] def w1a_v1364 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1363_1 V))
@[expose] def w1a_v1365 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1363_0 V))
@[expose] def w1a_v1366 (V : Nat → Value) : Value :=
  joinValue (w1a_v1365 V) (w1a_v1364 V)
@[expose] def w1a_v1367_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1931)).1
@[expose] def w1a_v1367_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1931)).2
@[expose] def w1a_v1368 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1367_1 V))
@[expose] def w1a_v1369 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1367_0 V))
@[expose] def w1a_v1370 (V : Nat → Value) : Value :=
  joinValue (w1a_v1369 V) (w1a_v1368 V)
@[expose] def w1a_v1371_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1930)).1
@[expose] def w1a_v1371_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1930)).2
@[expose] def w1a_v1372 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1371_1 V))
@[expose] def w1a_v1373 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1371_0 V))
@[expose] def w1a_v1374 (V : Nat → Value) : Value :=
  joinValue (w1a_v1373 V) (w1a_v1372 V)
@[expose] def w1a_v1375_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1929)).1
@[expose] def w1a_v1375_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1929)).2
@[expose] def w1a_v1376 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1375_1 V))
@[expose] def w1a_v1377 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1375_0 V))
@[expose] def w1a_v1378 (V : Nat → Value) : Value :=
  joinValue (w1a_v1377 V) (w1a_v1376 V)
@[expose] def w1a_v1379_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1928)).1
@[expose] def w1a_v1379_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1928)).2
@[expose] def w1a_v1380 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1379_1 V))
@[expose] def w1a_v1381 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1379_0 V))
@[expose] def w1a_v1382 (V : Nat → Value) : Value :=
  joinValue (w1a_v1381 V) (w1a_v1380 V)
@[expose] def w1a_v1383_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1927)).1
@[expose] def w1a_v1383_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1927)).2
@[expose] def w1a_v1384 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1383_1 V))
@[expose] def w1a_v1385 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1383_0 V))
@[expose] def w1a_v1386 (V : Nat → Value) : Value :=
  joinValue (w1a_v1385 V) (w1a_v1384 V)
@[expose] def w1a_v1387_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1926)).1
@[expose] def w1a_v1387_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1926)).2
@[expose] def w1a_v1388 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1387_1 V))
@[expose] def w1a_v1389 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1387_0 V))
@[expose] def w1a_v1390 (V : Nat → Value) : Value :=
  joinValue (w1a_v1389 V) (w1a_v1388 V)
@[expose] def w1a_v1391_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1925)).1
@[expose] def w1a_v1391_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1925)).2
@[expose] def w1a_v1392 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1391_1 V))
@[expose] def w1a_v1393 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1391_0 V))
@[expose] def w1a_v1394 (V : Nat → Value) : Value :=
  joinValue (w1a_v1393 V) (w1a_v1392 V)
@[expose] def w1a_v1395_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1924)).1
@[expose] def w1a_v1395_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1924)).2
@[expose] def w1a_v1396 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1395_1 V))
@[expose] def w1a_v1397 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1395_0 V))
@[expose] def w1a_v1398 (V : Nat → Value) : Value :=
  joinValue (w1a_v1397 V) (w1a_v1396 V)
@[expose] def w1a_v1399_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1923)).1
@[expose] def w1a_v1399_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1923)).2
@[expose] def w1a_v1400 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1399_1 V))
@[expose] def w1a_v1401 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1399_0 V))
@[expose] def w1a_v1402 (V : Nat → Value) : Value :=
  joinValue (w1a_v1401 V) (w1a_v1400 V)
@[expose] def w1a_v1403_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1922)).1
@[expose] def w1a_v1403_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1922)).2
@[expose] def w1a_v1404 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1403_1 V))
@[expose] def w1a_v1405 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1403_0 V))
@[expose] def w1a_v1406 (V : Nat → Value) : Value :=
  joinValue (w1a_v1405 V) (w1a_v1404 V)
@[expose] def w1a_v1407_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1921)).1
@[expose] def w1a_v1407_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1921)).2
@[expose] def w1a_v1408 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1407_1 V))
@[expose] def w1a_v1409 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1407_0 V))
@[expose] def w1a_v1410 (V : Nat → Value) : Value :=
  joinValue (w1a_v1409 V) (w1a_v1408 V)
@[expose] def w1a_v1411_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1920)).1
@[expose] def w1a_v1411_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1920)).2
@[expose] def w1a_v1412 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1411_1 V))
@[expose] def w1a_v1413 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1411_0 V))
@[expose] def w1a_v1414 (V : Nat → Value) : Value :=
  joinValue (w1a_v1413 V) (w1a_v1412 V)
@[expose] def w1a_v1415_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1919)).1
@[expose] def w1a_v1415_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1919)).2
@[expose] def w1a_v1416 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1415_1 V))
@[expose] def w1a_v1417 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1415_0 V))
@[expose] def w1a_v1418 (V : Nat → Value) : Value :=
  joinValue (w1a_v1417 V) (w1a_v1416 V)
@[expose] def w1a_v1419_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1918)).1
@[expose] def w1a_v1419_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1918)).2
@[expose] def w1a_v1420 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1419_1 V))
@[expose] def w1a_v1421 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1419_0 V))
@[expose] def w1a_v1422 (V : Nat → Value) : Value :=
  joinValue (w1a_v1421 V) (w1a_v1420 V)
@[expose] def w1a_v1423_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1917)).1
@[expose] def w1a_v1423_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1917)).2
@[expose] def w1a_v1424 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1423_1 V))
@[expose] def w1a_v1425 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1423_0 V))
@[expose] def w1a_v1426 (V : Nat → Value) : Value :=
  joinValue (w1a_v1425 V) (w1a_v1424 V)
@[expose] def w1a_v1427_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1916)).1
@[expose] def w1a_v1427_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1916)).2
@[expose] def w1a_v1428 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1427_1 V))
@[expose] def w1a_v1429 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (widenBias (w1a_v1427_0 V))
@[expose] def w1a_v1430 (V : Nat → Value) : Value :=
  joinValue (w1a_v1429 V) (w1a_v1428 V)
@[expose] def w1a_v1431 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1430 V) (V 1960) (V 2447))
@[expose] def w1a_v1432 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1426 V) (V 1960) (V 2448))
@[expose] def w1a_v1433 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1422 V) (V 1960) (V 2449))
@[expose] def w1a_v1434 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1418 V) (V 1960) (V 2450))
@[expose] def w1a_v1435 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1414 V) (V 1960) (V 2451))
@[expose] def w1a_v1436 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1410 V) (V 1960) (V 2452))
@[expose] def w1a_v1437 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1406 V) (V 1960) (V 2453))
@[expose] def w1a_v1438 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1402 V) (V 1960) (V 2454))
@[expose] def w1a_v1439 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1398 V) (V 1960) (V 2455))
@[expose] def w1a_v1440 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1394 V) (V 1960) (V 2456))
@[expose] def w1a_v1441 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1390 V) (V 1960) (V 2457))
@[expose] def w1a_v1442 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1386 V) (V 1960) (V 2458))
@[expose] def w1a_v1443 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1382 V) (V 1960) (V 2459))
@[expose] def w1a_v1444 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1378 V) (V 1960) (V 2460))
@[expose] def w1a_v1445 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1374 V) (V 1960) (V 2461))
@[expose] def w1a_v1446 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1370 V) (V 1960) (V 2462))
@[expose] def w1a_v1447 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1366 V) (V 1960) (V 2463))
@[expose] def w1a_v1448 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1362 V) (V 1960) (V 2464))
@[expose] def w1a_v1449 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1358 V) (V 1960) (V 2465))
@[expose] def w1a_v1450 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1354 V) (V 1960) (V 2466))
@[expose] def w1a_v1451 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1350 V) (V 1960) (V 2467))
@[expose] def w1a_v1452 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1346 V) (V 1960) (V 2468))
@[expose] def w1a_v1453 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1342 V) (V 1960) (V 2469))
@[expose] def w1a_v1454 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1338 V) (V 1960) (V 2470))
@[expose] def w1a_v1455 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1334 V) (V 1960) (V 2471))
@[expose] def w1a_v1456 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1330 V) (V 1960) (V 2472))
@[expose] def w1a_v1457 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1326 V) (V 1960) (V 2473))
@[expose] def w1a_v1458 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1322 V) (V 1960) (V 2474))
@[expose] def w1a_v1459 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1318 V) (V 1960) (V 2475))
@[expose] def w1a_v1460 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1314 V) (V 1960) (V 2476))
@[expose] def w1a_v1461 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1310 V) (V 1960) (V 2477))
@[expose] def w1a_v1462 (V : Nat → Value) : Value :=
  okVal (.bits 64 0) (biasFma (w1a_v1306 V) (V 1960) (V 2478))
@[expose] def w1a_v1463 (V : Nat → Value) : Value :=
  valOrZero (addColumns (V 1912) (immWord 127))
@[expose] def w1a_v1464 (V : Nat → Value) : Value :=
  valOrZero (compareWords .le .s (w1a_v1463 V) (V 482))
@[expose] def w1a_v1465 (V : Nat → Value) : Value :=
  valOrZero (narrowIndex (V 1956))

/-- The facts at pc 1303. -/
@[expose] def w1a_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (1912, V 1912),
  (1916, V 1916),
  (1917, V 1917),
  (1918, V 1918),
  (1919, V 1919),
  (1920, V 1920),
  (1921, V 1921),
  (1922, V 1922),
  (1923, V 1923),
  (1924, V 1924),
  (1925, V 1925),
  (1926, V 1926),
  (1927, V 1927),
  (1928, V 1928),
  (1929, V 1929),
  (1930, V 1930),
  (1931, V 1931),
  (1932, V 1932),
  (1933, V 1933),
  (1934, V 1934),
  (1935, V 1935),
  (1936, V 1936),
  (1937, V 1937),
  (1938, V 1938),
  (1939, V 1939),
  (1940, V 1940),
  (1941, V 1941),
  (1942, V 1942),
  (1943, V 1943),
  (1944, V 1944),
  (1945, V 1945),
  (1946, V 1946),
  (1947, V 1947),
  (1956, V 1956),
  (1960, V 1960),
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1335. -/
@[expose] def w1a_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (1912, V 1912),
  (1916, V 1916),
  (1917, V 1917),
  (1918, V 1918),
  (1919, V 1919),
  (1920, V 1920),
  (1921, V 1921),
  (1922, V 1922),
  (1923, V 1923),
  (1924, V 1924),
  (1925, V 1925),
  (1926, V 1926),
  (1927, V 1927),
  (1928, V 1928),
  (1929, V 1929),
  (1930, V 1930),
  (1931, V 1931),
  (1932, V 1932),
  (1933, V 1933),
  (1934, V 1934),
  (1935, V 1935),
  (1936, V 1936),
  (1937, V 1937),
  (1938, V 1938),
  (1939, V 1939),
  (1956, V 1956),
  (1960, V 1960),
  (2275, w1a_v1306 V),
  (2276, w1a_v1310 V),
  (2277, w1a_v1314 V),
  (2278, w1a_v1318 V),
  (2279, w1a_v1322 V),
  (2280, w1a_v1326 V),
  (2281, w1a_v1330 V),
  (2282, w1a_v1334 V),
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1367. -/
@[expose] def w1a_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (1912, V 1912),
  (1916, V 1916),
  (1917, V 1917),
  (1918, V 1918),
  (1919, V 1919),
  (1920, V 1920),
  (1921, V 1921),
  (1922, V 1922),
  (1923, V 1923),
  (1924, V 1924),
  (1925, V 1925),
  (1926, V 1926),
  (1927, V 1927),
  (1928, V 1928),
  (1929, V 1929),
  (1930, V 1930),
  (1931, V 1931),
  (1956, V 1956),
  (1960, V 1960),
  (2275, w1a_v1306 V),
  (2276, w1a_v1310 V),
  (2277, w1a_v1314 V),
  (2278, w1a_v1318 V),
  (2279, w1a_v1322 V),
  (2280, w1a_v1326 V),
  (2281, w1a_v1330 V),
  (2282, w1a_v1334 V),
  (2283, w1a_v1338 V),
  (2284, w1a_v1342 V),
  (2285, w1a_v1346 V),
  (2286, w1a_v1350 V),
  (2287, w1a_v1354 V),
  (2288, w1a_v1358 V),
  (2289, w1a_v1362 V),
  (2290, w1a_v1366 V),
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1399. -/
@[expose] def w1a_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (1912, V 1912),
  (1916, V 1916),
  (1917, V 1917),
  (1918, V 1918),
  (1919, V 1919),
  (1920, V 1920),
  (1921, V 1921),
  (1922, V 1922),
  (1923, V 1923),
  (1956, V 1956),
  (1960, V 1960),
  (2275, w1a_v1306 V),
  (2276, w1a_v1310 V),
  (2277, w1a_v1314 V),
  (2278, w1a_v1318 V),
  (2279, w1a_v1322 V),
  (2280, w1a_v1326 V),
  (2281, w1a_v1330 V),
  (2282, w1a_v1334 V),
  (2283, w1a_v1338 V),
  (2284, w1a_v1342 V),
  (2285, w1a_v1346 V),
  (2286, w1a_v1350 V),
  (2287, w1a_v1354 V),
  (2288, w1a_v1358 V),
  (2289, w1a_v1362 V),
  (2290, w1a_v1366 V),
  (2291, w1a_v1370 V),
  (2292, w1a_v1374 V),
  (2293, w1a_v1378 V),
  (2294, w1a_v1382 V),
  (2295, w1a_v1386 V),
  (2296, w1a_v1390 V),
  (2297, w1a_v1394 V),
  (2298, w1a_v1398 V),
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1431. -/
@[expose] def w1a_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (1912, V 1912),
  (1956, V 1956),
  (1960, V 1960),
  (2275, w1a_v1306 V),
  (2276, w1a_v1310 V),
  (2277, w1a_v1314 V),
  (2278, w1a_v1318 V),
  (2279, w1a_v1322 V),
  (2280, w1a_v1326 V),
  (2281, w1a_v1330 V),
  (2282, w1a_v1334 V),
  (2283, w1a_v1338 V),
  (2284, w1a_v1342 V),
  (2285, w1a_v1346 V),
  (2286, w1a_v1350 V),
  (2287, w1a_v1354 V),
  (2288, w1a_v1358 V),
  (2289, w1a_v1362 V),
  (2290, w1a_v1366 V),
  (2291, w1a_v1370 V),
  (2292, w1a_v1374 V),
  (2293, w1a_v1378 V),
  (2294, w1a_v1382 V),
  (2295, w1a_v1386 V),
  (2296, w1a_v1390 V),
  (2297, w1a_v1394 V),
  (2298, w1a_v1398 V),
  (2299, w1a_v1402 V),
  (2300, w1a_v1406 V),
  (2301, w1a_v1410 V),
  (2302, w1a_v1414 V),
  (2303, w1a_v1418 V),
  (2304, w1a_v1422 V),
  (2305, w1a_v1426 V),
  (2306, w1a_v1430 V),
  (2447, V 2447),
  (2448, V 2448),
  (2449, V 2449),
  (2450, V 2450),
  (2451, V 2451),
  (2452, V 2452),
  (2453, V 2453),
  (2454, V 2454),
  (2455, V 2455),
  (2456, V 2456),
  (2457, V 2457),
  (2458, V 2458),
  (2459, V 2459),
  (2460, V 2460),
  (2461, V 2461),
  (2462, V 2462),
  (2463, V 2463),
  (2464, V 2464),
  (2465, V 2465),
  (2466, V 2466),
  (2467, V 2467),
  (2468, V 2468),
  (2469, V 2469),
  (2470, V 2470),
  (2471, V 2471),
  (2472, V 2472),
  (2473, V 2473),
  (2474, V 2474),
  (2475, V 2475),
  (2476, V 2476),
  (2477, V 2477),
  (2478, V 2478)
]

/-- The facts at pc 1463. -/
@[expose] def w1a_facts5 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (1912, V 1912),
  (1956, V 1956),
  (2447, w1a_v1431 V),
  (2448, w1a_v1432 V),
  (2449, w1a_v1433 V),
  (2450, w1a_v1434 V),
  (2451, w1a_v1435 V),
  (2452, w1a_v1436 V),
  (2453, w1a_v1437 V),
  (2454, w1a_v1438 V),
  (2455, w1a_v1439 V),
  (2456, w1a_v1440 V),
  (2457, w1a_v1441 V),
  (2458, w1a_v1442 V),
  (2459, w1a_v1443 V),
  (2460, w1a_v1444 V),
  (2461, w1a_v1445 V),
  (2462, w1a_v1446 V),
  (2463, w1a_v1447 V),
  (2464, w1a_v1448 V),
  (2465, w1a_v1449 V),
  (2466, w1a_v1450 V),
  (2467, w1a_v1451 V),
  (2468, w1a_v1452 V),
  (2469, w1a_v1453 V),
  (2470, w1a_v1454 V),
  (2471, w1a_v1455 V),
  (2472, w1a_v1456 V),
  (2473, w1a_v1457 V),
  (2474, w1a_v1458 V),
  (2475, w1a_v1459 V),
  (2476, w1a_v1460 V),
  (2477, w1a_v1461 V),
  (2478, w1a_v1462 V)
]

/-- The facts at pc 1466. -/
@[expose] def w1a_facts6 (V : Nat → Value) : List (Nat × Value) := [
  (97, w1a_v1464 V),
  (1901, w1a_v1465 V),
  (2447, w1a_v1431 V),
  (2448, w1a_v1432 V),
  (2449, w1a_v1433 V),
  (2450, w1a_v1434 V),
  (2451, w1a_v1435 V),
  (2452, w1a_v1436 V),
  (2453, w1a_v1437 V),
  (2454, w1a_v1438 V),
  (2455, w1a_v1439 V),
  (2456, w1a_v1440 V),
  (2457, w1a_v1441 V),
  (2458, w1a_v1442 V),
  (2459, w1a_v1443 V),
  (2460, w1a_v1444 V),
  (2461, w1a_v1445 V),
  (2462, w1a_v1446 V),
  (2463, w1a_v1447 V),
  (2464, w1a_v1448 V),
  (2465, w1a_v1449 V),
  (2466, w1a_v1450 V),
  (2467, w1a_v1451 V),
  (2468, w1a_v1452 V),
  (2469, w1a_v1453 V),
  (2470, w1a_v1454 V),
  (2471, w1a_v1455 V),
  (2472, w1a_v1456 V),
  (2473, w1a_v1457 V),
  (2474, w1a_v1458 V),
  (2475, w1a_v1459 V),
  (2476, w1a_v1460 V),
  (2477, w1a_v1461 V),
  (2478, w1a_v1462 V)
]

private def biasSteps0 : List ScoreStep := [
  .unpackBf 397 398 1947,
  .widenBf 946 398,
  .widenBf 947 397,
  .pack 2275 947 946,
  .unpackBf 399 400 1946,
  .widenBf 948 400,
  .widenBf 949 399,
  .pack 2276 949 948,
  .unpackBf 401 402 1945,
  .widenBf 950 402,
  .widenBf 951 401,
  .pack 2277 951 950,
  .unpackBf 403 404 1944,
  .widenBf 952 404,
  .widenBf 953 403,
  .pack 2278 953 952,
  .unpackBf 405 406 1943,
  .widenBf 954 406,
  .widenBf 955 405,
  .pack 2279 955 954,
  .unpackBf 407 408 1942,
  .widenBf 956 408,
  .widenBf 957 407,
  .pack 2280 957 956,
  .unpackBf 409 410 1941,
  .widenBf 958 410,
  .widenBf 959 409,
  .pack 2281 959 958,
  .unpackBf 411 412 1940,
  .widenBf 960 412,
  .widenBf 961 411,
  .pack 2282 961 960
]

private theorem biasCode0 : checkCodeTable kernel (scoreCode 1303 biasSteps0) := by
  refine
    scoreCode_cons (code_at% 1303) (scoreCode_cons (code_at% 1304)
      (scoreCode_cons (code_at% 1305) (scoreCode_cons (code_at% 1306)
      (scoreCode_cons (code_at% 1307) (scoreCode_cons (code_at% 1308)
      (scoreCode_cons (code_at% 1309) (scoreCode_cons (code_at% 1310)
      (scoreCode_cons (code_at% 1311) (scoreCode_cons (code_at% 1312)
      (scoreCode_cons (code_at% 1313) (scoreCode_cons (code_at% 1314)
      (scoreCode_cons (code_at% 1315) (scoreCode_cons (code_at% 1316)
      (scoreCode_cons (code_at% 1317) (scoreCode_cons (code_at% 1318)
      (scoreCode_cons (code_at% 1319) (scoreCode_cons (code_at% 1320)
      (scoreCode_cons (code_at% 1321) (scoreCode_cons (code_at% 1322)
      (scoreCode_cons (code_at% 1323) (scoreCode_cons (code_at% 1324)
      (scoreCode_cons (code_at% 1325) (scoreCode_cons (code_at% 1326)
      (scoreCode_cons (code_at% 1327) (scoreCode_cons (code_at% 1328)
      (scoreCode_cons (code_at% 1329) (scoreCode_cons (code_at% 1330)
      (scoreCode_cons (code_at% 1331) (scoreCode_cons (code_at% 1332)
      (scoreCode_cons (code_at% 1333) (scoreCode_cons (code_at% 1334)
        rfl)))))))))))))))))))))))))))))))

private theorem biasPiece0 (V : Nat → Value) :
    WindowRun L g 32 1303 (w1a_facts0 V) (w1a_facts1 V)
      (scoreCondition (w1a_facts0 V) biasSteps0) :=
  scorePiece biasCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def biasSteps1 : List ScoreStep := [
  .unpackBf 413 414 1939,
  .widenBf 962 414,
  .widenBf 963 413,
  .pack 2283 963 962,
  .unpackBf 415 416 1938,
  .widenBf 964 416,
  .widenBf 965 415,
  .pack 2284 965 964,
  .unpackBf 417 418 1937,
  .widenBf 966 418,
  .widenBf 967 417,
  .pack 2285 967 966,
  .unpackBf 419 420 1936,
  .widenBf 968 420,
  .widenBf 969 419,
  .pack 2286 969 968,
  .unpackBf 421 422 1935,
  .widenBf 970 422,
  .widenBf 971 421,
  .pack 2287 971 970,
  .unpackBf 423 424 1934,
  .widenBf 972 424,
  .widenBf 973 423,
  .pack 2288 973 972,
  .unpackBf 425 426 1933,
  .widenBf 974 426,
  .widenBf 975 425,
  .pack 2289 975 974,
  .unpackBf 427 428 1932,
  .widenBf 976 428,
  .widenBf 977 427,
  .pack 2290 977 976
]

private theorem biasCode1 : checkCodeTable kernel (scoreCode 1335 biasSteps1) := by
  refine
    scoreCode_cons (code_at% 1335) (scoreCode_cons (code_at% 1336)
      (scoreCode_cons (code_at% 1337) (scoreCode_cons (code_at% 1338)
      (scoreCode_cons (code_at% 1339) (scoreCode_cons (code_at% 1340)
      (scoreCode_cons (code_at% 1341) (scoreCode_cons (code_at% 1342)
      (scoreCode_cons (code_at% 1343) (scoreCode_cons (code_at% 1344)
      (scoreCode_cons (code_at% 1345) (scoreCode_cons (code_at% 1346)
      (scoreCode_cons (code_at% 1347) (scoreCode_cons (code_at% 1348)
      (scoreCode_cons (code_at% 1349) (scoreCode_cons (code_at% 1350)
      (scoreCode_cons (code_at% 1351) (scoreCode_cons (code_at% 1352)
      (scoreCode_cons (code_at% 1353) (scoreCode_cons (code_at% 1354)
      (scoreCode_cons (code_at% 1355) (scoreCode_cons (code_at% 1356)
      (scoreCode_cons (code_at% 1357) (scoreCode_cons (code_at% 1358)
      (scoreCode_cons (code_at% 1359) (scoreCode_cons (code_at% 1360)
      (scoreCode_cons (code_at% 1361) (scoreCode_cons (code_at% 1362)
      (scoreCode_cons (code_at% 1363) (scoreCode_cons (code_at% 1364)
      (scoreCode_cons (code_at% 1365) (scoreCode_cons (code_at% 1366)
        rfl)))))))))))))))))))))))))))))))

private theorem biasPiece1 (V : Nat → Value) :
    WindowRun L g 32 1335 (w1a_facts1 V) (w1a_facts2 V)
      (scoreCondition (w1a_facts1 V) biasSteps1) :=
  scorePiece biasCode1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def biasSteps2 : List ScoreStep := [
  .unpackBf 429 430 1931,
  .widenBf 978 430,
  .widenBf 979 429,
  .pack 2291 979 978,
  .unpackBf 431 432 1930,
  .widenBf 980 432,
  .widenBf 981 431,
  .pack 2292 981 980,
  .unpackBf 433 434 1929,
  .widenBf 982 434,
  .widenBf 983 433,
  .pack 2293 983 982,
  .unpackBf 435 436 1928,
  .widenBf 984 436,
  .widenBf 985 435,
  .pack 2294 985 984,
  .unpackBf 437 438 1927,
  .widenBf 986 438,
  .widenBf 987 437,
  .pack 2295 987 986,
  .unpackBf 439 440 1926,
  .widenBf 988 440,
  .widenBf 989 439,
  .pack 2296 989 988,
  .unpackBf 441 442 1925,
  .widenBf 990 442,
  .widenBf 991 441,
  .pack 2297 991 990,
  .unpackBf 443 444 1924,
  .widenBf 992 444,
  .widenBf 993 443,
  .pack 2298 993 992
]

private theorem biasCode2 : checkCodeTable kernel (scoreCode 1367 biasSteps2) := by
  refine
    scoreCode_cons (code_at% 1367) (scoreCode_cons (code_at% 1368)
      (scoreCode_cons (code_at% 1369) (scoreCode_cons (code_at% 1370)
      (scoreCode_cons (code_at% 1371) (scoreCode_cons (code_at% 1372)
      (scoreCode_cons (code_at% 1373) (scoreCode_cons (code_at% 1374)
      (scoreCode_cons (code_at% 1375) (scoreCode_cons (code_at% 1376)
      (scoreCode_cons (code_at% 1377) (scoreCode_cons (code_at% 1378)
      (scoreCode_cons (code_at% 1379) (scoreCode_cons (code_at% 1380)
      (scoreCode_cons (code_at% 1381) (scoreCode_cons (code_at% 1382)
      (scoreCode_cons (code_at% 1383) (scoreCode_cons (code_at% 1384)
      (scoreCode_cons (code_at% 1385) (scoreCode_cons (code_at% 1386)
      (scoreCode_cons (code_at% 1387) (scoreCode_cons (code_at% 1388)
      (scoreCode_cons (code_at% 1389) (scoreCode_cons (code_at% 1390)
      (scoreCode_cons (code_at% 1391) (scoreCode_cons (code_at% 1392)
      (scoreCode_cons (code_at% 1393) (scoreCode_cons (code_at% 1394)
      (scoreCode_cons (code_at% 1395) (scoreCode_cons (code_at% 1396)
      (scoreCode_cons (code_at% 1397) (scoreCode_cons (code_at% 1398)
        rfl)))))))))))))))))))))))))))))))

private theorem biasPiece2 (V : Nat → Value) :
    WindowRun L g 32 1367 (w1a_facts2 V) (w1a_facts3 V)
      (scoreCondition (w1a_facts2 V) biasSteps2) :=
  scorePiece biasCode2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def biasSteps3 : List ScoreStep := [
  .unpackBf 445 446 1923,
  .widenBf 994 446,
  .widenBf 995 445,
  .pack 2299 995 994,
  .unpackBf 447 448 1922,
  .widenBf 996 448,
  .widenBf 997 447,
  .pack 2300 997 996,
  .unpackBf 449 450 1921,
  .widenBf 998 450,
  .widenBf 999 449,
  .pack 2301 999 998,
  .unpackBf 451 452 1920,
  .widenBf 1000 452,
  .widenBf 1001 451,
  .pack 2302 1001 1000,
  .unpackBf 453 454 1919,
  .widenBf 1002 454,
  .widenBf 1003 453,
  .pack 2303 1003 1002,
  .unpackBf 455 456 1918,
  .widenBf 1004 456,
  .widenBf 1005 455,
  .pack 2304 1005 1004,
  .unpackBf 457 458 1917,
  .widenBf 1006 458,
  .widenBf 1007 457,
  .pack 2305 1007 1006,
  .unpackBf 459 460 1916,
  .widenBf 1008 460,
  .widenBf 1009 459,
  .pack 2306 1009 1008
]

private theorem biasCode3 : checkCodeTable kernel (scoreCode 1399 biasSteps3) := by
  refine
    scoreCode_cons (code_at% 1399) (scoreCode_cons (code_at% 1400)
      (scoreCode_cons (code_at% 1401) (scoreCode_cons (code_at% 1402)
      (scoreCode_cons (code_at% 1403) (scoreCode_cons (code_at% 1404)
      (scoreCode_cons (code_at% 1405) (scoreCode_cons (code_at% 1406)
      (scoreCode_cons (code_at% 1407) (scoreCode_cons (code_at% 1408)
      (scoreCode_cons (code_at% 1409) (scoreCode_cons (code_at% 1410)
      (scoreCode_cons (code_at% 1411) (scoreCode_cons (code_at% 1412)
      (scoreCode_cons (code_at% 1413) (scoreCode_cons (code_at% 1414)
      (scoreCode_cons (code_at% 1415) (scoreCode_cons (code_at% 1416)
      (scoreCode_cons (code_at% 1417) (scoreCode_cons (code_at% 1418)
      (scoreCode_cons (code_at% 1419) (scoreCode_cons (code_at% 1420)
      (scoreCode_cons (code_at% 1421) (scoreCode_cons (code_at% 1422)
      (scoreCode_cons (code_at% 1423) (scoreCode_cons (code_at% 1424)
      (scoreCode_cons (code_at% 1425) (scoreCode_cons (code_at% 1426)
      (scoreCode_cons (code_at% 1427) (scoreCode_cons (code_at% 1428)
      (scoreCode_cons (code_at% 1429) (scoreCode_cons (code_at% 1430)
        rfl)))))))))))))))))))))))))))))))

private theorem biasPiece3 (V : Nat → Value) :
    WindowRun L g 32 1399 (w1a_facts3 V) (w1a_facts4 V)
      (scoreCondition (w1a_facts3 V) biasSteps3) :=
  scorePiece biasCode3 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def biasSteps4 : List ScoreStep := [
  .fmaPair 2447 2306 1960 2447,
  .fmaPair 2448 2305 1960 2448,
  .fmaPair 2449 2304 1960 2449,
  .fmaPair 2450 2303 1960 2450,
  .fmaPair 2451 2302 1960 2451,
  .fmaPair 2452 2301 1960 2452,
  .fmaPair 2453 2300 1960 2453,
  .fmaPair 2454 2299 1960 2454,
  .fmaPair 2455 2298 1960 2455,
  .fmaPair 2456 2297 1960 2456,
  .fmaPair 2457 2296 1960 2457,
  .fmaPair 2458 2295 1960 2458,
  .fmaPair 2459 2294 1960 2459,
  .fmaPair 2460 2293 1960 2460,
  .fmaPair 2461 2292 1960 2461,
  .fmaPair 2462 2291 1960 2462,
  .fmaPair 2463 2290 1960 2463,
  .fmaPair 2464 2289 1960 2464,
  .fmaPair 2465 2288 1960 2465,
  .fmaPair 2466 2287 1960 2466,
  .fmaPair 2467 2286 1960 2467,
  .fmaPair 2468 2285 1960 2468,
  .fmaPair 2469 2284 1960 2469,
  .fmaPair 2470 2283 1960 2470,
  .fmaPair 2471 2282 1960 2471,
  .fmaPair 2472 2281 1960 2472,
  .fmaPair 2473 2280 1960 2473,
  .fmaPair 2474 2279 1960 2474,
  .fmaPair 2475 2278 1960 2475,
  .fmaPair 2476 2277 1960 2476,
  .fmaPair 2477 2276 1960 2477,
  .fmaPair 2478 2275 1960 2478
]

private theorem biasCode4 : checkCodeTable kernel (scoreCode 1431 biasSteps4) := by
  refine
    scoreCode_cons (code_at% 1431) (scoreCode_cons (code_at% 1432)
      (scoreCode_cons (code_at% 1433) (scoreCode_cons (code_at% 1434)
      (scoreCode_cons (code_at% 1435) (scoreCode_cons (code_at% 1436)
      (scoreCode_cons (code_at% 1437) (scoreCode_cons (code_at% 1438)
      (scoreCode_cons (code_at% 1439) (scoreCode_cons (code_at% 1440)
      (scoreCode_cons (code_at% 1441) (scoreCode_cons (code_at% 1442)
      (scoreCode_cons (code_at% 1443) (scoreCode_cons (code_at% 1444)
      (scoreCode_cons (code_at% 1445) (scoreCode_cons (code_at% 1446)
      (scoreCode_cons (code_at% 1447) (scoreCode_cons (code_at% 1448)
      (scoreCode_cons (code_at% 1449) (scoreCode_cons (code_at% 1450)
      (scoreCode_cons (code_at% 1451) (scoreCode_cons (code_at% 1452)
      (scoreCode_cons (code_at% 1453) (scoreCode_cons (code_at% 1454)
      (scoreCode_cons (code_at% 1455) (scoreCode_cons (code_at% 1456)
      (scoreCode_cons (code_at% 1457) (scoreCode_cons (code_at% 1458)
      (scoreCode_cons (code_at% 1459) (scoreCode_cons (code_at% 1460)
      (scoreCode_cons (code_at% 1461) (scoreCode_cons (code_at% 1462)
        rfl)))))))))))))))))))))))))))))))

private theorem biasPiece4 (V : Nat → Value) :
    WindowRun L g 32 1431 (w1a_facts4 V) (w1a_facts5 V)
      (scoreCondition (w1a_facts4 V) biasSteps4) :=
  scorePiece biasCode4 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def biasSteps5 : List ScoreStep := [
  .addTail 1010 1912,
  .compareTail 97 1010 482,
  .narrow 1901 1956
]

private theorem biasCode5 : checkCodeTable kernel (scoreCode 1463 biasSteps5) := by
  refine
    scoreCode_cons (code_at% 1463) (scoreCode_cons (code_at% 1464)
      (scoreCode_cons (code_at% 1465)
        rfl))

private theorem biasPiece5 (V : Nat → Value) :
    WindowRun L g 3 1463 (w1a_facts5 V) (w1a_facts6 V)
      (scoreCondition (w1a_facts5 V) biasSteps5) :=
  scorePiece biasCode5 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)


/-- Every unpack, widening, pack, fused multiply-add and tail instruction succeeds. -/
def w1a_cond (V : Nat → Value) : Prop :=
  ((((scoreCondition (w1a_facts0 V) biasSteps0 ∧
    scoreCondition (w1a_facts1 V) biasSteps1) ∧
    scoreCondition (w1a_facts2 V) biasSteps2) ∧
    scoreCondition (w1a_facts3 V) biasSteps3) ∧
    scoreCondition (w1a_facts4 V) biasSteps4) ∧
    scoreCondition (w1a_facts5 V) biasSteps5

/-- The window adds the relative bias and computes the next branch predicate. -/
theorem w1a_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1303 (w1a_facts0 V)) :
    (w1a_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 163 t = some u ∧ At u 1466 (w1a_facts6 V)) ∧
    (¬ w1a_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp
    (windowRun_comp
      (windowRun_comp
        (windowRun_comp (windowRun_comp (biasPiece0 V) (biasPiece1 V)) (biasPiece2 V))
        (biasPiece3 V))
      (biasPiece4 V))
    (biasPiece5 V) t ht

/-! ## Packing the probabilities around the barrier -/

@[expose] def pk1_v951_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1994)).1

@[expose] def pk1_v951_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1994)).2

@[expose] def pk1_v952 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v951_1 V) (pk1_v951_0 V))

@[expose] def pk1_v953_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1995)).1

@[expose] def pk1_v953_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1995)).2

@[expose] def pk1_v954 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v953_1 V) (pk1_v953_0 V))

@[expose] def pk1_v955_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1996)).1

@[expose] def pk1_v955_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1996)).2

@[expose] def pk1_v956 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v955_1 V) (pk1_v955_0 V))

@[expose] def pk1_v957_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1997)).1

@[expose] def pk1_v957_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1997)).2

@[expose] def pk1_v958 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v957_1 V) (pk1_v957_0 V))

@[expose] def pk1_v959_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1998)).1

@[expose] def pk1_v959_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1998)).2

@[expose] def pk1_v960 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v959_1 V) (pk1_v959_0 V))

@[expose] def pk1_v961_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1999)).1

@[expose] def pk1_v961_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 1999)).2

@[expose] def pk1_v962 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v961_1 V) (pk1_v961_0 V))

@[expose] def pk1_v963_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2000)).1

@[expose] def pk1_v963_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2000)).2

@[expose] def pk1_v964 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v963_1 V) (pk1_v963_0 V))

@[expose] def pk1_v965_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2001)).1

@[expose] def pk1_v965_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2001)).2

@[expose] def pk1_v966 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v965_1 V) (pk1_v965_0 V))

@[expose] def pk1_v967_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2002)).1

@[expose] def pk1_v967_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2002)).2

@[expose] def pk1_v968 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v967_1 V) (pk1_v967_0 V))

@[expose] def pk1_v969_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2003)).1

@[expose] def pk1_v969_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2003)).2

@[expose] def pk1_v970 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v969_1 V) (pk1_v969_0 V))

@[expose] def pk1_v971_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2004)).1

@[expose] def pk1_v971_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2004)).2

@[expose] def pk1_v972 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v971_1 V) (pk1_v971_0 V))

@[expose] def pk1_v973_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2005)).1

@[expose] def pk1_v973_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2005)).2

@[expose] def pk1_v974 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v973_1 V) (pk1_v973_0 V))

@[expose] def pk1_v975_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2006)).1

@[expose] def pk1_v975_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2006)).2

@[expose] def pk1_v976 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v975_1 V) (pk1_v975_0 V))

@[expose] def pk1_v977_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2007)).1

@[expose] def pk1_v977_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2007)).2

@[expose] def pk1_v978 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v977_1 V) (pk1_v977_0 V))

@[expose] def pk1_v979_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2008)).1

@[expose] def pk1_v979_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2008)).2

@[expose] def pk1_v980 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v979_1 V) (pk1_v979_0 V))

@[expose] def pk1_v981_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2009)).1

@[expose] def pk1_v981_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2009)).2

@[expose] def pk1_v982 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v981_1 V) (pk1_v981_0 V))

@[expose] def pk1_v983_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2010)).1

@[expose] def pk1_v983_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2010)).2

@[expose] def pk1_v984 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v983_1 V) (pk1_v983_0 V))

@[expose] def pk1_v985_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2011)).1

@[expose] def pk1_v985_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2011)).2

@[expose] def pk1_v986 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v985_1 V) (pk1_v985_0 V))

@[expose] def pk1_v987_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2012)).1

@[expose] def pk1_v987_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2012)).2

@[expose] def pk1_v988 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v987_1 V) (pk1_v987_0 V))

@[expose] def pk1_v989_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2013)).1

@[expose] def pk1_v989_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2013)).2

@[expose] def pk1_v990 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v989_1 V) (pk1_v989_0 V))

@[expose] def pk1_v991_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2014)).1

@[expose] def pk1_v991_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2014)).2

@[expose] def pk1_v992 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v991_1 V) (pk1_v991_0 V))

@[expose] def pk1_v993_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2015)).1

@[expose] def pk1_v993_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2015)).2

@[expose] def pk1_v994 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v993_1 V) (pk1_v993_0 V))

@[expose] def pk1_v995_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2016)).1

@[expose] def pk1_v995_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2016)).2

@[expose] def pk1_v996 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v995_1 V) (pk1_v995_0 V))

@[expose] def pk1_v997_0 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2017)).1

@[expose] def pk1_v997_1 (V : Nat → Value) : Value :=
  (splitValue 64 (V 2017)).2

@[expose] def pk1_v998 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (pk1_v997_1 V) (pk1_v997_0 V))

@[expose] def pk1_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1994, V 1994),
  (1995, V 1995),
  (1996, V 1996),
  (1997, V 1997),
  (1998, V 1998),
  (1999, V 1999),
  (2000, V 2000),
  (2001, V 2001),
  (2002, V 2002),
  (2003, V 2003),
  (2004, V 2004),
  (2005, V 2005),
  (2006, V 2006),
  (2007, V 2007),
  (2008, V 2008),
  (2009, V 2009),
  (2010, V 2010),
  (2011, V 2011),
  (2012, V 2012),
  (2013, V 2013),
  (2014, V 2014),
  (2015, V 2015),
  (2016, V 2016),
  (2017, V 2017)
]

@[expose] def pk1_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1677, pk1_v952 V),
  (1678, pk1_v954 V),
  (1679, pk1_v956 V),
  (1680, pk1_v958 V),
  (1681, pk1_v960 V),
  (1682, pk1_v962 V),
  (1685, pk1_v964 V),
  (1686, pk1_v966 V),
  (1687, pk1_v968 V),
  (1688, pk1_v970 V),
  (1689, pk1_v972 V),
  (1690, pk1_v974 V),
  (1693, pk1_v976 V),
  (1694, pk1_v978 V),
  (1695, pk1_v980 V),
  (1696, pk1_v982 V),
  (2010, V 2010),
  (2011, V 2011),
  (2012, V 2012),
  (2013, V 2013),
  (2014, V 2014),
  (2015, V 2015),
  (2016, V 2016),
  (2017, V 2017)
]

@[expose] def pk1_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1677, pk1_v952 V),
  (1678, pk1_v954 V),
  (1679, pk1_v956 V),
  (1680, pk1_v958 V),
  (1681, pk1_v960 V),
  (1682, pk1_v962 V),
  (1685, pk1_v964 V),
  (1686, pk1_v966 V),
  (1687, pk1_v968 V),
  (1688, pk1_v970 V),
  (1689, pk1_v972 V),
  (1690, pk1_v974 V),
  (1693, pk1_v976 V),
  (1694, pk1_v978 V),
  (1695, pk1_v980 V),
  (1696, pk1_v982 V),
  (1697, pk1_v984 V),
  (1698, pk1_v986 V),
  (1701, pk1_v988 V),
  (1702, pk1_v990 V),
  (1703, pk1_v992 V),
  (1704, pk1_v994 V),
  (1705, pk1_v996 V),
  (1706, pk1_v998 V)
]

@[expose] def pk2_v1000 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 509) (V 508))

@[expose] def pk2_v1001 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 511) (V 510))

@[expose] def pk2_v1002 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 513) (V 512))

@[expose] def pk2_v1003 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 515) (V 514))

@[expose] def pk2_v1004 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 517) (V 516))

@[expose] def pk2_v1005 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 519) (V 518))

@[expose] def pk2_v1006 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 521) (V 520))

@[expose] def pk2_v1007 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (Step.bf2E (V 523) (V 522))

@[expose] def pk2_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (508, V 508),
  (509, V 509),
  (510, V 510),
  (511, V 511),
  (512, V 512),
  (513, V 513),
  (514, V 514),
  (515, V 515),
  (516, V 516),
  (517, V 517),
  (518, V 518),
  (519, V 519),
  (520, V 520),
  (521, V 521),
  (522, V 522),
  (523, V 523)
]

@[expose] def pk2_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1683, pk2_v1000 V),
  (1684, pk2_v1001 V),
  (1691, pk2_v1002 V),
  (1692, pk2_v1003 V),
  (1699, pk2_v1004 V),
  (1700, pk2_v1005 V),
  (1707, pk2_v1006 V),
  (1708, pk2_v1007 V)
]

private def pk1Steps0 : List ScoreStep := [
  .unpack 1710 1711 1994,
  .probability 1677 1711 1710,
  .unpack 1712 1713 1995,
  .probability 1678 1713 1712,
  .unpack 1714 1715 1996,
  .probability 1679 1715 1714,
  .unpack 1716 1717 1997,
  .probability 1680 1717 1716,
  .unpack 1718 1719 1998,
  .probability 1681 1719 1718,
  .unpack 1720 1721 1999,
  .probability 1682 1721 1720,
  .unpack 1722 1723 2000,
  .probability 1685 1723 1722,
  .unpack 1724 1725 2001,
  .probability 1686 1725 1724,
  .unpack 1726 1727 2002,
  .probability 1687 1727 1726,
  .unpack 1728 1729 2003,
  .probability 1688 1729 1728,
  .unpack 1730 1731 2004,
  .probability 1689 1731 1730,
  .unpack 1732 1733 2005,
  .probability 1690 1733 1732,
  .unpack 1734 1735 2006,
  .probability 1693 1735 1734,
  .unpack 1736 1737 2007,
  .probability 1694 1737 1736,
  .unpack 1738 1739 2008,
  .probability 1695 1739 1738,
  .unpack 1740 1741 2009,
  .probability 1696 1741 1740
]

private theorem pk1Code0 : checkCodeTable kernel (scoreCode 951 pk1Steps0) := by
  refine
    scoreCode_cons (code_at% 951) (scoreCode_cons (code_at% 952)
      (scoreCode_cons (code_at% 953) (scoreCode_cons (code_at% 954)
      (scoreCode_cons (code_at% 955) (scoreCode_cons (code_at% 956)
      (scoreCode_cons (code_at% 957) (scoreCode_cons (code_at% 958)
      (scoreCode_cons (code_at% 959) (scoreCode_cons (code_at% 960)
      (scoreCode_cons (code_at% 961) (scoreCode_cons (code_at% 962)
      (scoreCode_cons (code_at% 963) (scoreCode_cons (code_at% 964)
      (scoreCode_cons (code_at% 965) (scoreCode_cons (code_at% 966)
      (scoreCode_cons (code_at% 967) (scoreCode_cons (code_at% 968)
      (scoreCode_cons (code_at% 969) (scoreCode_cons (code_at% 970)
      (scoreCode_cons (code_at% 971) (scoreCode_cons (code_at% 972)
      (scoreCode_cons (code_at% 973) (scoreCode_cons (code_at% 974)
      (scoreCode_cons (code_at% 975) (scoreCode_cons (code_at% 976)
      (scoreCode_cons (code_at% 977) (scoreCode_cons (code_at% 978)
      (scoreCode_cons (code_at% 979) (scoreCode_cons (code_at% 980)
      (scoreCode_cons (code_at% 981) (scoreCode_cons (code_at% 982)
        rfl)))))))))))))))))))))))))))))))

private theorem pk1Piece0 (V : Nat → Value) :
    WindowRun L g 32 951 (pk1_facts0 V) (pk1_facts1 V)
      (scoreCondition (pk1_facts0 V) pk1Steps0) :=
  scorePiece pk1Code0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def pk1Steps1 : List ScoreStep := [
  .unpack 1742 1743 2010,
  .probability 1697 1743 1742,
  .unpack 1744 1745 2011,
  .probability 1698 1745 1744,
  .unpack 1746 1747 2012,
  .probability 1701 1747 1746,
  .unpack 1748 1749 2013,
  .probability 1702 1749 1748,
  .unpack 1750 1751 2014,
  .probability 1703 1751 1750,
  .unpack 1752 1753 2015,
  .probability 1704 1753 1752,
  .unpack 1754 1755 2016,
  .probability 1705 1755 1754,
  .unpack 1756 1757 2017,
  .probability 1706 1757 1756
]

private theorem pk1Code1 : checkCodeTable kernel (scoreCode 983 pk1Steps1) := by
  refine
    scoreCode_cons (code_at% 983) (scoreCode_cons (code_at% 984)
      (scoreCode_cons (code_at% 985) (scoreCode_cons (code_at% 986)
      (scoreCode_cons (code_at% 987) (scoreCode_cons (code_at% 988)
      (scoreCode_cons (code_at% 989) (scoreCode_cons (code_at% 990)
      (scoreCode_cons (code_at% 991) (scoreCode_cons (code_at% 992)
      (scoreCode_cons (code_at% 993) (scoreCode_cons (code_at% 994)
      (scoreCode_cons (code_at% 995) (scoreCode_cons (code_at% 996)
      (scoreCode_cons (code_at% 997) (scoreCode_cons (code_at% 998)
        rfl)))))))))))))))

private theorem pk1Piece1 (V : Nat → Value) :
    WindowRun L g 16 983 (pk1_facts1 V) (pk1_facts2 V)
      (scoreCondition (pk1_facts1 V) pk1Steps1) :=
  scorePiece pk1Code1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def pk2Steps0 : List ScoreStep := [
  .probability 1683 509 508,
  .probability 1684 511 510,
  .probability 1691 513 512,
  .probability 1692 515 514,
  .probability 1699 517 516,
  .probability 1700 519 518,
  .probability 1707 521 520,
  .probability 1708 523 522
]

private theorem pk2Code0 : checkCodeTable kernel (scoreCode 1000 pk2Steps0) := by
  refine
    scoreCode_cons (code_at% 1000) (scoreCode_cons (code_at% 1001)
      (scoreCode_cons (code_at% 1002) (scoreCode_cons (code_at% 1003)
      (scoreCode_cons (code_at% 1004) (scoreCode_cons (code_at% 1005)
      (scoreCode_cons (code_at% 1006) (scoreCode_cons (code_at% 1007)
        rfl)))))))

private theorem pk2Piece0 (V : Nat → Value) :
    WindowRun L g 8 1000 (pk2_facts0 V) (pk2_facts1 V)
      (scoreCondition (pk2_facts0 V) pk2Steps0) :=
  scorePiece pk2Code0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def pk1_cond (V : Nat → Value) : Prop :=
  scoreCondition (pk1_facts0 V) pk1Steps0 ∧
    scoreCondition (pk1_facts1 V) pk1Steps1

theorem pk1_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 951 (pk1_facts0 V)) :
    (pk1_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 48 t = some u ∧
        At u 999 (pk1_facts2 V)) ∧
    (¬ pk1_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp (pk1Piece0 V) (pk1Piece1 V) t ht

def pk2_cond (V : Nat → Value) : Prop :=
  scoreCondition (pk2_facts0 V) pk2Steps0

theorem pk2_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1000 (pk2_facts0 V)) :
    (pk2_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 8 t = some u ∧
        At u 1008 (pk2_facts1 V)) ∧
    (¬ pk2_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  pk2Piece0 V t ht

/-! ## Exponent arithmetic and row sums -/

@[expose] def ex1_v1847 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1914) (V 1523) (V 168))

@[expose] def ex1_v1848 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentMul (ex1_v1847 V) (V 499))

@[expose] def ex1_v1849 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1415, V 498, ex1_v1848 V])

@[expose] def ex1_v1850 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1416, V 498, ex1_v1848 V])

@[expose] def ex1_v1851 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1417, V 498, ex1_v1848 V])

@[expose] def ex1_v1852 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1418, V 498, ex1_v1848 V])

@[expose] def ex1_v1853 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1420, V 498, ex1_v1848 V])

@[expose] def ex1_v1854 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1421, V 498, ex1_v1848 V])

@[expose] def ex1_v1855 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1422, V 498, ex1_v1848 V])

@[expose] def ex1_v1856 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1423, V 498, ex1_v1848 V])

@[expose] def ex1_v1857 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1425, V 498, ex1_v1848 V])

@[expose] def ex1_v1858 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1426, V 498, ex1_v1848 V])

@[expose] def ex1_v1859 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1428, V 498, ex1_v1848 V])

@[expose] def ex1_v1860 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1429, V 498, ex1_v1848 V])

@[expose] def ex1_v1861 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1431, V 498, ex1_v1848 V])

@[expose] def ex1_v1862 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1432, V 498, ex1_v1848 V])

@[expose] def ex1_v1863 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1433, V 498, ex1_v1848 V])

@[expose] def ex1_v1864 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1434, V 498, ex1_v1848 V])

@[expose] def ex1_v1865 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1436, V 498, ex1_v1848 V])

@[expose] def ex1_v1866 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1437, V 498, ex1_v1848 V])

@[expose] def ex1_v1867 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1438, V 498, ex1_v1848 V])

@[expose] def ex1_v1868 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1439, V 498, ex1_v1848 V])

@[expose] def ex1_v1869 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1441, V 498, ex1_v1848 V])

@[expose] def ex1_v1870 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1442, V 498, ex1_v1848 V])

@[expose] def ex1_v1871 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1443, V 498, ex1_v1848 V])

@[expose] def ex1_v1872 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1444, V 498, ex1_v1848 V])

@[expose] def ex1_v1873 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1446, V 498, ex1_v1848 V])

@[expose] def ex1_v1874 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1447, V 498, ex1_v1848 V])

@[expose] def ex1_v1875 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1449, V 498, ex1_v1848 V])

@[expose] def ex1_v1876 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1450, V 498, ex1_v1848 V])

@[expose] def ex1_v1877 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1452, V 498, ex1_v1848 V])

@[expose] def ex1_v1878 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1453, V 498, ex1_v1848 V])

@[expose] def ex1_v1879 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1454, V 498, ex1_v1848 V])

@[expose] def ex1_v1880 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1455, V 498, ex1_v1848 V])

@[expose] def ex1_v1881 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1457, V 498, ex1_v1848 V])

@[expose] def ex1_v1882 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1458, V 498, ex1_v1848 V])

@[expose] def ex1_v1883 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1460, V 498, ex1_v1848 V])

@[expose] def ex1_v1884 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1461, V 498, ex1_v1848 V])

@[expose] def ex1_v1885 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1463, V 498, ex1_v1848 V])

@[expose] def ex1_v1886 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1464, V 498, ex1_v1848 V])

@[expose] def ex1_v1887 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1465, V 498, ex1_v1848 V])

@[expose] def ex1_v1888 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1466, V 498, ex1_v1848 V])

@[expose] def ex1_v1889 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1468, V 498, ex1_v1848 V])

@[expose] def ex1_v1890 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1469, V 498, ex1_v1848 V])

@[expose] def ex1_v1891 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1471, V 498, ex1_v1848 V])

@[expose] def ex1_v1892 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1472, V 498, ex1_v1848 V])

@[expose] def ex1_v1893 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1474, V 498, ex1_v1848 V])

@[expose] def ex1_v1894 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1475, V 498, ex1_v1848 V])

@[expose] def ex1_v1895 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1476, V 498, ex1_v1848 V])

@[expose] def ex1_v1896 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1477, V 498, ex1_v1848 V])

@[expose] def ex1_v1897 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1479, V 498, ex1_v1848 V])

@[expose] def ex1_v1898 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1480, V 498, ex1_v1848 V])

@[expose] def ex1_v1899 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1481, V 498, ex1_v1848 V])

@[expose] def ex1_v1900 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1482, V 498, ex1_v1848 V])

@[expose] def ex1_v1901 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1484, V 498, ex1_v1848 V])

@[expose] def ex1_v1902 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1485, V 498, ex1_v1848 V])

@[expose] def ex1_v1903 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1486, V 498, ex1_v1848 V])

@[expose] def ex1_v1904 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1487, V 498, ex1_v1848 V])

@[expose] def ex1_v1905 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1489, V 498, ex1_v1848 V])

@[expose] def ex1_v1906 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1490, V 498, ex1_v1848 V])

@[expose] def ex1_v1907 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1492, V 498, ex1_v1848 V])

@[expose] def ex1_v1908 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1493, V 498, ex1_v1848 V])

@[expose] def ex1_v1909 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1495, V 498, ex1_v1848 V])

@[expose] def ex1_v1910 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1496, V 498, ex1_v1848 V])

@[expose] def ex1_v1911 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1497, V 498, ex1_v1848 V])

@[expose] def ex1_v1912 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (fmaI .rn false) [V 1498, V 498, ex1_v1848 V])

@[expose] def ex1_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (168, V 168),
  (498, V 498),
  (499, V 499),
  (1415, V 1415),
  (1416, V 1416),
  (1417, V 1417),
  (1418, V 1418),
  (1420, V 1420),
  (1421, V 1421),
  (1422, V 1422),
  (1423, V 1423),
  (1425, V 1425),
  (1426, V 1426),
  (1428, V 1428),
  (1429, V 1429),
  (1431, V 1431),
  (1432, V 1432),
  (1433, V 1433),
  (1434, V 1434),
  (1436, V 1436),
  (1437, V 1437),
  (1438, V 1438),
  (1439, V 1439),
  (1441, V 1441),
  (1442, V 1442),
  (1443, V 1443),
  (1444, V 1444),
  (1446, V 1446),
  (1447, V 1447),
  (1449, V 1449),
  (1450, V 1450),
  (1452, V 1452),
  (1453, V 1453),
  (1454, V 1454),
  (1455, V 1455),
  (1457, V 1457),
  (1458, V 1458),
  (1460, V 1460),
  (1461, V 1461),
  (1463, V 1463),
  (1464, V 1464),
  (1465, V 1465),
  (1466, V 1466),
  (1468, V 1468),
  (1469, V 1469),
  (1471, V 1471),
  (1472, V 1472),
  (1474, V 1474),
  (1475, V 1475),
  (1476, V 1476),
  (1477, V 1477),
  (1479, V 1479),
  (1480, V 1480),
  (1481, V 1481),
  (1482, V 1482),
  (1484, V 1484),
  (1485, V 1485),
  (1486, V 1486),
  (1487, V 1487),
  (1489, V 1489),
  (1490, V 1490),
  (1492, V 1492),
  (1493, V 1493),
  (1495, V 1495),
  (1496, V 1496),
  (1497, V 1497),
  (1498, V 1498),
  (1523, V 1523),
  (1914, V 1914)
]

@[expose] def ex1_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (498, V 498),
  (1288, ex1_v1849 V),
  (1290, ex1_v1850 V),
  (1292, ex1_v1851 V),
  (1294, ex1_v1852 V),
  (1296, ex1_v1853 V),
  (1298, ex1_v1854 V),
  (1300, ex1_v1855 V),
  (1302, ex1_v1856 V),
  (1304, ex1_v1857 V),
  (1306, ex1_v1858 V),
  (1308, ex1_v1859 V),
  (1310, ex1_v1860 V),
  (1312, ex1_v1861 V),
  (1314, ex1_v1862 V),
  (1316, ex1_v1863 V),
  (1318, ex1_v1864 V),
  (1320, ex1_v1865 V),
  (1322, ex1_v1866 V),
  (1324, ex1_v1867 V),
  (1326, ex1_v1868 V),
  (1328, ex1_v1869 V),
  (1330, ex1_v1870 V),
  (1332, ex1_v1871 V),
  (1334, ex1_v1872 V),
  (1336, ex1_v1873 V),
  (1338, ex1_v1874 V),
  (1340, ex1_v1875 V),
  (1342, ex1_v1876 V),
  (1344, ex1_v1877 V),
  (1346, ex1_v1878 V),
  (1454, V 1454),
  (1455, V 1455),
  (1457, V 1457),
  (1458, V 1458),
  (1460, V 1460),
  (1461, V 1461),
  (1463, V 1463),
  (1464, V 1464),
  (1465, V 1465),
  (1466, V 1466),
  (1468, V 1468),
  (1469, V 1469),
  (1471, V 1471),
  (1472, V 1472),
  (1474, V 1474),
  (1475, V 1475),
  (1476, V 1476),
  (1477, V 1477),
  (1479, V 1479),
  (1480, V 1480),
  (1481, V 1481),
  (1482, V 1482),
  (1484, V 1484),
  (1485, V 1485),
  (1486, V 1486),
  (1487, V 1487),
  (1489, V 1489),
  (1490, V 1490),
  (1492, V 1492),
  (1493, V 1493),
  (1495, V 1495),
  (1496, V 1496),
  (1497, V 1497),
  (1498, V 1498),
  (1526, ex1_v1848 V)
]

@[expose] def ex1_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (498, V 498),
  (1288, ex1_v1849 V),
  (1290, ex1_v1850 V),
  (1292, ex1_v1851 V),
  (1294, ex1_v1852 V),
  (1296, ex1_v1853 V),
  (1298, ex1_v1854 V),
  (1300, ex1_v1855 V),
  (1302, ex1_v1856 V),
  (1304, ex1_v1857 V),
  (1306, ex1_v1858 V),
  (1308, ex1_v1859 V),
  (1310, ex1_v1860 V),
  (1312, ex1_v1861 V),
  (1314, ex1_v1862 V),
  (1316, ex1_v1863 V),
  (1318, ex1_v1864 V),
  (1320, ex1_v1865 V),
  (1322, ex1_v1866 V),
  (1324, ex1_v1867 V),
  (1326, ex1_v1868 V),
  (1328, ex1_v1869 V),
  (1330, ex1_v1870 V),
  (1332, ex1_v1871 V),
  (1334, ex1_v1872 V),
  (1336, ex1_v1873 V),
  (1338, ex1_v1874 V),
  (1340, ex1_v1875 V),
  (1342, ex1_v1876 V),
  (1344, ex1_v1877 V),
  (1346, ex1_v1878 V),
  (1348, ex1_v1879 V),
  (1350, ex1_v1880 V),
  (1352, ex1_v1881 V),
  (1354, ex1_v1882 V),
  (1356, ex1_v1883 V),
  (1358, ex1_v1884 V),
  (1360, ex1_v1885 V),
  (1362, ex1_v1886 V),
  (1364, ex1_v1887 V),
  (1366, ex1_v1888 V),
  (1368, ex1_v1889 V),
  (1370, ex1_v1890 V),
  (1372, ex1_v1891 V),
  (1374, ex1_v1892 V),
  (1376, ex1_v1893 V),
  (1378, ex1_v1894 V),
  (1380, ex1_v1895 V),
  (1382, ex1_v1896 V),
  (1384, ex1_v1897 V),
  (1386, ex1_v1898 V),
  (1388, ex1_v1899 V),
  (1390, ex1_v1900 V),
  (1392, ex1_v1901 V),
  (1394, ex1_v1902 V),
  (1396, ex1_v1903 V),
  (1398, ex1_v1904 V),
  (1400, ex1_v1905 V),
  (1402, ex1_v1906 V),
  (1404, ex1_v1907 V),
  (1406, ex1_v1908 V),
  (1408, ex1_v1909 V),
  (1410, ex1_v1910 V),
  (1497, V 1497),
  (1498, V 1498),
  (1526, ex1_v1848 V)
]

@[expose] def ex1_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (1288, ex1_v1849 V),
  (1290, ex1_v1850 V),
  (1292, ex1_v1851 V),
  (1294, ex1_v1852 V),
  (1296, ex1_v1853 V),
  (1298, ex1_v1854 V),
  (1300, ex1_v1855 V),
  (1302, ex1_v1856 V),
  (1304, ex1_v1857 V),
  (1306, ex1_v1858 V),
  (1308, ex1_v1859 V),
  (1310, ex1_v1860 V),
  (1312, ex1_v1861 V),
  (1314, ex1_v1862 V),
  (1316, ex1_v1863 V),
  (1318, ex1_v1864 V),
  (1320, ex1_v1865 V),
  (1322, ex1_v1866 V),
  (1324, ex1_v1867 V),
  (1326, ex1_v1868 V),
  (1328, ex1_v1869 V),
  (1330, ex1_v1870 V),
  (1332, ex1_v1871 V),
  (1334, ex1_v1872 V),
  (1336, ex1_v1873 V),
  (1338, ex1_v1874 V),
  (1340, ex1_v1875 V),
  (1342, ex1_v1876 V),
  (1344, ex1_v1877 V),
  (1346, ex1_v1878 V),
  (1348, ex1_v1879 V),
  (1350, ex1_v1880 V),
  (1352, ex1_v1881 V),
  (1354, ex1_v1882 V),
  (1356, ex1_v1883 V),
  (1358, ex1_v1884 V),
  (1360, ex1_v1885 V),
  (1362, ex1_v1886 V),
  (1364, ex1_v1887 V),
  (1366, ex1_v1888 V),
  (1368, ex1_v1889 V),
  (1370, ex1_v1890 V),
  (1372, ex1_v1891 V),
  (1374, ex1_v1892 V),
  (1376, ex1_v1893 V),
  (1378, ex1_v1894 V),
  (1380, ex1_v1895 V),
  (1382, ex1_v1896 V),
  (1384, ex1_v1897 V),
  (1386, ex1_v1898 V),
  (1388, ex1_v1899 V),
  (1390, ex1_v1900 V),
  (1392, ex1_v1901 V),
  (1394, ex1_v1902 V),
  (1396, ex1_v1903 V),
  (1398, ex1_v1904 V),
  (1400, ex1_v1905 V),
  (1402, ex1_v1906 V),
  (1404, ex1_v1907 V),
  (1406, ex1_v1908 V),
  (1408, ex1_v1909 V),
  (1410, ex1_v1910 V),
  (1412, ex1_v1911 V),
  (1414, ex1_v1912 V)
]

@[expose] def ex2_v2089 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1288))

@[expose] def ex2_v2090 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1290))

@[expose] def ex2_v2091 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1292))

@[expose] def ex2_v2092 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1294))

@[expose] def ex2_v2093 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1296))

@[expose] def ex2_v2094 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1298))

@[expose] def ex2_v2095 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1300))

@[expose] def ex2_v2096 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1302))

@[expose] def ex2_v2097 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1304))

@[expose] def ex2_v2098 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1306))

@[expose] def ex2_v2099 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1308))

@[expose] def ex2_v2100 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1310))

@[expose] def ex2_v2101 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1312))

@[expose] def ex2_v2102 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1314))

@[expose] def ex2_v2103 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1316))

@[expose] def ex2_v2104 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1318))

@[expose] def ex2_v2105 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1320))

@[expose] def ex2_v2106 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1322))

@[expose] def ex2_v2107 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1324))

@[expose] def ex2_v2108 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1326))

@[expose] def ex2_v2109 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1328))

@[expose] def ex2_v2110 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1330))

@[expose] def ex2_v2111 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1332))

@[expose] def ex2_v2112 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1334))

@[expose] def ex2_v2113 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1336))

@[expose] def ex2_v2114 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1338))

@[expose] def ex2_v2115 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1340))

@[expose] def ex2_v2116 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1342))

@[expose] def ex2_v2117 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1344))

@[expose] def ex2_v2118 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1346))

@[expose] def ex2_v2119 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1348))

@[expose] def ex2_v2120 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1350))

@[expose] def ex2_v2121 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1352))

@[expose] def ex2_v2122 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1354))

@[expose] def ex2_v2123 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1356))

@[expose] def ex2_v2124 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1358))

@[expose] def ex2_v2125 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1360))

@[expose] def ex2_v2126 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1362))

@[expose] def ex2_v2127 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1364))

@[expose] def ex2_v2128 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1366))

@[expose] def ex2_v2129 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1368))

@[expose] def ex2_v2130 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1370))

@[expose] def ex2_v2131 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1372))

@[expose] def ex2_v2132 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1374))

@[expose] def ex2_v2133 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1376))

@[expose] def ex2_v2134 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1378))

@[expose] def ex2_v2135 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1380))

@[expose] def ex2_v2136 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1382))

@[expose] def ex2_v2137 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1384))

@[expose] def ex2_v2138 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1386))

@[expose] def ex2_v2139 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1388))

@[expose] def ex2_v2140 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1390))

@[expose] def ex2_v2141 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1392))

@[expose] def ex2_v2142 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1394))

@[expose] def ex2_v2143 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1396))

@[expose] def ex2_v2144 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1398))

@[expose] def ex2_v2145 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1400))

@[expose] def ex2_v2146 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1402))

@[expose] def ex2_v2147 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1404))

@[expose] def ex2_v2148 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1406))

@[expose] def ex2_v2149 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1408))

@[expose] def ex2_v2150 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1410))

@[expose] def ex2_v2151 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1412))

@[expose] def ex2_v2152 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (V 1414))

@[expose] def ex2_v2153 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1271) (ex2_v2101 V) (V 179))

@[expose] def ex2_v2154 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1272) (ex2_v2102 V) (V 179))

@[expose] def ex2_v2155 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1273) (ex2_v2103 V) (V 179))

@[expose] def ex2_v2156 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1274) (ex2_v2104 V) (V 179))

@[expose] def ex2_v2157 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1275) (ex2_v2117 V) (V 179))

@[expose] def ex2_v2158 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1276) (ex2_v2118 V) (V 179))

@[expose] def ex2_v2159 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1277) (ex2_v2119 V) (V 179))

@[expose] def ex2_v2160 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1278) (ex2_v2120 V) (V 179))

@[expose] def ex2_v2161 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1279) (ex2_v2133 V) (V 180))

@[expose] def ex2_v2162 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1280) (ex2_v2134 V) (V 180))

@[expose] def ex2_v2163 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1281) (ex2_v2135 V) (V 180))

@[expose] def ex2_v2164 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1282) (ex2_v2136 V) (V 180))

@[expose] def ex2_v2165 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1283) (ex2_v2149 V) (V 180))

@[expose] def ex2_v2166 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1284) (ex2_v2150 V) (V 180))

@[expose] def ex2_v2167 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1285) (ex2_v2151 V) (V 180))

@[expose] def ex2_v2168 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (selectFloat (V 1286) (ex2_v2152 V) (V 180))

@[expose] def ex2_v2169 (V : Nat → Value) : Value :=
  joinValue (ex2_v2089 V) (ex2_v2090 V)

@[expose] def ex2_v2170 (V : Nat → Value) : Value :=
  joinValue (ex2_v2091 V) (ex2_v2092 V)

@[expose] def ex2_v2171 (V : Nat → Value) : Value :=
  joinValue (ex2_v2093 V) (ex2_v2094 V)

@[expose] def ex2_v2172 (V : Nat → Value) : Value :=
  joinValue (ex2_v2095 V) (ex2_v2096 V)

@[expose] def ex2_v2173 (V : Nat → Value) : Value :=
  joinValue (ex2_v2097 V) (ex2_v2098 V)

@[expose] def ex2_v2174 (V : Nat → Value) : Value :=
  joinValue (ex2_v2099 V) (ex2_v2100 V)

@[expose] def ex2_v2175 (V : Nat → Value) : Value :=
  joinValue (ex2_v2153 V) (ex2_v2154 V)

@[expose] def ex2_v2176 (V : Nat → Value) : Value :=
  joinValue (ex2_v2155 V) (ex2_v2156 V)

@[expose] def ex2_v2177 (V : Nat → Value) : Value :=
  joinValue (ex2_v2105 V) (ex2_v2106 V)

@[expose] def ex2_v2178 (V : Nat → Value) : Value :=
  joinValue (ex2_v2107 V) (ex2_v2108 V)

@[expose] def ex2_v2179 (V : Nat → Value) : Value :=
  joinValue (ex2_v2109 V) (ex2_v2110 V)

@[expose] def ex2_v2180 (V : Nat → Value) : Value :=
  joinValue (ex2_v2111 V) (ex2_v2112 V)

@[expose] def ex2_v2181 (V : Nat → Value) : Value :=
  joinValue (ex2_v2113 V) (ex2_v2114 V)

@[expose] def ex2_v2182 (V : Nat → Value) : Value :=
  joinValue (ex2_v2115 V) (ex2_v2116 V)

@[expose] def ex2_v2183 (V : Nat → Value) : Value :=
  joinValue (ex2_v2157 V) (ex2_v2158 V)

@[expose] def ex2_v2184 (V : Nat → Value) : Value :=
  joinValue (ex2_v2159 V) (ex2_v2160 V)

@[expose] def ex2_v2185 (V : Nat → Value) : Value :=
  joinValue (ex2_v2121 V) (ex2_v2122 V)

@[expose] def ex2_v2186 (V : Nat → Value) : Value :=
  joinValue (ex2_v2123 V) (ex2_v2124 V)

@[expose] def ex2_v2187 (V : Nat → Value) : Value :=
  joinValue (ex2_v2125 V) (ex2_v2126 V)

@[expose] def ex2_v2188 (V : Nat → Value) : Value :=
  joinValue (ex2_v2127 V) (ex2_v2128 V)

@[expose] def ex2_v2189 (V : Nat → Value) : Value :=
  joinValue (ex2_v2129 V) (ex2_v2130 V)

@[expose] def ex2_v2190 (V : Nat → Value) : Value :=
  joinValue (ex2_v2131 V) (ex2_v2132 V)

@[expose] def ex2_v2191 (V : Nat → Value) : Value :=
  joinValue (ex2_v2161 V) (ex2_v2162 V)

@[expose] def ex2_v2192 (V : Nat → Value) : Value :=
  joinValue (ex2_v2163 V) (ex2_v2164 V)

@[expose] def ex2_v2193 (V : Nat → Value) : Value :=
  joinValue (ex2_v2137 V) (ex2_v2138 V)

@[expose] def ex2_v2194 (V : Nat → Value) : Value :=
  joinValue (ex2_v2139 V) (ex2_v2140 V)

@[expose] def ex2_v2195 (V : Nat → Value) : Value :=
  joinValue (ex2_v2141 V) (ex2_v2142 V)

@[expose] def ex2_v2196 (V : Nat → Value) : Value :=
  joinValue (ex2_v2143 V) (ex2_v2144 V)

@[expose] def ex2_v2197 (V : Nat → Value) : Value :=
  joinValue (ex2_v2145 V) (ex2_v2146 V)

@[expose] def ex2_v2198 (V : Nat → Value) : Value :=
  joinValue (ex2_v2147 V) (ex2_v2148 V)

@[expose] def ex2_v2199 (V : Nat → Value) : Value :=
  joinValue (ex2_v2165 V) (ex2_v2166 V)

@[expose] def ex2_v2200 (V : Nat → Value) : Value :=
  joinValue (ex2_v2167 V) (ex2_v2168 V)

@[expose] def ex2_v2201 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2169 V) (ex2_v2170 V))

@[expose] def ex2_v2202 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2171 V) (ex2_v2172 V))

@[expose] def ex2_v2203 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2173 V) (ex2_v2174 V))

@[expose] def ex2_v2204 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2175 V) (ex2_v2176 V))

@[expose] def ex2_v2205 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2177 V) (ex2_v2178 V))

@[expose] def ex2_v2206 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2179 V) (ex2_v2180 V))

@[expose] def ex2_v2207 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2181 V) (ex2_v2182 V))

@[expose] def ex2_v2208 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2183 V) (ex2_v2184 V))

@[expose] def ex2_v2209 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2185 V) (ex2_v2186 V))

@[expose] def ex2_v2210 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2187 V) (ex2_v2188 V))

@[expose] def ex2_v2211 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2189 V) (ex2_v2190 V))

@[expose] def ex2_v2212 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2191 V) (ex2_v2192 V))

@[expose] def ex2_v2213 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2193 V) (ex2_v2194 V))

@[expose] def ex2_v2214 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2195 V) (ex2_v2196 V))

@[expose] def ex2_v2215 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2197 V) (ex2_v2198 V))

@[expose] def ex2_v2216 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2199 V) (ex2_v2200 V))

@[expose] def ex2_v2217 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2201 V) (ex2_v2202 V))

@[expose] def ex2_v2218 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2203 V) (ex2_v2204 V))

@[expose] def ex2_v2219 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2205 V) (ex2_v2206 V))

@[expose] def ex2_v2220 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2207 V) (ex2_v2208 V))

@[expose] def ex2_v2221 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2209 V) (ex2_v2210 V))

@[expose] def ex2_v2222 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2211 V) (ex2_v2212 V))

@[expose] def ex2_v2223 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2213 V) (ex2_v2214 V))

@[expose] def ex2_v2224 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2215 V) (ex2_v2216 V))

@[expose] def ex2_v2225 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2217 V) (ex2_v2218 V))

@[expose] def ex2_v2226 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2219 V) (ex2_v2220 V))

@[expose] def ex2_v2227 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2221 V) (ex2_v2222 V))

@[expose] def ex2_v2228 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2223 V) (ex2_v2224 V))

@[expose] def ex2_v2229 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2225 V) (ex2_v2226 V))

@[expose] def ex2_v2230 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2227 V) (ex2_v2228 V))

@[expose] def ex2_v2231 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (exponentPairAdd (ex2_v2229 V) (ex2_v2230 V))

@[expose] def ex2_v2232_0 (V : Nat → Value) : Value :=
  (splitValue 64 (ex2_v2231 V)).1

@[expose] def ex2_v2232_1 (V : Nat → Value) : Value :=
  (splitValue 64 (ex2_v2231 V)).2

@[expose] def ex2_v2233 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (addI false) [ex2_v2232_0 V, ex2_v2232_1 V])

@[expose] def ex2_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (179, V 179),
  (180, V 180),
  (1271, V 1271),
  (1272, V 1272),
  (1273, V 1273),
  (1274, V 1274),
  (1275, V 1275),
  (1276, V 1276),
  (1277, V 1277),
  (1278, V 1278),
  (1279, V 1279),
  (1280, V 1280),
  (1281, V 1281),
  (1282, V 1282),
  (1283, V 1283),
  (1284, V 1284),
  (1285, V 1285),
  (1286, V 1286),
  (1288, V 1288),
  (1290, V 1290),
  (1292, V 1292),
  (1294, V 1294),
  (1296, V 1296),
  (1298, V 1298),
  (1300, V 1300),
  (1302, V 1302),
  (1304, V 1304),
  (1306, V 1306),
  (1308, V 1308),
  (1310, V 1310),
  (1312, V 1312),
  (1314, V 1314),
  (1316, V 1316),
  (1318, V 1318),
  (1320, V 1320),
  (1322, V 1322),
  (1324, V 1324),
  (1326, V 1326),
  (1328, V 1328),
  (1330, V 1330),
  (1332, V 1332),
  (1334, V 1334),
  (1336, V 1336),
  (1338, V 1338),
  (1340, V 1340),
  (1342, V 1342),
  (1344, V 1344),
  (1346, V 1346),
  (1348, V 1348),
  (1350, V 1350),
  (1352, V 1352),
  (1354, V 1354),
  (1356, V 1356),
  (1358, V 1358),
  (1360, V 1360),
  (1362, V 1362),
  (1364, V 1364),
  (1366, V 1366),
  (1368, V 1368),
  (1370, V 1370),
  (1372, V 1372),
  (1374, V 1374),
  (1376, V 1376),
  (1378, V 1378),
  (1380, V 1380),
  (1382, V 1382),
  (1384, V 1384),
  (1386, V 1386),
  (1388, V 1388),
  (1390, V 1390),
  (1392, V 1392),
  (1394, V 1394),
  (1396, V 1396),
  (1398, V 1398),
  (1400, V 1400),
  (1402, V 1402),
  (1404, V 1404),
  (1406, V 1406),
  (1408, V 1408),
  (1410, V 1410),
  (1412, V 1412),
  (1414, V 1414)
]

@[expose] def ex2_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (179, V 179),
  (180, V 180),
  (1271, V 1271),
  (1272, V 1272),
  (1273, V 1273),
  (1274, V 1274),
  (1275, V 1275),
  (1276, V 1276),
  (1277, V 1277),
  (1278, V 1278),
  (1279, V 1279),
  (1280, V 1280),
  (1281, V 1281),
  (1282, V 1282),
  (1283, V 1283),
  (1284, V 1284),
  (1285, V 1285),
  (1286, V 1286),
  (1287, ex2_v2089 V),
  (1289, ex2_v2090 V),
  (1291, ex2_v2091 V),
  (1293, ex2_v2092 V),
  (1295, ex2_v2093 V),
  (1297, ex2_v2094 V),
  (1299, ex2_v2095 V),
  (1301, ex2_v2096 V),
  (1303, ex2_v2097 V),
  (1305, ex2_v2098 V),
  (1307, ex2_v2099 V),
  (1309, ex2_v2100 V),
  (1311, ex2_v2101 V),
  (1313, ex2_v2102 V),
  (1315, ex2_v2103 V),
  (1317, ex2_v2104 V),
  (1319, ex2_v2105 V),
  (1321, ex2_v2106 V),
  (1323, ex2_v2107 V),
  (1325, ex2_v2108 V),
  (1327, ex2_v2109 V),
  (1329, ex2_v2110 V),
  (1331, ex2_v2111 V),
  (1333, ex2_v2112 V),
  (1335, ex2_v2113 V),
  (1337, ex2_v2114 V),
  (1339, ex2_v2115 V),
  (1341, ex2_v2116 V),
  (1343, ex2_v2117 V),
  (1345, ex2_v2118 V),
  (1347, ex2_v2119 V),
  (1349, ex2_v2120 V),
  (1352, V 1352),
  (1354, V 1354),
  (1356, V 1356),
  (1358, V 1358),
  (1360, V 1360),
  (1362, V 1362),
  (1364, V 1364),
  (1366, V 1366),
  (1368, V 1368),
  (1370, V 1370),
  (1372, V 1372),
  (1374, V 1374),
  (1376, V 1376),
  (1378, V 1378),
  (1380, V 1380),
  (1382, V 1382),
  (1384, V 1384),
  (1386, V 1386),
  (1388, V 1388),
  (1390, V 1390),
  (1392, V 1392),
  (1394, V 1394),
  (1396, V 1396),
  (1398, V 1398),
  (1400, V 1400),
  (1402, V 1402),
  (1404, V 1404),
  (1406, V 1406),
  (1408, V 1408),
  (1410, V 1410),
  (1412, V 1412),
  (1414, V 1414)
]

@[expose] def ex2_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (179, V 179),
  (180, V 180),
  (1271, V 1271),
  (1272, V 1272),
  (1273, V 1273),
  (1274, V 1274),
  (1275, V 1275),
  (1276, V 1276),
  (1277, V 1277),
  (1278, V 1278),
  (1279, V 1279),
  (1280, V 1280),
  (1281, V 1281),
  (1282, V 1282),
  (1283, V 1283),
  (1284, V 1284),
  (1285, V 1285),
  (1286, V 1286),
  (1287, ex2_v2089 V),
  (1289, ex2_v2090 V),
  (1291, ex2_v2091 V),
  (1293, ex2_v2092 V),
  (1295, ex2_v2093 V),
  (1297, ex2_v2094 V),
  (1299, ex2_v2095 V),
  (1301, ex2_v2096 V),
  (1303, ex2_v2097 V),
  (1305, ex2_v2098 V),
  (1307, ex2_v2099 V),
  (1309, ex2_v2100 V),
  (1311, ex2_v2101 V),
  (1313, ex2_v2102 V),
  (1315, ex2_v2103 V),
  (1317, ex2_v2104 V),
  (1319, ex2_v2105 V),
  (1321, ex2_v2106 V),
  (1323, ex2_v2107 V),
  (1325, ex2_v2108 V),
  (1327, ex2_v2109 V),
  (1329, ex2_v2110 V),
  (1331, ex2_v2111 V),
  (1333, ex2_v2112 V),
  (1335, ex2_v2113 V),
  (1337, ex2_v2114 V),
  (1339, ex2_v2115 V),
  (1341, ex2_v2116 V),
  (1343, ex2_v2117 V),
  (1345, ex2_v2118 V),
  (1347, ex2_v2119 V),
  (1349, ex2_v2120 V),
  (1351, ex2_v2121 V),
  (1353, ex2_v2122 V),
  (1355, ex2_v2123 V),
  (1357, ex2_v2124 V),
  (1359, ex2_v2125 V),
  (1361, ex2_v2126 V),
  (1363, ex2_v2127 V),
  (1365, ex2_v2128 V),
  (1367, ex2_v2129 V),
  (1369, ex2_v2130 V),
  (1371, ex2_v2131 V),
  (1373, ex2_v2132 V),
  (1375, ex2_v2133 V),
  (1377, ex2_v2134 V),
  (1379, ex2_v2135 V),
  (1381, ex2_v2136 V),
  (1383, ex2_v2137 V),
  (1385, ex2_v2138 V),
  (1387, ex2_v2139 V),
  (1389, ex2_v2140 V),
  (1391, ex2_v2141 V),
  (1393, ex2_v2142 V),
  (1395, ex2_v2143 V),
  (1397, ex2_v2144 V),
  (1399, ex2_v2145 V),
  (1401, ex2_v2146 V),
  (1403, ex2_v2147 V),
  (1405, ex2_v2148 V),
  (1407, ex2_v2149 V),
  (1409, ex2_v2150 V),
  (1411, ex2_v2151 V),
  (1413, ex2_v2152 V)
]

@[expose] def ex2_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (508, ex2_v2153 V),
  (509, ex2_v2154 V),
  (510, ex2_v2155 V),
  (511, ex2_v2156 V),
  (512, ex2_v2157 V),
  (513, ex2_v2158 V),
  (514, ex2_v2159 V),
  (515, ex2_v2160 V),
  (516, ex2_v2161 V),
  (517, ex2_v2162 V),
  (518, ex2_v2163 V),
  (519, ex2_v2164 V),
  (520, ex2_v2165 V),
  (521, ex2_v2166 V),
  (522, ex2_v2167 V),
  (523, ex2_v2168 V),
  (1351, ex2_v2121 V),
  (1353, ex2_v2122 V),
  (1355, ex2_v2123 V),
  (1357, ex2_v2124 V),
  (1359, ex2_v2125 V),
  (1361, ex2_v2126 V),
  (1363, ex2_v2127 V),
  (1365, ex2_v2128 V),
  (1367, ex2_v2129 V),
  (1369, ex2_v2130 V),
  (1371, ex2_v2131 V),
  (1373, ex2_v2132 V),
  (1383, ex2_v2137 V),
  (1385, ex2_v2138 V),
  (1387, ex2_v2139 V),
  (1389, ex2_v2140 V),
  (1391, ex2_v2141 V),
  (1393, ex2_v2142 V),
  (1395, ex2_v2143 V),
  (1397, ex2_v2144 V),
  (1399, ex2_v2145 V),
  (1401, ex2_v2146 V),
  (1403, ex2_v2147 V),
  (1405, ex2_v2148 V),
  (1994, ex2_v2169 V),
  (1995, ex2_v2170 V),
  (1996, ex2_v2171 V),
  (1997, ex2_v2172 V),
  (1998, ex2_v2173 V),
  (1999, ex2_v2174 V),
  (2000, ex2_v2177 V),
  (2001, ex2_v2178 V),
  (2002, ex2_v2179 V),
  (2003, ex2_v2180 V),
  (2004, ex2_v2181 V),
  (2005, ex2_v2182 V),
  (2307, ex2_v2175 V),
  (2308, ex2_v2176 V),
  (2309, ex2_v2183 V),
  (2310, ex2_v2184 V)
]

@[expose] def ex2_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (508, ex2_v2153 V),
  (509, ex2_v2154 V),
  (510, ex2_v2155 V),
  (511, ex2_v2156 V),
  (512, ex2_v2157 V),
  (513, ex2_v2158 V),
  (514, ex2_v2159 V),
  (515, ex2_v2160 V),
  (516, ex2_v2161 V),
  (517, ex2_v2162 V),
  (518, ex2_v2163 V),
  (519, ex2_v2164 V),
  (520, ex2_v2165 V),
  (521, ex2_v2166 V),
  (522, ex2_v2167 V),
  (523, ex2_v2168 V),
  (1994, ex2_v2169 V),
  (1995, ex2_v2170 V),
  (1996, ex2_v2171 V),
  (1997, ex2_v2172 V),
  (1998, ex2_v2173 V),
  (1999, ex2_v2174 V),
  (2000, ex2_v2177 V),
  (2001, ex2_v2178 V),
  (2002, ex2_v2179 V),
  (2003, ex2_v2180 V),
  (2004, ex2_v2181 V),
  (2005, ex2_v2182 V),
  (2006, ex2_v2185 V),
  (2007, ex2_v2186 V),
  (2008, ex2_v2187 V),
  (2009, ex2_v2188 V),
  (2010, ex2_v2189 V),
  (2011, ex2_v2190 V),
  (2012, ex2_v2193 V),
  (2013, ex2_v2194 V),
  (2014, ex2_v2195 V),
  (2015, ex2_v2196 V),
  (2016, ex2_v2197 V),
  (2017, ex2_v2198 V),
  (2315, ex2_v2201 V),
  (2316, ex2_v2202 V),
  (2317, ex2_v2203 V),
  (2318, ex2_v2204 V),
  (2319, ex2_v2205 V),
  (2320, ex2_v2206 V),
  (2321, ex2_v2207 V),
  (2322, ex2_v2208 V),
  (2323, ex2_v2209 V),
  (2324, ex2_v2210 V),
  (2325, ex2_v2211 V),
  (2326, ex2_v2212 V),
  (2327, ex2_v2213 V),
  (2328, ex2_v2214 V),
  (2329, ex2_v2215 V),
  (2330, ex2_v2216 V)
]

@[expose] def ex2_facts5 (V : Nat → Value) : List (Nat × Value) := [
  (508, ex2_v2153 V),
  (509, ex2_v2154 V),
  (510, ex2_v2155 V),
  (511, ex2_v2156 V),
  (512, ex2_v2157 V),
  (513, ex2_v2158 V),
  (514, ex2_v2159 V),
  (515, ex2_v2160 V),
  (516, ex2_v2161 V),
  (517, ex2_v2162 V),
  (518, ex2_v2163 V),
  (519, ex2_v2164 V),
  (520, ex2_v2165 V),
  (521, ex2_v2166 V),
  (522, ex2_v2167 V),
  (523, ex2_v2168 V),
  (1529, ex2_v2233 V),
  (1994, ex2_v2169 V),
  (1995, ex2_v2170 V),
  (1996, ex2_v2171 V),
  (1997, ex2_v2172 V),
  (1998, ex2_v2173 V),
  (1999, ex2_v2174 V),
  (2000, ex2_v2177 V),
  (2001, ex2_v2178 V),
  (2002, ex2_v2179 V),
  (2003, ex2_v2180 V),
  (2004, ex2_v2181 V),
  (2005, ex2_v2182 V),
  (2006, ex2_v2185 V),
  (2007, ex2_v2186 V),
  (2008, ex2_v2187 V),
  (2009, ex2_v2188 V),
  (2010, ex2_v2189 V),
  (2011, ex2_v2190 V),
  (2012, ex2_v2193 V),
  (2013, ex2_v2194 V),
  (2014, ex2_v2195 V),
  (2015, ex2_v2196 V),
  (2016, ex2_v2197 V),
  (2017, ex2_v2198 V)
]

private def ex1Steps0 : List ScoreStep := [
  .expSelect 1525 1914 1523 168,
  .expMul 1526 1525 499,
  .expFma 1288 1415 498 1526,
  .expFma 1290 1416 498 1526,
  .expFma 1292 1417 498 1526,
  .expFma 1294 1418 498 1526,
  .expFma 1296 1420 498 1526,
  .expFma 1298 1421 498 1526,
  .expFma 1300 1422 498 1526,
  .expFma 1302 1423 498 1526,
  .expFma 1304 1425 498 1526,
  .expFma 1306 1426 498 1526,
  .expFma 1308 1428 498 1526,
  .expFma 1310 1429 498 1526,
  .expFma 1312 1431 498 1526,
  .expFma 1314 1432 498 1526,
  .expFma 1316 1433 498 1526,
  .expFma 1318 1434 498 1526,
  .expFma 1320 1436 498 1526,
  .expFma 1322 1437 498 1526,
  .expFma 1324 1438 498 1526,
  .expFma 1326 1439 498 1526,
  .expFma 1328 1441 498 1526,
  .expFma 1330 1442 498 1526,
  .expFma 1332 1443 498 1526,
  .expFma 1334 1444 498 1526,
  .expFma 1336 1446 498 1526,
  .expFma 1338 1447 498 1526,
  .expFma 1340 1449 498 1526,
  .expFma 1342 1450 498 1526,
  .expFma 1344 1452 498 1526,
  .expFma 1346 1453 498 1526
]

private theorem ex1Code0 : checkCodeTable kernel (scoreCode 1847 ex1Steps0) := by
  refine
    scoreCode_cons (code_at% 1847) (scoreCode_cons (code_at% 1848)
      (scoreCode_cons (code_at% 1849) (scoreCode_cons (code_at% 1850)
      (scoreCode_cons (code_at% 1851) (scoreCode_cons (code_at% 1852)
      (scoreCode_cons (code_at% 1853) (scoreCode_cons (code_at% 1854)
      (scoreCode_cons (code_at% 1855) (scoreCode_cons (code_at% 1856)
      (scoreCode_cons (code_at% 1857) (scoreCode_cons (code_at% 1858)
      (scoreCode_cons (code_at% 1859) (scoreCode_cons (code_at% 1860)
      (scoreCode_cons (code_at% 1861) (scoreCode_cons (code_at% 1862)
      (scoreCode_cons (code_at% 1863) (scoreCode_cons (code_at% 1864)
      (scoreCode_cons (code_at% 1865) (scoreCode_cons (code_at% 1866)
      (scoreCode_cons (code_at% 1867) (scoreCode_cons (code_at% 1868)
      (scoreCode_cons (code_at% 1869) (scoreCode_cons (code_at% 1870)
      (scoreCode_cons (code_at% 1871) (scoreCode_cons (code_at% 1872)
      (scoreCode_cons (code_at% 1873) (scoreCode_cons (code_at% 1874)
      (scoreCode_cons (code_at% 1875) (scoreCode_cons (code_at% 1876)
      (scoreCode_cons (code_at% 1877) (scoreCode_cons (code_at% 1878)
        rfl)))))))))))))))))))))))))))))))

private theorem ex1Piece0 (V : Nat → Value) :
    WindowRun L g 32 1847 (ex1_facts0 V) (ex1_facts1 V) (scoreCondition (ex1_facts0 V) ex1Steps0) :=
  scorePiece ex1Code0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def ex1Steps1 : List ScoreStep := [
  .expFma 1348 1454 498 1526,
  .expFma 1350 1455 498 1526,
  .expFma 1352 1457 498 1526,
  .expFma 1354 1458 498 1526,
  .expFma 1356 1460 498 1526,
  .expFma 1358 1461 498 1526,
  .expFma 1360 1463 498 1526,
  .expFma 1362 1464 498 1526,
  .expFma 1364 1465 498 1526,
  .expFma 1366 1466 498 1526,
  .expFma 1368 1468 498 1526,
  .expFma 1370 1469 498 1526,
  .expFma 1372 1471 498 1526,
  .expFma 1374 1472 498 1526,
  .expFma 1376 1474 498 1526,
  .expFma 1378 1475 498 1526,
  .expFma 1380 1476 498 1526,
  .expFma 1382 1477 498 1526,
  .expFma 1384 1479 498 1526,
  .expFma 1386 1480 498 1526,
  .expFma 1388 1481 498 1526,
  .expFma 1390 1482 498 1526,
  .expFma 1392 1484 498 1526,
  .expFma 1394 1485 498 1526,
  .expFma 1396 1486 498 1526,
  .expFma 1398 1487 498 1526,
  .expFma 1400 1489 498 1526,
  .expFma 1402 1490 498 1526,
  .expFma 1404 1492 498 1526,
  .expFma 1406 1493 498 1526,
  .expFma 1408 1495 498 1526,
  .expFma 1410 1496 498 1526
]

private theorem ex1Code1 : checkCodeTable kernel (scoreCode 1879 ex1Steps1) := by
  refine
    scoreCode_cons (code_at% 1879) (scoreCode_cons (code_at% 1880)
      (scoreCode_cons (code_at% 1881) (scoreCode_cons (code_at% 1882)
      (scoreCode_cons (code_at% 1883) (scoreCode_cons (code_at% 1884)
      (scoreCode_cons (code_at% 1885) (scoreCode_cons (code_at% 1886)
      (scoreCode_cons (code_at% 1887) (scoreCode_cons (code_at% 1888)
      (scoreCode_cons (code_at% 1889) (scoreCode_cons (code_at% 1890)
      (scoreCode_cons (code_at% 1891) (scoreCode_cons (code_at% 1892)
      (scoreCode_cons (code_at% 1893) (scoreCode_cons (code_at% 1894)
      (scoreCode_cons (code_at% 1895) (scoreCode_cons (code_at% 1896)
      (scoreCode_cons (code_at% 1897) (scoreCode_cons (code_at% 1898)
      (scoreCode_cons (code_at% 1899) (scoreCode_cons (code_at% 1900)
      (scoreCode_cons (code_at% 1901) (scoreCode_cons (code_at% 1902)
      (scoreCode_cons (code_at% 1903) (scoreCode_cons (code_at% 1904)
      (scoreCode_cons (code_at% 1905) (scoreCode_cons (code_at% 1906)
      (scoreCode_cons (code_at% 1907) (scoreCode_cons (code_at% 1908)
      (scoreCode_cons (code_at% 1909) (scoreCode_cons (code_at% 1910)
        rfl)))))))))))))))))))))))))))))))

private theorem ex1Piece1 (V : Nat → Value) :
    WindowRun L g 32 1879 (ex1_facts1 V) (ex1_facts2 V) (scoreCondition (ex1_facts1 V) ex1Steps1) :=
  scorePiece ex1Code1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def ex1Steps2 : List ScoreStep := [
  .expFma 1412 1497 498 1526,
  .expFma 1414 1498 498 1526
]

private theorem ex1Code2 : checkCodeTable kernel (scoreCode 1911 ex1Steps2) := by
  refine
    scoreCode_cons (code_at% 1911) (scoreCode_cons (code_at% 1912)
        rfl)

private theorem ex1Piece2 (V : Nat → Value) :
    WindowRun L g 2 1911 (ex1_facts2 V) (ex1_facts3 V) (scoreCondition (ex1_facts2 V) ex1Steps2) :=
  scorePiece ex1Code2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def ex1_cond (V : Nat → Value) : Prop :=
  scoreCondition (ex1_facts0 V) ex1Steps0 ∧
    scoreCondition (ex1_facts1 V) ex1Steps1 ∧
    scoreCondition (ex1_facts2 V) ex1Steps2

theorem ex1_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 1847 (ex1_facts0 V)) :
    (ex1_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 66 t = some u ∧
        At u 1913 (ex1_facts3 V)) ∧
    (¬ ex1_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp (ex1Piece0 V)
    (windowRun_comp (ex1Piece1 V)
    ((ex1Piece2 V))) t ht

private theorem ex1Path0 (V : Nat → Value) :
    WindowPath L g 32 1847 (ex1_facts0 V) (ex1_facts1 V)
      (scoreCondition (ex1_facts0 V) ex1Steps0) :=
  scorePiecePath ex1Code0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private theorem ex1Path1 (V : Nat → Value) :
    WindowPath L g 32 1879 (ex1_facts1 V) (ex1_facts2 V)
      (scoreCondition (ex1_facts1 V) ex1Steps1) :=
  scorePiecePath ex1Code1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private theorem ex1Path2 (V : Nat → Value) :
    WindowPath L g 2 1911 (ex1_facts2 V) (ex1_facts3 V)
      (scoreCondition (ex1_facts2 V) ex1Steps2) :=
  scorePiecePath ex1Code2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

/-- The native exponent path determines the registers at the start of the software instances. -/
theorem ex1_path (L : Launch) (g : Nat) (V : Nat → Value) :
    ∀ t, At t 1847 (ex1_facts0 V) → ∀ t',
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' → 1913 ≤ t'.pc →
      ex1_cond V ∧ ∃ u, Core.run kernel Assumptions.all L g 66 t = some u ∧
        At u 1913 (ex1_facts3 V) ∧ Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' :=
  windowPath_comp (ex1Path0 V) (windowPath_comp (ex1Path1 V) (ex1Path2 V))

/-- The operations that produce and reduce the exponentials in the second window. -/
inductive ExpSumStep where
  | exp2 (d a : Nat)
  | expSelect (d a b p : Nat)
  | pack (d a b : Nat)
  | expPairAdd (d a b : Nat)
  | unpack (lo hi a : Nat)
  | expAdd (d a b : Nat)

private def ExpSumStep.score : ExpSumStep → ScoreStep
  | .exp2 d a => .exp2 d a
  | .expSelect d a b p => .expSelect d a b p
  | .pack d a b => .pack d a b
  | .expPairAdd d a b => .expPairAdd d a b
  | .unpack lo hi a => .unpack lo hi a
  | .expAdd d a b => .expAdd d a b

/-- The destination registers of an exponent or sum step. -/
@[expose] def ExpSumStep.destinations : ExpSumStep → List Nat
  | .exp2 d _ | .expSelect d _ _ _ | .pack d _ _ | .expPairAdd d _ _ | .expAdd d _ _ => [d]
  | .unpack lo hi _ => [lo, hi]

/-- The value function applied to the inputs of the step. -/
@[expose] def ExpSumStep.values (V : Nat → Value) : ExpSumStep → List (Nat × Value)
  | .exp2 d a => [(d, okVal (.bits 32 0) (ex2E true (V a)))]
  | .expSelect d a b p => [(d, okVal (.bits 32 0) (selectFloat (V a) (V b) (V p)))]
  | .pack d a b => [(d, joinValue (V a) (V b))]
  | .expPairAdd d a b => [(d, okVal (.bits 32 0) (exponentPairAdd (V a) (V b)))]
  | .unpack lo hi a => [(lo, (splitValue 64 (V a)).1), (hi, (splitValue 64 (V a)).2)]
  | .expAdd d a b => [(d, okVal (.bits 32 0) (floatE (addI false) [V a, V b]))]

/-- The register value named in a finite set of facts. -/
@[expose] def expSumValue (F : List (Nat × Value)) (r : Nat) : Value :=
  (F.lookup r).getD (.bits 32 0)

/-- Update the facts with the step's writes and keep its unmodified registers. -/
@[expose] def expSumUpdate (F : List (Nat × Value)) (m : ExpSumStep) : List (Nat × Value) :=
  m.values (expSumValue F) ++ F.filter (fun p => !m.destinations.contains p.1)

private theorem expSumUpdate_eq (F : Facts) (m : ExpSumStep) :
    expSumUpdate F m = m.score.outputs F ++ m.score.keep F := by
  cases m <;> rfl

private theorem expSumFinal_eq (cs : List ExpSumStep) (F : Facts) :
    cs.foldl expSumUpdate F = scoreFinal F (cs.map ExpSumStep.score) := by
  induction cs generalizing F with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, ih, expSumUpdate_eq]
    rfl

private theorem scoreCode_append (p : Nat) (a b : List ScoreStep) :
    scoreCode p (a ++ b) = scoreCode p a ++ scoreCode (p + a.length) b := by
  induction a generalizing p with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append, scoreCode, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

private theorem append_code (p : Nat) (a b : List ScoreStep)
    (ha : checkCodeTable kernel (scoreCode p a))
    (hb : checkCodeTable kernel (scoreCode (p + a.length) b)) :
    checkCodeTable kernel (scoreCode p (a ++ b)) := by
  rw [scoreCode_append]
  simp only [checkCodeTable, List.map_append] at ha hb ⊢
  rw [ha, hb]

@[expose] def exponentSums0 : List ExpSumStep := [
  .exp2 1287 1288,
  .exp2 1289 1290,
  .exp2 1291 1292,
  .exp2 1293 1294,
  .exp2 1295 1296,
  .exp2 1297 1298,
  .exp2 1299 1300,
  .exp2 1301 1302,
  .exp2 1303 1304,
  .exp2 1305 1306,
  .exp2 1307 1308,
  .exp2 1309 1310,
  .exp2 1311 1312,
  .exp2 1313 1314,
  .exp2 1315 1316,
  .exp2 1317 1318,
  .exp2 1319 1320,
  .exp2 1321 1322,
  .exp2 1323 1324,
  .exp2 1325 1326,
  .exp2 1327 1328,
  .exp2 1329 1330,
  .exp2 1331 1332,
  .exp2 1333 1334,
  .exp2 1335 1336,
  .exp2 1337 1338,
  .exp2 1339 1340,
  .exp2 1341 1342,
  .exp2 1343 1344,
  .exp2 1345 1346,
  .exp2 1347 1348,
  .exp2 1349 1350
]

private abbrev ex2Steps0 : List ScoreStep := exponentSums0.map ExpSumStep.score

private theorem ex2Code0 : checkCodeTable kernel (scoreCode 2089 ex2Steps0) := by
  refine
    scoreCode_cons (code_at% 2089) (scoreCode_cons (code_at% 2090)
      (scoreCode_cons (code_at% 2091) (scoreCode_cons (code_at% 2092)
      (scoreCode_cons (code_at% 2093) (scoreCode_cons (code_at% 2094)
      (scoreCode_cons (code_at% 2095) (scoreCode_cons (code_at% 2096)
      (scoreCode_cons (code_at% 2097) (scoreCode_cons (code_at% 2098)
      (scoreCode_cons (code_at% 2099) (scoreCode_cons (code_at% 2100)
      (scoreCode_cons (code_at% 2101) (scoreCode_cons (code_at% 2102)
      (scoreCode_cons (code_at% 2103) (scoreCode_cons (code_at% 2104)
      (scoreCode_cons (code_at% 2105) (scoreCode_cons (code_at% 2106)
      (scoreCode_cons (code_at% 2107) (scoreCode_cons (code_at% 2108)
      (scoreCode_cons (code_at% 2109) (scoreCode_cons (code_at% 2110)
      (scoreCode_cons (code_at% 2111) (scoreCode_cons (code_at% 2112)
      (scoreCode_cons (code_at% 2113) (scoreCode_cons (code_at% 2114)
      (scoreCode_cons (code_at% 2115) (scoreCode_cons (code_at% 2116)
      (scoreCode_cons (code_at% 2117) (scoreCode_cons (code_at% 2118)
      (scoreCode_cons (code_at% 2119) (scoreCode_cons (code_at% 2120)
        rfl)))))))))))))))))))))))))))))))

private theorem ex2Piece0 (V : Nat → Value) :
    WindowRun L g 32 2089 (ex2_facts0 V) (ex2_facts1 V) (scoreCondition (ex2_facts0 V) ex2Steps0) :=
  scorePiece ex2Code0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

@[expose] def exponentSums1 : List ExpSumStep := [
  .exp2 1351 1352,
  .exp2 1353 1354,
  .exp2 1355 1356,
  .exp2 1357 1358,
  .exp2 1359 1360,
  .exp2 1361 1362,
  .exp2 1363 1364,
  .exp2 1365 1366,
  .exp2 1367 1368,
  .exp2 1369 1370,
  .exp2 1371 1372,
  .exp2 1373 1374,
  .exp2 1375 1376,
  .exp2 1377 1378,
  .exp2 1379 1380,
  .exp2 1381 1382,
  .exp2 1383 1384,
  .exp2 1385 1386,
  .exp2 1387 1388,
  .exp2 1389 1390,
  .exp2 1391 1392,
  .exp2 1393 1394,
  .exp2 1395 1396,
  .exp2 1397 1398,
  .exp2 1399 1400,
  .exp2 1401 1402,
  .exp2 1403 1404,
  .exp2 1405 1406,
  .exp2 1407 1408,
  .exp2 1409 1410,
  .exp2 1411 1412,
  .exp2 1413 1414
]

private abbrev ex2Steps1 : List ScoreStep := exponentSums1.map ExpSumStep.score

private theorem ex2Code1 : checkCodeTable kernel (scoreCode 2121 ex2Steps1) := by
  refine
    scoreCode_cons (code_at% 2121) (scoreCode_cons (code_at% 2122)
      (scoreCode_cons (code_at% 2123) (scoreCode_cons (code_at% 2124)
      (scoreCode_cons (code_at% 2125) (scoreCode_cons (code_at% 2126)
      (scoreCode_cons (code_at% 2127) (scoreCode_cons (code_at% 2128)
      (scoreCode_cons (code_at% 2129) (scoreCode_cons (code_at% 2130)
      (scoreCode_cons (code_at% 2131) (scoreCode_cons (code_at% 2132)
      (scoreCode_cons (code_at% 2133) (scoreCode_cons (code_at% 2134)
      (scoreCode_cons (code_at% 2135) (scoreCode_cons (code_at% 2136)
      (scoreCode_cons (code_at% 2137) (scoreCode_cons (code_at% 2138)
      (scoreCode_cons (code_at% 2139) (scoreCode_cons (code_at% 2140)
      (scoreCode_cons (code_at% 2141) (scoreCode_cons (code_at% 2142)
      (scoreCode_cons (code_at% 2143) (scoreCode_cons (code_at% 2144)
      (scoreCode_cons (code_at% 2145) (scoreCode_cons (code_at% 2146)
      (scoreCode_cons (code_at% 2147) (scoreCode_cons (code_at% 2148)
      (scoreCode_cons (code_at% 2149) (scoreCode_cons (code_at% 2150)
      (scoreCode_cons (code_at% 2151) (scoreCode_cons (code_at% 2152)
        rfl)))))))))))))))))))))))))))))))

private theorem ex2Piece1 (V : Nat → Value) :
    WindowRun L g 32 2121 (ex2_facts1 V) (ex2_facts2 V) (scoreCondition (ex2_facts1 V) ex2Steps1) :=
  scorePiece ex2Code1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

@[expose] def exponentSums2 : List ExpSumStep := [
  .expSelect 508 1271 1311 179,
  .expSelect 509 1272 1313 179,
  .expSelect 510 1273 1315 179,
  .expSelect 511 1274 1317 179,
  .expSelect 512 1275 1343 179,
  .expSelect 513 1276 1345 179,
  .expSelect 514 1277 1347 179,
  .expSelect 515 1278 1349 179,
  .expSelect 516 1279 1375 180,
  .expSelect 517 1280 1377 180,
  .expSelect 518 1281 1379 180,
  .expSelect 519 1282 1381 180,
  .expSelect 520 1283 1407 180,
  .expSelect 521 1284 1409 180,
  .expSelect 522 1285 1411 180,
  .expSelect 523 1286 1413 180,
  .pack 1994 1287 1289,
  .pack 1995 1291 1293,
  .pack 1996 1295 1297,
  .pack 1997 1299 1301,
  .pack 1998 1303 1305,
  .pack 1999 1307 1309,
  .pack 2307 508 509,
  .pack 2308 510 511,
  .pack 2000 1319 1321,
  .pack 2001 1323 1325,
  .pack 2002 1327 1329,
  .pack 2003 1331 1333,
  .pack 2004 1335 1337,
  .pack 2005 1339 1341,
  .pack 2309 512 513,
  .pack 2310 514 515
]

private abbrev ex2Steps2 : List ScoreStep := exponentSums2.map ExpSumStep.score

private theorem ex2Code2 : checkCodeTable kernel (scoreCode 2153 ex2Steps2) := by
  refine
    scoreCode_cons (code_at% 2153) (scoreCode_cons (code_at% 2154)
      (scoreCode_cons (code_at% 2155) (scoreCode_cons (code_at% 2156)
      (scoreCode_cons (code_at% 2157) (scoreCode_cons (code_at% 2158)
      (scoreCode_cons (code_at% 2159) (scoreCode_cons (code_at% 2160)
      (scoreCode_cons (code_at% 2161) (scoreCode_cons (code_at% 2162)
      (scoreCode_cons (code_at% 2163) (scoreCode_cons (code_at% 2164)
      (scoreCode_cons (code_at% 2165) (scoreCode_cons (code_at% 2166)
      (scoreCode_cons (code_at% 2167) (scoreCode_cons (code_at% 2168)
      (scoreCode_cons (code_at% 2169) (scoreCode_cons (code_at% 2170)
      (scoreCode_cons (code_at% 2171) (scoreCode_cons (code_at% 2172)
      (scoreCode_cons (code_at% 2173) (scoreCode_cons (code_at% 2174)
      (scoreCode_cons (code_at% 2175) (scoreCode_cons (code_at% 2176)
      (scoreCode_cons (code_at% 2177) (scoreCode_cons (code_at% 2178)
      (scoreCode_cons (code_at% 2179) (scoreCode_cons (code_at% 2180)
      (scoreCode_cons (code_at% 2181) (scoreCode_cons (code_at% 2182)
      (scoreCode_cons (code_at% 2183) (scoreCode_cons (code_at% 2184)
        rfl)))))))))))))))))))))))))))))))

private theorem ex2Piece2 (V : Nat → Value) :
    WindowRun L g 32 2153 (ex2_facts2 V) (ex2_facts3 V) (scoreCondition (ex2_facts2 V) ex2Steps2) :=
  scorePiece ex2Code2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

@[expose] def exponentSums3 : List ExpSumStep := [
  .pack 2006 1351 1353,
  .pack 2007 1355 1357,
  .pack 2008 1359 1361,
  .pack 2009 1363 1365,
  .pack 2010 1367 1369,
  .pack 2011 1371 1373,
  .pack 2311 516 517,
  .pack 2312 518 519,
  .pack 2012 1383 1385,
  .pack 2013 1387 1389,
  .pack 2014 1391 1393,
  .pack 2015 1395 1397,
  .pack 2016 1399 1401,
  .pack 2017 1403 1405,
  .pack 2313 520 521,
  .pack 2314 522 523,
  .expPairAdd 2315 1994 1995,
  .expPairAdd 2316 1996 1997,
  .expPairAdd 2317 1998 1999,
  .expPairAdd 2318 2307 2308,
  .expPairAdd 2319 2000 2001,
  .expPairAdd 2320 2002 2003,
  .expPairAdd 2321 2004 2005,
  .expPairAdd 2322 2309 2310,
  .expPairAdd 2323 2006 2007,
  .expPairAdd 2324 2008 2009,
  .expPairAdd 2325 2010 2011,
  .expPairAdd 2326 2311 2312,
  .expPairAdd 2327 2012 2013,
  .expPairAdd 2328 2014 2015,
  .expPairAdd 2329 2016 2017,
  .expPairAdd 2330 2313 2314
]

private abbrev ex2Steps3 : List ScoreStep := exponentSums3.map ExpSumStep.score

private theorem ex2Code3 : checkCodeTable kernel (scoreCode 2185 ex2Steps3) := by
  refine
    scoreCode_cons (code_at% 2185) (scoreCode_cons (code_at% 2186)
      (scoreCode_cons (code_at% 2187) (scoreCode_cons (code_at% 2188)
      (scoreCode_cons (code_at% 2189) (scoreCode_cons (code_at% 2190)
      (scoreCode_cons (code_at% 2191) (scoreCode_cons (code_at% 2192)
      (scoreCode_cons (code_at% 2193) (scoreCode_cons (code_at% 2194)
      (scoreCode_cons (code_at% 2195) (scoreCode_cons (code_at% 2196)
      (scoreCode_cons (code_at% 2197) (scoreCode_cons (code_at% 2198)
      (scoreCode_cons (code_at% 2199) (scoreCode_cons (code_at% 2200)
      (scoreCode_cons (code_at% 2201) (scoreCode_cons (code_at% 2202)
      (scoreCode_cons (code_at% 2203) (scoreCode_cons (code_at% 2204)
      (scoreCode_cons (code_at% 2205) (scoreCode_cons (code_at% 2206)
      (scoreCode_cons (code_at% 2207) (scoreCode_cons (code_at% 2208)
      (scoreCode_cons (code_at% 2209) (scoreCode_cons (code_at% 2210)
      (scoreCode_cons (code_at% 2211) (scoreCode_cons (code_at% 2212)
      (scoreCode_cons (code_at% 2213) (scoreCode_cons (code_at% 2214)
      (scoreCode_cons (code_at% 2215) (scoreCode_cons (code_at% 2216)
        rfl)))))))))))))))))))))))))))))))

private theorem ex2Piece3 (V : Nat → Value) :
    WindowRun L g 32 2185 (ex2_facts3 V) (ex2_facts4 V) (scoreCondition (ex2_facts3 V) ex2Steps3) :=
  scorePiece ex2Code3 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

@[expose] def exponentSums4 : List ExpSumStep := [
  .expPairAdd 2331 2315 2316,
  .expPairAdd 2332 2317 2318,
  .expPairAdd 2333 2319 2320,
  .expPairAdd 2334 2321 2322,
  .expPairAdd 2335 2323 2324,
  .expPairAdd 2336 2325 2326,
  .expPairAdd 2337 2327 2328,
  .expPairAdd 2338 2329 2330,
  .expPairAdd 2339 2331 2332,
  .expPairAdd 2340 2333 2334,
  .expPairAdd 2341 2335 2336,
  .expPairAdd 2342 2337 2338,
  .expPairAdd 2343 2339 2340,
  .expPairAdd 2344 2341 2342,
  .expPairAdd 2345 2343 2344,
  .unpack 1527 1528 2345,
  .expAdd 1529 1527 1528
]

private abbrev ex2Steps4 : List ScoreStep := exponentSums4.map ExpSumStep.score

private theorem ex2Code4 : checkCodeTable kernel (scoreCode 2217 ex2Steps4) := by
  refine
    scoreCode_cons (code_at% 2217) (scoreCode_cons (code_at% 2218)
      (scoreCode_cons (code_at% 2219) (scoreCode_cons (code_at% 2220)
      (scoreCode_cons (code_at% 2221) (scoreCode_cons (code_at% 2222)
      (scoreCode_cons (code_at% 2223) (scoreCode_cons (code_at% 2224)
      (scoreCode_cons (code_at% 2225) (scoreCode_cons (code_at% 2226)
      (scoreCode_cons (code_at% 2227) (scoreCode_cons (code_at% 2228)
      (scoreCode_cons (code_at% 2229) (scoreCode_cons (code_at% 2230)
      (scoreCode_cons (code_at% 2231) (scoreCode_cons (code_at% 2232)
      (scoreCode_cons (code_at% 2233)
        rfl))))))))))))))))

private theorem ex2Piece4 (V : Nat → Value) :
    WindowRun L g 17 2217 (ex2_facts4 V) (ex2_facts5 V) (scoreCondition (ex2_facts4 V) ex2Steps4) :=
  scorePiece ex2Code4 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def ex2_cond (V : Nat → Value) : Prop :=
  scoreCondition (ex2_facts0 V) ex2Steps0 ∧
    scoreCondition (ex2_facts1 V) ex2Steps1 ∧
    scoreCondition (ex2_facts2 V) ex2Steps2 ∧
    scoreCondition (ex2_facts3 V) ex2Steps3 ∧
    scoreCondition (ex2_facts4 V) ex2Steps4

theorem ex2_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 2089 (ex2_facts0 V)) :
    (ex2_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 145 t = some u ∧
        At u 2234 (ex2_facts5 V)) ∧
    (¬ ex2_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp (ex2Piece0 V)
    (windowRun_comp (ex2Piece1 V)
    (windowRun_comp (ex2Piece2 V)
    (windowRun_comp (ex2Piece3 V)
    ((ex2Piece4 V))))) t ht

/-- The shared decoded list of instructions for the second exponent window. -/
@[expose] def exponentSums : List ExpSumStep :=
  exponentSums0 ++ (exponentSums1 ++ (exponentSums2 ++ (exponentSums3 ++ exponentSums4)))

/-- The values after the first `n` instructions of the second exponent window. -/
@[expose] def exponentPrefix (V : Nat → Value) (n : Nat) : List (Nat × Value) :=
  (exponentSums.take n).foldl expSumUpdate (ex2_facts0 V)

private abbrev exponentScore : List ScoreStep := exponentSums.map ExpSumStep.score

private theorem exponentSums_code :
    checkCodeTable kernel (scoreCode 2089 exponentScore) := by
  simp only [exponentScore, exponentSums, List.map_append]
  exact append_code _ ex2Steps0 _ ex2Code0
    (append_code _ ex2Steps1 _ ex2Code1
      (append_code _ ex2Steps2 _ ex2Code2 (append_code _ ex2Steps3 _ ex2Code3 ex2Code4)))

private theorem exponentSums_length : exponentScore.length = 145 := by kernel_rfl

private theorem exponentSums_reads {V : Nat → Value} :
    checkScoreSteps 2089 ((ex2_facts0 V).map Prod.fst) exponentScore = true := by kernel_rfl

/-- A reached state inside the exponent-sum window has the certified prefix's register facts. -/
theorem exponentPrefix_at {L : Launch} {g : Nat} {V : Nat → Value} {t u : TState}
    (ht : At t 2089 (ex2_facts0 V))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u)
    (hstop : ∀ w, w.pc = 2234 → Relation.ReflTransGen (Tau kernel Assumptions.all L g) w u →
      2234 ≤ u.pc) (hub : u.pc < 2234) :
    ∃ j < 145, At u (2089 + j) (exponentPrefix V j) := by
  have hi : 2089 + exponentScore.length ≤ 2234 := by rw [exponentSums_length]
  have ha : 2089 + exponentScore.length = 2234 := by rw [exponentSums_length]
  have hs : ∀ w, w.pc = 2089 + exponentScore.length →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) w u →
      2089 + exponentScore.length ≤ u.pc := by simpa only [ha] using hstop
  have hu : u.pc < 2089 + exponentScore.length := by rw [ha]; exact hub
  obtain ⟨j, hj, hav⟩ := scorePrefix exponentSums_code exponentSums_reads (by decide)
    (Or.inr ⟨by decide, hi⟩) ht hr (fun w h hw => hs w h.1 hw) hu
  refine ⟨j, by rwa [exponentSums_length] at hj, ?_⟩
  simpa only [exponentPrefix, exponentScore, expSumFinal_eq, List.map_take] using hav

/-! ## Entry values and column offsets -/

@[expose] def en_v576 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.and32.out (V 462) (entryImm 32 (15)))

@[expose] def en_v577 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.and32.out (V 462) (entryImm 32 (96)))

@[expose] def en_v578 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.shr32.out (en_v577 V) (entryImm 32 (1)))

@[expose] def en_v579 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.or32.out (en_v578 V) (en_v576 V))

@[expose] def en_v580 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (resizeIndex 16 32 (en_v579 V))

@[expose] def en_v581 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.mul16.out (en_v580 V) (entryImm 16 (43)))

@[expose] def en_v582 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.shr16.out (en_v581 V) (entryImm 32 (8)))

@[expose] def en_v583 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (resizeIndex 32 16 (en_v582 V))

@[expose] def en_v584 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (compareWords .lt .u (en_v579 V) (entryImm 32 (60)))

@[expose] def en_v585 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (compareWords .gt .s (V 481) (en_v583 V))

@[expose] def en_v586 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (andPredicates (en_v584 V) (en_v585 V))

@[expose] def en_v587 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.shl32.out (V 462) (entryImm 32 (2)))

@[expose] def en_v588 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.and32.out (en_v587 V) (entryImm 32 (64)))

@[expose] def en_v589 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.shr32.out (V 462) (entryImm 32 (4)))

@[expose] def en_v590 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.and32.out (en_v589 V) (entryImm 32 (1)))

@[expose] def en_v591 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (compareWords .ne .b (en_v590 V) (entryImm 32 (0)))

@[expose] def en_v592 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (compareWords .eq .b (en_v588 V) (entryImm 32 (0)))

@[expose] def en_v593 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.mul16.out (en_v582 V) (entryImm 16 (6)))

@[expose] def en_v594 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (entrySub16 (en_v580 V) (en_v593 V))

@[expose] def en_v595 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (resizeIndex 32 16 (en_v594 V))

@[expose] def en_v596 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (EntryBin.and32.out (en_v595 V) (entryImm 32 (255)))

@[expose] def en_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (462, V 462),
  (481, V 481)
]

@[expose] def en_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1, en_v591 V),
  (2, en_v592 V),
  (496, en_v583 V),
  (798, en_v588 V)
]

@[expose] def dv_v599 (_V : Nat → Value) : Value :=
  (.bits 32 (BitVec.ofNat 64 1065353216))

@[expose] def dv_v600 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (divideEntry (dv_v599 V) (V 525))

@[expose] def dv_v601 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (entryMul (V 525) (.bits 32 (BitVec.ofNat 64 1069066811)))

@[expose] def dv_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (525, V 525)
]

@[expose] def dv_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (498, dv_v601 V),
  (805, dv_v600 V)
]

@[expose] def e8_v609 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (resizeIndex 64 32 (V 798))

@[expose] def e8_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (798, V 798)
]

@[expose] def e8_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1956, e8_v609 V)
]

@[expose] def ng_v807 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (negateEntry (V 498))

@[expose] def ng_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (498, V 498)
]

@[expose] def ng_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (499, ng_v807 V)
]

@[expose] def ie_v814 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 482) (V 496))

@[expose] def ie_v815 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subColumns (V 798) (ie_v814 V))

@[expose] def ie_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482),
  (496, V 496),
  (798, V 798)
]

@[expose] def ie_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (810, ie_v814 V),
  (811, ie_v815 V)
]

@[expose] def io_v848 (V : Nat → Value) : Value :=
  joinValue (V 805) (V 805)

@[expose] def io_v849 (V : Nat → Value) : Value :=
  joinValue (V 810) (V 811)

@[expose] def io_v850 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-63)))

@[expose] def io_v851 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-62)))

@[expose] def io_v852 (V : Nat → Value) : Value :=
  joinValue (io_v851 V) (io_v850 V)

@[expose] def io_v853 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-61)))

@[expose] def io_v854 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-60)))

@[expose] def io_v855 (V : Nat → Value) : Value :=
  joinValue (io_v854 V) (io_v853 V)

@[expose] def io_v856 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-59)))

@[expose] def io_v857 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-58)))

@[expose] def io_v858 (V : Nat → Value) : Value :=
  joinValue (io_v857 V) (io_v856 V)

@[expose] def io_v859 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-57)))

@[expose] def io_v860 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-56)))

@[expose] def io_v861 (V : Nat → Value) : Value :=
  joinValue (io_v860 V) (io_v859 V)

@[expose] def io_v862 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-55)))

@[expose] def io_v863 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-54)))

@[expose] def io_v864 (V : Nat → Value) : Value :=
  joinValue (io_v863 V) (io_v862 V)

@[expose] def io_v865 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-53)))

@[expose] def io_v866 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-52)))

@[expose] def io_v867 (V : Nat → Value) : Value :=
  joinValue (io_v866 V) (io_v865 V)

@[expose] def io_v868 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-51)))

@[expose] def io_v869 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-50)))

@[expose] def io_v870 (V : Nat → Value) : Value :=
  joinValue (io_v869 V) (io_v868 V)

@[expose] def io_v871 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-49)))

@[expose] def io_v872 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-48)))

@[expose] def io_v873 (V : Nat → Value) : Value :=
  joinValue (io_v872 V) (io_v871 V)

@[expose] def io_v874 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-47)))

@[expose] def io_v875 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-46)))

@[expose] def io_v876 (V : Nat → Value) : Value :=
  joinValue (io_v875 V) (io_v874 V)

@[expose] def io_v877 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-45)))

@[expose] def io_v878 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-44)))

@[expose] def io_v879 (V : Nat → Value) : Value :=
  joinValue (io_v878 V) (io_v877 V)

@[expose] def io_v880 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-43)))

@[expose] def io_v881 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-42)))

@[expose] def io_v882 (V : Nat → Value) : Value :=
  joinValue (io_v881 V) (io_v880 V)

@[expose] def io_v883 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-41)))

@[expose] def io_v884 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-40)))

@[expose] def io_v885 (V : Nat → Value) : Value :=
  joinValue (io_v884 V) (io_v883 V)

@[expose] def io_v886 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-39)))

@[expose] def io_v887 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-38)))

@[expose] def io_v888 (V : Nat → Value) : Value :=
  joinValue (io_v887 V) (io_v886 V)

@[expose] def io_v889 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-37)))

@[expose] def io_v890 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-36)))

@[expose] def io_v891 (V : Nat → Value) : Value :=
  joinValue (io_v890 V) (io_v889 V)

@[expose] def io_v892 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-35)))

@[expose] def io_v893 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-34)))

@[expose] def io_v894 (V : Nat → Value) : Value :=
  joinValue (io_v893 V) (io_v892 V)

@[expose] def io_v895 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-33)))

@[expose] def io_v896 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-32)))

@[expose] def io_v897 (V : Nat → Value) : Value :=
  joinValue (io_v896 V) (io_v895 V)

@[expose] def io_v898 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-31)))

@[expose] def io_v899 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-30)))

@[expose] def io_v900 (V : Nat → Value) : Value :=
  joinValue (io_v899 V) (io_v898 V)

@[expose] def io_v901 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-29)))

@[expose] def io_v902 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-28)))

@[expose] def io_v903 (V : Nat → Value) : Value :=
  joinValue (io_v902 V) (io_v901 V)

@[expose] def io_v904 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-27)))

@[expose] def io_v905 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-26)))

@[expose] def io_v906 (V : Nat → Value) : Value :=
  joinValue (io_v905 V) (io_v904 V)

@[expose] def io_v907 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-25)))

@[expose] def io_v908 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-24)))

@[expose] def io_v909 (V : Nat → Value) : Value :=
  joinValue (io_v908 V) (io_v907 V)

@[expose] def io_v910 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-23)))

@[expose] def io_v911 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-22)))

@[expose] def io_v912 (V : Nat → Value) : Value :=
  joinValue (io_v911 V) (io_v910 V)

@[expose] def io_v913 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-21)))

@[expose] def io_v914 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-20)))

@[expose] def io_v915 (V : Nat → Value) : Value :=
  joinValue (io_v914 V) (io_v913 V)

@[expose] def io_v916 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-19)))

@[expose] def io_v917 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-18)))

@[expose] def io_v918 (V : Nat → Value) : Value :=
  joinValue (io_v917 V) (io_v916 V)

@[expose] def io_v919 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-17)))

@[expose] def io_v920 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-16)))

@[expose] def io_v921 (V : Nat → Value) : Value :=
  joinValue (io_v920 V) (io_v919 V)

@[expose] def io_v922 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-15)))

@[expose] def io_v923 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-14)))

@[expose] def io_v924 (V : Nat → Value) : Value :=
  joinValue (io_v923 V) (io_v922 V)

@[expose] def io_v925 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-13)))

@[expose] def io_v926 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-12)))

@[expose] def io_v927 (V : Nat → Value) : Value :=
  joinValue (io_v926 V) (io_v925 V)

@[expose] def io_v928 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-11)))

@[expose] def io_v929 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-10)))

@[expose] def io_v930 (V : Nat → Value) : Value :=
  joinValue (io_v929 V) (io_v928 V)

@[expose] def io_v931 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-9)))

@[expose] def io_v932 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-8)))

@[expose] def io_v933 (V : Nat → Value) : Value :=
  joinValue (io_v932 V) (io_v931 V)

@[expose] def io_v934 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-7)))

@[expose] def io_v935 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-6)))

@[expose] def io_v936 (V : Nat → Value) : Value :=
  joinValue (io_v935 V) (io_v934 V)

@[expose] def io_v937 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-5)))

@[expose] def io_v938 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-4)))

@[expose] def io_v939 (V : Nat → Value) : Value :=
  joinValue (io_v938 V) (io_v937 V)

@[expose] def io_v940 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-3)))

@[expose] def io_v941 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (addColumns (V 810) (entryImm 32 (-2)))

@[expose] def io_v942 (V : Nat → Value) : Value :=
  joinValue (io_v941 V) (io_v940 V)

@[expose] def io_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (805, V 805),
  (810, V 810),
  (811, V 811)
]

@[expose] def io_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (810, V 810),
  (1960, io_v848 V),
  (1961, io_v849 V),
  (1983, io_v879 V),
  (1984, io_v876 V),
  (1985, io_v873 V),
  (1986, io_v870 V),
  (1987, io_v867 V),
  (1988, io_v864 V),
  (1989, io_v861 V),
  (1990, io_v858 V),
  (1991, io_v855 V),
  (1992, io_v852 V)
]

@[expose] def io_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (810, V 810),
  (852, io_v910 V),
  (853, io_v911 V),
  (1960, io_v848 V),
  (1961, io_v849 V),
  (1973, io_v909 V),
  (1974, io_v906 V),
  (1975, io_v903 V),
  (1976, io_v900 V),
  (1977, io_v897 V),
  (1978, io_v894 V),
  (1979, io_v891 V),
  (1980, io_v888 V),
  (1981, io_v885 V),
  (1982, io_v882 V),
  (1983, io_v879 V),
  (1984, io_v876 V),
  (1985, io_v873 V),
  (1986, io_v870 V),
  (1987, io_v867 V),
  (1988, io_v864 V),
  (1989, io_v861 V),
  (1990, io_v858 V),
  (1991, io_v855 V),
  (1992, io_v852 V)
]

@[expose] def io_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (1960, io_v848 V),
  (1961, io_v849 V),
  (1962, io_v942 V),
  (1963, io_v939 V),
  (1964, io_v936 V),
  (1965, io_v933 V),
  (1966, io_v930 V),
  (1967, io_v927 V),
  (1968, io_v924 V),
  (1969, io_v921 V),
  (1970, io_v918 V),
  (1971, io_v915 V),
  (1972, io_v912 V),
  (1973, io_v909 V),
  (1974, io_v906 V),
  (1975, io_v903 V),
  (1976, io_v900 V),
  (1977, io_v897 V),
  (1978, io_v894 V),
  (1979, io_v891 V),
  (1980, io_v888 V),
  (1981, io_v885 V),
  (1982, io_v882 V),
  (1983, io_v879 V),
  (1984, io_v876 V),
  (1985, io_v873 V),
  (1986, io_v870 V),
  (1987, io_v867 V),
  (1988, io_v864 V),
  (1989, io_v861 V),
  (1990, io_v858 V),
  (1991, io_v855 V),
  (1992, io_v852 V)
]

private def enSteps0 : List ScoreStep := [
  .entry (.binaryImm .and32 793 462 (15)),
  .entry (.binaryImm .and32 794 462 (96)),
  .entry (.binaryImm .shr32 795 794 (1)),
  .entry (.binaryReg .or32 796 795 793),
  .entry (.cvt 16 32 327 796),
  .entry (.binaryImm .mul16 328 327 (43)),
  .entry (.binaryImm .shr16 329 328 (8)),
  .entry (.cvt 32 16 496 329),
  .entry (.compareImm .lt .u 86 796 (60)),
  .entry (.compareReg .gt .s 87 481 496),
  .entry (.andPred 175 86 87),
  .entry (.binaryImm .shl32 797 462 (2)),
  .entry (.binaryImm .and32 798 797 (64)),
  .entry (.binaryImm .shr32 799 462 (4)),
  .entry (.binaryImm .and32 800 799 (1)),
  .entry (.compareImm .ne .b 1 800 (0)),
  .entry (.compareImm .eq .b 2 798 (0)),
  .entry (.binaryImm .mul16 330 329 (6)),
  .entry (.sub16 331 327 330),
  .entry (.cvt 32 16 801 331),
  .entry (.binaryImm .and32 802 801 (255))
]

private theorem enCode0 : checkCodeTable kernel (scoreCode 576 enSteps0) := by
  refine
    scoreCode_cons (code_at% 576) (scoreCode_cons (code_at% 577)
      (scoreCode_cons (code_at% 578) (scoreCode_cons (code_at% 579)
      (scoreCode_cons (code_at% 580) (scoreCode_cons (code_at% 581)
      (scoreCode_cons (code_at% 582) (scoreCode_cons (code_at% 583)
      (scoreCode_cons (code_at% 584) (scoreCode_cons (code_at% 585)
      (scoreCode_cons (code_at% 586) (scoreCode_cons (code_at% 587)
      (scoreCode_cons (code_at% 588) (scoreCode_cons (code_at% 589)
      (scoreCode_cons (code_at% 590) (scoreCode_cons (code_at% 591)
      (scoreCode_cons (code_at% 592) (scoreCode_cons (code_at% 593)
      (scoreCode_cons (code_at% 594) (scoreCode_cons (code_at% 595)
      (scoreCode_cons (code_at% 596)
        rfl))))))))))))))))))))

private theorem enPiece0 (V : Nat → Value) :
    WindowRun L g 21 576 (en_facts0 V) (en_facts1 V) (scoreCondition (en_facts0 V) enSteps0) :=
  scorePiece enCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def en_cond (V : Nat → Value) : Prop :=
  scoreCondition (en_facts0 V) enSteps0

theorem en_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 576 (en_facts0 V)) :
    (en_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 21 t = some u ∧
        At u 597 (en_facts1 V)) ∧
    (¬ en_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  (enPiece0 V) t ht

private def dvSteps0 : List ScoreStep := [
  .entry (.movImm 804 1065353216),
  .entry (.divExact 805 804 525),
  .entry (.mulLiteral 498 525 1069066811)
]

private theorem dvCode0 : checkCodeTable kernel (scoreCode 599 dvSteps0) := by
  refine
    scoreCode_cons (code_at% 599) (scoreCode_cons (code_at% 600)
      (scoreCode_cons (code_at% 601)
        rfl))

private theorem dvPiece0 (V : Nat → Value) :
    WindowRun L g 3 599 (dv_facts0 V) (dv_facts1 V) (scoreCondition (dv_facts0 V) dvSteps0) :=
  scorePiece dvCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def dv_cond (V : Nat → Value) : Prop :=
  scoreCondition (dv_facts0 V) dvSteps0

theorem dv_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 599 (dv_facts0 V)) :
    (dv_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 3 t = some u ∧
        At u 602 (dv_facts1 V)) ∧
    (¬ dv_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  (dvPiece0 V) t ht

private def e8Steps0 : List ScoreStep := [
  .entry (.cvt 64 32 1956 798)
]

private theorem e8Code0 : checkCodeTable kernel (scoreCode 609 e8Steps0) := by
  refine
    scoreCode_cons (code_at% 609)
        rfl

private theorem e8Piece0 (V : Nat → Value) :
    WindowRun L g 1 609 (e8_facts0 V) (e8_facts1 V) (scoreCondition (e8_facts0 V) e8Steps0) :=
  scorePiece e8Code0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def e8_cond (V : Nat → Value) : Prop :=
  scoreCondition (e8_facts0 V) e8Steps0

theorem e8_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 609 (e8_facts0 V)) :
    (e8_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 1 t = some u ∧
        At u 610 (e8_facts1 V)) ∧
    (¬ e8_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  (e8Piece0 V) t ht

private def ngSteps0 : List ScoreStep := [
  .entry (.negExact 499 498)
]

private theorem ngCode0 : checkCodeTable kernel (scoreCode 807 ngSteps0) := by
  refine
    scoreCode_cons (code_at% 807)
        rfl

private theorem ngPiece0 (V : Nat → Value) :
    WindowRun L g 1 807 (ng_facts0 V) (ng_facts1 V) (scoreCondition (ng_facts0 V) ngSteps0) :=
  scorePiece ngCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def ng_cond (V : Nat → Value) : Prop :=
  scoreCondition (ng_facts0 V) ngSteps0

theorem ng_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 807 (ng_facts0 V)) :
    (ng_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 1 t = some u ∧
        At u 808 (ng_facts1 V)) ∧
    (¬ ng_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  (ngPiece0 V) t ht

private def ieSteps0 : List ScoreStep := [
  .add 810 482 496,
  .sub 811 798 810
]

private theorem ieCode0 : checkCodeTable kernel (scoreCode 814 ieSteps0) := by
  refine
    scoreCode_cons (code_at% 814) (scoreCode_cons (code_at% 815)
        rfl)

private theorem iePiece0 (V : Nat → Value) :
    WindowRun L g 2 814 (ie_facts0 V) (ie_facts1 V) (scoreCondition (ie_facts0 V) ieSteps0) :=
  scorePiece ieCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def ie_cond (V : Nat → Value) : Prop :=
  scoreCondition (ie_facts0 V) ieSteps0

theorem ie_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 814 (ie_facts0 V)) :
    (ie_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 2 t = some u ∧
        At u 816 (ie_facts1 V)) ∧
    (¬ ie_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  (iePiece0 V) t ht

private def ioSteps0 : List ScoreStep := [
  .pack 1960 805 805,
  .pack 1961 810 811,
  .entry (.addImm 812 810 (-63)),
  .entry (.addImm 813 810 (-62)),
  .pack 1992 813 812,
  .entry (.addImm 814 810 (-61)),
  .entry (.addImm 815 810 (-60)),
  .pack 1991 815 814,
  .entry (.addImm 816 810 (-59)),
  .entry (.addImm 817 810 (-58)),
  .pack 1990 817 816,
  .entry (.addImm 818 810 (-57)),
  .entry (.addImm 819 810 (-56)),
  .pack 1989 819 818,
  .entry (.addImm 820 810 (-55)),
  .entry (.addImm 821 810 (-54)),
  .pack 1988 821 820,
  .entry (.addImm 822 810 (-53)),
  .entry (.addImm 823 810 (-52)),
  .pack 1987 823 822,
  .entry (.addImm 824 810 (-51)),
  .entry (.addImm 825 810 (-50)),
  .pack 1986 825 824,
  .entry (.addImm 826 810 (-49)),
  .entry (.addImm 827 810 (-48)),
  .pack 1985 827 826,
  .entry (.addImm 828 810 (-47)),
  .entry (.addImm 829 810 (-46)),
  .pack 1984 829 828,
  .entry (.addImm 830 810 (-45)),
  .entry (.addImm 831 810 (-44)),
  .pack 1983 831 830
]

private theorem ioCode0 : checkCodeTable kernel (scoreCode 848 ioSteps0) := by
  refine
    scoreCode_cons (code_at% 848) (scoreCode_cons (code_at% 849)
      (scoreCode_cons (code_at% 850) (scoreCode_cons (code_at% 851)
      (scoreCode_cons (code_at% 852) (scoreCode_cons (code_at% 853)
      (scoreCode_cons (code_at% 854) (scoreCode_cons (code_at% 855)
      (scoreCode_cons (code_at% 856) (scoreCode_cons (code_at% 857)
      (scoreCode_cons (code_at% 858) (scoreCode_cons (code_at% 859)
      (scoreCode_cons (code_at% 860) (scoreCode_cons (code_at% 861)
      (scoreCode_cons (code_at% 862) (scoreCode_cons (code_at% 863)
      (scoreCode_cons (code_at% 864) (scoreCode_cons (code_at% 865)
      (scoreCode_cons (code_at% 866) (scoreCode_cons (code_at% 867)
      (scoreCode_cons (code_at% 868) (scoreCode_cons (code_at% 869)
      (scoreCode_cons (code_at% 870) (scoreCode_cons (code_at% 871)
      (scoreCode_cons (code_at% 872) (scoreCode_cons (code_at% 873)
      (scoreCode_cons (code_at% 874) (scoreCode_cons (code_at% 875)
      (scoreCode_cons (code_at% 876) (scoreCode_cons (code_at% 877)
      (scoreCode_cons (code_at% 878) (scoreCode_cons (code_at% 879)
        rfl)))))))))))))))))))))))))))))))

private theorem ioPiece0 (V : Nat → Value) :
    WindowRun L g 32 848 (io_facts0 V) (io_facts1 V) (scoreCondition (io_facts0 V) ioSteps0) :=
  scorePiece ioCode0 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def ioSteps1 : List ScoreStep := [
  .entry (.addImm 832 810 (-43)),
  .entry (.addImm 833 810 (-42)),
  .pack 1982 833 832,
  .entry (.addImm 834 810 (-41)),
  .entry (.addImm 835 810 (-40)),
  .pack 1981 835 834,
  .entry (.addImm 836 810 (-39)),
  .entry (.addImm 837 810 (-38)),
  .pack 1980 837 836,
  .entry (.addImm 838 810 (-37)),
  .entry (.addImm 839 810 (-36)),
  .pack 1979 839 838,
  .entry (.addImm 840 810 (-35)),
  .entry (.addImm 841 810 (-34)),
  .pack 1978 841 840,
  .entry (.addImm 842 810 (-33)),
  .entry (.addImm 843 810 (-32)),
  .pack 1977 843 842,
  .entry (.addImm 844 810 (-31)),
  .entry (.addImm 845 810 (-30)),
  .pack 1976 845 844,
  .entry (.addImm 846 810 (-29)),
  .entry (.addImm 847 810 (-28)),
  .pack 1975 847 846,
  .entry (.addImm 848 810 (-27)),
  .entry (.addImm 849 810 (-26)),
  .pack 1974 849 848,
  .entry (.addImm 850 810 (-25)),
  .entry (.addImm 851 810 (-24)),
  .pack 1973 851 850,
  .entry (.addImm 852 810 (-23)),
  .entry (.addImm 853 810 (-22))
]

private theorem ioCode1 : checkCodeTable kernel (scoreCode 880 ioSteps1) := by
  refine
    scoreCode_cons (code_at% 880) (scoreCode_cons (code_at% 881)
      (scoreCode_cons (code_at% 882) (scoreCode_cons (code_at% 883)
      (scoreCode_cons (code_at% 884) (scoreCode_cons (code_at% 885)
      (scoreCode_cons (code_at% 886) (scoreCode_cons (code_at% 887)
      (scoreCode_cons (code_at% 888) (scoreCode_cons (code_at% 889)
      (scoreCode_cons (code_at% 890) (scoreCode_cons (code_at% 891)
      (scoreCode_cons (code_at% 892) (scoreCode_cons (code_at% 893)
      (scoreCode_cons (code_at% 894) (scoreCode_cons (code_at% 895)
      (scoreCode_cons (code_at% 896) (scoreCode_cons (code_at% 897)
      (scoreCode_cons (code_at% 898) (scoreCode_cons (code_at% 899)
      (scoreCode_cons (code_at% 900) (scoreCode_cons (code_at% 901)
      (scoreCode_cons (code_at% 902) (scoreCode_cons (code_at% 903)
      (scoreCode_cons (code_at% 904) (scoreCode_cons (code_at% 905)
      (scoreCode_cons (code_at% 906) (scoreCode_cons (code_at% 907)
      (scoreCode_cons (code_at% 908) (scoreCode_cons (code_at% 909)
      (scoreCode_cons (code_at% 910) (scoreCode_cons (code_at% 911)
        rfl)))))))))))))))))))))))))))))))

private theorem ioPiece1 (V : Nat → Value) :
    WindowRun L g 32 880 (io_facts1 V) (io_facts2 V) (scoreCondition (io_facts1 V) ioSteps1) :=
  scorePiece ioCode1 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

private def ioSteps2 : List ScoreStep := [
  .pack 1972 853 852,
  .entry (.addImm 854 810 (-21)),
  .entry (.addImm 855 810 (-20)),
  .pack 1971 855 854,
  .entry (.addImm 856 810 (-19)),
  .entry (.addImm 857 810 (-18)),
  .pack 1970 857 856,
  .entry (.addImm 858 810 (-17)),
  .entry (.addImm 859 810 (-16)),
  .pack 1969 859 858,
  .entry (.addImm 860 810 (-15)),
  .entry (.addImm 861 810 (-14)),
  .pack 1968 861 860,
  .entry (.addImm 862 810 (-13)),
  .entry (.addImm 863 810 (-12)),
  .pack 1967 863 862,
  .entry (.addImm 864 810 (-11)),
  .entry (.addImm 865 810 (-10)),
  .pack 1966 865 864,
  .entry (.addImm 866 810 (-9)),
  .entry (.addImm 867 810 (-8)),
  .pack 1965 867 866,
  .entry (.addImm 868 810 (-7)),
  .entry (.addImm 869 810 (-6)),
  .pack 1964 869 868,
  .entry (.addImm 870 810 (-5)),
  .entry (.addImm 871 810 (-4)),
  .pack 1963 871 870,
  .entry (.addImm 872 810 (-3)),
  .entry (.addImm 873 810 (-2)),
  .pack 1962 873 872
]

private theorem ioCode2 : checkCodeTable kernel (scoreCode 912 ioSteps2) := by
  refine
    scoreCode_cons (code_at% 912) (scoreCode_cons (code_at% 913)
      (scoreCode_cons (code_at% 914) (scoreCode_cons (code_at% 915)
      (scoreCode_cons (code_at% 916) (scoreCode_cons (code_at% 917)
      (scoreCode_cons (code_at% 918) (scoreCode_cons (code_at% 919)
      (scoreCode_cons (code_at% 920) (scoreCode_cons (code_at% 921)
      (scoreCode_cons (code_at% 922) (scoreCode_cons (code_at% 923)
      (scoreCode_cons (code_at% 924) (scoreCode_cons (code_at% 925)
      (scoreCode_cons (code_at% 926) (scoreCode_cons (code_at% 927)
      (scoreCode_cons (code_at% 928) (scoreCode_cons (code_at% 929)
      (scoreCode_cons (code_at% 930) (scoreCode_cons (code_at% 931)
      (scoreCode_cons (code_at% 932) (scoreCode_cons (code_at% 933)
      (scoreCode_cons (code_at% 934) (scoreCode_cons (code_at% 935)
      (scoreCode_cons (code_at% 936) (scoreCode_cons (code_at% 937)
      (scoreCode_cons (code_at% 938) (scoreCode_cons (code_at% 939)
      (scoreCode_cons (code_at% 940) (scoreCode_cons (code_at% 941)
      (scoreCode_cons (code_at% 942)
        rfl))))))))))))))))))))))))))))))

private theorem ioPiece2 (V : Nat → Value) :
    WindowRun L g 31 912 (io_facts2 V) (io_facts3 V) (scoreCondition (io_facts2 V) ioSteps2) :=
  scorePiece ioCode2 (by kernel_rfl) (by decide) (by decide)
    (by kernel_rfl) (by kernel_rfl)

def io_cond (V : Nat → Value) : Prop :=
  scoreCondition (io_facts0 V) ioSteps0 ∧
    scoreCondition (io_facts1 V) ioSteps1 ∧
    scoreCondition (io_facts2 V) ioSteps2

theorem io_run (L : Launch) (g : Nat) (V : Nat → Value) (t : TState)
    (ht : At t 848 (io_facts0 V)) :
    (io_cond V →
      ∃ u, Core.run kernel Assumptions.all L g 95 t = some u ∧
        At u 943 (io_facts3 V)) ∧
    (¬ io_cond V → Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) :=
  windowRun_comp (ioPiece0 V) (windowRun_comp (ioPiece1 V) ((ioPiece2 V))) t ht

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Gen

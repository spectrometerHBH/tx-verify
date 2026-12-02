-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsSchedule
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Lemmas.V5.Domain.WarpUniform
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
noncomputable section
/-- The CTA barriers before round `u` (`nB` Bias rounds: two barriers in the first and each Bias
round, one in each plain round). -/
@[expose] def rbase (nB u : Nat) : Nat := if u ≤ nB then 2 * u + 2 else 3 + nB + u
/-- The barriers of the current round before a round site. -/
@[expose] def roff : Softmax.Site → Nat
  | .barr _ => 1
  | .stat pl => if pl then 0 else 1
  | .narr r => if r = .plain then 0 else 1
  | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r | .pwend r =>
    if r = .plain then 1 else 2
  | _ => 0
/-- **The CTA barriers before a softmax state** (`C`: the credit polls, round `C - 1`). -/
@[expose] def bcOf (nB n : Nat) (s : Softmax.Site) (C : Nat) : Nat :=
  match s with
  | .setmax | .bar1 => 1
  | .word k | .down k | .up k _ | .total k => if k.late then 4 + nB + n else 2
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l => if l then 4 + nB + n else 2
  | .exit l => if l then 5 + nB + n else 3
  | .q0 | .q1 | .uk | .wq => 2
  | .fin _ | .finarr => 3 + nB + n
  | s => rbase nB (C - 1) + roff s
/-- The first pass's sites before the rounds. -/
@[expose] def preS : Softmax.Site → Bool
  | .setmax | .bar1 | .q0 | .q1 | .uk | .wq => true
  | .word k | .down k | .up k _ | .total k => !k.late
  | .vote l | .pre l | .tiles l => !l
  | _ => false
/-- The round sites up to the Bias poll. -/
@[expose] def beforeWb : Softmax.Site → Bool
  | .ws _ | .sld _ _ | .wb _ => true
  | _ => false
/-- A slot wait site. -/
@[expose] def isWs : Softmax.Site → Bool
  | .ws _ => true
  | _ => false
/-- **The rounds of the poll at `x` before a softmax state**, where they are fixed. -/
@[expose] def ex (nB x : Nat) (s : Softmax.Site) (C : Nat) : Option Nat :=
  if x = 7738 then (match s with | .barEnd _ | .exit _ => none | _ => some 0)
  else match rk s with
  | none => if preS s then some 0 else none
  | some .first =>
    if x = 3420 then none
    else if x = 3425 then (if isWs s then some 0 else none)
    else if x = 3498 then (if beforeWb s then some 0 else none)
    else some 0
  | some .bias =>
    if x = 5109 then some (if isWs s then C - 2 else C - 1)
    else if x = 5181 then some (if beforeWb s then C - 2 else C - 1)
    else if x = 6558 then some (C - 2)
    else if x = 6676 ∨ x = 7463 then some 0 else none
  | some .plain =>
    if x = 6676 then some (if isWs s then C - 2 - nB else C - 1 - nB)
    else if x = 7463 then some (C - 2 - nB) else none
/-- The round facts of a state with `C` credit polls. -/
@[expose] def RF (nB n : Nat) (s : Softmax.Site) (C : Nat) : Prop :=
  (∀ r, rk s = some r → 1 ≤ C ∧ C - 1 < n ∧ (r = .first ↔ C - 1 = 0) ∧
    (r = .bias ↔ 1 ≤ C - 1 ∧ C - 1 ≤ nB) ∧ (r = .plain ↔ nB < C - 1)) ∧
  (FinS s → C = n + 1)
variable {p : Params} {L : Launch} {g nB n : Nat}
/-- **One step of the counts** from a state `d`. -/
@[expose] def StepOK (p : Params) (L : Launch) (g nB n : Nat) (d : Softmax.Control.D) : Prop :=
  ∀ (d' : Softmax.Control.D) (pc : Nat) (kd : Kind) (C : Nat),
    Softmax.Control.Ev p L g d ⟨pc, kd⟩ → pc = d.site.pc → (∀ f, kd ≠ .ub f) →
    Softmax.Control.succ p L g d ⟨pc, kd⟩ = some (some d') → nB ≤ n - 1 →
    RF nB n d.site C → RF nB n d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) →
    bcOf nB n d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) =
        bcOf nB n d.site C + b2n (Iface.isBarEv ⟨pc, kd⟩) ∧
      ∀ x v', ex nB x d'.site (C + b2n (okPoll (Softmax.bl L g 192) ⟨pc, kd⟩)) = some v' →
        ∃ v, ex nB x d.site C = some v ∧ v' = v + b2n (okPollAt x ⟨pc, kd⟩)
set_option hygiene false in
/-- The step proof's first part: the event kind. -/
local macro "step_pre" : tactic => `(tactic| (
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0, or_false] at hev
  (try split at hev) <;> (try simp only [h0, or_false] at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev))))
set_option hygiene false in
/-- The step proof after the event kind is known. -/
local macro "step_core" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;>
  (try clear h0 hub) <;>
  refine ⟨?_, fun x v' hx => ?_⟩ <;>
  simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hd hd' ⊢ <;>
  (try simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hx) <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hx ⊢ <;>
      simp only [Option.some.injEq, reduceCtorEq, exists_eq_left', false_and,
        exists_false] at hx ⊢ <;> omega)
  | fail "LEFT"))
set_option hygiene false in
/-- The step proof of one site. -/
local macro "step_tac" : tactic => `(tactic| (step_pre <;>
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;> (try simp only [Bool.not_eq_true] at *) <;> (try subst_vars) <;>
  (try clear h0 hub) <;>
  refine ⟨?_, fun x v' hx => ?_⟩ <;>
  simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hd hd' ⊢ <;>
  (try simp only [bcOf, ex, rk, preS, beforeWb, isWs, roff, rbase, FinS, RF,
    Softmax.rdOf, Iface.isBarEv, okPoll, sourceWaitSuccess, okPollAt, b2n,
    Epilogue.Scan.late, Softmax.pollOff, bl_eq, Softmax.Site.pc, Softmax.Rd.pc, beq_iff_eq,
    decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    Option.some.injEq, reduceCtorEq, forall_eq', false_implies, true_implies,
    imp_false, not_true_eq_false, implies_true, and_true, true_and, Bool.not_false,
    Bool.not_true, Softmax.loopOf, false_iff, true_iff, iff_false, iff_true] at hx) <;>
  first
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | (split_ifs <;> omega)
  | (split_ifs at hx ⊢ <;>
      simp only [Option.some.injEq, reduceCtorEq, exists_eq_left', false_and,
        exists_false] at hx ⊢ <;> omega)
  | fail "LEFT"))
theorem cs_setmax  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.setmax, v, kk, acc⟩ := by
  step_tac
theorem cs_bar1  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.bar1, v, kk, acc⟩ := by
  step_tac
theorem cs_word (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.word sk, v, kk, acc⟩ := by
  cases sk <;> step_tac
theorem cs_down (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.down sk, v, kk, acc⟩ := by
  cases sk <;> step_tac
theorem cs_up (sk : Epilogue.Scan) (j : Fin 5)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.up sk j, v, kk, acc⟩ := by
  cases sk <;> step_tac
theorem cs_total (sk : Epilogue.Scan) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.total sk, v, kk, acc⟩ := by
  cases sk <;> step_tac
theorem cs_vote (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.vote l, v, kk, acc⟩ := by
  cases l <;> step_tac
theorem cs_pre (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pre l, v, kk, acc⟩ := by
  cases l <;> step_tac
theorem cs_tiles (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.tiles l, v, kk, acc⟩ := by
  cases l <;> step_tac
theorem cs_q0  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.q0, v, kk, acc⟩ := by
  step_tac
theorem cs_q1  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.q1, v, kk, acc⟩ := by
  step_tac
theorem cs_uk  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.uk, v, kk, acc⟩ := by
  step_tac
theorem cs_wq  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.wq, v, kk, acc⟩ := by
  step_tac
theorem cs_ws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.ws r, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_sld (r : Softmax.Rd) (c : Fin 4)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.sld r c, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_sldw (c : Fin 4) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.sldw c, v, kk, acc⟩ := by
  step_tac
theorem cs_wb (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.wb b, v, kk, acc⟩ := by
  cases b <;> step_tac
theorem cs_bld (b : Bool) (c : Fin 16) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.bld b c, v, kk, acc⟩ := by
  cases b <;> step_tac
theorem cs_fence (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.fence b, v, kk, acc⟩ := by
  cases b <;> step_tac
theorem cs_bsync (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.bsync b, v, kk, acc⟩ := by
  cases b <;> step_tac
theorem cs_barr (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.barr b, v, kk, acc⟩ := by
  cases b <;> step_tac
theorem cs_stat (b : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.stat b, v, kk, acc⟩ := by
  cases b <;> step_tac
theorem cs_narr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.narr r, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_pst_first0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 0, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_first1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 1, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_first2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 2, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_first3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .first 3, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_bias0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 0, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_bias1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 1, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_bias2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 2, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_bias3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .bias 3, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_plain0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 0, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_plain1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 1, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_plain2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 2, v, kk, acc⟩ := by
  step_tac
theorem cs_pst_plain3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pst .plain 3, v, kk, acc⟩ := by
  step_tac
theorem cs_pwst (r : Softmax.Rd) (q : Fin 2)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwst r q, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_parr (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.parr r, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_pws (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pws r, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_pel (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pel r, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_parr2 (r : Softmax.Rd) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.parr2 r, v, kk, acc⟩ := by
  cases r <;> step_tac
theorem cs_pwend_first (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwend .first, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> step_core
theorem cs_pwend_bias (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwend .bias, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> step_core
theorem cs_pwend_plain (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.pwend .plain, v, kk, acc⟩ := by
  intro d' pc kd C hev hpc hub hn hnB hd hd'
  simp only at hpc hd hd' ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> step_core
theorem cs_fin0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.fin 0, v, kk, acc⟩ := by
  step_tac
theorem cs_fin1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.fin 1, v, kk, acc⟩ := by
  step_tac
theorem cs_finarr  (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.finarr, v, kk, acc⟩ := by
  step_tac
theorem cs_wend (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.wend l, v, kk, acc⟩ := by
  cases l <;> step_tac
theorem cs_barEnd (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.barEnd l, v, kk, acc⟩ := by
  cases l <;> step_tac
theorem cs_exit (l : Bool) (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    StepOK p L g nB n ⟨.exit l, v, kk, acc⟩ := by
  cases l <;> step_tac
/-- The second pass and its end poll: the sites after the final statistics where the credit
polls are the rounds plus one. -/
@[expose] def postFin : Softmax.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .wend l => l
  | _ => false
/-- **A step into the second pass** comes from the final statistics or the second pass and is no
credit poll. -/
@[expose] def PfOK (p : Params) (L : Launch) (g : Nat) (d : Softmax.Control.D) : Prop :=
  ∀ (d' : Softmax.Control.D) (pc : Nat) (kd : Kind),
    Softmax.Control.Ev p L g d ⟨pc, kd⟩ → pc = d.site.pc → (∀ f, kd ≠ .ub f) →
    Softmax.Control.succ p L g d ⟨pc, kd⟩ = some (some d') → postFin d'.site = true →
    (FinS d.site ∨ postFin d.site = true) ∧ okPoll (Softmax.bl L g 192) ⟨pc, kd⟩ = false
set_option hygiene false in
/-- The proof of `PfOK` at one site. -/
local macro "pf_tac" : tactic => `(tactic| (
  intro d' pc kd hev hpc hub hn hpf
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0, or_false] at hev
  (try split at hev) <;> (try simp only [h0, or_false] at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev)) <;>
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;> (try simp only [Bool.not_eq_true] at *) <;> (try subst_vars) <;>
  simp only [postFin, FinS, okPoll, sourceWaitSuccess, Softmax.pollOff, bl_eq,
    Epilogue.Scan.late, Softmax.loopOf, Bool.false_eq_true, decide_true, decide_false,
    true_or, or_true, and_true, true_and, reduceCtorEq, Bool.not_eq_true,
    decide_eq_false_iff_not, ite_false,
    ite_true, ↓reduceIte]
    at hpf ⊢ <;>
  first
  | done
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | fail "LEFT"))
set_option hygiene false in
/-- The proof of `PfOK` once the event kind is known. -/
local macro "pf_core" : tactic => `(tactic| (
  simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
  (repeat' split at hn) <;>
  (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at hn) <;>
  (try subst hn) <;>
  simp only [postFin, FinS, okPoll, sourceWaitSuccess, Softmax.pollOff, bl_eq,
    Epilogue.Scan.late, Softmax.loopOf, Bool.false_eq_true, decide_true, decide_false,
    true_or, or_true, and_true, true_and, reduceCtorEq, Bool.not_eq_true,
    decide_eq_false_iff_not, ite_false,
    ite_true, ↓reduceIte]
    at hpf ⊢ <;>
  first
  | done
  | (simp only [Bool.false_eq_true, not_true_eq_false] at *; done)
  | omega
  | fail "LEFT"))
theorem pf_setmax (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.setmax, v, kk, acc⟩ := by
  pf_tac
theorem pf_bar1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.bar1, v, kk, acc⟩ := by
  pf_tac
theorem pf_word (sk : Epilogue.Scan)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.word sk, v, kk, acc⟩ := by
  cases sk <;> pf_tac
theorem pf_down (sk : Epilogue.Scan)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.down sk, v, kk, acc⟩ := by
  cases sk <;> pf_tac
theorem pf_up (sk : Epilogue.Scan) (j : Fin 5)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.up sk j, v, kk, acc⟩ := by
  cases sk <;> pf_tac
theorem pf_total (sk : Epilogue.Scan)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.total sk, v, kk, acc⟩ := by
  cases sk <;> pf_tac
theorem pf_vote (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.vote l, v, kk, acc⟩ := by
  cases l <;> pf_tac
theorem pf_pre (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pre l, v, kk, acc⟩ := by
  cases l <;> pf_tac
theorem pf_tiles (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.tiles l, v, kk, acc⟩ := by
  cases l <;> pf_tac
theorem pf_q0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.q0, v, kk, acc⟩ := by
  pf_tac
theorem pf_q1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.q1, v, kk, acc⟩ := by
  pf_tac
theorem pf_uk (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.uk, v, kk, acc⟩ := by
  pf_tac
theorem pf_wq (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.wq, v, kk, acc⟩ := by
  pf_tac
theorem pf_ws (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.ws r, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_sld (r : Softmax.Rd) (c : Fin 4)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.sld r c, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_sldw (c : Fin 4)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.sldw c, v, kk, acc⟩ := by
  pf_tac
theorem pf_wb (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.wb b, v, kk, acc⟩ := by
  cases b <;> pf_tac
theorem pf_bld (b : Bool) (c : Fin 16)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.bld b c, v, kk, acc⟩ := by
  cases b <;> pf_tac
theorem pf_fence (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.fence b, v, kk, acc⟩ := by
  cases b <;> pf_tac
theorem pf_bsync (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.bsync b, v, kk, acc⟩ := by
  cases b <;> pf_tac
theorem pf_barr (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.barr b, v, kk, acc⟩ := by
  cases b <;> pf_tac
theorem pf_stat (b : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.stat b, v, kk, acc⟩ := by
  cases b <;> pf_tac
theorem pf_narr (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.narr r, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_pwst (r : Softmax.Rd) (q : Fin 2)
    (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwst r q, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_parr (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.parr r, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_pws (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pws r, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_pel (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pel r, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_parr2 (r : Softmax.Rd)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.parr2 r, v, kk, acc⟩ := by
  cases r <;> pf_tac
theorem pf_finarr (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.finarr, v, kk, acc⟩ := by
  pf_tac
theorem pf_wend (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.wend l, v, kk, acc⟩ := by
  cases l <;> pf_tac
theorem pf_barEnd (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.barEnd l, v, kk, acc⟩ := by
  cases l <;> pf_tac
theorem pf_exit (l : Bool)(v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.exit l, v, kk, acc⟩ := by
  cases l <;> pf_tac
theorem pf_pst_first0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 0, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_first1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 1, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_first2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 2, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_first3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .first 3, v, kk, acc⟩ := by
  pf_tac
theorem pf_pwend_first (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwend .first, v, kk, acc⟩ := by
  intro d' pc kd hev hpc hub hn hpf
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> pf_core
theorem pf_pst_bias0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 0, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_bias1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 1, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_bias2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 2, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_bias3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .bias 3, v, kk, acc⟩ := by
  pf_tac
theorem pf_pwend_bias (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwend .bias, v, kk, acc⟩ := by
  intro d' pc kd hev hpc hub hn hpf
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> pf_core
theorem pf_pst_plain0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 0, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_plain1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 1, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_plain2 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 2, v, kk, acc⟩ := by
  pf_tac
theorem pf_pst_plain3 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pst .plain 3, v, kk, acc⟩ := by
  pf_tac
theorem pf_pwend_plain (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.pwend .plain, v, kk, acc⟩ := by
  intro d' pc kd hev hpc hub hn hpf
  simp only at hpc ⊢
  subst hpc
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok <;> pf_core
theorem pf_fin0 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.fin 0, v, kk, acc⟩ := by
  pf_tac
theorem pf_fin1 (v : Softmax.Control.V) (kk : Fin 4) (acc : List Value) :
    PfOK p L g ⟨.fin 1, v, kk, acc⟩ := by
  pf_tac
/-- **Steps into the second pass**, from every softmax state. -/
theorem pf_ok (d : Softmax.Control.D) : PfOK p L g d := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | setmax => exact pf_setmax v kk acc
  | bar1 => exact pf_bar1 v kk acc
  | word sk => exact pf_word sk v kk acc
  | down sk => exact pf_down sk v kk acc
  | up sk j => exact pf_up sk j v kk acc
  | total sk => exact pf_total sk v kk acc
  | vote l => exact pf_vote l v kk acc
  | pre l => exact pf_pre l v kk acc
  | tiles l => exact pf_tiles l v kk acc
  | q0 => exact pf_q0 v kk acc
  | q1 => exact pf_q1 v kk acc
  | uk => exact pf_uk v kk acc
  | wq => exact pf_wq v kk acc
  | ws r => exact pf_ws r v kk acc
  | sld r c => exact pf_sld r c v kk acc
  | sldw c => exact pf_sldw c v kk acc
  | wb b => exact pf_wb b v kk acc
  | bld b c => exact pf_bld b c v kk acc
  | fence b => exact pf_fence b v kk acc
  | bsync b => exact pf_bsync b v kk acc
  | barr b => exact pf_barr b v kk acc
  | stat b => exact pf_stat b v kk acc
  | narr r => exact pf_narr r v kk acc
  | pst r q =>
    cases r <;> fin_cases q
    · exact pf_pst_first0 v kk acc
    · exact pf_pst_first1 v kk acc
    · exact pf_pst_first2 v kk acc
    · exact pf_pst_first3 v kk acc
    · exact pf_pst_bias0 v kk acc
    · exact pf_pst_bias1 v kk acc
    · exact pf_pst_bias2 v kk acc
    · exact pf_pst_bias3 v kk acc
    · exact pf_pst_plain0 v kk acc
    · exact pf_pst_plain1 v kk acc
    · exact pf_pst_plain2 v kk acc
    · exact pf_pst_plain3 v kk acc
  | pwst r q => exact pf_pwst r q v kk acc
  | parr r => exact pf_parr r v kk acc
  | pws r => exact pf_pws r v kk acc
  | pel r => exact pf_pel r v kk acc
  | parr2 r => exact pf_parr2 r v kk acc
  | pwend r =>
    cases r
    · exact pf_pwend_first v kk acc
    · exact pf_pwend_bias v kk acc
    · exact pf_pwend_plain v kk acc
  | fin q =>
    fin_cases q
    · exact pf_fin0 v kk acc
    · exact pf_fin1 v kk acc
  | finarr => exact pf_finarr v kk acc
  | wend l => exact pf_wend l v kk acc
  | barEnd l => exact pf_barEnd l v kk acc
  | exit l => exact pf_exit l v kk acc
/-- **One step of the counts**, from every softmax state. -/
theorem step_ok (d : Softmax.Control.D) : StepOK p L g nB n d := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site with
  | setmax => exact cs_setmax v kk acc
  | bar1 => exact cs_bar1 v kk acc
  | word sk => exact cs_word sk v kk acc
  | down sk => exact cs_down sk v kk acc
  | up sk j => exact cs_up sk j v kk acc
  | total sk => exact cs_total sk v kk acc
  | vote l => exact cs_vote l v kk acc
  | pre l => exact cs_pre l v kk acc
  | tiles l => exact cs_tiles l v kk acc
  | q0 => exact cs_q0 v kk acc
  | q1 => exact cs_q1 v kk acc
  | uk => exact cs_uk v kk acc
  | wq => exact cs_wq v kk acc
  | ws r => exact cs_ws r v kk acc
  | sld r c => exact cs_sld r c v kk acc
  | sldw c => exact cs_sldw c v kk acc
  | wb b => exact cs_wb b v kk acc
  | bld b c => exact cs_bld b c v kk acc
  | fence b => exact cs_fence b v kk acc
  | bsync b => exact cs_bsync b v kk acc
  | barr b => exact cs_barr b v kk acc
  | stat b => exact cs_stat b v kk acc
  | narr r => exact cs_narr r v kk acc
  | pst r q =>
    cases r <;> fin_cases q
    · exact cs_pst_first0 v kk acc
    · exact cs_pst_first1 v kk acc
    · exact cs_pst_first2 v kk acc
    · exact cs_pst_first3 v kk acc
    · exact cs_pst_bias0 v kk acc
    · exact cs_pst_bias1 v kk acc
    · exact cs_pst_bias2 v kk acc
    · exact cs_pst_bias3 v kk acc
    · exact cs_pst_plain0 v kk acc
    · exact cs_pst_plain1 v kk acc
    · exact cs_pst_plain2 v kk acc
    · exact cs_pst_plain3 v kk acc
  | pwst r q => exact cs_pwst r q v kk acc
  | parr r => exact cs_parr r v kk acc
  | pws r => exact cs_pws r v kk acc
  | pel r => exact cs_pel r v kk acc
  | parr2 r => exact cs_parr2 r v kk acc
  | pwend r =>
    cases r
    · exact cs_pwend_first v kk acc
    · exact cs_pwend_bias v kk acc
    · exact cs_pwend_plain v kk acc
  | fin q =>
    fin_cases q
    · exact cs_fin0 v kk acc
    · exact cs_fin1 v kk acc
  | finarr => exact cs_finarr v kk acc
  | wend l => exact cs_wend l v kk acc
  | barEnd l => exact cs_barEnd l v kk acc
  | exit l => exact cs_exit l v kk acc
/-- The second pass's sites. -/
@[expose] def lateS : Softmax.Site → Bool
  | .word k | .down k | .up k _ | .total k => k.late
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l
  | _ => false
section Tile
variable {m : Mem0} {X : Execution} {S : CollSched L}
theorem cta_lt (hg : g < L.threads) : g / L.block < L.grid :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
/-- **A softmax state after the first pass's pick has a tile.** -/
theorem tile_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat} {d : Softmax.Control.D}
    (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hrb : RecvBefore L X S g k) (hs : Post d.site ∨ lateS d.site = true) :
    ∃ t, Thread.tileMap p L (g / L.block) = some t := by
  have hF := (sinv hp hX hI hS hg hr k d hk.le hσ).2 hk hrb
  have hc := cta_lt hg
  rcases hs with hs | hs
  · obtain ⟨R, bal, hC, -, -⟩ := fits_post hF hs
    exact Corr.picked_tile hp hc hC.1.1
  · have hPS : ∃ n0 v0, PassStart p (g / L.block) true n0 v0 := by
      rcases d with ⟨site, v, kk, acc⟩
      cases site <;> simp only [lateS, Bool.false_eq_true] at hs <;>
        simp only [Fits, toE, siteE] at hF
      all_goals first
        | (obtain ⟨_, n0, v0, h, -⟩ := hF; simp only [hs] at h; exact ⟨n0, v0, h⟩)
        | (subst hs; obtain ⟨n0, v0, h, -⟩ := hF; exact ⟨n0, v0, h⟩)
    obtain ⟨n0, v0, R, bal, hP, -⟩ := hPS
    exact Corr.picked_tile hp hc hP
/-- **A softmax lane that ends after the first pass has no tile.** -/
theorem notile_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat} {d : Softmax.Control.D}
    (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hrb : RecvBefore L X S g k) (hs : siteE d.site = .exit false) :
    Thread.tileMap p L (g / L.block) = none := by
  have hF := (sinv hp hX hI hS hg hr k d hk.le hσ).2 hk hrb
  have hc := cta_lt hg
  simp only [Fits, toE, hs] at hF
  obtain ⟨n0, v0, -, R, hE, hA⟩ := hF
  cases ht : Thread.tileMap p L (g / L.block) with
  | none => rfl
  | some t =>
    exfalso
    have hP := ((scan_tile hp hc).1 t ht).1
    obtain rfl := hE.unique hP.1
    rcases hA with ⟨h1, -⟩ | ⟨bal, hB, -, -, -, hn⟩
    · rw [hP.2.2.1] at h1; cases h1
    · obtain rfl := hB.unique hP.2.1
      exact hn rfl hP
end Tile
section Inv
variable {m : Mem0} {X : Execution} {S : CollSched L}
/-- The Bias rounds of lane `g`'s tile (`0` without a tile). -/
@[expose] def nBOf (p : Params) (L : Launch) (g : Nat) : Nat :=
  match Thread.tileMap p L (g / L.block) with
  | some t => biasRounds p L g t
  | none => 0
/-- The rounds of lane `g`'s tile (`0` without a tile). -/
@[expose] def nOf (p : Params) (L : Launch) (g : Nat) : Nat :=
  match Thread.tileMap p L (g / L.block) with
  | some t => t.n
  | none => 0
theorem nB_le : nBOf p L g ≤ nOf p L g - 1 := by
  unfold nBOf nOf biasRounds; split <;> omega
theorem soft_warp (hr : Role.ofWarp (Thread.warp L g) = .softmax) : Iface.warp L g < 8 := by
  have : Thread.warp L g < 8 := by unfold Role.ofWarp at hr; split_ifs at hr; omega
  exact this
/-- **The round facts at a softmax state.** -/
theorem rf_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat} {d : Softmax.Control.D}
    (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    RF (nBOf p L g) (nOf p L g) d.site (ctOf L X g k).C := by
  have hw := soft_warp hr
  obtain ⟨e, he⟩ : ∃ e, X.get (g, k) = some e := ⟨_, List.getElem?_eq_getElem hk⟩
  have hno := noUb_of hX he
  have hpost : (∃ r, rk d.site = some r) ∨ FinS d.site → Post d.site := by
    rcases d with ⟨site, v, kk, acc⟩
    rintro (⟨r, h⟩ | h) <;> cases site <;> simp_all [rk, FinS, Post]
  refine ⟨fun r hrk => ?_, fun hf => ?_⟩
  · obtain ⟨t, hT⟩ := tile_at hp hX hI hS hg hr hk hσ (hrb k) (.inl (hpost (.inl ⟨r, hrk⟩)))
    obtain ⟨u, hC, hu, h1, h2, h3⟩ := round_of hp hX hI hU hS hrb hg hw hT hk.le hσ hno hrk
    simp only [nBOf, nOf, hT]
    rw [hC]
    exact ⟨by omega, by omega, by simpa using h1, by simpa using h2, by simpa using h3⟩
  · obtain ⟨t, hT⟩ := tile_at hp hX hI hS hg hr hk hσ (hrb k) (.inl (hpost (.inr hf)))
    have := (fin_of hp hX hI hU hS hrb hg hw hT hk.le hσ hno hf).2.2.1
    simp only [nOf, hT]
    exact this
theorem get_of_lt {i : Nat} (h : i < (X.tr g).length) : ∃ f, X.get (g, i) = some f :=
  ⟨_, List.getElem?_eq_getElem h⟩
/-- A softmax state makes no startup barrier. -/
theorem soft_not_bar0 (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.warp L g < 8) {j pc : Nat} {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d⟩)))
    (he : X.get (g, j) = some ⟨pc, .bar Iface.barStart none .sync⟩) : False := by
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  have hev := Softmax.Control.shape hp hg hat hin.1 hc hf
  have hnb : 3 ≤ (Softmax.nbW L g).toNat := by rw [nbW_eq hw]; simp only [Iface.statId]; omega
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    (try split at hev) <;> simp [Iface.barStart] at hev
/-- The startup's barrier is the only one before the role's entry. -/
theorem entry_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {k : Nat} {s : Startup.D} (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s)))
    {k' : Nat} {e' : Event} (he' : X.get (g, k') = some e') (hk' : k < k')
    {d : Softmax.Control.D}
    (hσ' : Frame.stateAt (Thread.ctl p L) X g k' = some (some (.inr ⟨.softmax, d⟩)))
    {d1 : Softmax.Control.D}
    (hent : Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨.softmax, d1⟩))) :
    ((X.tr g).take (k + 1)).countP Iface.isBarEv = 1 := by
  obtain ⟨j, hj, pc, hbj⟩ := Thread.bar0_before hp hX he' hσ'
  have hlen : k' < (X.tr g).length := (List.getElem?_eq_some_iff.mp he').1
  obtain ⟨k0, hk0, s0, e0, h1, -, h3, hall⟩ := Thread.inr_entry (R := Thread.roleCtl p L) hσ'
  have hk0 : k0 = k := by
    rcases Nat.lt_trichotomy k0 k with h | h | h
    · obtain ⟨d', hd'⟩ := hall k h hk'.le
      rw [hσ] at hd'; cases hd'
    · exact h
    · obtain ⟨s', hs'⟩ := Thread.inl_le (R := Thread.roleCtl p L) h1 (show k + 1 ≤ k0 by omega)
      rw [hs'] at hent; cases hent
  subst hk0
  have hjk : j ≤ k0 := by
    by_contra hc
    obtain ⟨d', hd'⟩ := hall j (by omega) hj.le
    exact soft_not_bar0 hp hX hg hw hd' hbj
  have key : ∀ i, j < i → i ≤ k0 + 1 → ((X.tr g).take i).countP Iface.isBarEv = 1 := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro h1' h2
      obtain ⟨f, hf⟩ := get_of_lt (X := X) (g := g) (i := i) (by omega)
      rw [Thread.countP_succ hf]
      obtain ⟨si, hsi⟩ := Thread.inl_le (R := Thread.roleCtl p L) h1 (show i ≤ k0 by omega)
      by_cases hij : i = j
      · subst hij
        rw [hbj] at hf
        cases hf
        have := (TraceStart.start_bar_first hp hX hbj rfl ⟨si, hsi⟩).2
        change ((X.tr g).take i).countP Iface.isBarEv = 0 at this
        rw [this]; rfl
      · have ih' := ih (by omega) (by omega)
        cases hb : Iface.isBarEv f
        · rw [ih']; rfl
        · have := (TraceStart.start_bar_first hp hX hf hb ⟨si, hsi⟩).2
          change ((X.tr g).take i).countP Iface.isBarEv = 0 at this
          omega
  exact key (k0 + 1) (by omega) le_rfl
/-- **The count invariant** at a softmax state before an event. -/
@[expose] def CInv (p : Params) (L : Launch) (X : Execution) (g : Nat) (d : Softmax.Control.D)
    (k : Nat) : Prop :=
  k < (X.tr g).length →
    ((X.tr g).take k).countP Iface.isBarEv =
        bcOf (nBOf p L g) (nOf p L g) d.site (ctOf L X g k).C ∧
      (∀ x v, ex (nBOf p L g) x d.site (ctOf L X g k).C = some v →
        pollRound x ((X.tr g).take k) = v) ∧
      (postFin d.site = true → (ctOf L X g k).C = nOf p L g + 1)
theorem cinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      CInv p L X g d k := by
  have hw := soft_warp hr
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax) (fun d k => CInv p L X g d k)
    ?_ ?_
  · intro k s e hσ he h1 hk1
    obtain ⟨e1, he1⟩ := get_of_lt (X := X) (g := g) hk1
    have hz := zero_entry hp hX hw hσ he
    have hC : (ctOf L X g (k + 1)).C = 0 := hz.2.1
    rw [hC]
    refine ⟨?_, fun x v hx => ?_, fun h => by simp [postFin] at h⟩
    · rw [entry_bars hp hX hg hw hσ he1 (by omega) h1 h1]
      rfl
    · have hv : v = 0 := by
        change ex _ x Softmax.Site.setmax 0 = some v at hx
        simp only [ex, rk, preS] at hx
        split at hx <;> simp_all
      subst hv
      apply Thread.countP_zero
      intro j hj f hf
      obtain ⟨sj, hsj⟩ := Thread.inl_le (R := Thread.roleCtl p L) hσ (show j ≤ k by omega)
      have hub := Thread.not_last hX hf (by omega)
      rcases start_kinds hp hX hf hub hsj with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨_, _, h⟩ | h | h <;> obtain ⟨pc, kd⟩ := f <;> simp only at h <;> subst h <;> rfl
  · intro k d e d' hσ hP he hn hk1
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hub := Thread.not_last hX he hk1
    obtain ⟨hb, hpl, hpf⟩ := hP hk
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C =
        (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Softmax.Control.shape hp hg hat hinv.1 hc hf
    have hpc := PTX.Proof.fires_event_pc hf
    have hrf := rf_at hp hX hI hU hS hrb hg hr hk hσ
    have hrf' := rf_at hp hX hI hU hS hrb hg hr hk1 hσ'
    obtain ⟨pc, kd⟩ := e
    rw [hC] at hrf' ⊢
    obtain ⟨h1, h2⟩ := step_ok d d' pc kd (ctOf L X g k).C hev hpc hub hn nB_le hrf hrf'
    refine ⟨?_, fun x v' hx => ?_, fun h' => ?_⟩
    rotate_right
    · obtain ⟨h3 | h3, h4⟩ := pf_ok d d' pc kd hev hpc hub hn h'
      · rw [h4, hrf.2 h3]; rfl
      · rw [h4, hpf h3]; rfl
    · rw [Thread.countP_succ he, h1, hb]; rfl
    · obtain ⟨v, hv, rfl⟩ := h2 x v' hx
      change ((X.tr g).take (k + 1)).countP (okPollAt x) = _
      rw [Thread.countP_succ he]
      change pollRound x ((X.tr g).take k) + _ = _
      rw [hpl x v hv]; rfl
end Inv
section Rows
variable {m : Mem0} {X : Execution} {S : CollSched L}
theorem rep_eq (hp : Pre p L m) (g : Nat) :
    (g / L.block * L.block + 32 * Thread.warp L g) % L.block / 32 = g % L.block / 32 ∧
      (g / L.block * L.block + 32 * Thread.warp L g) / L.block = g / L.block := by
  have hb : L.block = 512 := hp.block
  unfold Thread.warp
  rw [hb]
  omega
theorem rep_bias (hp : Pre p L m) (g : Nat) (t : Iface.Tile) :
    biasRounds p L (g / L.block * L.block + 32 * Thread.warp L g) t = biasRounds p L g t := by
  simp only [biasRounds, sbOf, Softmax.stg, Softmax.warpW, (rep_eq hp g).1]
end Rows
end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

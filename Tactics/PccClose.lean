-- SPDX-License-Identifier: Apache-2.0
module

public import Tactics.ExecRun
public import Lemmas.V5.Arith
public import Lemmas.V5.Cert.UnrollCheck
public import Lemmas.V5.Cert.ShardLookup
public meta import Lean

public section

/-! # Closing tactics for Pure-PCC V5 path obligations (`pcc_norm`, `pcc_frame`, `pcc_close`)

* `pcc_norm [ts]` normalizes word arithmetic (`BitVec`, `truncBits`, `PTX.compare`, `.ptr`
  offsets, `sregValue`) with the `@[pcc_arith]` simp set, discharging range side conditions by
  `omega`.
* `pcc_frame [ts]` discharges register-frame goals `t'.regs r = t.regs r` and
  `toRegsOver writes base r = base r`, for literal registers and parametric ones (`rFull b`,
  `b : Fin 8`) through literal evaluation, local `≠` hypotheses, `freshFrom` and a generalized
  `decide +kernel`, also across conjunctions of such goals.
* `pcc_close [ts]` runs `pcc_unroll_run` on `∃ t', execPath … = some t' ∧ Q t'` (or a bare
  `execPath` goal) and then closes `Q t'` conjunct by conjunct with `pcc_frame` and `pcc_norm`,
  leaving any residual conjunct in normal form. -/

namespace PTX.V5.Tactics

/-- Normalize word arithmetic with `@[pcc_arith]` plus Nat literal folding (`omega` discharges
range side conditions such as `x < 2 ^ 32`). -/
macro "pcc_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [pcc_arith, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceBEq,
    $ts,*])

macro "pcc_norm" : tactic => `(tactic| pcc_norm [])

/-- Close one register-frame goal (`t'.regs r = t.regs r` or `toRegsOver m base r = base r`). -/
macro "pcc_frame_one" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | with_reducible rfl
      | assumption
      | (pcc_read_eval [$ts,*]; done)
      | (apply PTX.V5.Cert.toRegsOver_of_fresh
         simp only [List.map_cons, List.map_nil]
         first
           | decide
           | pcc_fin_decide
           | (simp [PTX.V5.Cert.freshFrom, $ts,*]; done))
      | (simp only [PTX.V5.Cert.toRegsOver_cons_of_ne, PTX.V5.Cert.toRegsOver_nil,
           PTX.V5.Cert.nat_beq_false_of_ne, $ts,*]; done)))

/-- Discharge register-frame goals and conjunctions of them (fails unless all are closed). -/
macro "pcc_frame" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try and_intros)
    all_goals pcc_frame_one [$ts,*]))

macro "pcc_frame" : tactic => `(tactic| pcc_frame [])

/-- Close as many conjuncts of a post-state obligation as possible: frames, register reads,
word arithmetic and `pc` arithmetic. Residual conjuncts are left normalized. -/
macro "pcc_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try and_intros)
    all_goals first
      | pcc_frame_one [$ts,*]
      | (pcc_norm [$ts,*]; done)
      | (pcc_read_eval [$ts,*]; first | done | omega | (pcc_norm [$ts,*]; done))
      | omega
      | ((try pcc_read_eval [$ts,*]); (try pcc_norm [$ts,*]))))

/-- Run a (possibly parametric) path and close its postcondition:
`∃ t', execPath A L g path t = some t' ∧ Q t'`, or a bare `execPath … = some ?t'`. -/
macro "pcc_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (apply Exists.intro
         constructor
         · pcc_unroll_run [$ts,*]
           done
         · pcc_post [$ts,*])
      | (pcc_unroll_run [$ts,*]; done)
      | pcc_post [$ts,*]))

macro "pcc_close" : tactic => `(tactic| pcc_close [])

end PTX.V5.Tactics

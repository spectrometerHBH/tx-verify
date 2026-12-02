-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Lean.Elab.Tactic.Basic
import Tactics.ExecRun
meta import Tactics.ExecRun
meta import Lean

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof

open Lean Meta Elab Tactic in
/-- Replay a straight-line segment using the decoded instructions at its literal endpoints. -/
elab "replay_segment" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``PTX.PCC.Seg 9 do
    throwError "Expected a straight-line segment, got {target}"
  let #[_, _, _, _, count, pc, _, _, _] := target.getAppArgs |
    throwError "Expected a straight-line segment, got {target}"
  let count ← whnfD count
  let pc ← whnfD pc
  let some count := count.rawNatLit? <|> count.nat? | throwError "Expected a segment length"
  let some pc := pc.rawNatLit? <|> pc.nat? | throwError "Expected a segment start"
  let pcs ← (List.range' pc count).toArray.mapM fun k =>
    `(term| $(⟨Syntax.mkNumLit (toString k)⟩):num)
  evalTactic (← `(tactic| (
    refine replaySegment (path := PTX.V5.Cert.pathOfPcs
      PTX.Kernels.FlashKdaFwd.kernel [$pcs,*])
      (PTX.V5.Cert.checkCodeTable_pathOfPcs _ _) ?_
    intro R cf
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · first | rfl | exec_run
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      holds_facts <;> rfl)))

/-- Reach the successor site by replaying its local instructions. -/
macro "replay_to_site " steps:num : tactic =>
  `(tactic| (
    refine Local.site ⟨$steps, ?_⟩ rfl rfl trivial
    replay_segment))

/-- Prove the continuation of an issue with a consecutive local path to its successor. -/
macro "replay_issue " steps:num " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ev_issue _ (by replay_to_site $steps) trans [$ls,*])

end PTX.Kernels.FlashKdaFwd.Proof.Thread

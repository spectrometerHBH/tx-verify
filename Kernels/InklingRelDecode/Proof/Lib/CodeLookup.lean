-- SPDX-License-Identifier: Apache-2.0
module

public meta import Tactics.KernelRfl
public meta import Lean
public import Lemmas.V5.Cert.ShardLookup

/-! ## Lib.CodeLookup -/

section

open Lean Lean.Meta Lean.Elab.Term in
/-- Prove a concrete instruction lookup using its 512-instruction code shard. -/
elab "code_at% " pc:num : term => do
  let shard := pc.getNat / 512
  let cert := mkIdent <| Name.str
    (Name.str `PTX.Kernels.InklingRelDecode.Proof.Cert s!"Shard{shard}") "shardCode_ok"
  let chunk := mkIdent <|
    Name.str `PTX.Kernels.InklingRelDecode.Decoded s!"code{pc.getNat / 32}"
  let offset := Syntax.mkNumLit (toString (pc.getNat % 32))
  let instr ← elabTerm (← `($chunk[$offset]'(by decide))) none
  synthesizeSyntheticMVarsNoPostponing
  let concrete ← exprToSyntax (← whnf (← instantiateMVars instr))
  elabTerm (← `(PTX.V5.Cert.shard_code $cert (pc := $pc)
    (ins := $concrete) (by kernel_rfl))) none

end

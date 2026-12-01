-- SPDX-License-Identifier: Apache-2.0
module

public import Lean.Elab.Tactic
import Lemmas.V5.Cert.CodeCert
public meta import Lean

open Lean Meta Elab Tactic

private meta def certificateProof (pc : Nat) : MetaM Expr := do
  let shard := `PTX.Kernels.FlashKdaFwd.Proof ++ Name.mkSimple s!"Shard{pc / 512}"
  let code := mkConst (shard ++ `shardCode)
  let valid := mkConst (shard ++ `shardCode_ok)
  let i := mkNatLit (pc % 512)
  let entry ← whnfD (← mkAppM ``GetElem?.getElem? #[code, i])
  unless entry.isAppOfArity ``Option.some 2 do
    throwError "No certified instruction at PC {pc}"
  mkAppOptM ``PTX.V5.Cert.codeSlice_at #[none, none, none, some valid, some i,
    some entry.appArg!, some (← mkEqRefl entry)]

/-- The instruction at a literal PC, using the corresponding imported slice certificate. -/
elab "cert_code% " pc:num : term => certificateProof pc.getNat

namespace PTX.Kernels.FlashKdaFwd.Proof

/-- Close a literal instruction lookup using the corresponding slice certificate. -/
public meta def evalCertifiedLookup : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := tgt.consumeMData.eq? | throwUnsupportedSyntax
  unless lhs.isAppOfArity ``GetElem?.getElem? 7 do throwUnsupportedSyntax
  let code := lhs.getArg! 5
  unless code.isAppOfArity ``PTX.Kernel.code 1 do throwUnsupportedSyntax
  let kernel ← whnfD code.appArg!
  let flashKda ← whnfD (mkConst `PTX.Kernels.FlashKdaFwd.Decoded.kernel)
  unless kernel == flashKda do throwUnsupportedSyntax
  let index ← whnfD (lhs.getArg! 6)
  let some pc := index.nat? <|> index.rawNatLit? | throwUnsupportedSyntax
  unless (← getEnv).contains
      (`PTX.Kernels.FlashKdaFwd.Proof ++ Name.mkSimple s!"Shard{pc / 512}" ++ `shardCode) do
    throwUnsupportedSyntax
  let proof ← certificateProof pc
  unless ← withAssignableSyntheticOpaque (isDefEq tgt (← inferType proof)) do
    throwUnsupportedSyntax
  goal.assign proof
  replaceMainGoal []

end PTX.Kernels.FlashKdaFwd.Proof

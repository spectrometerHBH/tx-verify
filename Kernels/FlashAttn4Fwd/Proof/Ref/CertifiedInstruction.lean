-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public meta import Lean

public section

/-! ### `code_at`: the instruction at a closed position, from the certificate shards -/

open Lean Meta Elab Tactic in
/-- A natural number literal, by evaluation. -/
meta def codeAtNat (e : Expr) : MetaM Nat := do
  let e' ← whnfD (← instantiateMVars e)
  if let some n := e'.nat? <|> e'.rawNatLit? then return n
  let e'' ← reduce e' (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if let some n := e''.nat? <|> e''.rawNatLit? then return n
  throwError "code_at: not a number {e}"

open Lean Meta Elab Tactic in
/-- `code_at h` turns `h : kernel.code[i]? = some ins`, for a closed index `i`, into
`h : ins = I` with the (unfolded) instruction `I` at `i`, from the certificate lookup
`Cert.ShardN.code_<op>_<k>` (searched among the imported shards) whose position is `i`. -/
elab "code_at " h:ident : tactic => withMainContext do
  let hE ← elabTerm h none
  let ty ← instantiateMVars (← inferType hE)
  let some (_, lhs, _) := ty.consumeMData.eq? | throwError "code_at: {h} is not an equation"
  unless lhs.isAppOfArity ``GetElem?.getElem? 7 do throwError "code_at: expected K.code[i]?"
  let n ← codeAtNat (lhs.getArg! 6)
  let env ← getEnv
  let pre := `PTX.Kernels.FlashAttn4Fwd.Proof.Cert
  let mut found : Option (Name × Expr) := none
  for (nm, info) in env.constants.toList do
    if found.isSome then break
    unless pre.isPrefixOf nm do continue
    let .str _ s := nm | continue
    unless s.startsWith "code_" do continue
    let some (_, l, r) := info.type.eq? | continue
    unless l.isAppOfArity ``GetElem?.getElem? 7 do continue
    let i := l.getArg! 6
    let some c := i.constName? | continue
    let some ci := env.find? c | continue
    let some v := ci.value? | continue
    let some m := v.nat? <|> v.rawNatLit? <|> (match v with
      | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal k))) _ => some k
      | _ => none) | continue
    if m == n then found := some (nm, r)
  let some (lemmaName, rhs) := found | throwError "code_at: no certificate lookup for pc {n}"
  let rhsLit ← match rhs.appArg!.constName? with
    | some c => do
      let some ci := env.find? c | pure rhs
      let some v := ci.value? | pure rhs
      pure (mkApp (rhs.appFn!) v)
    | none => pure rhs
  let lem ← mkExpectedTypeHint (mkConst lemmaName) (← mkEq lhs rhsLit)
  let pf ← mkAppM ``Option.some.inj #[← mkEqTrans (← mkEqSymm lem) hE]
  let g ← getMainGoal
  let (_, g) ← g.note h.getId pf
  replaceMainGoal [g]

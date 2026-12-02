-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Source.Decode
public meta import Core.Source.Decode
public import Kernels.TmlFa4Fwd.Ptx
public meta import Kernels.TmlFa4Fwd.Ptx
public import Tactics.KernelRfl
public meta import Lean.ToExpr
public meta import Lean.Elab.Command

@[expose] public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax Lean

def source : Function := Generated.TmlFa4Fwd.module.functions.head!

meta section
deriving instance ToExpr for PTX.Syntax.Operand
deriving instance ToExpr for PTX.Syntax.Statement
deriving instance ToExpr for PTX.Decode.RegClass
deriving instance ToExpr for PTX.ParamObjectDecl
deriving instance ToExpr for PTX.Decode.Env
deriving instance ToExpr for PTX.Decode.Binding
end

private meta def prepared : Except String Prepared :=
  prepare Generated.TmlFa4Fwd.module.globals Generated.TmlFa4Fwd.module.functions.head!

elab "tml_audit_env%" : term =>
  match prepared with
  | .ok p => pure (toExpr p.env)
  | .error e => throwError "Decode.prepare: {e}"

elab "tml_audit_instrs%" start:num count:num : term =>
  match prepared with
  | .ok p => pure (toExpr ((p.instrs.drop start.getNat).take count.getNat))
  | .error e => throwError "Decode.prepare: {e}"

elab "tml_audit_bindings%" : term => do
  let body := Generated.TmlFa4Fwd.module.functions.head!.body
  match scopeBindings body [] "" with
  | .ok bs => pure (toExpr bs)
  | .error e => throwError "Decode.scopeBindings: {e}"

elab "tml_audit_resolved%" start:num count:num : term => do
  let body := Generated.TmlFa4Fwd.module.functions.head!.body
  let offset := start.getNat
  let part := do
    let bindings ← scopeBindings body [] ""
    resolveScopePart (resolveScopes (scopeDepth body - 1))
      ((body.drop offset).take count.getNat) bindings "" offset
  match part with
  | .ok stmts => pure (toExpr stmts)
  | .error e => throwError "Decode.resolveScopePart: {e}"

set_option maxRecDepth 100000

/-- Closed terms from the decoder, checked by the independent audit proofs. -/
def env : Env := tml_audit_env%

def rootBindings : List Binding := tml_audit_bindings%

def instrs0 : List SourceInstr := tml_audit_instrs% 0 512

def instrs1 : List SourceInstr := tml_audit_instrs% 512 512

def instrs2 : List SourceInstr := tml_audit_instrs% 1024 512

def instrs3 : List SourceInstr := tml_audit_instrs% 1536 512

def instrs4 : List SourceInstr := tml_audit_instrs% 2048 512

def instrs5 : List SourceInstr := tml_audit_instrs% 2560 512

def instrs6 : List SourceInstr := tml_audit_instrs% 3072 512

def instrs7 : List SourceInstr := tml_audit_instrs% 3584 512

def instrs8 : List SourceInstr := tml_audit_instrs% 4096 512

def instrs9 : List SourceInstr := tml_audit_instrs% 4608 512

def instrs10 : List SourceInstr := tml_audit_instrs% 5120 512

def instrs11 : List SourceInstr := tml_audit_instrs% 5632 512

def instrs12 : List SourceInstr := tml_audit_instrs% 6144 512

def instrs13 : List SourceInstr := tml_audit_instrs% 6656 512

def instrs14 : List SourceInstr := tml_audit_instrs% 7168 512

def instrs15 : List SourceInstr := tml_audit_instrs% 7680 512

def instrs16 : List SourceInstr := tml_audit_instrs% 8192 512

def instrs17 : List SourceInstr := tml_audit_instrs% 8704 512

def instrs : List SourceInstr :=
  instrs0 ++ instrs1 ++ instrs2 ++ instrs3 ++ instrs4 ++ instrs5 ++
  instrs6 ++ instrs7 ++ instrs8 ++ instrs9 ++ instrs10 ++ instrs11 ++
  instrs12 ++ instrs13 ++ instrs14 ++ instrs15 ++ instrs16 ++ instrs17

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

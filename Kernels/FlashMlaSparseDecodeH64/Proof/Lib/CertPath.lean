-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Core.Values
import Lemmas.V5.Step.OutRun

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open Lean Meta Elab Tactic CertLookup

private theorem writeCertFact {t : TState} {pc r : Nat} {v : Value}
    {F : List (Nat × Value)} (h : V5.Cert.At t pc F) (hf : r ∉ F.map Prod.fst) :
    V5.Cert.At (setReg t r v) pc ((r, v) :: F) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Function.update_self ..,
    holds_update h.2.2.2.2 fun _ hp he => hf (he ▸ List.mem_map_of_mem hp)⟩

/-- Record two fresh destination registers and advance to the next instruction. -/
theorem certWritePair {t : TState} {pc d1 d2 : Nat} {v1 v2 : Value}
    {F : List (Nat × Value)} (h : V5.Cert.At t pc F)
    (hf : d1 ∉ F.map Prod.fst ∧ d2 ∉ F.map Prod.fst ∧ d1 ≠ d2) :
    V5.Cert.At (PTX.next (setReg (setReg t d1 v1) d2 v2)) (pc + 1)
      ((d2, v2) :: (d1, v1) :: F) := by
  have h2 : d2 ∉ ((d1, v1) :: F).map Prod.fst := by
    simpa only [List.map_cons, List.mem_cons, not_or] using ⟨hf.2.2.symm, hf.2.1⟩
  have hu := writeCertFact (v := v2) (writeCertFact (v := v1) h hf.1) h2
  exact ⟨congrArg (· + 1) hu.1, hu.2⟩

section
variable {K : Kernel} {A : List Assumption} {L : Launch} {g s q b : Nat}
  {F H G : List (Nat × Value)}

/-- Compose exact checked continuations at the scalar segment boundary. -/
theorem certThen (h1 : ∃ m, Seg K A L g m s F q H) (h2 : ∃ n, Seg K A L g n q H b G) :
    ∃ k, Seg K A L g k s F b G := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, hm.comp hn⟩

/-- A decided predicate is available at the start of an exact checked continuation. -/
theorem certPredicate {p : Nat} {c c' : Bool}
    (hm : (p, .pred c) ∈ F) (hc : c = c')
    (h : ∃ n, Seg K A L g n s ((p, .pred c') :: F) b G) : ∃ n, Seg K A L g n s F b G := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun t ht => hn t ?_⟩
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, hc ▸ holds_mem ht.2.2.2.2 hm, ht.2.2.2.2⟩

/-- Restrict the resulting register facts of an exact checked continuation. -/
theorem certFinalFacts {G' : List (Nat × Value)}
    (h : ∃ n, Seg K A L g n s F b G) (hg : ∀ R, Holds R G → Holds R G') :
    ∃ n, Seg K A L g n s F b G' := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.weaken_end hg⟩

end

private theorem certInitialState {t : TState} {pc : Nat} {F : List (Nat × Value)}
    (ht : V5.Cert.At t pc F) :
    (⟨pc, V5.Cert.toRegsOver F t.regs, t.cf, 0, [], none⟩ : TState) = t := by
  obtain ⟨hp, hs, ha, hf, hF⟩ := ht
  cases t
  simp only [TState.mk.injEq]
  exact ⟨hp.symm, V5.Cert.toRegsOver_eq_of_holds hF, trivial, hs.symm, ha.symm, hf.symm⟩

/-- A checked path preserves the exact segment interface used by the trace proofs. -/
theorem certPathAt {L : Launch} {g pc b : Nat} {t : TState}
    {F G : List (Nat × Value)} {path : List (Nat × Instr)}
    (hc : V5.Cert.checkCodeTable kernel path) (ht : At t pc F)
    (he : ∃ u, V5.Cert.execPath Assumptions.all L g path
      ⟨pc, V5.Cert.toRegsOver F t.regs, t.cf, 0, [], none⟩ = some u ∧ At u b G) :
    ∃ u, V5.Core.run kernel Assumptions.all L g path.length t = some u ∧ At u b G := by
  obtain ⟨u, hu, hU⟩ := he
  rw [certInitialState ht] at hu
  exact ⟨u, V5.Cert.runPath_generic hc hu, hU⟩

/-- Extend a verified path with one instruction from a shard. -/
theorem certPathCons {pc : Nat} {ins : Instr} {path : List (Nat × Instr)}
    (hc : kernel.code[pc]? = some ins) (hs : V5.Cert.checkCodeTable kernel path) :
    V5.Cert.checkCodeTable kernel ((pc, ins) :: path) := by
  unfold V5.Cert.checkCodeTable at hs ⊢
  simp only [List.map_cons, hc, hs]

/-- Execute an integer selection whose predicate is symbolic. -/
theorem certSelectBits {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {ty : DType} {d p : Nat} {a b : Opnd} {x y : BitVec 64} {c : Bool}
    (hl : (Op.int ⟨.selp, ty, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hf : t.fault = none) (hp : t.regs p = some (.pred c))
    (ha : readValue L g t ty.width a = .ok (.bits ty.width x))
    (hb : readValue L g t ty.width b = .ok (.bits ty.width y))
    (hr : let op := Op.int ⟨.selp, ty, false, [some d], [a, b, .reg p]⟩
      execLocalA A L g t op = execLocal L g t op) :
    V5.Cert.execInstr A L g ⟨none, .int ⟨.selp, ty, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits ty.width (if c then x else y)))) := by
  refine V5.Cert.execInstr_unguarded hf hl (hr.trans ?_)
  have hsel := V5.Step.execLocal_selp_of (d := d) hp ha hb rfl rfl
  cases c <;> exact hsel

/-- The local branches and register accesses of one decoded instruction. -/
private meta structure PathInstr where
  ins : Expr
  next : List Nat
  reads : Array Nat
  writes : Array Nat
  guarded : Bool

private meta abbrev PathPlan := StateRefT (Std.HashMap Nat (Option PathInstr)) MetaM

private meta def pathInstr (code : Expr) (pc : Nat) : PathPlan (Option PathInstr) := do
  if let some cached := (← get)[pc]? then return cached
  let cell ← whnfD (← mkAppM ``GetElem?.getElem? #[code, mkNatLit pc])
  unless cell.isAppOfArity ``Option.some 2 do
    modify (·.insert pc none)
    return none
  let ins ← whnfD (cell.getArg! 1)
  let guard ← whnfD (ins.getArg! 0)
  let guarded := guard.isAppOfArity ``Option.some 2
  let op ← whnfD (ins.getArg! 1)
  let next ← if op.isAppOfArity ``Op.bra 2 then do
      let dest ← decodedNat (op.getArg! 0)
      pure (if guarded then [pc + 1, dest] else [dest])
    else do
      let localOp ← whnfD (← mkAppM ``Op.isLocal #[op])
      pure (if guarded || localOp.isConstOf ``Bool.true then [pc + 1] else [])
  let reads ← decodedRegs (← mkAppM ``V5.Cert.instrReads #[ins])
  let writes ← decodedRegs (← mkAppM ``V5.Cert.instrWrites #[ins])
  let result := some { ins, next, reads, writes, guarded }
  modify (·.insert pc result)
  return result

/-- Decode the paths of the required span. The certificate checks each selected instruction. -/
private meta def pathCandidates (code : Expr) (pc b : Nat) : Nat → PathPlan (List (List Nat))
  | 0 => pure (if pc = b then [[]] else [])
  | n + 1 => do
    let some ins ← pathInstr code pc | return []
    let mut paths := []
    for next in ins.next do
      for path in ← pathCandidates code next b n do
        paths := (pc :: path) :: paths
    return paths

/-- Build a literal register list used by a checked path premise. -/
meta def quotedRegs (regs : Array Nat) : MetaM Expr :=
  mkListLit (mkConst ``Nat) (regs.toList.map mkNatLit)

/-- Find the decoded local paths of the requested span. -/
meta def decodedPaths (code : Expr) (start stop n : Nat) : MetaM (List (List Nat)) :=
  (pathCandidates code start stop n).run' {}

/-- Assemble a path certificate from the checked shard entries. -/
meta def pathCertificate (pcs : List Nat) : TacticM (TSyntax `term) := do
  let mut cert ← `(term| (show V5.Cert.checkCodeTable kernel [] from rfl))
  for pc in pcs.reverse do
    let pc : TSyntax `num := ⟨Syntax.mkNumLit (toString pc)⟩
    cert ← `(term| certPathCons (mla_code% $pc) $cert)
  pure cert

/-- Collect the incoming reads and possible writes of a checked path. -/
private meta def pathRegisters (code : Expr) (path : List Nat) :
    PathPlan (Array Nat × Array Nat × Array (Nat × Expr)) := do
  let mut reads := #[]
  let mut writes := #[]
  let mut assigned := #[]
  let mut instrs := #[]
  for pc in path do
    let some ins ← pathInstr code pc | throwError "no instruction at {pc}"
    instrs := instrs.push (pc, ins.ins)
    for r in ins.reads ++ (if ins.guarded then ins.writes else #[]) do
      unless assigned.contains r || reads.contains r do reads := reads.push r
    for r in ins.writes do
      unless writes.contains r do writes := writes.push r
      unless ins.guarded || assigned.contains r do assigned := assigned.push r
  return (reads, writes, instrs)

/-- Candidate local spans to one boundary, in increasing order of length. -/
private meta def pathSpans (code : Expr) (start stop : Nat) : PathPlan (Array Nat) := do
  let mut frontier := #[start]
  let mut lengths := #[]
  for n in [0:1025] do
    if frontier.contains stop then
      lengths := lengths.push n
      if lengths.size = 4 then break
    let mut next := #[]
    for pc in frontier do
      if let some ins ← pathInstr code pc then
        for dest in ins.next do
          unless next.contains dest do next := next.push dest
    if next.isEmpty then break
    frontier := next
  return lengths

private theorem intTypeWidth (k : IType) (w : Nat) : (DType.int k w).width = w := rfl

macro "cert_dtype" : tactic => `(tactic|
  (repeat rw [intTypeWidth]) <;> try simp only [PTX.DType.width, PTX.DType.kind?])

/-- Supply a span for a local path and discharge its concrete certificate. -/
elab "cert_span " "using " close:tacticSeq : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, body) := goal.app2? ``Exists | throwError "expected an existential path span"
  let .lam _ _ seg _ := body.consumeMData | throwError "expected an existential path span"
  let args := seg.getAppArgs
  unless args.size = 9 do throwError "expected a scalar segment"
  let start ← decodedNat args[5]!
  let stop ← decodedNat args[7]!
  let code ← mkAppM ``Kernel.code #[args[0]!]
  let ns ← (pathSpans code start stop).run' {}
  let saved ← saveState
  let mut last : Option Exception := none
  for n in ns do
    let len : TSyntax `num := ⟨Syntax.mkNumLit (toString n)⟩
    try
      Term.withoutErrToSorry <| evalTactic (← `(tactic| focus
        refine ⟨$len, ?_⟩
        ($close)
        done))
      return
    catch e =>
      last := some e
      saved.restore (restoreInfo := true)
  if let some e := last then throw e
  throwError "no local path from {start} to {stop}"

elab "cert_rfl" : tactic => do
  let saved ← saveState
  tryCatchRuntimeEx (evalTactic (← `(tactic| rfl))) fun ex => do
    saved.restore (restoreInfo := true)
    throwError "{ex.toMessageData}"

/-- Match a decoded predicate to the value established by the surrounding proof. -/
elab "cert_pred" : tactic => withMainContext do
  let m ← getMainGoal
  let ty ← instantiateMVars (← m.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "expected a decoded predicate equality"
  unless lhs.isAppOfArity ``Value.pred 1 && rhs.isAppOfArity ``Value.pred 1 do
    throwError "expected a decoded predicate equality"
  let x := lhs.getArg! 0
  let y := rhs.getArg! 0
  let same (a b : Expr) : MetaM Bool :=
    withNewMCtxDepth (withReducible (isDefEq a b))
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    if let some (_, a, b) := h.type.eq? then
      if (← same a x) && (← same b y) then
        m.assign (← mkCongrArg (mkConst ``Value.pred) h.toExpr)
        replaceMainGoal []
        return
      if (← same a y) && (← same b x) then
        m.assign (← mkCongrArg (mkConst ``Value.pred) (← mkEqSymm h.toExpr))
        replaceMainGoal []
        return
    if let some neq := h.type.app1? ``Not then
      if let some (_, a, b) := neq.eq? then
        if b.isConstOf ``Bool.true then
          if y.isConstOf ``Bool.false && (← same a x) then
            let iff ← mkAppOptM ``Bool.eq_false_iff #[some a]
            let eq ← mkAppM ``Iff.mpr #[iff, h.toExpr]
            m.assign (← mkCongrArg (mkConst ``Value.pred) eq)
            replaceMainGoal []
            return
          if x.isConstOf ``Bool.false && (← same a y) then
            let iff ← mkAppOptM ``Bool.eq_false_iff #[some a]
            let eq ← mkAppM ``Iff.mpr #[iff, h.toExpr]
            m.assign (← mkCongrArg (mkConst ``Value.pred) (← mkEqSymm eq))
            replaceMainGoal []
            return
  throwError "no hypothesis gives the decoded predicate value"

/-- Close a decoded value using facts and case hypotheses already in scope. -/
macro "cert_close" : tactic => `(tactic| first
  | cert_rfl
  | cert_pred
  | solve | simp only [*]
  | solve | split <;> first | cert_rfl | contradiction | simp only [*])

/-- Evaluate a step, proving a symbolic selection or taking a known guard when needed. -/
private meta def runCertInstr (call : Expr) : TacticM (Expr × Expr) := do
  let next ← whnfD call
  if next.isAppOfArity ``Option.some 2 then
    return (next.getArg! 1, ← mkEqRefl next)
  let u ← mkFreshExprMVar (mkConst ``TState)
  let result ← mkAppM ``Option.some #[u]
  let obligation ← mkFreshExprSyntheticOpaqueMVar (← mkEq call result)
  let remaining ← Tactic.run obligation.mvarId! <| Term.withoutErrToSorry <|
    evalTactic (← `(tactic| first
      | exact certSelectBits rfl rfl rfl rfl rfl rfl
      | refine V5.Cert.execInstr_guarded_take rfl ?_ rfl rfl
        first | rfl | (apply congrArg some; cert_pred)
      | refine V5.Cert.execInstr_guarded_skip rfl ?_
        first | rfl | (apply congrArg some; cert_pred)))
  unless remaining.isEmpty && (← u.mvarId!.isAssigned) do
    throwError "cannot evaluate certified instruction"
  return (← instantiateMVars u, ← instantiateMVars obligation)

/-- Assemble the checked run from individually reduced instruction steps. -/
private meta def executePathSteps : TacticM Unit := withMainContext do
  let main ← getMainGoal
  let target := (← instantiateMVars (← main.getType)).consumeMData
  let some (_, body) := target.app2? ``Exists | throwError "expected a run witness"
  let .lam name type body info := body.consumeMData | throwError "expected a final state"
  let some (eqE, _) := body.consumeMData.app2? ``And | throwError "expected a run equality"
  let some (_, exec, _) := eqE.app3? ``Eq | throwError "expected path execution"
  unless exec.isAppOfArity ``V5.Cert.execPath 5 do throwError "expected a certified path"
  let #[asms, launch, thread, path, start] := exec.getAppArgs |
    throwError "expected path execution"
  let mut t := start
  let mut cursor := path
  let mut steps : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  while true do
    let cell ← whnfD cursor
    if cell.isAppOfArity ``List.nil 1 then break
    unless cell.isAppOfArity ``List.cons 3 do throwError "expected the next instruction"
    let entry ← whnfD (cell.getArg! 1)
    let pc := entry.getArg! 2
    let ins := entry.getArg! 3
    let (u, hstep) ← runCertInstr (mkAppN (mkConst ``V5.Cert.execInstr)
      #[asms, launch, thread, ins, t])
    cursor := cell.getArg! 2
    steps := steps.push (pc, ins, cursor, t, u, hstep)
    t := u
  let fin := t
  let refl (type value : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type value
  let state := mkConst ``TState
  let stateOption := mkApp (mkConst ``Option [0]) state
  let someState := mkApp (mkConst ``Option.some [0]) state
  let mut proof := refl stateOption (mkApp someState fin)
  for (pc, ins, tail, initial, final, hstep) in steps.reverse do
    proof := mkAppN (mkConst ``V5.Cert.execPath_step)
      #[asms, launch, thread, pc, ins, tail, initial, final, fin,
        refl (mkConst ``Nat) pc, hstep, proof]
  let result ← mkFreshExprSyntheticOpaqueMVar ((body.getArg! 1).instantiate1 fin)
  let andProof :=
    mkApp4 (mkConst ``And.intro) ((body.getArg! 0).instantiate1 fin) (← inferType result)
      proof result
  main.assign (mkApp4 (mkConst ``Exists.intro [1]) type (.lam name type body info) fin andProof)
  replaceMainGoal [result.mvarId!]

/-- Evaluate an exact local path with the V5 interpreter and the checked instruction shards. -/
elab "cert_path " h:ident " using " close:tacticSeq : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, body) := goal.app2? ``Exists | throwError "expected a local run"
  let .lam _ _ body _ := body.consumeMData | throwError "expected a final state"
  let some (eqE, atE) := body.consumeMData.app2? ``And | throwError "expected final facts"
  let some (_, runE, _) := eqE.app3? ``Eq | throwError "expected a run equality"
  unless runE.isAppOfArity ``V5.Core.run 6 do throwError "expected a local run"
  unless atE.isAppOfArity ``At 3 || atE.isAppOfArity ``V5.Cert.At 3 do
    throwError "expected scalar final facts"
  let ht := (← getLocalDeclFromUserName h.getId).type.consumeMData
  unless ht.isAppOfArity ``At 3 || ht.isAppOfArity ``V5.Cert.At 3 do
    throwError "expected scalar initial facts"
  let k := runE.getArg! 0
  let n ← decodedNat (runE.getArg! 4)
  let start ← decodedNat (ht.getArg! 1)
  let stop ← decodedNat (atE.getArg! 1)
  let code ← mkAppM ``Kernel.code #[k]
  let paths ← decodedPaths code start stop n
  let mainGoal :: otherGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
  setGoals [mainGoal]
  let saved ← saveState
  let mut lastError : Option Exception := none
  for pcs in paths do
    try
      let cert ← pathCertificate pcs
      try
        Term.withoutErrToSorry <| evalTactic (← `(tactic| (
          refine certPathAt $cert $h ?_
          refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
          cert_holds
          all_goals (first | cert_rfl | cert_pred | (cert_dtype <;> ($close)))
          done)))
      catch _ =>
        saved.restore (restoreInfo := true)
        Term.withoutErrToSorry <| evalTactic (← `(tactic| refine certPathAt $cert $h ?_))
        executePathSteps
        Term.withoutErrToSorry <| evalTactic (← `(tactic| (
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          cert_holds
          all_goals (first | cert_rfl | cert_pred | (cert_dtype <;> ($close)))
          done)))
      setGoals otherGoals
      return
    catch e =>
      lastError := some e
      saved.restore (restoreInfo := true)
  if let some e := lastError then throw e
  throwError "no certified path from {start} to {stop} in {n} instructions"

/-- Evaluate a checked path with the standard symbolic arithmetic simplifications. -/
macro "cert_path " h:ident : tactic => `(tactic| cert_path $h using cert_close)

/-- Lift V5 path execution on the inputs it reads to the full register frame. -/
theorem certPathFootprint {L : Launch} {g a b : Nat}
    {path : List (Nat × Instr)} {t : TState}
    {extraIn extraOut inputs : List (Nat × Value)}
    {before after read written checked carried : List Nat} {v w : Nat → Value}
    (ht : At t a (extraIn ++ factsFrom before v))
    (hread : ∀ r ∈ read, r ∈ before)
    (hin : Holds t.regs (extraIn ++ factsFrom read v) → Holds t.regs inputs)
    (htable : V5.Cert.checkCodeTable kernel path)
    (hexec : ∀ R, ∃ u, V5.Cert.execPath Assumptions.all L g path
        ⟨a, V5.Cert.toRegsOver inputs R, t.cf, 0, [], none⟩ = some u ∧
      u.pc = b ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
      Holds u.regs (extraOut ++ factsFrom checked w) ∧
      ∀ r, r ∉ written → u.regs r = V5.Cert.toRegsOver inputs R r)
    (hchecked : ∀ r ∈ written, r ∈ checked ∨ r ∉ after)
    (hcoverage : ∀ r ∈ after, r ∈ written ∨ r ∈ before ∨ r ∈ carried)
    (hcarry : ∀ r ∈ carried, (r, w r) ∈ extraIn)
    (hvalues : ∀ r ∈ after, r ∉ written → r ∉ carried → w r = v r) :
    ∃ u, V5.Core.run kernel Assumptions.all L g path.length t = some u ∧
      At u b (extraOut ++ factsFrom after w) := by
  have hF := ht.2.2.2.2
  obtain ⟨hExtra, hBefore⟩ := (holds_append ..).mp hF
  have hInputs := hin ((holds_append ..).mpr ⟨hExtra, holds_factsFrom_mono hBefore hread⟩)
  have hRegs := V5.Cert.toRegsOver_eq_of_holds hInputs
  obtain ⟨u, hrun, hpc, hs, ha, hf, hOut, hframe⟩ := hexec t.regs
  rw [certInitialState (⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, hInputs⟩ :
    V5.Cert.At t a inputs)] at hrun
  rw [hRegs] at hframe
  refine ⟨u, V5.Cert.runPath_generic htable hrun, hpc, hs, ha, hf, ?_⟩
  obtain ⟨hExtraOut, hWritten⟩ := (holds_append ..).mp hOut
  apply (holds_append ..).mpr
  refine ⟨hExtraOut, holds_of_pointwise fun r hr => ?_⟩
  by_cases hw : r ∈ written
  · rcases hchecked r hw with h | h
    · exact holds_mem hWritten (mem_factsFrom h)
    · exact (h hr).elim
  · rw [hframe r hw]
    by_cases he : r ∈ carried
    · exact holds_mem hExtra (hcarry r he)
    · rcases hcoverage r hr with h | h | h
      · exact (hw h).elim
      · rw [hvalues r hr hw he]
        exact holds_mem hBefore (mem_factsFrom h)
      · exact (he h).elim

/-- Read explicit facts followed by a register table, including an ordinary mapped list. -/
meta partial def splitCertFacts (e : Expr) : MetaM (Array Expr × Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isFVar then
    if let some val := (← e.fvarId!.getDecl).value? then
      return ← splitCertFacts val
  if e.isAppOfArity ``List.cons 3 then
    let (ex, table) ← splitCertFacts (e.getArg! 2)
    return (#[e.getArg! 1] ++ ex, table)
  if e.isAppOfArity ``List.map 4 then
    let makePair := e.getArg! 2
    if let .lam r type body bi := makePair then
      if body.isAppOfArity ``Prod.mk 4 && body.getArg! 2 == .bvar 0 then
        return (#[], some (e.getArg! 3, .lam r type (body.getArg! 3) bi))
  if e.isAppOfArity ``List.nil 1 then return (#[], none)
  if e.isAppOfArity ``factsFrom 2 then return (#[], some (e.getArg! 0, e.getArg! 1))
  if let some unfolded ← unfoldDefinition? e then
    return ← splitCertFacts unfolded.headBeta
  throwError "cannot read the register facts {e}"

/-- Supply a closed finite-register premise of the checked footprint theorem. -/
private meta def decideFootprintPremise (rule : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  let .forallE _ premise _ _ ← instantiateForall (← inferType rule) args |
    throwError "expected a register coverage premise"
  return args.push (← mkDecideProof premise)

theorem certRegisterForallCons {P : Nat → Prop} {r : Nat} {rs : List Nat}
    (hr : P r) (hs : ∀ q ∈ rs, P q) : ∀ q ∈ r :: rs, P q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hm
  · exact hr
  · exact hs q hm

theorem certRegisterForallNil (P : Nat → Prop) : ∀ q ∈ ([] : List Nat), P q :=
  fun _ h => by cases h

private meta def certifyRegisters (P : Expr) (proveAt : Nat → MetaM Expr) :
    List Nat → MetaM Expr
  | [] => mkAppM ``certRegisterForallNil #[P]
  | r :: rs => do
    let proofs ← certifyRegisters P proveAt rs
    let head ← proveAt r
    mkAppOptM ``certRegisterForallCons #[some P, some (mkNatLit r),
      some (← quotedRegs rs.toArray), some head, some proofs]

private meta def frameCarryProof (w : Expr) (pairs : Array Expr) (keys carried : Array Nat) :
    MetaM Expr := do
  let pairType ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Value]
  let facts ← mkListLit pairType pairs.toList
  let P ← withLocalDeclD `r (mkConst ``Nat) fun r => do
    let pair ← mkAppM ``Prod.mk #[r, mkApp w r]
    mkLambdaFVars #[r] (← mkAppM ``Membership.mem #[facts, pair])
  certifyRegisters P (fun r => do
    let some pos := keys.idxOf? r | throwError "no incoming fact for register {r}"
    let tail ← mkListLit pairType (pairs.toList.drop (pos + 1))
    let mut proof := mkApp3 (mkConst ``List.Mem.head [0]) pairType pairs[pos]! tail
    let mut rest := pairs.toList.drop pos
    for entry in (pairs.toList.take pos).reverse do
      proof := mkApp5 (mkConst ``List.Mem.tail [0]) pairType pairs[pos]! entry
        (← mkListLit pairType rest) proof
      rest := entry :: rest
    return proof) carried.toList

private meta abbrev RegisterTables :=
  IO.Ref (Std.HashMap Expr (Option (Std.HashMap Nat Expr)))

private meta def readRegisterTable (entries : Expr) : MetaM (Option (Std.HashMap Nat Expr)) := do
  let mut cursor := entries
  let mut values := {}
  repeat
    let row ← whnf cursor
    if row.isAppOfArity ``List.nil 1 then return some values
    unless row.isAppOfArity ``List.cons 3 do return none
    let pair ← whnf (row.getArg! 1)
    unless pair.isAppOfArity ``Prod.mk 4 do return none
    let reg ← decodedNat (pair.getArg! 2)
    unless values.contains reg do values := values.insert reg (pair.getArg! 3)
    cursor := row.getArg! 2
  return none

private meta def declaredTable (tables : RegisterTables) (entries : Expr) :
    MetaM (Option (Std.HashMap Nat Expr)) := do
  if let some cached := (← tables.get)[entries]? then return cached
  let values ← readRegisterTable entries
  tables.modify (·.insert entries values)
  return values

private meta def evaluateRegisterValue (tables : RegisterTables) (e : Expr) (fuel : Nat := 32) :
    MetaM Expr := do
  let rec go (e : Expr) : Nat → MetaM Expr
    | 0 => pure e
    | n + 1 => do
      let e ← whnfCore e
      if e.isAppOfArity ``Option.getD 3 then
        let choice ← go (e.getArg! 1) n
        if choice.isAppOfArity ``Option.some 2 then return choice.getArg! 1
        if choice.isAppOfArity ``Option.none 1 then return ← go (e.getArg! 2) n
      if e.isAppOfArity ``List.lookup 5 then
        let reg ← decodedNat (e.getArg! 3)
        if let some values ← declaredTable tables (e.getArg! 4) then
          match values[reg]? with
          | some value => return ← mkAppM ``Option.some #[value]
          | none => return ← mkAppOptM ``Option.none #[some (e.getArg! 1)]
      let some name := e.getAppFn.constName? | return e
      let isValue := (name.components.getLast?.map (·.toString.startsWith "value")).getD false
      if isValue || (← isMatcher name) then
        if let some body ← unfoldDefinition? e then
          return ← go body n
      return e
  go e fuel

private meta def frameValuesProof (tables : RegisterTables) (v w : Expr)
    (written carried after : Array Nat) : MetaM Expr := do
  let writtenE ← quotedRegs written
  let carriedE ← quotedRegs carried
  let condition (r : Expr) (regs : Expr) : MetaM Expr := do
    pure (mkNot (← mkAppM ``Membership.mem #[regs, r]))
  let P ← withLocalDeclD `r (mkConst ``Nat) fun r => do
    let eq ← mkEq (mkApp w r) (mkApp v r)
    let premise ← mkArrow (← condition r carriedE) eq
    mkLambdaFVars #[r] (← mkArrow (← condition r writtenE) premise)
  if ← withNewMCtxDepth (withReducible (isDefEq v w)) then
    let afterE ← quotedRegs after
    return ← withLocalDeclD `r (mkConst ``Nat) fun r => do
      withLocalDeclD `hl (← mkAppM ``Membership.mem #[afterE, r]) fun hl => do
        withLocalDeclD `hw (← condition r writtenE) fun hw => do
          withLocalDeclD `hc (← condition r carriedE) fun hc => do
            mkLambdaFVars #[r, hl, hw, hc] (← mkEqRefl (mkApp v r))
  certifyRegisters P (fun r => do
    let rE := mkNatLit r
    let eq ← mkEq (mkApp w rE) (mkApp v rE)
    let nw ← condition rE writtenE
    let nc ← condition rE carriedE
    withLocalDeclD `hw nw fun hw =>
      withLocalDeclD `hc nc fun hc => do
        let proof ← if written.contains r then
          mkAbsurd eq (← mkDecideProof (← mkAppM ``Membership.mem #[writtenE, rE])) hw
        else if carried.contains r then
          mkAbsurd eq (← mkDecideProof (← mkAppM ``Membership.mem #[carriedE, rE])) hc
        else do
          let beforeValue ← evaluateRegisterValue tables (mkApp v rE)
          let afterValue ← evaluateRegisterValue tables (mkApp w rE)
          unless ← withNewMCtxDepth (isDefEq beforeValue afterValue) do
            throwError "value of live register {r} changes outside the decoded path"
          mkExpectedTypeHint (← mkEqRefl beforeValue) eq
        mkLambdaFVars #[hw, hc] proof) after.toList

/-- Verify a local path on the registers it uses and check its frame separately. -/
elab "cert_path_frame " h:ident " using " close:tacticSeq : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, body) := goal.app2? ``Exists | throwError "expected a local run"
  let .lam _ _ body _ := body.consumeMData | throwError "expected a final state"
  let some (eqE, atE) := body.consumeMData.app2? ``And | throwError "expected final facts"
  let some (_, runE, _) := eqE.app3? ``Eq | throwError "expected a run equality"
  unless runE.isAppOfArity ``V5.Core.run 6 do throwError "expected a local run"
  unless atE.isAppOfArity ``At 3 do throwError "expected scalar final facts"
  let hdecl ← getLocalDeclFromUserName h.getId
  let ht := hdecl.type.consumeMData
  unless ht.isAppOfArity ``At 3 do throwError "expected scalar initial facts"
  let k := runE.getArg! 0
  let n ← decodedNat (runE.getArg! 4)
  let a ← decodedNat (ht.getArg! 1)
  let b ← decodedNat (atE.getArg! 1)
  let code ← mkAppM ``Kernel.code #[k]
  let paths ← decodedPaths code a b n
  let (extraIn, inTable) ← splitCertFacts (ht.getArg! 2)
  let (extraOut, outTable) ← splitCertFacts (atE.getArg! 2)
  let nil ← mkListLit (mkConst ``Nat) []
  let zero ← mkAppM ``PTX.V5.Core.b32 #[mkNatLit 0]
  let defaultValue ← withLocalDeclD `r (mkConst ``Nat) fun r => mkLambdaFVars #[r] zero
  let (before, v) := inTable.getD (nil, (outTable.map (·.2)).getD defaultValue)
  let (after, w) := outTable.getD (nil, v)
  let before ← decodedRegs before
  let after ← decodedRegs after
  let key (p : Expr) : TacticM Nat := do
    decodedNat (← mkAppM ``Prod.fst #[p])
  let extraKeys ← extraIn.mapM key
  let outputKeys ← extraOut.mapM key
  let pair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Value]
  let extraInExpr ← mkListLit pair extraIn.toList
  let extraOutExpr ← mkListLit pair extraOut.toList
  let tables ← IO.mkRef ({} : Std.HashMap Expr (Option (Std.HashMap Nat Expr)))
  let saved ← saveState
  let mut lastError : Option Exception := none
  for pcs in paths do
    try
      let (reads, writes, decoded) ← (pathRegisters code pcs).run' {}
      let reads := (reads ++ outputKeys.filter (!writes.contains ·)).filter before.contains
      let checked := writes.filter after.contains
      let carried := after.filter fun r => !writes.contains r && !before.contains r
      let mut inputs := extraIn
      for r in reads do
        let value ← evaluateRegisterValue tables (mkApp v (mkNatLit r))
        inputs := inputs.push (← mkAppM ``Prod.mk #[mkNatLit r, value])
      let instrPair ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Instr]
      let mut instrs := #[]
      for (pc, ins) in decoded do
        instrs := instrs.push (← mkAppM ``Prod.mk #[mkNatLit pc, ins])
      let path ← mkListLit instrPair instrs.toList
      let cert ← pathCertificate pcs
      let certificate ← elabTerm cert none
      let readList ← quotedRegs reads
      let inValues ← mkListLit pair inputs.toList
      let facts ← mkAppM ``HAppend.hAppend
        #[extraInExpr, ← mkAppM ``factsFrom #[readList, v]]
      let holds ← mkAppM ``Holds
        #[← mkAppM ``TState.regs #[ht.getArg! 0], facts]
      let ident := mkApp (mkConst ``id [Level.zero]) holds
      let base := runE.getAppArgs
      let rule := mkConst ``certPathFootprint
      let pre := #[base[2]!, base[3]!, ht.getArg! 1, atE.getArg! 1, path, ht.getArg! 0,
        extraInExpr, extraOutExpr, inValues, ← quotedRegs before, ← quotedRegs after, readList,
        ← quotedRegs writes, ← quotedRegs checked, ← quotedRegs carried, v, w, hdecl.toExpr]
      let pre ← decideFootprintPremise rule pre
      let pre := pre ++ #[ident, certificate]
      let .forallE _ runTy _ _ ← instantiateForall (← inferType rule) pre |
        throwError "expected the path execution premise"
      let runGoal ← mkFreshExprSyntheticOpaqueMVar runTy
      let args ← decideFootprintPremise rule (pre.push runGoal)
      let args ← decideFootprintPremise rule args
      let args := args.push (← frameCarryProof w extraIn extraKeys carried)
      let values ← frameValuesProof tables v w writes carried after
      (← getMainGoal).assign (mkAppN rule (args.push values))
      replaceMainGoal [runGoal.mvarId!]
      Term.withoutErrToSorry <| evalTactic (← `(tactic| intro R))
      let beforeRun ← saveState
      try
        executePathSteps
        Term.withoutErrToSorry <|
          evalTactic (← `(tactic| refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩))
      catch _ =>
        beforeRun.restore (restoreInfo := true)
        Term.withoutErrToSorry <|
          evalTactic (← `(tactic| refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩))
      Term.withoutErrToSorry <| evalTactic (← `(tactic| (
        · cert_holds
          all_goals (first | cert_pred | (cert_dtype <;> ($close)))
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [PTX.setDst, PTX.setReg, PTX.next, PTX.skip, Function.update_apply, hr,
            ite_false]
          try (($close) <;> (simp only [PTX.setDst, PTX.setReg, PTX.next, PTX.skip,
            Function.update_apply, hr, ite_false]) <;> rfl)
        done)))
      return
    catch e =>
      lastError := some e
      saved.restore (restoreInfo := true)
  if let some e := lastError then throw e
  throwError "no certified path from {a} to {b} in {n} instructions"

/-- Verify a local path using the symbolic arithmetic simplifier. -/
macro "cert_path_frame " h:ident : tactic => `(tactic| cert_path_frame $h using cert_close)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

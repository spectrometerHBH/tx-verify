-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public meta import Lean

public section

/-! # Compiled MetaM linear PCC path-stepping tactics (`pcc_step`, `pcc_run`, `pcc_outcome`)

Steps `PTX.V5.Cert.execPath` and `PTX.V5.Cert.execPathOutcome` over pre-extracted `(pc, Instr)`
path lists (`Cert.lean` / `Cert/<Role>.lean`) through all 10 `Core.execLocal` rules and arbitrary
`A : List Assumption`.

Uses zero-proof-overhead `dsimproc` reducers for `toRegs`, `toRegsOver`, and `insReg` so untouched
live registers are **never** traversed or simplified, keeping elaboration `O(block_len)` even on
80–120 live-register Blackwell states. -/

namespace PTX.V5.Tactics
open Lean Meta Elab Tactic

/-- Extract a `Nat` literal from an expression (reduces `abbrev`s like `reg_load_0_addr`). -/
private meta def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfR e
  if let some n := e.rawNatLit? then return some n
  let e ← whnfD e
  return e.rawNatLit?

/-- Walk a `List (Nat × Value)` literal to find key `target` without touching any other values.
Returns `some (some v)` on a hit, `some none` when every key is a literal different from `target`,
and `none` when the walk reaches a non-literal key or list tail before deciding. -/
private meta partial def assocFind? (m : Expr) (target : Nat) : MetaM (Option (Option Expr)) := do
  let m ← whnfR m
  if m.isAppOfArity ``List.nil 1 then return some none
  unless m.isAppOfArity ``List.cons 3 do return none
  let hd ← whnfR (m.getArg! 1)
  unless hd.isAppOfArity ``Prod.mk 4 do return none
  let some k ← evalNatLit? (hd.getArg! 2) | return none
  if k == target then return some (some (hd.getArg! 3))
  assocFind? (m.getArg! 2) target

/-- Walk a `List (Nat × Value)` literal and insert/overwrite `(target, val)` in sorted order
without touching or simplifying any other entry's value. -/
private meta partial def assocInsert? (m : Expr) (target : Nat) (val : Expr) :
    MetaM (Option Expr) := do
  let m ← whnfR m
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``Nat) (mkConst ``PTX.Value)
  let mkPair (k : Nat) (v : Expr) : Expr :=
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``Nat) (mkConst ``PTX.Value) (mkNatLit k) v
  let mkCons (hd tl : Expr) : Expr :=
    mkApp3 (mkConst ``List.cons [Level.zero]) pairTy hd tl
  if m.isAppOfArity ``List.nil 1 then
    return some (mkCons (mkPair target val) m)
  unless m.isAppOfArity ``List.cons 3 do return none
  let hd ← whnfR (m.getArg! 1)
  let tl := m.getArg! 2
  unless hd.isAppOfArity ``Prod.mk 4 do return none
  let some k ← evalNatLit? (hd.getArg! 2) | return none
  if target < k then
    return some (mkCons (mkPair target val) m)
  else if target == k then
    return some (mkCons (mkPair target val) tl)
  else
    let some tl' ← assocInsert? tl target val | return none
    return some (mkCons hd tl')

/-- Zero-proof-overhead `dsimproc` for `toRegs m r` (never traverses untouched values). -/
dsimproc [simp] reduceToRegs (PTX.V5.Cert.toRegs _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.toRegs 2 do return .continue
  let some r ← evalNatLit? (e.getArg! 1) | return .continue
  let m := e.getArg! 0
  match ← assocFind? m r with
  | some (some v) =>
    return .done (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``PTX.Value) v)
  | some none => return .done (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``PTX.Value))
  | none => return .continue

/-- Zero-proof-overhead `dsimproc` for `toRegsOver m base r` (never traverses untouched values). -/
dsimproc [simp] reduceToRegsOver (PTX.V5.Cert.toRegsOver _ _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.toRegsOver 3 do return .continue
  let some r ← evalNatLit? (e.getArg! 2) | return .continue
  let m := e.getArg! 0
  let base := e.getArg! 1
  match ← assocFind? m r with
  | some (some v) =>
    return .done (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``PTX.Value) v)
  | some none => return .visit (mkApp base (mkNatLit r))
  | none => return .continue

/-- Zero-proof-overhead `dsimproc` for `insReg r v m` (sorted insert, ignores other vals). -/
dsimproc [simp] reduceInsReg (PTX.V5.Cert.insReg _ _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.insReg 3 do return .continue
  let some r ← evalNatLit? (e.getArg! 0) | return .continue
  let v := e.getArg! 1
  let m := e.getArg! 2
  match ← assocInsert? m r v with
  | some m' => return .done m'
  | none => return .continue

/-! ## Register clearing (`mbarStateDest`) and plain dispatch off the segment sites -/

/-- A register cleared by `Function.update … none` (the `mbarrier.arrive` state destination,
`mbarStateDest`) reads `none`; every other register is unchanged. -/
theorem update_none_apply (f : Nat → Option PTX.Value) (d x : Nat) :
    Function.update f d none x = if x == d then none else f x := by
  by_cases h : x = d
  · subst h; simp
  · simp [h]

/-- The registers after `mbarStateDest t (some d)`, read at `x`. -/
theorem mbarStateDest_some_regs_apply (t : PTX.TState) (d x : Nat) :
    (PTX.mbarStateDest t (some d)).regs x = if x == d then none else t.regs x :=
  update_none_apply _ _ _

/-- The registers after `mbarStateDest t none`, read at `x`. -/
theorem mbarStateDest_none_regs_apply (t : PTX.TState) (x : Nat) :
    (PTX.mbarStateDest t none).regs x = t.regs x := rfl

/-- Reduce `execLocalA A L g t op` to Core's `execLocal` through a `PlainNonFloatOffSeg A S`
instance: `t.pc ∉ S` by evaluation and the operation's `FloatForm` / `ApproxForm` by `rfl`.
Fails (without side goals) when no instance exists, `t.pc` is a segment site or the operation
is a floating or approximate form. -/
macro "pcc_plain_off_seg" : tactic =>
  `(tactic| (
    refine (PTX.V5.Core.execLocalA_of_plainOffSeg ?_ ?_ ?_).trans ?_
    · first | decide | (simp; done) | (simp_all; done) | omega
    · rfl
    · rfl))

/-- Dispatch `execLocal` directly to the exact matching Core rule among all 10 local rules,
falling back to `dsimp only [PTX.execLocal]` for any future/unrecognized form. -/
macro "pcc_dispatch_local" : tactic =>
  `(tactic| (
    first
      | rw [PTX.execLocal_int (by rfl)]
      | rw [PTX.execLocal_move (by rfl)]
      | rw [PTX.execLocal_mem (by rfl)]
      | rw [PTX.execLocal_cvta (by rfl)]
      | rw [PTX.execLocal_cvt (by rfl)]
      | rw [PTX.execLocal_selp (by rfl)]
      | rw [PTX.V5.Cert.execLocal_float (by rfl)]
      | rw [PTX.V5.Cert.execLocal_bra]
      | rw [PTX.V5.Cert.execLocal_brx]
      | rw [PTX.execLocal_shared (by rfl)]
      | rw [PTX.V5.Cert.execLocal_prefetch (by rfl)]
      | rw [PTX.V5.Cert.execLocal_misc_policy (by rfl)]
      | rw [PTX.V5.Cert.execLocal_misc_noEffect (by rfl)]
      | rw [PTX.V5.Cert.execLocal_tensorMapPrefetch]
      | dsimp only [PTX.execLocal]))

/-- Evaluate a single `execLocalA A L g t op = .ok _` goal through Core's 10 local rules and
zero-overhead `toRegs`/`toRegsOver`/`insReg` `dsimproc`s. Works for both `A = []` and arbitrary
non-empty `A : List Assumption` (including `idealReal`, `approxExact`, `clusterScopeMbarAt`,
and custom kernel assumptions). -/
macro "pcc_local_eval" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (first
      | rw [PTX.V5.Core.execLocalA_nil]
      | (simp only [$ts,*])
      | ((repeat rw [PTX.V5.Cert.execLocalA_cons_skip
           (by simp [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*])
           (by simp [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*])]);
         rw [PTX.V5.Core.execLocalA_nil])
      | (rw [PTX.V5.Cert.execLocalA_of_noSeg_noRule
          (fun _ ha => by simp_all [$ts,*]) (fun _ ha => by simp_all [$ts,*])])
      | pcc_plain_off_seg
      | skip)
    (try pcc_dispatch_local)
    simp only [PTX.execMove, PTX.execInt, PTX.execCvta, PTX.execCvt, PTX.execFloat,
      PTX.execBranch, PTX.execSharedAddress, PTX.execPrefetch, PTX.execMisc,
      PTX.execTensorMapPrefetch, PTX.Assumption.execIdealFloat, PTX.Assumption.execApproxExact,
      PTX.Assumption.readERealOpnd, PTX.Assumption.readEReal, PTX.Assumption.addEReal,
      PTX.Assumption.mulEReal, PTX.Assumption.erealValue, PTX.Assumption.bindRead,
      PTX.MemAccess.regs, PTX.MemExt.extendBits, PTX.DType.width,
      PTX.DType.kind?, Option.getD, PTX.SReg.width, PTX.Value.bytes, PTX.compare,
      PTX.V5.Core.b32, PTX.V5.Core.b64, PTX.V5.Core.truncBits_idem,
      PTX.readValue, PTX.readBits, PTX.readPred, PTX.readReg,
      PTX.V5.Core.offsetPointer_local, PTX.V5.Core.offsetPointer_bits,
      List.filterMap_cons, List.filterMap_nil, id_eq,
      PTX.V5.Cert.setReg_mk_toRegs, PTX.V5.Cert.setReg_mk_toRegsOver,
      PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
      PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk,
      bind, Except.bind, pure, Except.pure,
      Int.ofNat_le, Int.ofNat_lt, ge_iff_le, gt_iff_lt,
      Option.some.injEq, reduceCtorEq,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceLT, Nat.reduceBEq,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, beq_self_eq_true, ↓reduceIte, $ts,*]
    (try rfl)))

/-- `pcc_local_eval` with the opt-in rules for parameter loads (`loadParamObject`, given a
`ParamSupplied` hypothesis among the user lemmas), the shared-address reads of `cvta` / `mapa`
(`readSharedAddress`, `Launch.mapShared`) and the `mbarrier.arrive` state destination
(`mbarStateDest`). They change the normal form of `truncBits 64` and `Int.toNat` terms, so the
default `pcc_*` simp sets leave them out. -/
macro "pcc_local_eval_ext" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pcc_local_eval [PTX.V5.Core.loadParamObject_one, PTX.V5.Core.loadParamObject_two,
      PTX.V5.Core.loadParamObject_eq, PTX.V5.Core.loadParamRegs_nil,
      PTX.V5.Core.loadParamRegs_cons, PTX.paramElem, Functor.map, Except.map,
      Int.toNat_zero, Int.toNat_natCast,
      PTX.readSharedAddress, PTX.Launch.mapShared, PTX.V5.Core.exec_truncBits_64,
      PTX.V5.Core.mbarStateDest_none, PTX.V5.Core.mbarStateDest_some,
      PTX.V5.Tactics.update_none_apply, PTX.V5.Tactics.mbarStateDest_some_regs_apply,
      PTX.V5.Tactics.mbarStateDest_none_regs_apply, $ts,*])

/-- Advance one instruction in `execPath A L g ((pc, ins) :: rest) t = some _` with optional
user simplification lemmas `[t₁, t₂, ...]` (handles unguarded, skipped-guard, and taken-guard
local instructions over all 10 Core rules and arbitrary `A`). -/
macro "pcc_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try dsimp only [HAppend.hAppend, Append.append, List.append])
    apply PTX.V5.Cert.execPath_step
    (on_goal 1 =>
      first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl) | omega)
    (on_goal 1 => first
      | (apply PTX.V5.Cert.execInstr_unguarded
         (on_goal 1 => first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl))
         (on_goal 1 => rfl)
         pcc_local_eval [$ts,*])
      | (apply PTX.V5.Cert.execInstr_guarded_skip_mk
         simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
           PTX.V5.Cert.toRegs_nil, PTX.V5.Cert.toRegs_cons,
           PTX.V5.Cert.toRegsOver_nil, PTX.V5.Cert.toRegsOver_cons,
           Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
           beq_self_eq_true, ↓reduceIte, $ts,*]
         (try (first | rfl | decide))
         done)
      | (apply PTX.V5.Cert.execInstr_guarded_take
         (on_goal 1 => first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl))
         (on_goal 1 =>
           simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegs_nil, PTX.V5.Cert.toRegs_cons,
             PTX.V5.Cert.toRegsOver_nil, PTX.V5.Cert.toRegsOver_cons,
             Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
             beq_self_eq_true, ↓reduceIte, $ts,*]
           (try (first | rfl | decide))
           done)
         (on_goal 1 => rfl)
         pcc_local_eval [$ts,*]))))

/-- Advance one instruction in `execPath` with no extra user lemmas. -/
macro "pcc_step" : tactic => `(tactic| pcc_step [])

/-- Step through an entire `execPath` list with extra user lemmas `[t₁, t₂, ...]`, initializing
`{}` to `toRegs []` automatically and closing the trailing `execPath []` by `rfl`. -/
macro "pcc_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    (repeat pcc_step [$ts,*])
    try rfl))

/-- Step through an entire `execPath` list with no extra user lemmas. -/
macro "pcc_run" : tactic => `(tactic| pcc_run [])

macro "exec_step" : tactic => `(tactic| pcc_step)
macro "exec_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_step [$ts,*])
macro "exec_run" : tactic => `(tactic| pcc_run)
macro "exec_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_run [$ts,*])

/-! ## Parametric (`UnrollSpec`) stepping: symbolic register IDs and symbolic guards

Unrolled templates name registers by expressions like `rWaitAddr b` (`b : Fin 8`). The literal
`dsimproc`s above give up on such keys; the simprocs below take over:

* a write `toRegsOver (insReg r v m) base` with an undecidable position is prepended,
  `toRegsOver ((r, v) :: m) base` (`toRegsOver_insReg`);
* a read `toRegsOver ((k, v) :: rest) base r` hits when `k` and `r` are the same expression and
  skips the entry when `r ≠ k` is proved by literal evaluation, a local hypothesis, or
  `decide +kernel` over the `Fin n` / `Bool` variables the two IDs mention. -/

/-- Close a closed decidable proposition by `decide +kernel`. -/
private meta def kernelDecide? (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar then return none
  let mv ← mkFreshExprMVar p
  try
    let (gs, _) ← Lean.Elab.runTactic mv.mvarId! (← `(tactic| decide +kernel))
    unless gs.isEmpty do return none
    return some (← instantiateMVars mv)
  catch _ => return none

/-- Prove `p` by generalizing every `Fin n` / `Bool` free variable it mentions and running
`decide +kernel` on the closed statement (`∀ b : Fin 8, rA b ≠ rB b`). -/
meta def finDecide? (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasMVar then return none
  let fvs := (collectFVars {} p).fvarIds
  for fv in fvs do
    let ty ← whnfR (← instantiateMVars (← fv.getType))
    unless ty.isAppOfArity ``Fin 1 || ty.isConstOf ``Bool do return none
  let xs := fvs.map mkFVar
  let closed ← mkForallFVars xs p
  let some pf ← kernelDecide? closed | return none
  return some (mkAppN pf xs)

/-- Prove a hypothesis `hty` of the shape `(a == b) = false` (Nat registers). -/
private meta def proveBeqFalse? (a b hty : Expr) : MetaM (Option Expr) := do
  if let some x ← evalNatLit? a then
    if let some y ← evalNatLit? b then
      if x != y then
        let rflFalse := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``false)
        return some (← mkExpectedTypeHint rflFalse hty)
      return none
  -- a local hypothesis `a ≠ b`, `b ≠ a`, or `(a == b) = false`
  let neAB ← mkAppM ``Ne #[a, b]
  let neBA ← mkAppM ``Ne #[b, a]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ← withReducible (isDefEq ty hty) then return some ldecl.toExpr
    if ← withReducible (isDefEq ty neAB) then
      return some (← mkAppM ``PTX.V5.Cert.nat_beq_false_of_ne #[ldecl.toExpr])
    if ← withReducible (isDefEq ty neBA) then
      return some (← mkAppM ``PTX.V5.Cert.nat_beq_false_of_ne #[← mkAppM ``Ne.symm #[ldecl.toExpr]])
  finDecide? hty

/-- Head of a `List (Nat × Value)` literal: `(k, v, rest)`. -/
private meta def assocHead? (m : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let m ← whnfR m
  unless m.isAppOfArity ``List.cons 3 do return none
  let hd ← whnfR (m.getArg! 1)
  unless hd.isAppOfArity ``Prod.mk 4 do return none
  return some (hd.getArg! 2, hd.getArg! 3, m.getArg! 2)

/-- One symbolic lookup step of `toRegsOver m base r` (only where the literal walk gives up). -/
simproc_decl reduceToRegsOverSym (PTX.V5.Cert.toRegsOver _ _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.toRegsOver 3 do return .continue
  let m := e.getArg! 0
  let base := e.getArg! 1
  let r := e.getArg! 2
  if let some n ← evalNatLit? r then
    if (← assocFind? m n).isSome then return .continue
  let mw ← whnfR m
  if mw.isAppOfArity ``List.nil 1 then
    return .visit { expr := mkApp base r }
  let some (k, v, rest) ← assocHead? m | return .continue
  if (← instantiateMVars k) == (← instantiateMVars r) then
    let pf := mkAppN (mkConst ``PTX.V5.Cert.toRegsOver_cons_self) #[r, v, rest, base]
    return .done { expr := ← mkAppM ``Option.some #[v], proof? := some pf }
  let lem := mkApp2 (mkConst ``PTX.V5.Cert.toRegsOver_cons_of_ne) r k
  let .forallE _ hty _ _ ← whnfR (← inferType lem) | return .continue
  let some h ← proveBeqFalse? r k hty | return .continue
  let pf := mkAppN lem #[h, v, rest, base]
  let tl := mkApp3 (mkConst ``PTX.V5.Cert.toRegsOver) rest base r
  return .visit { expr := tl, proof? := some pf }

/-- One symbolic lookup step of `toRegs m r` (only where the literal walk gives up). -/
simproc_decl reduceToRegsSym (PTX.V5.Cert.toRegs _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.toRegs 2 do return .continue
  let m := e.getArg! 0
  let r := e.getArg! 1
  if let some n ← evalNatLit? r then
    if (← assocFind? m n).isSome then return .continue
  let some (k, v, rest) ← assocHead? m | return .continue
  if (← instantiateMVars k) == (← instantiateMVars r) then
    let pf := mkAppN (mkConst ``PTX.V5.Cert.toRegs_cons_self) #[r, v, rest]
    return .done { expr := ← mkAppM ``Option.some #[v], proof? := some pf }
  let lem := mkApp2 (mkConst ``PTX.V5.Cert.toRegs_cons_of_ne) r k
  let .forallE _ hty _ _ ← whnfR (← inferType lem) | return .continue
  let some h ← proveBeqFalse? r k hty | return .continue
  let pf := mkAppN lem #[h, v, rest]
  return .visit { expr := mkApp2 (mkConst ``PTX.V5.Cert.toRegs) rest r, proof? := some pf }

/-- Close the main goal by `decide +kernel` after generalizing its `Fin n` / `Bool` variables
(for `∀ b`-uniform register-disjointness facts such as `rWaitAddr b ≠ rFull b`). -/
elab "pcc_fin_decide" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some pf ← finDecide? (← g.getType) | throwError "pcc_fin_decide: failed"
    g.assign pf
    replaceMainGoal []

/-- Rewrite `execPath A L g p t` with `t` not a `TState.mk` literal into the overlay form
`⟨t.pc, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩` (needs `t.fault = none`). -/
elab "pcc_over_init" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (_, lhs, _) := tgt.eq? | throwError "pcc_over_init: not an equation"
    unless lhs.isAppOfArity ``PTX.V5.Cert.execPath 5 do
      throwError "pcc_over_init: not an execPath goal"
    let t := lhs.appArg!
    if (← whnfR t).isAppOf ``PTX.TState.mk then throwError "pcc_over_init: already a literal state"
    let ts ← Term.exprToSyntax t
    evalTactic (← `(tactic| rw [PTX.V5.Cert.execPath_over (t := $ts)
      (by first | rfl | assumption | simp_all)]))

/-- Read evaluation (`t.regs r`, guard predicates) over literal and symbolic overlays. -/
macro "pcc_read_eval" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
      PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
      PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
      PTX.V5.Cert.toRegs_insReg_apply,
      PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
      Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      beq_self_eq_true, ↓reduceIte, $ts,*]
    (try (first | rfl | decide))))

/-- `pcc_read_eval` with the `mbarStateDest` register lookups (`Function.update … none`). -/
macro "pcc_read_eval_ext" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pcc_read_eval [PTX.V5.Tactics.update_none_apply,
      PTX.V5.Tactics.mbarStateDest_some_regs_apply, PTX.V5.Tactics.mbarStateDest_none_regs_apply,
      PTX.V5.Core.mbarStateDest_none, PTX.V5.Core.mbarStateDest_some, $ts,*])

/-- Peel one head assumption that claims neither a segment nor a local rule at this state. -/
macro "pcc_assume_peel" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine (PTX.V5.Cert.execLocalA_cons_skip ?_ ?_).trans ?_
    · simp [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*]; done
    · simp [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*]; done))

/-- Reduce `execLocalA A` to Core `execLocal`, or to the result of a custom head `localRule`
characterized by a lemma in `ts`. All side conditions run as tactic goals, so a failing
alternative backtracks cleanly. -/
macro "pcc_assume_dispatch" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (repeat pcc_assume_peel [$ts,*])
    first
      | rw [PTX.V5.Core.execLocalA_nil]
      | (refine' (PTX.V5.Cert.execLocalA_cons_localRule ?_ ?_).trans ?_
         · intro a ha
           simp_all [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*]
           done
         · simp [$ts,*] <;> rfl)
      | (refine (PTX.V5.Cert.execLocalA_of_noSeg_noRule ?_ ?_).trans ?_
         · intro _ ha; simp_all [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*]; done
         · intro _ ha; simp_all [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*]
           done)
      | pcc_plain_off_seg
      | skip))

/-- Like `pcc_local_eval`, plus symbolic register IDs and custom `Assumption` rules from `ts`. -/
macro "pcc_local_eval_sym" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    pcc_assume_dispatch [$ts,*]
    (try pcc_dispatch_local)
    simp only [PTX.execMove, PTX.execInt, PTX.execCvta, PTX.execCvt, PTX.execFloat,
      PTX.execBranch, PTX.execSharedAddress, PTX.execPrefetch, PTX.execMisc,
      PTX.execTensorMapPrefetch, PTX.Assumption.execIdealFloat, PTX.Assumption.execApproxExact,
      PTX.Assumption.readERealOpnd, PTX.Assumption.readEReal, PTX.Assumption.addEReal,
      PTX.Assumption.mulEReal, PTX.Assumption.erealValue, PTX.Assumption.bindRead,
      PTX.MemAccess.regs, PTX.MemExt.extendBits, PTX.DType.width,
      PTX.DType.kind?, Option.getD, PTX.SReg.width, PTX.Value.bytes, PTX.compare,
      PTX.V5.Core.b32, PTX.V5.Core.b64, PTX.V5.Core.truncBits_idem,
      PTX.readValue, PTX.readBits, PTX.readPred, PTX.readReg,
      PTX.V5.Core.offsetPointer_local, PTX.V5.Core.offsetPointer_bits,
      List.filterMap_cons, List.filterMap_nil, id_eq,
      PTX.V5.Cert.setReg_mk_toRegs, PTX.V5.Cert.setReg_mk_toRegsOver,
      PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
      PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
      PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
      PTX.V5.Cert.toRegsOver_insReg, PTX.V5.Cert.toRegs_insReg,
      PTX.V5.Cert.toRegsOver_insReg_apply, PTX.V5.Cert.toRegs_insReg_apply,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk,
      bind, Except.bind, pure, Except.pure,
      Int.ofNat_le, Int.ofNat_lt, ge_iff_le, gt_iff_lt,
      Option.some.injEq, reduceCtorEq,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceLT, Nat.reduceBEq,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, beq_self_eq_true, ↓reduceIte, $ts,*]
    (try rfl)))

/-- Evaluate `execLocalA A L g t op = .ok (PTX.next (setReg t ?d ?v))`, keeping the result in
`next (setReg _ d v)` form so that `?d` / `?v` unify (used by `execInstr_guarded_sym_mk`). -/
macro "pcc_local_eval_lazy" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    pcc_assume_dispatch [$ts,*]
    (try pcc_dispatch_local)
    simp only [PTX.execMove, PTX.execInt, PTX.execCvta, PTX.execCvt, PTX.execFloat,
      PTX.execSharedAddress, PTX.Assumption.execIdealFloat, PTX.Assumption.execApproxExact,
      PTX.Assumption.readERealOpnd, PTX.Assumption.readEReal, PTX.Assumption.addEReal,
      PTX.Assumption.mulEReal, PTX.Assumption.erealValue, PTX.Assumption.bindRead,
      PTX.MemAccess.regs, PTX.MemExt.extendBits, PTX.DType.width,
      PTX.DType.kind?, Option.getD, PTX.SReg.width, PTX.Value.bytes, PTX.compare,
      PTX.V5.Core.b32, PTX.V5.Core.b64, PTX.V5.Core.truncBits_idem,
      PTX.readValue, PTX.readBits, PTX.readPred, PTX.readReg,
      PTX.V5.Core.offsetPointer_local, PTX.V5.Core.offsetPointer_bits,
      List.filterMap_cons, List.filterMap_nil, id_eq,
      PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
      PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
      PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
      bind, Except.bind, pure, Except.pure,
      Int.ofNat_le, Int.ofNat_lt, ge_iff_le, gt_iff_lt,
      Option.some.injEq, reduceCtorEq,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceLT, Nat.reduceBEq,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, beq_self_eq_true, ↓reduceIte, $ts,*]
    (try rfl)))

/-- Advance one instruction of a (possibly parametric) `execPath` goal. Extends `pcc_step` with
symbolic register IDs (`rWaitAddr b`), symbolic guard predicates (`@p` with
`t.regs p = some (.pred c)`), `Assumption.segmentRule`s and custom `localRule`s given in `ts`. -/
macro "pcc_unroll_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try dsimp only [HAppend.hAppend, Append.append, List.append])
    apply PTX.V5.Cert.execPath_step
    (on_goal 1 =>
      first
        | rfl
        | (dsimp only; first | rfl | omega | (simp only [$ts,*]; done))
        | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
        | omega)
    (on_goal 1 => first
      | (apply PTX.V5.Cert.execInstr_unguarded
         (on_goal 1 => first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl))
         (on_goal 1 => rfl)
         pcc_local_eval_sym [$ts,*]
         done)
      | (apply PTX.V5.Cert.execInstr_segment
         (on_goal 1 => first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl))
         (on_goal 1 => rfl)
         simp only [List.findSome?_cons, List.findSome?_nil, $ts,*]
         done)
      | (apply PTX.V5.Cert.execInstr_guarded_skip_mk
         pcc_read_eval [$ts,*]
         done)
      | (apply PTX.V5.Cert.execInstr_guarded_take
         (on_goal 1 => first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl))
         (on_goal 1 => pcc_read_eval [$ts,*]; done)
         (on_goal 1 => rfl)
         pcc_local_eval_sym [$ts,*]
         done)
      | (apply PTX.V5.Cert.execInstr_guarded_sym_mk
         (on_goal 1 => pcc_read_eval [$ts,*]; done)
         (on_goal 1 => rfl)
         (on_goal 1 => pcc_local_eval_lazy [$ts,*]; done)
         (on_goal 1 => pcc_read_eval [$ts,*]; done))
      | (apply PTX.V5.Cert.execInstr_guarded_ite
         (on_goal 1 => first | rfl | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl))
         (on_goal 1 => pcc_read_eval [$ts,*]; done)
         (on_goal 1 => rfl)
         pcc_local_eval_sym [$ts,*]
         done))))

macro "pcc_unroll_step" : tactic => `(tactic| pcc_unroll_step [])

/-- Step an entire (possibly parametric) `execPath` in one call. An abstract start state `t` with
`t.fault = none` in context is first put in overlay form `toRegsOver [] t.regs`. -/
macro "pcc_unroll_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_unroll_step [$ts,*])
    try rfl))

macro "pcc_unroll_run" : tactic => `(tactic| pcc_unroll_run [])

end PTX.V5.Tactics

namespace PTX.V5.Cert
open PTX

/-! ## The `pairEvenAt` peer-bit step on certified paths -/

/-- `and.b32 d, a, -16777217` at a `pairEvenAt` site, as one certified-path step: the even CTA's
`.shared::cluster` pointer to the byte `a` names. -/
theorem execInstr_pairEvenAt {A₁ A₂ : List Assumption} {K : Kernel} {name why : String}
    {sites : List Nat} {L : Launch} {g : Nat} {t : TState} {d a w : Nat} {x : BitVec 64}
    {even : Nat} (hf : t.fault = none) (h₁ : PTX.V5.Core.SegFreeAt A₁ L g t)
    (hs : t.pc ∈ sites) (hsub : t.sub = 0)
    (hc : K.code[t.pc]? = some ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩)
    (hr : t.regs a = some (.bits w x)) (hoff : (truncBits 32 x).toNat < 2 ^ 24)
    (hcl : L.clusterSizeOf (g / L.block) % 2 = 0)
    (hp : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some even) :
    execInstr (A₁ ++ Assumption.pairEvenAt K name sites why :: A₂) L g
        ⟨none, .int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm Assumption.peerBitMask]⟩⟩
        t =
      some (next (setReg t d (.ptr 32 false (.shared (g / L.block) even)
        (BitVec.ofNat 64 (truncBits 32 x).toNat)))) := by
  have hl : (Op.int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩).isLocal = true := rfl
  simp only [execInstr, hf, guardHolds, pure, Except.pure, hl, ↓reduceIte,
    PTX.V5.Core.execLocalA_pairEvenAt h₁ hs hsub hc hr hoff hcl hp]

/-- `execInstr_pairEvenAt` for the fallible outcome runner (`execInstrOutcome`). -/
theorem execInstrOutcome_pairEvenAt {A₁ A₂ : List Assumption} {K : Kernel} {name why : String}
    {sites : List Nat} {L : Launch} {g : Nat} {t : TState} {d a w : Nat} {x : BitVec 64}
    {even : Nat} (hf : t.fault = none) (h₁ : PTX.V5.Core.SegFreeAt A₁ L g t)
    (hs : t.pc ∈ sites) (hsub : t.sub = 0)
    (hc : K.code[t.pc]? = some ⟨none, .int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩⟩)
    (hr : t.regs a = some (.bits w x)) (hoff : (truncBits 32 x).toNat < 2 ^ 24)
    (hcl : L.clusterSizeOf (g / L.block) % 2 = 0)
    (hp : L.peerCta (g / L.block) (L.rankOfCta (g / L.block) / 2 * 2) = some even) :
    execInstrOutcome (A₁ ++ Assumption.pairEvenAt K name sites why :: A₂) L g
        ⟨none, .int ⟨.and, .int .b 32, false, [some d], [.reg a, .imm Assumption.peerBitMask]⟩⟩
        t =
      some (.ok (next (setReg t d (.ptr 32 false (.shared (g / L.block) even)
        (BitVec.ofNat 64 (truncBits 32 x).toNat))))) := by
  have hl : (Op.int ⟨.and, .int .b 32, false, [some d],
      [.reg a, .imm Assumption.peerBitMask]⟩).isLocal = true := rfl
  simp only [execInstrOutcome, hf, guardHolds, pure, Except.pure, hl, ↓reduceIte,
    PTX.V5.Core.execLocalA_pairEvenAt h₁ hs hsub hc hr hoff hcl hp]

end PTX.V5.Cert

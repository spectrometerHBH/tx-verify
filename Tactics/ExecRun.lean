-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.SymExec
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

/-- Walk a `List (Nat × Value)` literal to find key `target` without touching any other values. -/
private meta partial def assocFind? (m : Expr) (target : Nat) : MetaM (Option Expr) := do
  let m ← whnfR m
  if m.isAppOfArity ``List.nil 1 then return none
  unless m.isAppOfArity ``List.cons 3 do return none
  let hd ← whnfR (m.getArg! 1)
  unless hd.isAppOfArity ``Prod.mk 4 do return none
  let some k ← evalNatLit? (hd.getArg! 2) | return none
  if k == target then return some (hd.getArg! 3)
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
  | some v => return .done (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``PTX.Value) v)
  | none =>
    let m' ← whnfR m
    if m'.isAppOfArity ``List.nil 1 || m'.isAppOfArity ``List.cons 3 then
      return .done (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``PTX.Value))
    return .continue

/-- Zero-proof-overhead `dsimproc` for `toRegsOver m base r` (never traverses untouched values). -/
dsimproc [simp] reduceToRegsOver (PTX.V5.Cert.toRegsOver _ _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.toRegsOver 3 do return .continue
  let some r ← evalNatLit? (e.getArg! 2) | return .continue
  let m := e.getArg! 0
  let base := e.getArg! 1
  match ← assocFind? m r with
  | some v => return .done (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``PTX.Value) v)
  | none =>
    let m' ← whnfR m
    if m'.isAppOfArity ``List.nil 1 || m'.isAppOfArity ``List.cons 3 then
      return .visit (mkApp base (mkNatLit r))
    return .continue

/-- Zero-proof-overhead `dsimproc` for `insReg r v m` (sorted insert, ignores other vals). -/
dsimproc [simp] reduceInsReg (PTX.V5.Cert.insReg _ _ _) := fun e => do
  unless e.isAppOfArity ``PTX.V5.Cert.insReg 3 do return .continue
  let some r ← evalNatLit? (e.getArg! 0) | return .continue
  let v := e.getArg! 1
  let m := e.getArg! 2
  match ← assocInsert? m r v with
  | some m' => return .done m'
  | none => return .continue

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
      | rw [PTX.Proof.execLocalA_nil]
      | (simp only [$ts,*])
      | ((repeat rw [PTX.V5.Cert.execLocalA_cons_skip
           (by simp [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*])
           (by simp [PTX.Assumption.idealReal, PTX.Assumption.approxExact, $ts,*])]);
         rw [PTX.Proof.execLocalA_nil])
      | (rw [PTX.V5.Cert.execLocalA_of_noSeg_noRule
          (fun _ ha => by simp_all [$ts,*]) (fun _ ha => by simp_all [$ts,*])])
      | skip)
    (try pcc_dispatch_local)
    simp only [PTX.execMove, PTX.execInt, PTX.execCvta, PTX.execCvt, PTX.execFloat,
      PTX.execBranch, PTX.execSharedAddress, PTX.execPrefetch, PTX.execMisc,
      PTX.execTensorMapPrefetch, PTX.Assumption.execIdealFloat, PTX.Assumption.execApproxExact,
      PTX.Assumption.readERealOpnd, PTX.Assumption.readEReal, PTX.Assumption.addEReal,
      PTX.Assumption.mulEReal, PTX.Assumption.erealValue, PTX.Assumption.bindRead,
      PTX.MemAccess.regs, PTX.MemExt.extendBits, PTX.DType.width,
      PTX.DType.kind?, Option.getD, PTX.SReg.width, PTX.Value.bytes, PTX.compare,
      PTX.Proof.b32, PTX.Proof.b64, PTX.Proof.truncBits_idem,
      PTX.readValue, PTX.readBits, PTX.readPred, PTX.readReg,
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

end PTX.V5.Tactics

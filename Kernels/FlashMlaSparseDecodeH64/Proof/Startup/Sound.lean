-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.Step.Combinators
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertPath
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath

public section

open PTX.V5.Cert (codeTable_at)

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open Lean Meta Elab Tactic CertLookup
/-- Reduce a literal register lookup while keeping the selected value symbolic. -/
simproc_decl startupRegister (List.lookup _ _) := fun e => do
  unless e.isAppOfArity ``List.lookup 5 do return .continue
  let key ← whnfD (e.getArg! 3)
  let some r := key.nat? <|> key.rawNatLit? | return .continue
  let mut rows := e.getArg! 4
  repeat
    let row ← whnfD rows
    if row.isAppOfArity ``List.nil 1 then
      return .done { expr := ← mkAppOptM ``Option.none #[some (e.getArg! 1)] }
    unless row.isAppOfArity ``List.cons 3 do return .continue
    let pair ← whnfD (row.getArg! 1)
    unless pair.isAppOfArity ``Prod.mk 4 do return .continue
    let k ← whnfD (pair.getArg! 2)
    let some key := k.nat? <|> k.rawNatLit? | return .continue
    if key == r then
      return .done { expr := ← mkAppM ``Option.some #[pair.getArg! 3] }
    rows := row.getArg! 2
  return .continue

elab "startup_attempt " t:tacticSeq : tactic => do
  let saved ← saveState
  tryCatchRuntimeEx (Term.withoutErrToSorry (evalTactic t)) fun e => do
    let details ← e.toMessageData.toString
    saved.restore (restoreInfo := true)
    throwError "startup proof attempt: {details}"

macro "startup_address" : tactic => `(tactic| (
  show Value.bits _ _ = _
  simp only [b32, sb, PTX.DType.width, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  address_arith [truncBits_ofNat_mod, V5.Core.exec_truncBits_64]
  omega))

elab "startup_cert_path_core " hp:term : tactic => do
  let h := mkIdent (← mkFreshUserName `hAt)
  evalTactic (← `(tactic| intro _ $h))
  withMainContext do
    let goal := (← instantiateMVars (← getMainTarget)).consumeMData
    let some (_, body) := goal.app2? ``Exists | throwError "expected local run"
    let .lam _ _ body _ := body.consumeMData | throwError "expected final state"
    let some (eqE, atE) := body.consumeMData.app2? ``And | throwError "expected final facts"
    let some (_, runE, _) := eqE.app3? ``Eq | throwError "expected run equality"
    unless runE.isAppOfArity ``V5.Core.run 6 do throwError "unexpected run {runE}"
    unless atE.isAppOfArity ``At 3 do throwError "unexpected target {atE}"
    let ht := (← getLocalDeclFromUserName h.getId).type.consumeMData
    unless ht.isAppOfArity ``At 3 do throwError "unexpected hypotheses {ht}"
    let K := runE.getArg! 0
    let n ← decodedNat (runE.getArg! 4)
    let start ← decodedNat (ht.getArg! 1)
    let stop ← decodedNat (atE.getArg! 1)
    let code ← mkAppM ``Kernel.code #[K]
    let paths ← decodedPaths code start stop n
    let [pcs] := paths | throwError "expected a single startup path {start} to {stop}"
    let cert ← pathCertificate pcs
    evalTactic (← `(tactic| refine certPathAt $cert $h ?_))
    evalTactic (← `(tactic| have hbase := sharedBase_lt ($hp)))
    evalTactic (← `(tactic| refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩))
    evalTactic (← `(tactic| cert_holds))
    evalTactic (← `(tactic| all_goals (try (startup_attempt rfl))))
    evalTactic (← `(tactic| all_goals (try simp only [valueOf, values, entryVal, entryVals,
      startupRegister, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append])))
    evalTactic (← `(tactic| all_goals (try launch_norm ($hp))))
    evalTactic (← `(tactic| all_goals (try first
      | startup_attempt with_reducible rfl
      | (show PTX.joinValue _ _ = _; simp [PTX.joinValue, PTX.Value.bytes])
      | (show PTX.Value.ptr _ _ (.param _) 0 = _; simp)
      | startup_attempt startup_address
      | startup_attempt decide +kernel)))
    evalTactic (← `(tactic| all_goals (try simp only [b32, sb, Value.bits.injEq, true_and])))
    evalTactic (← `(tactic| all_goals (try (startup_attempt rfl))))
    evalTactic (← `(tactic| all_goals decide +kernel))
macro "startup_cert_path " hp:term:max : tactic => `(tactic|
  set_option maxRecDepth 100000 in startup_cert_path_core $hp)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

/-! # The startup's obligations at every state that is not an exit -/

/-! # The startup's obligations: the initializations, and the first state

The 23 initializations each continue to the next one, the last to the fence (`initSucc`). The
first state is reached from the empty state by the six local instructions of the ABI prefix. -/

/-! # The startup's read-back of the allocated address, over any value

The read at pc 92 returns bytes another thread wrote, so the value they rebuild to is abstract;
the comparison `setp.eq.b32` at pc 93 reads it through Core's `readBits`, which the evaluation of a
segment does not reduce on an abstract value. This file takes the two local steps by hand: the
comparison writes `scmpi .eq .b w 0` of the word `ldWord` names (`seg_setp`), the branch at pc 94
then goes to the relinquishment or the `trap`, and a value the comparison cannot read
faults at pc 93 (`dead_setp`). -/

/-! # The startup's obligations: the shuffles, the elections and the tail

The trap, fence and relinquishment use checked V5 site steps. The first election's elected
lane runs the descriptor prefetches (`seg_leader`). -/

/-! # The prefetch of the elected lane of warp 0, as a segment

Pcs 21 to 27: `cvta.param` of the `param_1` object's address, three descriptor-offset additions
(`+128`, `+512`, `+768`) that the kernel's parameter-pointer reading turns into numeric
addresses, and the three `prefetch.tensormap` of the published descriptors. The steps are
`run_cvtaParam`, `run_paramAdd` and `run_prefetchMap` (`Lib/Launch.lean`); here they are stated
for any facts that hold the parameter pointer, as one segment `seg_leader`
composed with the evaluated segments around it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The facts after the prefetches: the generic pointer and the three descriptor addresses. -/
@[expose]
def leaderFacts (P : Params) (F : List (Nat × Value)) : List (Nat × Value) :=
  (3021, .bits 64 (BitVec.ofNat 64 (P.param1Base + 768))) ::
  (3020, .bits 64 (BitVec.ofNat 64 (P.param1Base + 512))) ::
  (3019, .bits 64 (BitVec.ofNat 64 (P.param1Base + 128))) ::
  (Regs.startupParam1, .ptr 64 true (.param (param "1")) 0) :: F

private theorem fresh_cons {F : List (Nat × Value)} {r s : Nat} {v : Value} (h1 : s ≠ r)
    (h2 : ∀ p ∈ F, p.1 ≠ r) : ∀ p ∈ (s, v) :: F, p.1 ≠ r :=
  not_mem_facts_cons h1 h2

/-- **The elected lane's prefetches** (pcs 21 to 27) from any facts holding the `param_1`
pointer in `%rd1` and none of the four registers the steps write. -/
theorem seg_leader (hp : Pre P L m) {F : List (Nat × Value)}
    (h1 : (Regs.param1Base, .ptr 64 false (.param (param "1")) 0) ∈ F)
    (hk : ∀ q ∈ F, q.1 ≠ 3019 ∧ q.1 ≠ 3020 ∧ q.1 ≠ 3021 ∧ q.1 ≠ 3022) :
    Seg kernel Assumptions.all L g 7 21 F 28 (leaderFacts P F) := by
  have k1 : ∀ q ∈ F, q.1 ≠ 3019 := fun q hq => by obtain ⟨h1, -, -, -⟩ := hk q hq; exact h1
  have k2 : ∀ q ∈ F, q.1 ≠ 3020 := fun q hq => by obtain ⟨-, h2, -, -⟩ := hk q hq; exact h2
  have k3 : ∀ q ∈ F, q.1 ≠ 3021 := fun q hq => by obtain ⟨-, -, h3, -⟩ := hk q hq; exact h3
  have k4 : ∀ q ∈ F, q.1 ≠ 3022 := fun q hq => by obtain ⟨-, -, -, h4⟩ := hk q hq; exact h4
  intro t h
  have hr0 : t.regs 2990 = some (.ptr 64 false (.param (param "1")) 0) := holds_mem (atHolds h) h1
  have hR := hp.param1Range
  set v1 : Value := .ptr 64 true (.param (param "1")) 0
  set t1 := PTX.next (setReg t 3022 v1) with ht1
  have e1 : V5.Core.run kernel Assumptions.all L g 1 t = some t1 :=
    run_cvtaParam (codeTable_at Paths0.path_entry_5_ok (i := 0) rfl) h hr0
  have a1 : At t1 22 ((3022, v1) :: F) := At.set h k4
  have r1 : t1.regs 3022 = some v1 := holds_mem (atHolds a1) (by simp)
  set v2 : Value := .bits 64 (BitVec.ofNat 64 (P.param1Base + 128))
  set t2 := PTX.next (setReg t1 3019 v2) with ht2
  have e2 : V5.Core.run kernel Assumptions.all L g 1 t1 = some t2 :=
    run_paramAdd (pc := 22) (k := 128)
      (codeTable_at Paths0.path_entry_5_ok (i := 1) rfl) a1 (by decide) r1 hp.param1Object
      (by norm_num)
  have a2 : At t2 23 ((3019, v2) :: (3022, v1) :: F) :=
    At.set a1 (fresh_cons (by decide) k1)
  have r2 : t2.regs 3019 = some v2 := holds_mem (atHolds a2) (by simp)
  set t3 := PTX.next t2 with ht3
  have e3 : V5.Core.run kernel Assumptions.all L g 1 t2 = some t3 :=
    run_prefetchMap (pc := 23)
      (codeTable_at Paths0.path_entry_5_ok (i := 2) rfl) a2 (by decide) (by decide) r2
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hp.mapQBind]; rfl)
  have a3 : At t3 24 ((3019, v2) :: (3022, v1) :: F) := At.next a2
  have r3 : t3.regs 3022 = some v1 := holds_mem (atHolds a3) (by simp)
  set v4 : Value := .bits 64 (BitVec.ofNat 64 (P.param1Base + 512))
  set t4 := PTX.next (setReg t3 3020 v4) with ht4
  have e4 : V5.Core.run kernel Assumptions.all L g 1 t3 = some t4 :=
    run_paramAdd (pc := 24) (k := 512)
      (codeTable_at Paths0.path_entry_5_ok (i := 3) rfl) a3 (by decide) r3 hp.param1Object
      (by norm_num)
  have a4 : At t4 25 ((3020, v4) :: (3019, v2) :: (3022, v1) :: F) :=
    At.set a3 (fresh_cons (by decide) (fresh_cons (by decide) k2))
  have r4 : t4.regs 3020 = some v4 := holds_mem (atHolds a4) (by simp)
  set t5 := PTX.next t4 with ht5
  have e5 : V5.Core.run kernel Assumptions.all L g 1 t4 = some t5 :=
    run_prefetchMap (pc := 25)
      (codeTable_at Paths0.path_entry_5_ok (i := 4) rfl) a4 (by decide) (by decide) r4
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hp.mapOBind]; rfl)
  have a5 : At t5 26 ((3020, v4) :: (3019, v2) :: (3022, v1) :: F) := At.next a4
  have r5 : t5.regs 3022 = some v1 := holds_mem (atHolds a5) (by simp)
  set v6 : Value := .bits 64 (BitVec.ofNat 64 (P.param1Base + 768))
  set t6 := PTX.next (setReg t5 3021 v6) with ht6
  have e6 : V5.Core.run kernel Assumptions.all L g 1 t5 = some t6 :=
    run_paramAdd (pc := 26) (k := 768)
      (codeTable_at Paths0.path_entry_5_ok (i := 5) rfl) a5 (by decide) r5 hp.param1Object
      (by norm_num)
  have a6 : At t6 27 (leaderFacts P F) :=
    At.set a5 (fresh_cons (by decide) (fresh_cons (by decide) (fresh_cons (by decide)
      k3)))
  have r6 : t6.regs 3021 = some v6 := holds_mem (atHolds a6) List.mem_cons_self
  set t7 := PTX.next t6 with ht7
  have e7 : V5.Core.run kernel Assumptions.all L g 1 t6 = some t7 :=
    run_prefetchMap (pc := 27)
      (codeTable_at Paths0.path_entry_5_ok (i := 6) rfl) a6 (by decide) (by decide) r6
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hp.mapKVBind]; rfl)
  have e123 := V5.Core.run_comp (V5.Core.run_comp e1 e2) e3
  have e4567 := V5.Core.run_comp (V5.Core.run_comp (V5.Core.run_comp e4 e5) e6) e7
  exact ⟨t7, V5.Core.run_comp e123 e4567, At.next a6⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Record two distinct event destinations in the register facts at the next instruction. -/
private theorem atTwoWrites {t : TState} {pc r p : Nat} {v w : Value}
    {F : List (Nat × Value)} (h : At t pc F)
    (hr : ∀ q ∈ F, q.1 ≠ r) (hp : ∀ q ∈ F, q.1 ≠ p) (hrp : r ≠ p) :
    At (PTX.next (setReg (setReg t r v) p w)) (pc + 1) ((p, w) :: (r, v) :: F) := by
  have h' : At (setReg t r v) pc ((r, v) :: F) :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Function.update_self .., holds_update h.2.2.2.2 hr⟩
  exact h'.set (fresh_cons hrp hp)

/-- A checked local path between two startup events. -/
private abbrev Landing (L : Launch) (g pc : Nat) (F : List (Nat × Value)) (d : D) : Prop :=
  (∃ n, Seg kernel Assumptions.all L g n pc F d.site.pc (facts L g d)) ∧ d.site.sub = 0

private theorem landSite {d d' : D} {e : Event} {u : TState} {pc : Nat}
    {F : List (Nat × Value)} (hl : Landing L g pc F d')
    (hn : (siteMachine L g).next d e = some (some d'))
    (hu : At u pc F) :
    (siteMachine L g).next d e = some none ∨
      ∃ d' t', (siteMachine L g).next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        (siteMachine L g).Good (some d') t' := by
  obtain ⟨⟨n, hseg⟩, hsub⟩ := hl
  obtain ⟨t', hr, ht⟩ := hseg u hu
  exact .inr ⟨d', t', hn, V5.Core.run_rtg hr,
    siteAt_iff_facts.mpr ⟨ht.1, ht.2.1.trans hsub.symm, ht.2.2⟩, trivial⟩

set_option hygiene false in
local macro "startup_landing" hp:term:max : tactic => `(tactic| (
  refine ⟨?_, rfl⟩
  cert_span using (startup_cert_path $hp)))

/-- The first shuffle records the warpgroup word before the second shuffle. -/
private theorem shfl0SiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.sh 0, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_shfl_0, Shard0.code_shfl_0, rfl, rfl⟩
  step := by
    intro t e u ins ht hi hc hf
    have hr : t.regs Regs.reg_shfl_0_val = some (w32 (BitVec.ofNat 64 (tidOf L g / 128))) :=
      ht.2.2.2.2 _ (by cert_reg_mem)
    have hb : L.block % 32 = 0 := by simp [hp.block]
    obtain ⟨recv, ok, rfl, hu⟩ := V5.site_shfl_idx (p := some Regs.reg_shfl_0_dst1)
      (mv := i32 (-1)) (bv := 0) (cv := 31) hc Shard0.code_shfl_0 rfl (by decide) hb
      (by simp only [readValue, readReg, hr]; rfl) rfl rfl rfl hf
    obtain rfl := Option.some.inj hu
    have hn : (siteMachine L g).next ⟨.sh 0, x1, x2⟩
        ⟨6, .shfl .idx (w32 (BitVec.ofNat 64 (tidOf L g / 128))) 0 31 recv ok⟩ =
        word32 recv (fun x => ⟨.sh 1, x, x2⟩) := rfl
    unfold word32 at hn
    split at hn
    · rename_i x
      have hl : Landing L g 7
          ((Regs.reg_shfl_0_dst1, .pred ok) :: (Regs.reg_shfl_0_dst0, .bits 32 x) ::
            facts L g ⟨.sh 0, x1, x2⟩) ⟨.sh 1, x, x2⟩ := by
        startup_landing hp
      have h0 : At t 6 (facts L g ⟨.sh 0, x1, x2⟩) := siteAt_iff_facts.mp ht
      exact .inl <| landSite hl hn (atTwoWrites h0 (by fresh_fact) (by fresh_fact) (by decide))
    · exact .inl (.inl hn)

/-- The second shuffle dispatches warp 0 to the first election and the others to the barrier. -/
private abbrev shflBranchReg : Nat := 4

private abbrev shflBranchFacts (L : Launch) (g : Nat) (x1 x : BitVec 64) :=
  (shflBranchReg, Value.pred (scmpi .ne .b x 0)) ::
    facts L g ⟨.bar, x1, x⟩

private theorem shflBranchPrefix (hp : Pre P L m) (x1 x2 x : BitVec 64) (ok : Bool) :
    Seg kernel Assumptions.all L g 2 10
      ((Regs.reg_shfl_1_dst1, .pred ok) :: (Regs.reg_shfl_1_dst0, .bits 32 x) ::
        facts L g ⟨.sh 1, x1, x2⟩) 12 (shflBranchFacts L g x1 x) := by
  startup_cert_path hp

private theorem shflBarPath (hp : Pre P L m) (x1 x2 x : BitVec 64) (ok : Bool)
    (hb : scmpi .ne .b x 0 = true) :
    Landing L g 10 ((Regs.reg_shfl_1_dst1, .pred ok) ::
      (Regs.reg_shfl_1_dst0, .bits 32 x) :: facts L g ⟨.sh 1, x1, x2⟩)
      ⟨.bar, x1, x⟩ := by
  have hbranch : Seg kernel Assumptions.all L g 1 12
      (shflBranchFacts L g x1 x) 97 (shflBranchFacts L g x1 x) :=
    exactBranch true (mla_code% 12) bra_rule noSegments.segFreePc
      (by simp only [shflBranchFacts, hb, List.mem_cons, true_or])
  refine ⟨⟨3, ((shflBranchPrefix hp x1 x2 x ok).comp hbranch).weaken_end ?_⟩, rfl⟩
  exact fun _ h => h.2

private theorem shflElectPath (hp : Pre P L m) (x1 x2 x : BitVec 64) (ok : Bool)
    (hb : ¬ scmpi .ne .b x 0 = true) :
    Landing L g 10 ((Regs.reg_shfl_1_dst1, .pred ok) ::
      (Regs.reg_shfl_1_dst0, .bits 32 x) :: facts L g ⟨.sh 1, x1, x2⟩)
      ⟨.elect 0, x1, x⟩ := by
  have hbranch : Seg kernel Assumptions.all L g 1 12
      (shflBranchFacts L g x1 x) 13 (shflBranchFacts L g x1 x) :=
    exactBranch false (mla_code% 12) bra_rule noSegments.segFreePc
      (by simp only [shflBranchFacts, Bool.eq_false_iff.mpr hb, List.mem_cons, true_or])
  refine ⟨certThen ⟨3, (shflBranchPrefix hp x1 x2 x ok).comp hbranch⟩ ?_, rfl⟩
  cert_span using (startup_cert_path hp)

private theorem shfl1SiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.sh 1, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_shfl_1, Shard0.code_shfl_1, rfl, rfl⟩
  step := by
    intro t e u ins ht hi hc hf
    have hr : t.regs Regs.reg_shfl_1_val = some (w32 (shru (tw L g) 5)) :=
      ht.2.2.2.2 _ (by cert_reg_mem)
    have hb : L.block % 32 = 0 := by simp [hp.block]
    obtain ⟨recv, ok, rfl, hu⟩ := V5.site_shfl_idx (p := some Regs.reg_shfl_1_dst1)
      (mv := i32 (-1)) (bv := 0) (cv := 31) hc Shard0.code_shfl_1 rfl (by decide) hb
      (by simp only [readValue, readReg, hr]; rfl) rfl rfl rfl hf
    obtain rfl := Option.some.inj hu
    have hn : (siteMachine L g).next ⟨.sh 1, x1, x2⟩
        ⟨9, .shfl .idx (w32 (shru (tw L g) 5)) 0 31 recv ok⟩ =
        word32 recv (fun x => if scmpi .ne .b x 0 then ⟨.bar, x1, x⟩
          else ⟨.elect 0, x1, x⟩) := rfl
    unfold word32 at hn
    split at hn
    · rename_i x
      have h0 : At t 9 (facts L g ⟨.sh 1, x1, x2⟩) := siteAt_iff_facts.mp ht
      have hAt := atTwoWrites (r := Regs.reg_shfl_1_dst0) (p := Regs.reg_shfl_1_dst1)
        (v := .bits 32 x) (w := .pred ok) h0 (by fresh_fact)
        (by fresh_fact) (by decide)
      dsimp only at hn
      split_ifs at hn with hbranch
      · exact .inl <| landSite (shflBarPath hp x1 x2 x ok hbranch) hn hAt
      · exact .inl <| landSite (shflElectPath hp x1 x2 x ok hbranch) hn hAt
    · exact .inl (.inl hn)

theorem stepAt_sh (hp : Pre P L m) (j : Fin 2) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.sh j, x1, x2⟩ := by
  fin_cases j
  · exact shfl0SiteStep hp x1 x2
  · exact shfl1SiteStep hp x1 x2

private theorem elect0Landing (hp : Pre P L m) (x1 x2 : BitVec 64) (ld : Nat) :
    Landing L g 17
      ((Regs.reg_elect_0_dst1, .pred true) ::
        (Regs.reg_elect_0_dst0, .bits 32 (BitVec.ofNat 64 ld)) ::
        facts L g ⟨.elect 0, x1, x2⟩) ⟨.elect 1, x1, x2⟩ := by
  refine ⟨?_, rfl⟩
  refine certThen (q := 21)
    (H := factsFrom (liveAt 21) (valueOf L g ⟨.elect 1, x1, x2⟩))
    (by cert_span using (startup_cert_path hp)) ?_
  refine certThen (q := 28)
    (H := leaderFacts P (factsFrom (liveAt 21) (valueOf L g ⟨.elect 1, x1, x2⟩)))
    ⟨7, seg_leader hp (mem_factsFrom (by decide +kernel))
      (fun q hq => ⟨not_mem_factsFrom (by register_absent) q hq,
        not_mem_factsFrom (by register_absent) q hq,
        not_mem_factsFrom (by register_absent) q hq,
        not_mem_factsFrom (by register_absent) q hq⟩)⟩ ?_
  dsimp only [leaderFacts]
  cert_span using (startup_cert_path hp)

/-- The elected lane prefetches the descriptors before joining the second election. -/
private theorem elect0SiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.elect 0, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_elect_0, Shard0.code_elect_0, rfl, rfl⟩
  step := by
    intro t e u ins ht hi hc hf
    have hr : t.regs Regs.reg_elect_0_val = some (w32 (i32 (-1))) :=
      ht.2.2.2.2 _ (by cert_reg_mem)
    obtain ⟨inst, ld, rfl, hu⟩ := V5.site_elect (bits := i32 (-1)) hc Shard0.code_elect_0
      (by simp only [readBits, readReg, hr]; rfl)
      (by
        rw [show (i32 (-1)).toNat = 4294967295 by decide]
        exact V5.Core.electMember_full (Nat.mod_lt (g % L.block) (by decide))) hf
    obtain rfl := Option.some.inj hu
    have h0 : At t 16 (facts L g ⟨.elect 0, x1, x2⟩) := siteAt_iff_facts.mp ht
    have hAt := atTwoWrites (r := Regs.reg_elect_0_dst0) (p := Regs.reg_elect_0_dst1)
      (v := .bits 32 (BitVec.ofNat 64 ld)) (w := .pred (PTX.laneOf L g == ld))
      h0 (by fresh_fact) (by fresh_fact) (by decide)
    by_cases hld : PTX.laneOf L g = ld
    · exact .inl <| landSite (elect0Landing hp x1 x2 ld) rfl (by simpa [hld] using hAt)
    · have hb := beq_eq_false_iff_ne.mpr hld
      have hl : Landing L g 17
          ((Regs.reg_elect_0_dst1, .pred false) ::
            (Regs.reg_elect_0_dst0, .bits 32 (BitVec.ofNat 64 ld)) ::
            facts L g ⟨.elect 0, x1, x2⟩) ⟨.elect 1, x1, x2⟩ := by
        startup_landing hp
      exact .inl <| landSite hl rfl (by simpa only [hb] using hAt)

/-- The second election sends the leader to initialization and the other lanes to allocation. -/
private theorem elect1SiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.elect 1, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_elect_1, Shard0.code_elect_1, rfl, rfl⟩
  step := by
    intro t e u ins ht hi hc hf
    have hr : t.regs Regs.reg_elect_1_val = some (w32 (i32 (-1))) :=
      ht.2.2.2.2 _ (by cert_reg_mem)
    obtain ⟨inst, ld, rfl, hu⟩ := V5.site_elect (bits := i32 (-1)) hc Shard0.code_elect_1
      (by simp only [readBits, readReg, hr]; rfl)
      (by
        rw [show (i32 (-1)).toNat = 4294967295 by decide]
        exact V5.Core.electMember_full (Nat.mod_lt (g % L.block) (by decide))) hf
    obtain rfl := Option.some.inj hu
    have h0 : At t 31 (facts L g ⟨.elect 1, x1, x2⟩) := siteAt_iff_facts.mp ht
    have hAt := atTwoWrites (r := Regs.reg_elect_1_dst0) (p := Regs.reg_elect_1_dst1)
      (v := .bits 32 (BitVec.ofNat 64 ld)) (w := .pred (PTX.laneOf L g == ld))
      h0 (by fresh_fact) (by fresh_fact) (by decide)
    by_cases hld : PTX.laneOf L g = ld
    · have hl : Landing L g 32
          ((Regs.reg_elect_1_dst1, .pred true) ::
            (Regs.reg_elect_1_dst0, .bits 32 (BitVec.ofNat 64 ld)) ::
            facts L g ⟨.elect 1, x1, x2⟩) ⟨.init 0, x1, x2⟩ := by
        startup_landing hp
      exact .inl <| landSite hl (by simp [succ, hld])
        (by simpa only [hld, beq_self_eq_true] using hAt)
    · have hl : Landing L g 32
          ((Regs.reg_elect_1_dst1, .pred false) ::
            (Regs.reg_elect_1_dst0, .bits 32 (BitVec.ofNat 64 ld)) ::
            facts L g ⟨.elect 1, x1, x2⟩) ⟨.alloc, x1, x2⟩ := by
        startup_landing hp
      exact .inl <| landSite hl (by simp [succ, hld])
        (by simpa only [beq_eq_false_iff_ne.mpr hld] using hAt)

theorem stepAt_elect (hp : Pre P L m) (j : Fin 2) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.elect j, x1, x2⟩ := by
  fin_cases j
  · exact elect0SiteStep hp x1 x2
  · exact elect1SiteStep hp x1 x2

/-- The trap is terminal. -/
theorem stepAt_trap (x1 x2 : BitVec 64) : (siteMachine L g).StepAt ⟨.trap, x1, x2⟩ :=
  V5.Step.stepAt_trap (C := siteMachine L g) (d := ⟨.trap, x1, x2⟩)
    Shard0.code_trap_0 rfl rfl

/-- The relinquishment reaches the startup barrier with the same register facts. -/
private theorem stepAt_relinq (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.relinq, x1, x2⟩ := by
  have hb : L.block % 32 = 0 := by simp [hp.block]
  refine V5.Step.stepAt_next (C := siteMachine L g) (d := ⟨.relinq, x1, x2⟩)
    (d' := ⟨.bar, x1, x2⟩) (path := []) Shard0.code_tc_1 rfl rfl (by rfl) ?_ ?_
  · intro t e u _ _ hf
    exact Option.some.inj (V5.site_tc_relinquish Shard0.code_tc_1 Shard0.code_tc_1 hb hf).2
  · intro t e ht _ _
    exact ⟨rfl, PTX.next t, rfl,
      ⟨congrArg (· + 1) ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩, trivial⟩

/-- After the certified fence firing, the local setup reaches the allocation. -/
private theorem stepAt_fence (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.fence, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_fence_0, Shard0.code_fence_0, rfl, rfl⟩
  step := by
    intro t e u ins ht _ hc hf
    have hu := Option.some.inj (V5.site_fence_mbar_init hc Shard0.code_fence_0 hf).2
    subst u
    let d : D := ⟨.alloc, x1, x2⟩
    have hland : ∃ n, Seg kernel Assumptions.all L g n 88
        (facts L g ⟨.fence, x1, x2⟩) 91 (facts L g d) := by
      dsimp only [d, facts, Site.pc]
      cert_span using (startup_cert_path hp)
    obtain ⟨n, hseg⟩ := hland
    have hat : At (PTX.next t) 88 (facts L g ⟨.fence, x1, x2⟩) :=
      ⟨congrArg (· + 1) ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
        (siteAt_iff_facts.mp ht).2.2.2.2⟩
    obtain ⟨t', hrun, hAt⟩ := hseg _ hat
    exact .inl (.inr ⟨d, t', rfl, V5.Core.run_rtg hrun, siteAt_iff_facts.mpr hAt, trivial⟩)

/-- The tail of warp 0 contains the fence and relinquishment. -/
theorem stepAt_tail (hp : Pre P L m) (d : D) (hs : d.site = .fence ∨ d.site = .relinq) :
    (siteMachine L g).StepAt d := by
  obtain ⟨s, x1, x2⟩ := d
  rcases hs with hs | hs
  · change s = .fence at hs
    subst s
    exact stepAt_fence hp x1 x2
  · change s = .relinq at hs
    subst s
    exact stepAt_relinq hp x1 x2

private theorem allocReadback {t : TState} {x1 x2 : BitVec 64}
    (hp : t.pc = 91) (ha : t.acc = []) (hf : t.fault = none)
    (hF : Holds t.regs (facts L g ⟨.alloc, x1, x2⟩)) :
    (siteMachine L g).AtD ⟨.ld, x1, x2⟩ { t with pc := t.pc + 1, sub := 0 } := by
  refine ⟨congrArg (· + 1) hp, rfl, ha, hf, fun r hr => ?_⟩
  have hsub : (liveAt 92).all (fun r => (liveAt 91).contains r) = true := by decide +kernel
  have hr' : r ∈ liveAt 91 := by simpa using List.all_eq_true.mp hsub r hr
  exact holds_mem hF (mem_factsFrom hr')

private theorem allocSiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.alloc, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_tc_0, Shard0.code_tc_0, rfl, rfl⟩
  step := by
    intro t e u ins ht _ hc hf
    obtain ⟨hb, hd, hn, ha⟩ :=
      allocOperands (x1 := x1) (x2 := x2) hp (siteAt_iff_facts.mp ht).2.2.2.2
    have hu := Option.some.inj
      (V5.site_tc_alloc hc Shard0.code_tc_0 hb hd hn ha (by decide) ht.2.1 hf).2
    by_cases hz : PTX.laneOf L g = 0
    · rw [ite_eq_left hz] at hu
      subst u
      exact .inl (.inr ⟨⟨.allocSt, x1, x2⟩, _, by simp [siteMachine, succ, hz],
        .refl, ⟨ht.1, rfl, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩, trivial⟩)
    · rw [ite_eq_right hz] at hu
      subst u
      have hsub : t.sub = 0 := ht.2.1
      have hAt := allocReadback (L := L) (g := g) (x1 := x1) (x2 := x2)
        ht.1 ht.2.2.1 ht.2.2.2.1 (siteAt_iff_facts.mp ht).2.2.2.2
      exact .inl (.inr ⟨⟨.ld, x1, x2⟩, _, by simp [siteMachine, succ, hz], .refl,
        (by simpa [PTX.next, hsub] using hAt), trivial⟩)

private theorem allocStoreSiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.allocSt, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_tc_0, Shard0.code_tc_0, rfl, rfl⟩
  step := by
    intro t e u ins ht _ hc hf
    obtain ⟨hb, hd, hn, ha⟩ :=
      allocOperands (x1 := x1) (x2 := x2) hp (siteAt_iff_facts.mp ht).2.2.2.2
    have hsub : t.sub = 1 := ht.2.1
    obtain ⟨_, _, _, hu⟩ :=
      V5.site_tc_alloc_store hc Shard0.code_tc_0 hb hd hn ha (by decide) (by simp [hsub]) hf
    cases Option.some.inj hu
    exact .inl (.inr ⟨⟨.ld, x1, x2⟩, _, rfl, .refl,
      allocReadback ht.1 ht.2.2.1 ht.2.2.2.1 (siteAt_iff_facts.mp ht).2.2.2.2, trivial⟩)

/-- Allocation keeps lane 0 for the address store and advances the other lanes to the read-back. -/
theorem stepAt_alloc (hp : Pre P L m) (d : D) (hs : d.site = .alloc ∨ d.site = .allocSt) :
    (siteMachine L g).StepAt d := by
  obtain ⟨s, x1, x2⟩ := d
  rcases hs with hs | hs
  · change s = .alloc at hs
    subst s
    exact allocSiteStep hp x1 x2
  · change s = .allocSt at hs
    subst s
    exact allocStoreSiteStep hp x1 x2

private abbrev dispatchIsWg1 : Nat := 8
private abbrev dispatchIsWg2 : Nat := 9
private abbrev initialSinkReg : Nat := 2880

private abbrev dispatchFirstFacts (L : Launch) (g : Nat) (x1 x2 : BitVec 64) :=
  (dispatchIsWg1, Value.pred (scmpi .eq .b x1 1)) :: facts L g ⟨.bar, x1, x2⟩

private abbrev dispatchSecondFacts (L : Launch) (g : Nat) (x1 x2 : BitVec 64) :=
  (dispatchIsWg2, Value.pred (scmpi .ne .b x1 0)) ::
    (initialSinkReg, w32 (BitVec.ofNat 64 4286578688)) ::
    facts L g ⟨.bar, x1, x2⟩

private theorem dispatchFirstTest (x1 x2 : BitVec 64) :
    Seg kernel Assumptions.all L g 1 98 (facts L g ⟨.bar, x1, x2⟩)
      99 (dispatchFirstFacts L g x1 x2) := by
  intro t h
  cert_path h

private theorem dispatchSecondTest (x1 x2 : BitVec 64) :
    Seg kernel Assumptions.all L g 2 100 (dispatchFirstFacts L g x1 x2)
      102 (dispatchSecondFacts L g x1 x2) := by
  intro t h
  cert_path h

private theorem dispatchPath (x1 x2 : BitVec 64) :
    Landing L g 98 (facts L g ⟨.bar, x1, x2⟩) (enterOf ⟨.bar, x1, x2⟩) := by
  unfold enterOf
  by_cases h1 : scmpi .eq .b x1 1 = true
  · simp only [h1, ↓reduceIte]
    have htake : Seg kernel Assumptions.all L g 1 99
        (dispatchFirstFacts L g x1 x2) 1842 (dispatchFirstFacts L g x1 x2) :=
      exactBranch true (mla_code% 99) bra_rule noSegments.segFreePc
        (by simp only [dispatchFirstFacts, h1, List.mem_cons, true_or])
    refine ⟨certThen ⟨2, (dispatchFirstTest x1 x2).comp htake⟩ ?_, rfl⟩
    refine ⟨0, fun t ht => ⟨t, rfl, ht.mono ?_⟩⟩
    refine holds_factsFrom_mono ht.2.2.2.2.2 ?_
    change ∀ r ∈ liveAt 1842, r ∈ liveAt 97
    decide +kernel
  · have hf : scmpi .eq .b x1 1 = false := Bool.eq_false_iff.mpr h1
    have hskip : Seg kernel Assumptions.all L g 1 99
        (dispatchFirstFacts L g x1 x2) 100 (dispatchFirstFacts L g x1 x2) :=
      exactBranch false (mla_code% 99) bra_rule noSegments.segFreePc
        (by simp only [dispatchFirstFacts, hf, List.mem_cons, true_or])
    have hprefix := (dispatchFirstTest x1 x2).comp (hskip.comp (dispatchSecondTest x1 x2))
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : scmpi .ne .b x1 0 = true
    · simp only [h2, ↓reduceIte]
      have htake : Seg kernel Assumptions.all L g 1 102
          (dispatchSecondFacts L g x1 x2) 2606 (dispatchSecondFacts L g x1 x2) :=
        exactBranch true (mla_code% 102) bra_rule noSegments.segFreePc
          (by simp only [dispatchSecondFacts, h2, List.mem_cons, true_or])
      refine ⟨certThen ⟨5, hprefix.comp htake⟩ ?_, rfl⟩
      refine ⟨0, fun t ht => ⟨t, rfl, ht.mono ?_⟩⟩
      refine holds_factsFrom_mono ht.2.2.2.2.2.2 ?_
      change ∀ r ∈ liveAt 2606, r ∈ liveAt 97
      decide +kernel
    · have hf' : scmpi .ne .b x1 0 = false := Bool.eq_false_iff.mpr h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hskip' : Seg kernel Assumptions.all L g 1 102
          (dispatchSecondFacts L g x1 x2) 103 (dispatchSecondFacts L g x1 x2) :=
        exactBranch false (mla_code% 102) bra_rule noSegments.segFreePc
          (by simp only [dispatchSecondFacts, hf', List.mem_cons, true_or])
      refine ⟨certThen ⟨5, hprefix.comp hskip'⟩ ?_, rfl⟩
      refine ⟨0, fun t ht => ⟨t, rfl, ht.mono ?_⟩⟩
      apply holds_of_pointwise
      intro r hr
      by_cases he : r = initialSinkReg
      · subst r
        exact ht.2.2.2.2.2.1
      · have hsub : ∀ r ∈ liveAt 103, r ≠ initialSinkReg → r ∈ liveAt 97 := by
          decide +kernel
        exact holds_mem ht.2.2.2.2.2.2 (mem_factsFrom (hsub r hr he))

/-- The barrier advances to the dispatch, which uses the recorded warpgroup word. -/
private theorem barSiteStep (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.bar, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_bar_0, Shard0.code_bar_0, rfl, rfl⟩
  step := by
    intro t e u ins ht hi hc hf
    have hu := Option.some.inj (V5.site_bar_sync (id := 0) hc Shard0.code_bar_0
      rfl (by decide) hf).2
    subst u
    have hl := dispatchPath (L := L) (g := g) x1 x2
    have hAt : At t 97 (facts L g ⟨.bar, x1, x2⟩) := siteAt_iff_facts.mp ht
    exact .inl <| landSite hl rfl hAt.next

theorem stepAt_bar (_hp : Pre P L m) (d : D) (hs : d.site = .bar) :
    (siteMachine L g).StepAt d := by
  obtain ⟨s, x1, x2⟩ := d
  change s = .bar at hs
  subst s
  exact barSiteStep x1 x2

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option linter.unusedTactic false

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Core's integer read of a register holding `v` is the word `ldWord v` names. -/
theorem readBits_ldWord {w r : Nat} {t : TState} {v : Value} {x : BitVec 64}
    (hr : t.regs r = some v) (hw : ldWord v = some x) :
    readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v <;> simp only [ldWord, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hw <;>
    first
    | (obtain ⟨a, ha, rfl⟩ := hw
       simp [readBits, readReg, hr, ha, bind, Except.bind, pure, Except.pure])
    | (subst hw; simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure])

/-- Core's integer read of a register holding a value without a word faults. -/
theorem readBits_ldWord_none {w r : Nat} {t : TState} {v : Value}
    (hr : t.regs r = some v) (hw : ldWord v = none) :
    ∃ f, readBits L g t w (.reg r) = .error f := by
  cases v <;> simp_all [readBits, readReg, ldWord, bind, Except.bind, pure, Except.pure] <;>
    exact ⟨_, rfl⟩

/-- The comparison at pc 93. -/
abbrev setp93 : Op := .int ⟨.setp .eq none, .int .b 32, false, [some 7], [.reg 557, .imm 0]⟩

private theorem noRule93 {t : TState} (ht : t.pc = 93) :
    ∀ a ∈ Assumptions.all, a.localRule L g t setp93 = none :=
  asms_localRule_int (t := t) (by rw [ht]; decide) (by rw [ht]; decide)
    (by rw [ht]; decide) (by simp [Assumptions.peerPackRule])

/-- The comparison writes the predicate when the read-back holds a word. -/
private theorem seg_setp {F : List (Nat × Value)} {v : Value} {x : BitVec 64}
    (hv : (557, v) ∈ F) (hw : ldWord v = some x) (hk : ∀ q ∈ F, q.1 ≠ 7) :
    Seg kernel Assumptions.all L g 1 93 F 94 ((7, .pred (scmpi .eq .b x 0)) :: F) := by
  intro t ht
  have hb := readBits_ldWord (L := L) (g := g) (w := 32) (holds_mem ht.2.2.2.2 hv) hw
  have hc : kernel.code[t.pc]? = some ⟨none, setp93⟩ := ht.1.symm ▸ (mla_code% 93)
  have he : execLocalA Assumptions.all L g t setp93 =
      .ok (PTX.next (setReg t 7 (.pred (scmpi .eq .b x 0)))) := by
    rw [V5.Core.execLocalA_of_noSeg_noRule (noSegments.segFreePc.at ht.1) (noRule93 ht.1),
      execLocal_int rfl]
    simp [execInt, DType.width, hb, bind, Except.bind, pure, Except.pure]
    rfl
  have ho := V5.Core.out_tau ht.2.2.2.1 hc rfl rfl he
  refine ⟨_, ?_, ht.set hk⟩
  simp [V5.Core.run, V5.Core.tauStep, ho]

/-- The comparison is undefined for a read-back that contains no word. -/
private theorem dead_setp {F : List (Nat × Value)} {v : Value} {t : TState}
    (hv : (557, v) ∈ F) (hw : ldWord v = none) (ht : At t 93 F) :
    V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  obtain ⟨f, hf⟩ := readBits_ldWord_none (L := L) (g := g) (w := 32)
    (holds_mem ht.2.2.2.2 hv) hw
  have hc : kernel.code[t.pc]? = some ⟨none, setp93⟩ := ht.1.symm ▸ (mla_code% 93)
  have he : execLocalA Assumptions.all L g t setp93 = .error f := by
    rw [V5.Core.execLocalA_of_noSeg_noRule (noSegments.segFreePc.at ht.1) (noRule93 ht.1),
      execLocal_int rfl]
    simp [execInt, DType.width, hf, bind, Except.bind]
  exact V5.Core.Machine.dead_of_ub (V5.Core.out_ub ht.2.2.2.1 hc rfl rfl he)

private abbrev readbackLive : List Nat := (liveAt 92).erase 557

private abbrev readbackFacts (L : Launch) (g : Nat) (x1 x2 : BitVec 64) :=
  factsFrom readbackLive (valueOf L g ⟨.ld, x1, x2⟩)

/-- The read-back adds the value to the facts that the instruction preserves. -/
private abbrev ldFacts (L : Launch) (g : Nat) (x1 x2 : BitVec 64) (v : Value) :=
  (557, v) :: readbackFacts L g x1 x2

/-- The comparison and its certified local continuations reach the next startup event. -/
private theorem lands_ld (hp : Pre P L m) {x1 x2 w : BitVec 64} {v : Value} (hw : ldWord v = some w)
    (c : Bool) (hc : scmpi .eq .b w 0 = c) :
    Landing L g 93 (ldFacts L g x1 x2 v)
      ⟨if c then .relinq else .trap, x1, x2⟩ := by
  refine ⟨?_, by cases c <;> rfl⟩
  have hk : ∀ q ∈ ldFacts L g x1 x2 v, q.1 ≠ 7 :=
    fresh_cons (by decide) (not_mem_factsFrom (by decide +kernel))
  refine certThen ⟨1, seg_setp List.mem_cons_self hw hk⟩ ?_
  refine certPredicate (c' := c) List.mem_cons_self hc ?_
  cases c <;> cert_span using (startup_cert_path hp)

/-- **The read-back**: every value it returns is followed to the relinquishment or the `trap`,
or kills the thread at the comparison. -/
theorem stepAt_ld (hp : Pre P L m) (x1 x2 : BitVec 64) :
    (siteMachine L g).StepAt ⟨.ld, x1, x2⟩ where
  site := fun _ => ⟨Shard0.instr_load_0, Shard0.code_load_0, rfl, rfl⟩
  step := by
    intro t e u ins ht hi hc hf
    rw [readbackTmpl hp hc] at hf
    obtain ⟨bs, _, rfl, hu⟩ := hf
    obtain rfl := Option.some.inj hu
    cases hv : rebuild 3 bs with
    | error f =>
      exact .inr ⟨by simp [succ, hv], V5.Core.Machine.dead_of_fault
        (f := f) (by simp [afterAccessLoad, hv, bind, Except.bind])⟩
    | ok v =>
      have hs : t.sub = 0 := ht.2.1
      have ha : t.acc = [] := ht.2.2.1
      have hu : afterAccessLoad t .same 32 [Regs.reg_load_0_dst] bs =
          PTX.next (setReg t Regs.reg_load_0_dst v) := by
        cases t
        simp_all [afterAccessLoad, extendLoaded, bind, Except.bind, pure, Except.pure,
          setRegs, setReg, PTX.next]
      rw [hu]
      have h0 : At t 92 (readbackFacts L g x1 x2) :=
        ⟨ht.1, hs, ha, ht.2.2.2.1,
          holds_of_pointwise fun r hr => ht.2.2.2.2 r (List.mem_of_mem_erase hr)⟩
      have ha' : At (PTX.next (setReg t 557 v)) 93 (ldFacts L g x1 x2 v) :=
        h0.set (not_mem_factsFrom (by decide +kernel))
      cases hw : ldWord v with
      | none =>
        exact .inr ⟨by simp [succ, hv, afterLd, hw],
          dead_setp List.mem_cons_self hw ha'⟩
      | some w =>
        cases hb : scmpi .eq .b w 0 with
        | false =>
          exact .inl <| landSite (lands_ld hp hw false hb)
            (by simp [succ, hv, afterLd, hw, hb]) ha'
        | true =>
          exact .inl <| landSite (lands_ld hp hw true hb)
            (by simp [succ, hv, afterLd, hw, hb]) ha'

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

private abbrev InitLanding (L : Launch) (g : Nat) (x1 x2 : BitVec 64) (n : Fin 23) : Prop :=
  ∃ k, Seg kernel Assumptions.all L g k (initPc n + 1) (facts L g ⟨.init n, x1, x2⟩)
    (initSucc n).pc (facts L g ⟨initSucc n, x1, x2⟩)

-- Each initializer landing is checked with its own elaboration budget.
set_option hygiene false in
local macro "init_landing " name:ident "[" n:num "]" : command =>
  `(private theorem $name (hp : Pre P L m) (x1 x2 : BitVec 64) :
      InitLanding L g x1 x2 $n := by
    unfold InitLanding
    dsimp only [facts, Site.pc]
    cert_span using (startup_cert_path hp))

init_landing initLanding0 [0]
init_landing initLanding1 [1]
init_landing initLanding2 [2]
init_landing initLanding3 [3]
init_landing initLanding4 [4]
init_landing initLanding5 [5]
init_landing initLanding6 [6]
init_landing initLanding7 [7]
init_landing initLanding8 [8]
init_landing initLanding9 [9]
init_landing initLanding10 [10]
init_landing initLanding11 [11]
init_landing initLanding12 [12]
init_landing initLanding13 [13]
init_landing initLanding14 [14]
init_landing initLanding15 [15]
init_landing initLanding16 [16]
init_landing initLanding17 [17]
init_landing initLanding18 [18]
init_landing initLanding19 [19]
init_landing initLanding20 [20]
init_landing initLanding21 [21]
init_landing initLanding22 [22]

private theorem initLanding (hp : Pre P L m) (x1 x2 : BitVec 64) (n : Fin 23) :
    InitLanding L g x1 x2 n := by
  fin_cases n
  · exact initLanding0 hp x1 x2
  · exact initLanding1 hp x1 x2
  · exact initLanding2 hp x1 x2
  · exact initLanding3 hp x1 x2
  · exact initLanding4 hp x1 x2
  · exact initLanding5 hp x1 x2
  · exact initLanding6 hp x1 x2
  · exact initLanding7 hp x1 x2
  · exact initLanding8 hp x1 x2
  · exact initLanding9 hp x1 x2
  · exact initLanding10 hp x1 x2
  · exact initLanding11 hp x1 x2
  · exact initLanding12 hp x1 x2
  · exact initLanding13 hp x1 x2
  · exact initLanding14 hp x1 x2
  · exact initLanding15 hp x1 x2
  · exact initLanding16 hp x1 x2
  · exact initLanding17 hp x1 x2
  · exact initLanding18 hp x1 x2
  · exact initLanding19 hp x1 x2
  · exact initLanding20 hp x1 x2
  · exact initLanding21 hp x1 x2
  · exact initLanding22 hp x1 x2

private theorem initSiteStep (hp : Pre P L m) (x1 x2 : BitVec 64) (n : Fin 23) :
    (siteMachine L g).StepAt ⟨.init n, x1, x2⟩ where
  site := fun _ => ⟨_, init_ins n, rfl, rfl⟩
  step := by
    intro t e u ins ht _ hc hf
    have hu := Option.some.inj (init_fired hp n x1 x2 (siteAt_iff_facts.mp ht) hc hf).2
    subst u
    obtain ⟨k, hSeg⟩ := initLanding (g := g) hp x1 x2 n
    have hAt : At (PTX.next t) (initPc n + 1) (facts L g ⟨.init n, x1, x2⟩) :=
      ⟨congrArg (· + 1) ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1,
        (siteAt_iff_facts.mp ht).2.2.2.2⟩
    obtain ⟨t', hRun, hEnd⟩ := hSeg _ hAt
    have hsub : (initSucc n).sub = 0 := by
      unfold initSucc
      split <;> rfl
    exact .inl (.inr ⟨⟨initSucc n, x1, x2⟩, t', rfl, V5.Core.run_rtg hRun,
      siteAt_iff_facts.mpr ⟨hEnd.1, hEnd.2.1.trans hsub.symm, hEnd.2.2⟩, trivial⟩)

/-- Each initialization reaches the next initialization or the final fence. -/
theorem stepAt_init (hp : Pre P L m) (d : D) (hs : ∃ n, d.site = .init n) :
    (siteMachine L g).StepAt d := by
  obtain ⟨s, x1, x2⟩ := d
  obtain ⟨n, h⟩ := hs
  change s = .init n at h
  subst s
  exact initSiteStep hp x1 x2 n

/-- **The startup's first state**: from the empty state, the six local instructions of the ABI
prefix (the two parameter objects' addresses, `%ctaid.x`, `%ctaid.y`, `%tid.x` and the warpgroup
index) reach the first shuffle with the table's facts. -/
theorem start (hp : Pre P L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (siteMachine L g).Good (some (siteMachine L g).init) t := by
  let path := Paths0.path_entry_to_shfl_0
  let t : TState := (V5.Cert.execPath Assumptions.all L g path {}).getD {}
  have hr : V5.Core.run kernel Assumptions.all L g 6 {} = some t :=
    V5.Cert.runPath_generic Paths0.path_entry_to_shfl_0_ok (by rfl)
  refine ⟨t, V5.Core.run_rtg hr, siteAt_iff_facts.mpr ⟨rfl, rfl, rfl, rfl, ?_⟩, trivial⟩
  change Holds t.regs (facts L g (siteMachine L g).init)
  simp only [facts, Site.pc, liveAt, factsFrom]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · change some (w32 (truncBits 32 (.ofNat 64 (L.ctaidOf (g / L.block)).x))) =
      some (w32 (.ofNat 64 (ctaidX L g)))
    rw [truncBits_ofNat_mod]
    rfl
  · change some (w32 (truncBits 32 (.ofNat 64 (L.ctaidOf (g / L.block)).y))) =
      some (w32 (.ofNat 64 (ctaidY L g)))
    rw [truncBits_ofNat_mod]
    rfl
  · change some (w32 (truncBits 32 (.ofNat 64 (tidOf L g)))) = some (w32 (tw L g))
    rw [V5.Core.truncBits_ofNat (tidOf_lt hp g) (by decide)]
  · change some (w32 (if (truncBits 32 (.ofInt 64 7)).toNat ≥ 32 then 0 else
      truncBits 32 (truncBits 32 (.ofNat 64 (tidOf L g))) >>>
        (truncBits 32 (.ofInt 64 7)).toNat)) = some (w32 (.ofNat 64 (tidOf L g / 128)))
    rw [V5.Core.truncBits_ofNat (tidOf_lt hp g) (by decide), shr7_word _ (tidOf_lt hp g)]
  · kernel_rfl
  · kernel_rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **Every state of the startup that is not an exit obeys its step obligation.** -/
theorem stepAt_all (hp : Pre P L m) (d : D) (hx : exitOf d = none) :
    (siteMachine L g).StepAt d := by
  obtain ⟨s, x1, x2⟩ := d
  cases s with
  | sh j => exact stepAt_sh hp j x1 x2
  | elect j => exact stepAt_elect hp j x1 x2
  | init n => exact stepAt_init hp _ ⟨n, rfl⟩
  | fence => exact stepAt_tail hp _ (.inl rfl)
  | alloc => exact stepAt_alloc hp _ (.inl rfl)
  | allocSt => exact stepAt_alloc hp _ (.inr rfl)
  | ld => exact stepAt_ld hp x1 x2
  | trap => exact stepAt_trap x1 x2
  | relinq => exact stepAt_tail hp _ (.inr rfl)
  | bar => exact stepAt_bar hp _ rfl
  | enter r => simp [exitOf] at hx

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Proof.Contracts
import Kernels.RowSum.Proof.Cert
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep
import Lemmas.V5.ThreadKit
import Tactics.ExecRun

public section

/-! # `row_sum`: Pure-PCC v5.3 reflective thread layer

Steps label/site-anchored paths (`path_entry_0`..`path_entry_4`) and event sites (`code_load_0`,
`code_store_0`, `code_exit_0`) from `Proof/Cert.lean` via `pcc_run`, `SiteStep`, and `ThreadKit` —
zero raw PCs, zero raw PTX register names, zero hand-written `Instr` ASTs. -/

namespace PTX.Kernels.RowSum.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Tactics
open PTX.V5.Cert hiding At Holds

-- ExecRun quotes these names without importing their definitions.
open Lean in
local macro_rules
  | `(tactic| simp only [$lemmas,*]) => do
    let resolve : Syntax → Option Syntax
      | term@(.ident _ _ name []) =>
        if name.hasMacroScopes &&
            [`PTX.Proof.b32, `PTX.Proof.b64].contains name.eraseMacroScopes then
          some (mkIdentFrom term name.eraseMacroScopes)
        else none
      | _ => none
    let args := lemmas.elemsAndSeps
    unless args.any (fun arg => (arg.find? (resolve · |>.isSome)).isSome) do
      Macro.throwUnsupported
    let resolved := ⟨args.map (Syntax.replaceM (m := Id) resolve)⟩
    `(tactic| simp only [$resolved,*])

noncomputable section

local notation "Prod" => [Assumptions.idealAdd]

/-- Semantic register IDs for the thread's row index and loop down-counter. -/
private abbrev reg_row : Nat := 5
private abbrev reg_cnt : Nat := 12

private inductive Site | load (i : Nat) (a : Value) | store (i : Nat) (a : Value) | exit

private def Site.pc : Site → Nat
  | .load _ _ => pc_load_0 | .store _ _ => pc_store_0 | .exit => pc_exit_0

/-- Down-counter after `i` increments of `-K`, modulo `2^32`. -/
private def cnt (K i : Nat) : Nat := (2 ^ 32 + i - K) % 2 ^ 32

private def facts (A B K g : Nat) : Site → List (Nat × Value)
  | .load i a =>
    [(reg_row, b32 g), (reg_cnt, b32 (cnt K i)), (reg_store_0_val, a),
     (reg_param_1, b64 B), (reg_load_0_addr, b64 (A + 4 * (K * g + i)))]
  | .store _ a => [(reg_store_0_val, a), (reg_store_0_addr, b64 (B + 4 * g))]
  | .exit => []

private theorem readEReal_erealValue_coe (r : ℝ) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 (r : EReal)) =
      some (.ok (r : EReal)) := by
  have h : Assumption.erealValue .f32 (r : EReal) = .float .f32 r := by
    unfold Assumption.erealValue
    rw [ite_eq_right (EReal.coe_ne_top r), ite_eq_right (EReal.coe_ne_bot r)]
    simp
  rw [h]; simp [Assumption.readEReal, pure, Except.pure]

private theorem readEReal_erealValue_top :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 ⊤) = some (.ok ⊤) := by
  have h : Assumption.erealValue .f32 ⊤ =
      .bits 32 (BitVec.ofNat 64 (FloatFmt.f32.layout.infPattern false)) := by
    unfold Assumption.erealValue; rw [ite_eq_left rfl]; rfl
  rw [h]
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64
      (FloatFmt.f32.layout.infPattern false))) = .ok (.inf false) := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .f32)
      (n := FloatFmt.f32.layout.infPattern false) (x := .inf false) (by decide)
      (FloatFmt.decode_infPattern .f32 (by decide) false)
  simp only [Assumption.readEReal, hc]; rfl

private theorem readEReal_erealValue_bot :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 ⊥) = some (.ok ⊥) := by
  have h : Assumption.erealValue .f32 ⊥ =
      .bits 32 (BitVec.ofNat 64 (FloatFmt.f32.layout.infPattern true)) := by
    unfold Assumption.erealValue; rw [ite_eq_right (by simp), ite_eq_left rfl]; rfl
  rw [h]
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64
      (FloatFmt.f32.layout.infPattern true))) = .ok (.inf true) := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .f32)
      (n := FloatFmt.f32.layout.infPattern true) (x := .inf true) (by decide)
      (FloatFmt.decode_infPattern .f32 (by decide) true)
  simp only [Assumption.readEReal, hc]; rfl

private theorem readEReal_erealValue (r : EReal) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 r) = some (.ok r) := by
  rcases r with _ | _ | r
  · exact readEReal_erealValue_bot
  · exact readEReal_erealValue_top
  · exact readEReal_erealValue_coe r

private theorem erealValue_bytes (r : EReal) : (Assumption.erealValue .f32 r).bytes = 4 := by
  unfold Assumption.erealValue; split_ifs <;> rfl

private theorem valFloat_fl (y : ℝ) : valFloat .f32 (fl y) = .ok y := rfl

private theorem valFloat_z0 : valFloat .f32 (b32 0) = .ok 0 := PTX.V5.Core.valFloat_z0

private def AccOk (a : Value) : Prop :=
  a.bytes = 4 ∧ ∃ r : EReal, Assumption.readEReal .f32 a = some (.ok r)

private theorem accOk_z0 : AccOk (b32 0) := ⟨rfl, 0, readEReal_of_valFloat valFloat_z0⟩

private def addAcc (a v : Value) : Option Value :=
  match Assumption.readEReal .f32 a, Assumption.readEReal .f32 v with
  | some (.ok xr), some (.ok y) => (Assumption.addEReal xr y).map (Assumption.erealValue .f32)
  | _, _ => none

private def next (K : Nat) : Site → Event → Option (Option Site)
  | .load i a, e => match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => (addAcc a v).map fun a' =>
        some (if i + 1 < K then .load (i + 1) a' else .store (i + 1) a')
      | .error _ => none
    | _ => none
  | .store _ _, e => match e.kind with | .wr .. => some (some .exit) | _ => none
  | .exit, _ => none

private def Inv (M K g : Nat) : Site → Prop
  | .load i a => AccOk a ∧ i < K ∧ g < M
  | .store i a => AccOk a ∧ i = K ∧ g < M
  | .exit => True

private def code (L : Launch) (A B M K g : Nat) : Code kernel Prod L g where
  D := Site
  init := if M ≤ g then .exit else if K = 0 then .store 0 (b32 0) else .load 0 (b32 0)
  pc := Site.pc
  facts := facts A B K g
  inv := Inv M K g
  next := next K

variable {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0} {g : Nat}

private theorem trunc64_idem (y : BitVec 64) : truncBits 64 y = y :=
  BitVec.eq_of_toNat_eq (by simp [truncBits, Nat.mod_eq_of_lt y.isLt])

private theorem execLocalA_int {t : TState} {i : IntInstr} :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem execLocalA_move {t : TState} {m : MoveInstr} :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem execLocalA_mem {t : TState} {m : MemAccess} :
    execLocalA Prod L g t (.mem m) = execLocal L g t (.mem m) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem execLocalA_addr {t : TState} {a : AddrInstr} :
    execLocalA Prod L g t (.addr a) = execLocal L g t (.addr a) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem execLocalA_bra {t : TState} {target : Nat} {u : Bool} :
    execLocalA Prod L g t (.bra target u) = execLocal L g t (.bra target u) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem row_le (hgM : g < M) {i : Nat} (hi : i ≤ K) : K * g + i ≤ M * K := by
  have := Nat.mul_le_mul_left K (show g + 1 ≤ M by omega)
  rw [Nat.mul_succ] at this; rw [Nat.mul_comm M]; omega

private theorem good_rebuild {i : Nat} :
    rebuild 3 (good x K g i) = .ok (fl (x (K * g + i))) :=
  rebuild_scalar (by show 0 < 4; decide) rfl

private theorem valFloat_accV (i : Nat) : valFloat .f32 (accV x K g i) = .ok (S K x g i) := by
  unfold accV
  split_ifs with h
  · subst h; rw [show Value.bits 32 (BitVec.ofNat 64 0) = b32 0 from rfl, valFloat_z0]; simp [S]
  · rfl

private theorem start (hpre : Pre L A B M K x mem0) (hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel Prod L g) {} t ∧
      At t (code L A B M K g).init.pc (facts A B K g (code L A B M K g).init) := by
  obtain ⟨hs3, hs2, hs1, -⟩ := sregValue_oneDim hpre.oneDimLaunch.1 g
  have hg32 : g < 2 ^ 32 := by have := hpre.threads32; omega
  have hM32 := hpre.m32; have hK32 := hpre.k32
  have hmad : truncBits 32 (truncBits 32 (BitVec.ofNat 64 (g / L.block)) *
      truncBits 32 (BitVec.ofNat 64 L.block) + truncBits 32 (BitVec.ofNat 64 (g % L.block))) =
      BitVec.ofNat 64 g := by rw [trunc_mad, Nat.div_add_mod' g L.block, Nat.mod_eq_of_lt hg32]
  have hcmpM : decide ((truncBits 32 (BitVec.ofNat 64 M)).toNat ≤
      (truncBits 32 (BitVec.ofNat 64 g)).toNat) = decide (M ≤ g) := by
    rw [truncBits_ofNat hg32 (by decide), truncBits_ofNat hM32 (by decide)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show g < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show M < 2 ^ 64 by omega)]
  have hcmpK : decide ((truncBits 32 (BitVec.ofNat 64 K)).toNat =
      (truncBits 32 (BitVec.ofInt 64 0)).toNat) = decide (K = 0) := by
    rw [truncBits_ofNat hK32 (by decide)]
    have h0 : (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 := by decide
    rw [h0]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega)]
  by_cases hM : M ≤ g
  · have hdecM : decide (M ≤ g) = true := decide_eq_true hM
    have ⟨t', hev, hAt⟩ : ∃ t', execPath Prod L g path_entry_0 {} = some t' ∧
        At t' pc_exit_0 (facts A B K g .exit) :=
      ⟨_, by pcc_run [execLocalA_int, execLocalA_move, execLocalA_mem, execLocalA_addr,
        execLocalA_bra, hpre.param0, hpre.param1, hpre.param2, hpre.param3,
        hs1, hs2, hs3, hmad, hcmpM, hdecM, trunc64_idem], rfl, rfl, rfl, rfl, trivial⟩
    have hrun := runPath_generic path_entry_0_ok hev
    exact ⟨t', V5.Core.run_rtg hrun, by simpa [code, hM] using (show At t' Site.exit.pc _ from hAt)⟩
  · have hdecM : decide (M ≤ g) = false := decide_eq_false hM
    by_cases hK0 : K = 0
    · have hdecK : decide (K = 0) = true := decide_eq_true hK0
      have hrB := hpre.rangeB
      have h4 : (truncBits 32 (4#64 : BitVec 64)).toNat = 4 := by decide
      have ⟨t', hev, hAt⟩ : ∃ t',
          execPath Prod L g (path_entry_0 ++ path_entry_1 ++ path_entry_4) {} = some t' ∧
          At t' pc_store_0 (facts A B K g (.store 0 (b32 0))) := by
        refine ⟨_, by pcc_run [execLocalA_int, execLocalA_move, execLocalA_mem, execLocalA_addr,
          execLocalA_bra, hpre.param0, hpre.param1, hpre.param2, hpre.param3,
          hs1, hs2, hs3, hmad, hcmpM, hdecM, Nat.cast_inj, hcmpK, hdecK, trunc64_idem],
          rfl, rfl, rfl, rfl, ?_⟩
        simp [facts, Holds, reg_store_0_val, reg_store_0_addr, b32, b64,
          truncBits_ofNat hg32 (by decide)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4,
          Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega)]; omega
      have hok := checkCodeTable_append (checkCodeTable_append path_entry_0_ok path_entry_1_ok)
        path_entry_4_ok
      have hrun := runPath_generic hok hev
      exact ⟨t', V5.Core.run_rtg hrun,
        by simpa [code, hM, hK0] using (show At t' (Site.store 0 (b32 0)).pc _ from hAt)⟩
    · have hdecK : decide (K = 0) = false := decide_eq_false hK0
      have hrA := hpre.rangeA
      have hrow : K * g < M * K := by
        have := row_le (M := M) (K := K) (g := g) (by omega) (show 1 ≤ K by omega); omega
      have h2 : (truncBits 32 (2#64 : BitVec 64)).toNat = 2 := by decide
      have ⟨t', hev, hAt⟩ : ∃ t',
          execPath Prod L g (path_entry_0 ++ path_entry_1 ++ path_entry_2) {} = some t' ∧
          At t' pc_load_0 (facts A B K g (.load 0 (b32 0))) := by
        refine ⟨_, by pcc_run [execLocalA_int, execLocalA_move, execLocalA_mem, execLocalA_addr,
          execLocalA_bra, hpre.param0, hpre.param1, hpre.param2, hpre.param3,
          hs1, hs2, hs3, hmad, hcmpM, hdecM, Nat.cast_inj, hcmpK, hdecK, trunc64_idem],
          rfl, rfl, rfl, rfl, ?_⟩
        simp [facts, Holds, reg_row, reg_cnt, reg_store_0_val, reg_param_1, reg_load_0_addr,
          b32, b64, truncBits_ofNat hg32 (by decide), truncBits_ofNat hK32 (by decide)]
        refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
        · simp only [cnt, truncBits, BitVec.toNat_neg, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega)]; omega
        · have h64 : ¬ (64 ≤ 2) := by decide
          simp only [BitVec.toNat_add, h2, h64, ↓reduceIte, BitVec.toNat_shiftLeft,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show K < 18446744073709551616 by omega),
            Nat.mod_eq_of_lt (show g < 18446744073709551616 by omega),
            Nat.mod_eq_of_lt (show K * g < 2 ^ 64 by omega), Nat.shiftLeft_eq]
          have : K * g * 2 ^ 2 = 4 * (K * g) := by omega
          rw [this, Nat.mod_eq_of_lt (show 4 * (K * g) < 2 ^ 64 by omega)]
      have hok := checkCodeTable_append (checkCodeTable_append path_entry_0_ok path_entry_1_ok)
        path_entry_2_ok
      have hrun := runPath_generic hok hev
      exact ⟨t', V5.Core.run_rtg hrun,
        by simpa [code, hM, hK0] using (show At t' (Site.load 0 (b32 0)).pc _ from hAt)⟩

private def SiteStep (A B K g : Nat) (t : TState) (e : Event) (o : Option TState) : Site → Prop
  | .load i _ => ∃ bs, e = ⟨pc_load_0, .rd (accA A K g i) bs⟩ ∧
      o = some (afterLoad t [reg_load_0_dst] bs)
  | .store _ a => e = ⟨pc_store_0, .wr (accB B g) a.toBytes⟩ ∧
      o = some (afterStore t [.reg reg_store_0_val])
  | .exit => e = ⟨pc_exit_0, .exit⟩ ∧ o = none

private theorem site_step (hpre : Pre L A B M K x mem0) {s : Site} {t : TState} {e : Event}
    {o : Option TState} {ins : Instr} (hat : (code L A B M K g).AtD s t)
    (hinv : Inv M K g s) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) : SiteStep A B K g t e o s := by
  have hrA := hpre.rangeA; have haA := hpre.alignA
  have hrB := hpre.rangeB; have haB := hpre.alignB
  cases s with
  | load i a =>
    obtain ⟨-, hi, hgM⟩ := hinv
    have hrow := row_le hgM (show i + 1 ≤ K by omega)
    exact site_load_global hc code_load_0 (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.2.2.2.2.1) (ha := by omega)
      (hal := by show (A + 4 * (K * g + i)) % 4 = 0; omega) (hf := hf)
  | store i a =>
    obtain ⟨hab, -, hgM⟩ := hinv
    rcases site_store_global hc code_store_0 (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.2.1) (ha := by omega)
      (hal := by show (B + 4 * g) % 4 = 0; omega) (hv := hat.2.2.2.2.1)
      (hf := hf) with ⟨v', hsv, rfl, ho⟩ | ⟨f, hsv, -, -⟩
    · rw [storeValue_of_bytes (by exact hab.1)] at hsv; cases hsv; exact ⟨rfl, ho⟩
    · exact absurd hab.1 (storeValue_error_bytes hsv)
  | exit => exact site_ret hc code_exit_0 hf

private def SiteEvent (A B K g : Nat) : Site → Event → Prop
  | .load i _, e => ∃ bs, e = ⟨pc_load_0, .rd (accA A K g i) bs⟩
  | .store _ a, e => e = ⟨pc_store_0, .wr (accB B g) a.toBytes⟩
  | .exit, e => e = ⟨pc_exit_0, .exit⟩

private theorem site_event (hpre : Pre L A B M K x mem0) {s : Site} {t : TState} {e : Event}
    {o : Option TState} {ins : Instr} (hat : (code L A B M K g).AtD s t)
    (hinv : Inv M K g s) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) : SiteEvent A B K g s e := by
  have hs := site_step hpre hat hinv hc hf
  cases s with
  | load _ _ => obtain ⟨bs, rfl, -⟩ := hs; exact ⟨bs, rfl⟩
  | store _ _ => exact hs.1
  | exit => exact hs.1

/-! ### The loop's `add.f32`: Core `noRule` on decline, ideal rule on valid operands -/

private theorem code_fadd :
    kernel.code[pc_path_load_0_branch]? =
      some ⟨none, fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)⟩ :=
  codeTable_at path_entry_3_ok (i := 0) rfl

private theorem core_fadd_faults {t : TState} {va vb : Value}
    (ha : t.regs reg_store_0_val = some va) (hb : t.regs reg_load_0_dst = some vb) :
    ∃ f, execLocal L g t
      (fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)) = .error f := by
  cases hfa : classify .f32 va with
  | error e =>
    exact ⟨e, by simp [execLocal, Op.rule, execFloat, FloatInstr.rule, readValue, readReg, ty1,
      floatLane, boolCombine, hfa, ha, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
      pure, Except.pure]⟩
  | ok fa =>
    cases hfb : classify .f32 vb with
    | error e =>
      exact ⟨e, by simp [execLocal, Op.rule, execFloat, FloatInstr.rule, readValue, readReg, ty1,
        floatLane, boolCombine, hfa, hfb, ha, hb, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind, pure, Except.pure]⟩
    | ok fb =>
      exact ⟨.noRule, by simp [execLocal, Op.rule, execFloat, FloatInstr.rule, FloatInstr.lane,
        FloatInstr.ieee, FloatInstr.arith, readValue, readReg, ty1, floatLane, boolCombine, hfa,
        hfb, ha, hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]⟩

private theorem exec_fadd_decline {t : TState} {va vb : Value}
    (ha : t.regs reg_store_0_val = some va) (hb : t.regs reg_load_0_dst = some vb)
    (hn : Assumption.execIdealFloat L g t
      (fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)) = none) :
    ∃ f, execLocalA Prod L g t
      (fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)) = .error f := by
  obtain ⟨f, hf⟩ := core_fadd_faults (L := L) (g := g) ha hb
  refine ⟨f, ?_⟩
  rw [execLocalA_noSegment (A := Prod) (by simp [Assumptions.idealAdd, Assumption.idealReal]),
    execLocalRule_of_none (A := Prod) (by
      intro a' ha'; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'; subst ha'
      simp only [Assumptions.idealAdd, Assumption.idealReal]
      show (if Assumption.FloatForm.add .f32 ∈ [Assumption.FloatForm.add .f32] then
        Assumption.execIdealFloat L g t _ else none) = none
      rw [ite_eq_left (by simp), hn])]
  exact hf

private theorem out_fadd_dead {t : TState} {va vb : Value}
    (hpc : t.pc = pc_path_load_0_branch) (hf0 : t.fault = none)
    (ha : t.regs reg_store_0_val = some va) (hb : t.regs reg_load_0_dst = some vb)
    (hbad : addAcc va vb = none) :
    ∃ f, out kernel Prod L g t = .ev (.ub f) := by
  have hc : kernel.code[t.pc]? =
      some ⟨none, fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)⟩ := by
    rw [hpc]; exact code_fadd
  have hI : Assumption.IdealFor Prod (.add .f32) := by
    simp only [Assumptions.idealAdd]; exact Assumption.idealFor_head (by simp)
  unfold addAcc at hbad
  cases hra : Assumption.readEReal .f32 va with
  | none =>
    have hn : Assumption.execIdealFloat L g t
        (fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)) = none := by
      simp [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg ha, hra]
    obtain ⟨f, hfl⟩ := exec_fadd_decline (L := L) (g := g) ha hb hn
    exact ⟨f, out_ub hf0 hc rfl rfl hfl⟩
  | some ea =>
    cases ea with
    | error f =>
      obtain ⟨f', hfl⟩ := exec_fadd_error (A := Prod) hI ha hb (Or.inl ⟨f, hra⟩)
      exact ⟨f', out_ub hf0 hc rfl rfl hfl⟩
    | ok xr =>
      cases hrb : Assumption.readEReal .f32 vb with
      | none =>
        have hn : Assumption.execIdealFloat L g t
            (fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)) = none := by
          simp [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg ha,
            readERealOpnd_reg hb, hra, hrb]
        obtain ⟨f, hfl⟩ := exec_fadd_decline (L := L) (g := g) ha hb hn
        exact ⟨f, out_ub hf0 hc rfl rfl hfl⟩
      | some eb =>
        cases eb with
        | error f =>
          obtain ⟨f', hfl⟩ := exec_fadd_error (A := Prod) hI ha hb (Or.inr ⟨⟨xr, hra⟩, f, hrb⟩)
          exact ⟨f', out_ub hf0 hc rfl rfl hfl⟩
        | ok y =>
          cases hsum : Assumption.addEReal xr y with
          | some r' => simp [hra, hrb, hsum] at hbad
          | none =>
            have hn : Assumption.execIdealFloat L g t
                (fadd .f32 reg_store_0_val (.reg reg_store_0_val)
                  (.reg reg_load_0_dst)) = none := by
              simp [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg ha,
                readERealOpnd_reg hb, hra, hrb, hsum]
            obtain ⟨f, hfl⟩ := exec_fadd_decline (L := L) (g := g) ha hb hn
            exact ⟨f, out_ub hf0 hc rfl rfl hfl⟩

private theorem exec_fadd_ideal {t : TState} {va vb : Value} {xr y r' : EReal}
    (ha : t.regs reg_store_0_val = some va) (hb : t.regs reg_load_0_dst = some vb)
    (hra : Assumption.readEReal .f32 va = some (.ok xr))
    (hrb : Assumption.readEReal .f32 vb = some (.ok y))
    (hsum : Assumption.addEReal xr y = some r') :
    execLocalA Prod L g t
      (fadd .f32 reg_store_0_val (.reg reg_store_0_val) (.reg reg_load_0_dst)) =
      .ok (PTX.next (setReg t reg_store_0_val (Assumption.erealValue .f32 r'))) := by
  refine Assumption.execLocalA_idealReal (name := "row-sum-ideal-add")
    (s := { float := [.add .f32] }) (A' := []) (f := .add .f32) rfl (by simp) (by seg_free) ?_
  simp only [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg ha,
    readERealOpnd_reg hb, hra, hrb, hsum, pure, Except.pure]; rfl

private theorem sound (hpre : Pre L A B M K x mem0) (hg : g < L.threads) :
    (code L A B M K g).Sound where
  start := by
    obtain ⟨t, hr, ht⟩ := start hpre hg
    refine ⟨t, hr, ht, ?_⟩
    simp only [code]; split_ifs with h1 h2
    · trivial
    · exact ⟨accOk_z0, h2.symm, by omega⟩
    · exact ⟨accOk_z0, by omega, by omega⟩
  steps := fun s =>
    ⟨fun _ => match s with
      | .load _ _ => checkSitesLinear_unguarded_at siteCert_ok (i := 0) rfl rfl _
      | .store _ _ => checkSitesLinear_unguarded_at siteCert_ok (i := 1) rfl rfl _
      | .exit => checkSitesLinear_unguarded_at siteCert_ok (i := 2) rfl rfl _,
    fun {t e u} ins h hinv hc hf => by
      have hs := site_step hpre h hinv hc hf
      cases s with
      | load i a =>
        obtain ⟨bs, rfl, ho⟩ := hs; cases ho
        obtain ⟨-, hi, hgM⟩ := hinv
        cases hv : rebuild 3 bs with
        | error f =>
          exact .inr ⟨by simp [code, next, hv],
            Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
        | ok v =>
          rw [afterLoad_ok h.2.1 h.2.2.1 hv]
          have hrow_r : t.regs reg_row = some (b32 g) := h.2.2.2.2.1
          have hcnt_r : t.regs reg_cnt = some (b32 (cnt K i)) := h.2.2.2.2.2.1
          have hval_r : t.regs reg_store_0_val = some a := h.2.2.2.2.2.2.1
          have hB_r : t.regs reg_param_1 = some (b64 B) := h.2.2.2.2.2.2.2.1
          have hA_r : t.regs reg_load_0_addr = some (b64 (A + 4 * (K * g + i))) :=
            h.2.2.2.2.2.2.2.2.1
          have ht1 : { setReg t reg_load_0_dst v with pc := t.pc + 1, sub := 0, acc := [] } =
              ⟨pc_path_load_0_branch, toRegsOver [(reg_load_0_dst, v)] t.regs,
                t.cf, 0, [], none⟩ := by
            rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
            have hpc : pc = pc_load_0 := h.1; have hf0 : fault = none := h.2.2.2.1
            subst hpc hf0; rw [setReg_over]
          rw [ht1]
          cases hadd : addAcc a v with
          | none =>
            obtain ⟨f, hub⟩ := out_fadd_dead (L := L) (g := g)
              (t := ⟨pc_path_load_0_branch, toRegsOver [(reg_load_0_dst, v)] t.regs,
                t.cf, 0, [], none⟩) rfl rfl
              (by simpa [reduceToRegsOver] using hval_r) (by simp) hadd
            exact .inr ⟨by simp [code, next, hv, hadd], Machine.dead_of_ub hub⟩
          | some a' =>
            have hadd' := hadd; unfold addAcc at hadd'
            split at hadd' <;> try cases hadd'
            rename_i xr y hra hrb
            obtain ⟨r', hsum, rfl⟩ := Option.map_eq_some_iff.mp hadd'
            have hacc' : AccOk (Assumption.erealValue .f32 r') :=
              ⟨erealValue_bytes r', r', readEReal_erealValue r'⟩
            have hK32 := hpre.k32
            have hcnt_step :
                truncBits 32 (truncBits 32 (BitVec.ofNat 64 (cnt K i)) +
                  truncBits 32 (BitVec.ofInt 64 1)) = BitVec.ofNat 64 (cnt K (i + 1)) := by
              apply BitVec.eq_of_toNat_eq
              have h1 : (BitVec.ofInt 64 1).toNat = 1 := by decide
              simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, h1, cnt]
              omega
            have hne_cast : ∀ a b : Nat, ((a : Int) ≠ (b : Int)) ↔ (a ≠ b) := fun _ _ => by simp
            have hcnt_ne : decide ((truncBits 32 (BitVec.ofNat 64 (cnt K (i + 1)))).toNat ≠
                (truncBits 32 (BitVec.ofInt 64 0)).toNat) = decide (i + 1 < K) := by
              have h0 : (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 := by decide
              rw [h0, truncBits_ofNat (show cnt K (i + 1) < 2 ^ 32 by simp [cnt]; omega)
                (by decide)]
              simp only [ne_eq, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (show cnt K (i + 1) < 2 ^ 64 by simp [cnt]; omega),
                decide_eq_decide]
              simp only [cnt]; omega
            have hfadd := exec_fadd_ideal (L := L) (g := g)
              (t := ⟨pc_path_load_0_branch, toRegsOver [(reg_load_0_dst, v)] t.regs,
                t.cf, 0, [], none⟩)
              (by simpa [reduceToRegsOver] using hval_r) (by simp)
              hra hrb hsum
            have hfadd' : execLocalA Prod L g
                ⟨pc_path_load_0_branch, toRegsOver [(reg_load_0_dst, v)] t.regs,
                  t.cf, 0, [], none⟩
                (path_entry_3[0].2.op) =
                .ok ⟨pc_path_load_0_branch + 1,
                  toRegsOver [(reg_load_0_dst, v),
                    (reg_store_0_val, Assumption.erealValue .f32 r')] t.regs,
                  t.cf, 0, [], none⟩ := by
              simpa [path_entry_3, PTX.next, setReg_mk_toRegsOver, reduceInsReg] using hfadd
            have h4_64 : (4#64 : BitVec 64).toNat = 4 := by decide
            by_cases hlt : i + 1 < K
            · have hdec : decide (i + 1 < K) = true := decide_eq_true hlt
              have hrA := hpre.rangeA; have hrow := row_le hgM (show i + 1 ≤ K by omega)
              have ⟨t', hev, hAt'⟩ : ∃ t', execPath Prod L g path_entry_3
                  ⟨pc_path_load_0_branch, toRegsOver [(reg_load_0_dst, v)] t.regs,
                    t.cf, 0, [], none⟩ = some t' ∧
                  At t' pc_load_0 (facts A B K g (.load (i + 1) (Assumption.erealValue .f32 r')))
                  := by
                refine ⟨_, execPath_step rfl (execInstr_unguarded rfl rfl hfadd') (by
                  pcc_run [execLocalA_int, execLocalA_move, execLocalA_mem, execLocalA_addr,
                    execLocalA_bra, hcnt_r, hA_r, hcnt_step, hne_cast, hcnt_ne, hdec,
                    trunc64_idem]), rfl, rfl, rfl, rfl, ?_⟩
                simp [facts, Holds, reg_row, reg_cnt, reg_store_0_val, reg_param_1, reg_load_0_addr,
                  hrow_r, hB_r, b32, b64]
                refine ⟨rfl, BitVec.eq_of_toNat_eq ?_⟩
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4_64,
                  Nat.mod_eq_of_lt (show A + 4 * (K * g + i) < 2 ^ 64 by omega)]; omega
              have hrun := runPath_generic path_entry_3_ok hev
              exact .inl (.inr ⟨.load (i + 1) (Assumption.erealValue .f32 r'), t',
                by simp [code, next, hv, hadd, hlt], V5.Core.run_rtg hrun, hAt', ⟨hacc', hlt, hgM⟩⟩)
            · have hdec : decide (i + 1 < K) = false := decide_eq_false hlt
              have hg32 : g < 2 ^ 32 := by have := hpre.threads32; omega
              have hrB := hpre.rangeB
              have h4_32 : (truncBits 32 (4#64 : BitVec 64)).toNat = 4 := by decide
              have ⟨t', hev, hAt'⟩ : ∃ t',
                  execPath Prod L g (path_entry_3 ++ path_entry_4)
                    ⟨pc_path_load_0_branch, toRegsOver [(reg_load_0_dst, v)] t.regs,
                      t.cf, 0, [], none⟩ = some t' ∧
                  At t' pc_store_0
                    (facts A B K g (.store (i + 1) (Assumption.erealValue .f32 r'))) := by
                refine ⟨_, execPath_step rfl (execInstr_unguarded rfl rfl hfadd') (by
                  pcc_run [execLocalA_int, execLocalA_move, execLocalA_mem, execLocalA_addr,
                    execLocalA_bra, hcnt_r, hA_r, hB_r, hrow_r, hcnt_step, hne_cast, hcnt_ne,
                    hdec, trunc64_idem]), rfl, rfl, rfl, rfl, ?_⟩
                simp [facts, Holds, reg_store_0_val, reg_store_0_addr, b64,
                  truncBits_ofNat hg32 (by decide)]
                refine ⟨rfl, BitVec.eq_of_toNat_eq ?_⟩
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4_32,
                  Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega)]; omega
              have hrun :=
                runPath_generic (checkCodeTable_append path_entry_3_ok path_entry_4_ok) hev
              exact .inl (.inr ⟨.store (i + 1) (Assumption.erealValue .f32 r'), t',
                by simp [code, next, hv, hadd, hlt], V5.Core.run_rtg hrun, hAt',
                ⟨hacc', by omega, hgM⟩⟩)
      | store i a =>
        obtain ⟨rfl, ho⟩ := hs; cases ho
        exact .inl (.inr ⟨.exit, _, by simp [code, next], .refl,
          ⟨by simp [afterStore, h.2.1, h.1]; rfl, by simp [afterStore, h.2.1]; rfl,
            h.2.2.1, h.2.2.2.1, trivial⟩, trivial⟩)
      | exit => exact absurd hf (site_ret_succ hc code_exit_0)⟩

private def Along (A B M K : Nat) (x : Nat → ℝ) (g : Nat) : Site → List Event → Prop
  | .load i a, pre =>
    g < M ∧ i < K ∧ i = pre.length ∧
    ((∀ j < i, ∀ pc bs, pre[j]? = some ⟨pc, .rd (accA A K g j) bs⟩ → bs = good x K g j) →
      a = accV x K g i)
  | .store i a, pre =>
    g < M ∧ i = K ∧ i = pre.length ∧
    ((∀ j < K, ∀ pc bs, pre[j]? = some ⟨pc, .rd (accA A K g j) bs⟩ → bs = good x K g j) →
      a = accV x K g K)
  | .exit, pre =>
    g < M → ∃ pc bs, pre[K]? = some ⟨pc, .wr (accB B g) bs⟩

private theorem along {X : Execution} (hpre : Pre L A B M K x mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) :
    ∀ k s, Frame.stateAt (code L A B M K) X g k = some (some s) →
      Along A B M K x g s ((X.tr g).take k) := by
  refine Code.run_inv (sound hpre hg)
    (Frame.trace (C := code L A B M K) (fun _ h => sound hpre h) hX hg) (Along A B M K x g) ?_ ?_
  · simp only [code]; split_ifs with h1 h2
    · exact fun h => absurd h (by omega)
    · exact ⟨by omega, h2.symm, rfl, fun _ => by simp [accV, b32, h2]⟩
    · exact ⟨by omega, by omega, rfl, fun _ => by simp [accV, b32]⟩
  · intro s s' pre e t ins o hJ hat hinv hc hf hn
    have hev := site_event hpre hat hinv hc hf
    cases s with
    | load i a =>
      obtain ⟨hgM, hi, hlen, hacc⟩ := hJ
      obtain ⟨bs, rfl⟩ := hev; simp only [code, next] at hn
      cases hv : rebuild 3 bs with
      | error _ => simp [hv] at hn
      | ok v =>
        cases hadd : addAcc a v with
        | none => simp [hv, hadd] at hn
        | some a' =>
          simp only [hv, hadd, Option.map_some, Option.some.injEq] at hn; cases hn
          have hval' : (∀ j < i + 1, ∀ pc bs',
              (pre ++ [⟨pc_load_0, .rd (accA A K g i) bs⟩])[j]? =
                some ⟨pc, .rd (accA A K g j) bs'⟩ →
              bs' = good x K g j) → a' = accV x K g (i + 1) := by
            intro hgood
            have ha_eq : a = accV x K g i := hacc fun j hj pc bs' hget =>
              hgood j (by omega) pc bs' (by
                rw [List.getElem?_append_left (by omega)]; exact hget)
            have hbs : bs = good x K g i := hgood i (by omega) pc_load_0 bs (by
              rw [List.getElem?_append_right (by omega), show i - pre.length = 0 by omega]; rfl)
            have hv_eq : v = fl (x (K * g + i)) := by
              rw [hbs, good_rebuild] at hv; exact (Except.ok.inj hv).symm
            have hadd' := hadd; unfold addAcc at hadd'
            rw [ha_eq, hv_eq, readEReal_of_valFloat (valFloat_accV i),
              readEReal_of_valFloat (valFloat_fl _)] at hadd'
            have hsum : Assumption.addEReal (S K x g i : EReal) ((x (K * g + i) : ℝ) : EReal) =
                some ((S K x g i + x (K * g + i) : ℝ) : EReal) := by
              rw [Assumption.addEReal, ite_eq_right (by simp)]; push_cast; rfl
            dsimp only at hadd'; rw [hsum] at hadd'; cases hadd'
            unfold Assumption.erealValue
            rw [ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _),
              EReal.toReal_coe]
            simp only [accV, Nat.succ_ne_zero, ↓reduceIte, S, Finset.sum_range_succ]
          split_ifs with hlt
          · exact ⟨hgM, hlt, by simp [hlen], hval'⟩
          · have hiK : i + 1 = K := by omega
            exact ⟨hgM, hiK, by simp [hlen], fun hgood => by
              simpa [hiK] using hval' (by simpa [hiK] using hgood)⟩
    | store i a =>
      obtain ⟨hgM, rfl, hlen, -⟩ := hJ
      subst hev; simp only [code, next] at hn; cases hn
      intro _
      exact ⟨pc_store_0, a.toBytes, by
        rw [List.getElem?_append_right (by omega), show i - pre.length = 0 by omega]; rfl⟩
    | exit => simp [code, next] at hn

private theorem next_ne (s : Site) (e : Event) : next K s e ≠ some none := by
  cases s <;> simp only [next] <;> (repeat' split) <;> simp

private theorem tracked {X : Execution} : Frame.Tracked (code L A B M K) X :=
  Frame.tracked_of_next fun _ s e => next_ne s e

private def Expect (x : Nat → ℝ) (K g : Nat) : Site → Event → Prop
  | .load i _, e => ∀ a bs, e.kind = .rd a bs → bs = good x K g i
  | _, _ => True

private def frag (L : Launch) (A B M K : Nat) (x : Nat → ℝ) (g : Nat) :
    Fragment kernel Prod L g :=
  ⟨code L A B M K g, SiteEvent A B K g, fun _ => .any, fun _ => True, Expect x K g⟩

private theorem frag_ok (hpre : Pre L A B M K x mem0) (hg : g < L.threads) :
    (frag L A B M K x g).Ok :=
  frag_ok_of_always_tracked (sound hpre hg)
    (fun hat hinv hc hf => site_event hpre hat hinv hc hf) next_ne
    (fun {s e} hinv _ hE hev => by
      cases s with
      | load i a =>
        obtain ⟨bs, rfl⟩ := hev; have hbs := hE _ bs rfl; subst hbs
        obtain ⟨⟨-, r, hr⟩, -, -⟩ := hinv
        have hne : addAcc a (fl (x (K * g + i))) ≠ none := by
          rw [addAcc, hr, readEReal_of_valFloat (valFloat_fl _)]
          rcases r with _ | _ | r <;> simp [Assumption.addEReal]
        simp only [code, next, good_rebuild]
        cases hadd : addAcc a (fl (x (K * g + i))) with
        | none => exact absurd hadd hne
        | some a' => simp
      | store _ _ => subst hev; simp [code, next]
      | exit => subst hev; simp [code, next, Ends])
    (fun {s e} _ _ hev f => by
      cases s with
      | load _ _ => obtain ⟨_, rfl⟩ := hev; simp
      | store _ _ => subst hev; simp
      | exit => subst hev; simp)

private theorem take_get {es : List Event} {k j : Nat} {r : Event}
    (h : (es.take k)[j]? = some r) : es[j]? = some r := by
  rw [List.getElem?_take] at h; split_ifs at h; exact h

private theorem threadFacts {X : Execution} (hpre : Pre L A B M K x mem0)
    (hX : Consistent L kernel Prod mem0 X) : ThreadFacts L A B M K x X :=
  have ev_at := fun {g k e} (he : X.get (g, k) = some e) =>
    event_at_of_along (fun _ h => sound hpre h) tracked (fun _ h => along hpre hX h)
      (fun _ _ {_ _ _ _ _} hat hinv hc hf => site_event hpre hat hinv hc hf) hX he
  { kinds := fun {i e} he => by
      rcases ev_at (g := i.1) (k := i.2) he with ⟨s, -, -, hev⟩ | ⟨-, _, f, rfl⟩
      · cases s with
        | load _ _ => obtain ⟨_, rfl⟩ := hev; exact .inl ⟨_, _, rfl⟩
        | store _ _ => subst hev; exact .inr (.inl ⟨_, _, rfl⟩)
        | exit => subst hev; exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr ⟨f, rfl⟩))
    reads := fun {g k pc a bs} he => by
      rcases ev_at he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
      · cases s with
        | load i _ =>
          obtain ⟨hgM, hi, hlen, -⟩ := hJ; obtain ⟨_, hb⟩ := hev
          have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
          have hik : i = k := by rw [hlen, List.length_take]; omega
          subst hik; simp only [Event.mk.injEq, Kind.rd.injEq] at hb
          exact ⟨hgM, hi, hb.2.1⟩
        | store _ _ => simp [SiteEvent] at hev
        | exit => simp [SiteEvent] at hev
      · simp at hf
    writes := fun {g k pc a bs} he => by
      rcases ev_at he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
      · cases s with
        | load _ _ => obtain ⟨_, hb⟩ := hev; simp at hb
        | store i av =>
          obtain ⟨hgM, rfl, hlen, hval⟩ := hJ
          have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
          have hik : i = k := by rw [hlen, List.length_take]; omega
          simp only [SiteEvent, Event.mk.injEq, Kind.wr.injEq] at hev
          refine ⟨hgM, hik.symm, hev.2.1, fun hgood => ?_⟩
          rw [hev.2.2, hval fun j hj pc' bs' hget => hgood j hj pc' bs' (take_get hget)]
        | exit => simp [SiteEvent] at hev
      · simp at hf
    ub := fun {g k pc f} he => by
      have hg : g < L.threads := Frame.lt_of_get hX he
      by_contra hno; simp only [not_exists, not_and, not_not] at hno
      refine (Frame.thread_noUb (F := frag L A B M K x) (fun _ h => sound hpre h)
        (fun _ h => frag_ok hpre h) hX trivial (n := k + 1) ?_).1 k (by omega) _ he f rfl
      intro j _ s e hj hσ _
      cases s with
      | load i _ =>
        obtain ⟨bs, rfl⟩ := (Frame.fired_ev (F := frag L A B M K x) (fun _ h => sound hpre h)
          (fun _ h => frag_ok hpre h) hX hj hσ).1
        obtain ⟨-, hi, hlen, -⟩ := along hpre hX hg j (.load i _) hσ
        have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
        have hij : i = j := by rw [hlen, List.length_take]; omega
        subst hij
        intro _ _ hk; simp only [Kind.rd.injEq] at hk; obtain ⟨-, rfl⟩ := hk
        exact hno i hi pc_load_0 bs hj
      | _ => trivial
    exit_write := fun {g k pc} hgM he => by
      rcases ev_at he with ⟨s, -, hJ, hev⟩ | ⟨-, _, _, hf⟩
      · cases s with
        | load _ _ => obtain ⟨_, hb⟩ := hev; simp at hb
        | store _ _ => simp [SiteEvent] at hev
        | exit =>
          obtain ⟨pc', bs, hw⟩ := hJ hgM
          exact ⟨pc', bs, take_get hw⟩
      · simp at hf }

private def rank (K : Nat) : Site → Nat
  | .load i _ => max (K - i) 1 + 1
  | .store _ _ => 1
  | .exit => 0

private theorem rank_step {d d' : Site} {e : Event}
    (hn : (code L A B M K g).next d e = some (some d')) :
    rank K d' + (if e.counts then 1 else 0) ≤ rank K d := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  cases d with
  | load i a =>
    simp only [code, next] at hn
    split at hn
    · split at hn
      · obtain ⟨a', -, hd⟩ := Option.map_eq_some_iff.mp hn; cases hd
        by_cases h : i + 1 < K <;> simp only [rank, h, ↓reduceIte] <;> omega
      · cases hn
    · cases hn
  | store _ _ =>
    simp only [code, next] at hn; split at hn
    · cases hn; simp only [rank]; omega
    · cases hn
  | exit => simp [code, next] at hn

/-- **Thread-layer export**: facts, bound, and progress from the Pure-PCC v5.3 thread proof. -/
theorem threadBundle (hpre : Pre L A B M K x mem0) : ThreadBundle L A B M K x mem0 where
  facts := fun _ hX => threadFacts hpre hX
  bound := bound_of_noTma_rank (C := code L A B M K) (by rfl) (fun _ hg => sound hpre hg)
    (fun _ _ => tracked) (fun _ => rank K) (fun _ _ _ _ _ hn => rank_step hn) (K + 1)
    (fun g _ => by simp only [code]; split_ifs <;> simp only [rank] <;> omega)
  progress := progress_of_plain_flags (C := code L A B M K) (by rfl) (by rfl) (by rfl)
    (by decide +kernel) (fun _ hg => sound hpre hg) (fun _ _ => tracked)
    (fun _ _ _ => by simp [Execution.ExtWf, Assumptions.idealAdd])

end

end PTX.Kernels.RowSum.Proof

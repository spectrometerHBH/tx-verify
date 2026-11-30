-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.BlockSum.Proof.Contracts
import Kernels.BlockSum.Proof.Cert
import Lemmas.Kernel.Frame
import Lemmas.Kernel.Bound
import Lemmas.Kernel.Descent
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.ThreadKit
import Lemmas.V5.SafetyKit
import Tactics.ExecRun

public section

/-! # `block_sum`: Pure-PCC v5.3 thread refinement (`Ref/Thread.lean`)

Certifies the opening local run, reduction loop, branches, and all 6 event sites directly against
`Cert.lean`'s semantic register anchors, O(N) site table, and O(N) basic-block paths using
`pcc_run`, `SiteStep.Mem`, `SiteStep.Sync`, `ThreadKit`, and `SafetyKit`, and exports
`thread_facts : ThreadFacts pcs A B L mem0 X`. -/

namespace PTX.Kernels.BlockSum.Proof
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

/-- Concrete site PCs anchored to `Cert.lean`. -/
def pcs : SitePcs where
  load0 := pc_load_0
  store0 := pc_store_0
  bar0 := pc_bar_0
  load1 := pc_load_1
  store1 := pc_store_1
  exit0 := pc_exit_0

private def pcsVal : SitePcs :=
  ⟨pc_load_0, pc_store_0, pc_bar_0, pc_load_1, pc_store_1, pc_exit_0⟩

private theorem pcs_eq : pcs = pcsVal := rfl

/-! ### Semantic aliases for live non-site registers (`%ctaid.x`, `%tid.x`, loop index) -/

private abbrev regCta : Nat := 4
private abbrev regTid : Nat := 5
private abbrev regIdx : Nat := 14

/-! ### Abstract site machine -/

private def facts (A B : Nat) (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.site with
  | .input =>
    [(reg_load_0_addr, b64 (A + 4 * g)), (reg_param_1, b64 B),
     (regTid, b32 (g % 256)), (regCta, b32 (g / 256))]
  | .share =>
    [(reg_store_0_addr, b32 (L.sharedBase + 4 * (g % 256))), (reg_store_0_val, d.v),
     (reg_param_1, b64 B), (regTid, b32 (g % 256)), (regCta, b32 (g / 256))]
  | .bar =>
    [(reg_param_1, b64 B), (regTid, b32 (g % 256)), (regCta, b32 (g / 256))]
  | .sum =>
    [(reg_load_1_addr, b32 (L.sharedBase + 4 * d.i)), (reg_store_1_val, d.acc),
     (regIdx, b32 d.i), (reg_param_1, b64 B), (regCta, b32 (g / 256))]
  | .out =>
    [(reg_store_1_addr, b64 (B + 4 * (g / 256))), (reg_store_1_val, d.acc)]
  | .exit => []

private def accOf (r : EReal) : Value := Assumption.erealValue .f32 r

private def next (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .input =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => if v.bytes = 4 then some (some { d with site := .share, v := v }) else none
      | .error _ => none
    | _ => none
  | .share => some (some { d with site := .bar })
  | .bar =>
    if g % 256 = 0 then some (some { d with site := .sum, i := 0, acc := b32 0, s := 0 })
    else some (some { d with site := .exit })
  | .sum =>
    match e.kind with
    | .rd _ bs => match readVal bs with
      | some y => match Assumption.addEReal d.s y with
        | some r =>
          if d.i + 1 < 256 then
            some (some { d with i := d.i + 1, s := r, acc := accOf r })
          else
            some (some { d with site := .out, i := d.i + 1, s := r, acc := accOf r })
        | none => none
      | none => none
    | _ => none
  | .out => some (some { d with site := .exit })
  | .exit => none

private def code (A B : Nat) (L : Launch) (g : Nat) : Code kernel Prod L g where
  D := D
  init := { site := .input }
  pc := fun d => pcsVal.pc d.site
  facts := facts A B L g
  inv := Inv
  next := next g

/-! ### Bit-vector & extended-real helpers -/

private theorem trunc64_idem (v : BitVec 64) : truncBits 64 v = v :=
  BitVec.eq_of_toNat_eq (by simp [truncBits, Nat.mod_eq_of_lt v.isLt])

private theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by
    have h64 : n < 2 ^ 64 := by omega
    simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn])

private theorem readEReal_erealValue_coe (y : ℝ) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 (y : EReal)) = some (.ok (y : EReal)) :=
  by
  have h : Assumption.erealValue .f32 (y : EReal) = .float .f32 y := by
    unfold Assumption.erealValue
    rw [ite_eq_right (EReal.coe_ne_top y), ite_eq_right (EReal.coe_ne_bot y)]; simp
  rw [h]; simp [Assumption.readEReal, pure, Except.pure]

private theorem readEReal_erealValue_top :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 ⊤) = some (.ok ⊤) := by
  have h : Assumption.erealValue .f32 ⊤ =
      .bits 32 (BitVec.ofNat 64 (FloatFmt.f32.layout.infPattern false)) := by
    unfold Assumption.erealValue; rw [ite_eq_left rfl]; rfl
  rw [h]
  have hd : FloatFmt.f32.layout.decode (FloatFmt.f32.layout.infPattern false) =
      some (.inf false) := FloatFmt.decode_infPattern .f32 (by decide) false
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64
      (FloatFmt.f32.layout.infPattern false))) = .ok (.inf false) := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .f32)
      (n := FloatFmt.f32.layout.infPattern false) (x := .inf false) (by decide) hd
  simp only [Assumption.readEReal]; rw [hc]; rfl

private theorem readEReal_erealValue_bot :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 ⊥) = some (.ok ⊥) := by
  have h : Assumption.erealValue .f32 ⊥ =
      .bits 32 (BitVec.ofNat 64 (FloatFmt.f32.layout.infPattern true)) := by
    unfold Assumption.erealValue; rw [ite_eq_right (by simp), ite_eq_left rfl]; rfl
  rw [h]
  have hd : FloatFmt.f32.layout.decode (FloatFmt.f32.layout.infPattern true) = some (.inf true) :=
    FloatFmt.decode_infPattern .f32 (by decide) true
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64
      (FloatFmt.f32.layout.infPattern true))) = .ok (.inf true) := by
    simpa [FloatFmt.bytes] using classify_bits (fmt := .f32)
      (n := FloatFmt.f32.layout.infPattern true) (x := .inf true) (by decide) hd
  simp only [Assumption.readEReal]; rw [hc]; rfl

private theorem readEReal_erealValue (y : EReal) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 y) = some (.ok y) := by
  rcases y with _ | _ | y
  · exact readEReal_erealValue_bot
  · exact readEReal_erealValue_top
  · exact readEReal_erealValue_coe y

private theorem erealValue_bytes (r : EReal) : (Assumption.erealValue .f32 r).bytes = 4 := by
  unfold Assumption.erealValue; split_ifs <;> rfl

private theorem idealAdd_skip_mem {L : Launch} {g : Nat} {t : TState} {m : MemAccess} :
    execLocalA Prod L g t (.mem m) = execLocal L g t (.mem m) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem idealAdd_skip_int {L : Launch} {g : Nat} {t : TState} {i : IntInstr} :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem idealAdd_skip_move {L : Launch} {g : Nat} {t : TState} {m : MoveInstr} :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem idealAdd_skip_addr {L : Launch} {g : Nat} {t : TState} {c : AddrInstr} :
    execLocalA Prod L g t (.addr c) = execLocal L g t (.addr c) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem idealAdd_skip_bra {L : Launch} {g : Nat} {t : TState} {tgt : Nat} {u : Bool} :
    execLocalA Prod L g t (.bra tgt u) = execLocal L g t (.bra tgt u) :=
  execLocalA_cons_skip rfl (by simp [Assumptions.idealAdd, Assumption.idealReal])

private theorem valFloat_zero : valFloat .f32 (b32 0) = .ok 0 := by
  have h : FloatFmt.f32.layout.decode 0 = some (.zero false) := by
    simp [FloatFmt.layout, Layout.decode, Layout.fieldVal]
  have hc : classify .f32 (b32 0) = .ok (.zero false) := by
    simpa [b32, FloatFmt.bytes] using classify_bits (fmt := .f32) (by norm_num) h
  rw [valFloat_of_classify (fmt := .f32) (v := b32 0) (x := .zero false)
    (by intro _ _ hh; cases hh) hc]
  simp [FVal.finite, pure, Except.pure]

/-! ### Ideal `add.f32` step & fault helpers -/

variable {L : Launch} {A B : Nat} {x : Nat → ℝ} {mem0 : Mem0} {g : Nat}

private theorem exec_fadd_noRule {t : TState} {d a b : Nat} {va vb : Value} {fa fb : FVal}
    (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hfa : classify .f32 va = .ok fa) (hfb : classify .f32 vb = .ok fb) :
    execLocal L g t (fadd .f32 d (.reg a) (.reg b)) = .error .noRule := by
  simp [execLocal, Op.rule, execFloat, FloatInstr.rule, FloatInstr.lane, FloatInstr.ieee,
    FloatInstr.arith, readValue, readReg, ty1, floatLane, boolCombine, hfa, hfb, ha, hb, throw,
    throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

private theorem core_fadd_faults {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    ∃ f, execLocal L g t (fadd .f32 d (.reg a) (.reg b)) = .error f := by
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
    | ok fb => exact ⟨_, exec_fadd_noRule ha hb hfa hfb⟩

private theorem exec_fadd_decline {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hn : Assumption.execIdealFloat L g t (fadd .f32 d (.reg a) (.reg b)) = none) :
    ∃ f, execLocalA Prod L g t (fadd .f32 d (.reg a) (.reg b)) = .error f := by
  obtain ⟨g', hg'⟩ := core_fadd_faults (d := d) (L := L) (g := g) ha hb
  refine ⟨g', ?_⟩
  rw [execLocalA_noSegment (A := Prod) (by simp [Assumptions.idealAdd, Assumption.idealReal]),
    execLocalRule_of_none (A := Prod) (by
      intro a' ha'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl
      simp only [Assumptions.idealAdd, Assumption.idealReal]
      show (if Assumption.FloatForm.add .f32 ∈ [Assumption.FloatForm.add .f32] then
        Assumption.execIdealFloat L g t (fadd .f32 d (.reg a) (.reg b)) else none) = none
      rw [ite_eq_left (by simp), hn])]
  exact hg'

private theorem code_fadd :
    kernel.code[pc_path_load_1_branch]? =
      some (path_entry_4[0]'(by decide)).2 :=
  codeTable_at path_entry_4_ok (i := 0) rfl

private theorem out_fadd_ok {t : TState} {acc w : Value} {xr yr r : EReal}
    (hpc : t.pc = pc_path_load_1_branch) (hf : t.fault = none)
    (hacc : t.regs reg_store_1_val = some acc) (hw : t.regs reg_load_1_dst = some w)
    (hx : Assumption.readEReal .f32 acc = some (.ok xr))
    (hy : Assumption.readEReal .f32 w = some (.ok yr))
    (hr : Assumption.addEReal xr yr = some r) :
    out kernel Prod L g t =
      .tau (PTX.next (setReg t reg_store_1_val (Assumption.erealValue .f32 r))) := by
  have hc : kernel.code[t.pc]? = some (path_entry_4[0]'(by decide)).2 := by
    rw [hpc]; exact code_fadd
  refine out_tau hf hc rfl rfl ?_
  have hx' : Assumption.readERealOpnd t .f32 (.reg reg_store_1_val) = some (.ok xr) := by
    rw [readERealOpnd_reg hacc]; exact hx
  have hy' : Assumption.readERealOpnd t .f32 (.reg reg_load_1_dst) = some (.ok yr) := by
    rw [readERealOpnd_reg hw]; exact hy
  simp only [path_entry_4, List.getElem_cons_zero, execLocalA, execLocalRule, execLocal,
    Assumptions.idealAdd, Assumption.idealReal, List.findSome?, Assumption.execIdealFloat,
    hx', hy', Assumption.bindRead, hr, pure, Except.pure]
  rfl

private theorem out_fadd_dead {t : TState} {acc w : Value}
    (hpc : t.pc = pc_path_load_1_branch) (hf : t.fault = none)
    (hacc : t.regs reg_store_1_val = some acc) (hw : t.regs reg_load_1_dst = some w)
    (hbad : ¬ ∃ xr yr r : EReal, Assumption.readEReal .f32 acc = some (.ok xr) ∧
      Assumption.readEReal .f32 w = some (.ok yr) ∧ Assumption.addEReal xr yr = some r) :
    ∃ f, out kernel Prod L g t = .ev (.ub f) := by
  have hc : kernel.code[t.pc]? = some (path_entry_4[0]'(by decide)).2 := by
    rw [hpc]; exact code_fadd
  have hcode : (path_entry_4[0]'(by decide)).2.op =
      fadd .f32 reg_store_1_val (.reg reg_store_1_val) (.reg reg_load_1_dst) := rfl
  cases ha : Assumption.readEReal .f32 acc with
  | none =>
    have hn : Assumption.execIdealFloat L g t
        (fadd .f32 reg_store_1_val (.reg reg_store_1_val) (.reg reg_load_1_dst)) = none := by
      simp [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg hacc, ha]
    obtain ⟨f, hfl⟩ := exec_fadd_decline (L := L) (g := g) hacc hw hn
    exact ⟨f, out_ub hf hc rfl rfl (by rw [hcode]; exact hfl)⟩
  | some ea =>
    cases ea with
    | error f =>
      obtain ⟨f', hfl⟩ := exec_fadd_error (A := Prod) (by
        simp only [Assumptions.idealAdd]; exact Assumption.idealFor_head (by simp))
        hacc hw (Or.inl ⟨f, ha⟩)
      exact ⟨f', out_ub hf hc rfl rfl (by rw [hcode]; exact hfl)⟩
    | ok xr =>
      cases hb : Assumption.readEReal .f32 w with
      | none =>
        have hn : Assumption.execIdealFloat L g t
            (fadd .f32 reg_store_1_val (.reg reg_store_1_val) (.reg reg_load_1_dst)) = none := by
          simp [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg hacc,
            readERealOpnd_reg hw, ha, hb]
        obtain ⟨f, hfl⟩ := exec_fadd_decline (L := L) (g := g) hacc hw hn
        exact ⟨f, out_ub hf hc rfl rfl (by rw [hcode]; exact hfl)⟩
      | some eb =>
        cases eb with
        | error f =>
          obtain ⟨f', hfl⟩ := exec_fadd_error (A := Prod) (by
            simp only [Assumptions.idealAdd]; exact Assumption.idealFor_head (by simp))
            hacc hw (Or.inr ⟨⟨xr, ha⟩, f, hb⟩)
          exact ⟨f', out_ub hf hc rfl rfl (by rw [hcode]; exact hfl)⟩
        | ok yr =>
          cases hr : Assumption.addEReal xr yr with
          | none =>
            have hn : Assumption.execIdealFloat L g t
                (fadd .f32 reg_store_1_val (.reg reg_store_1_val) (.reg reg_load_1_dst)) = none :=
              by simp [Assumption.execIdealFloat, Assumption.bindRead, readERealOpnd_reg hacc,
                readERealOpnd_reg hw, ha, hb, hr]
            obtain ⟨f, hfl⟩ := exec_fadd_decline (L := L) (g := g) hacc hw hn
            exact ⟨f, out_ub hf hc rfl rfl (by rw [hcode]; exact hfl)⟩
          | some r => exact absurd ⟨xr, yr, r, ha, hb, hr⟩ hbad

/-! ### Opening local run (`start`) -/

private theorem start (hpre : Pre L A B x mem0) (hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel Prod L g) {} t ∧
      At t (pcsVal.pc .input) (facts A B L g { site := .input }) := by
  obtain ⟨hctaid, -, htid, -⟩ := sregValue_oneDim hpre.oneDimLaunch.1 g
  have hb := hpre.block
  rw [hb] at hctaid htid
  have hg32 : g < 2 ^ 32 := lt_of_lt_of_le hg hpre.threads32
  have hrA := hpre.rangeA
  have h4 : (truncBits 32 (BitVec.ofInt 64 4)).toNat = 4 := by decide
  have h8 : (truncBits 32 (BitVec.ofInt 64 8)).toNat = 8 := by decide
  have hlt8 : (32 ≤ 8) = false := by decide
  have hus : (some IType.u == some IType.s) = false := rfl
  have hshl8 : truncBits 32 (BitVec.ofNat 64 (g / 256) <<< 8) =
      BitVec.ofNat 64 (256 * (g / 256)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show g / 256 < 2 ^ 64 by omega), Nat.shiftLeft_eq]
    omega
  have ⟨t', hev, hAt⟩ : ∃ t', execPath Prod L g path_entry_0 {} = some t' ∧
      At t' (pcsVal.pc .input) (facts A B L g { site := .input }) := by
    refine ⟨_, by dsimp only [path_entry_0]
                  pcc_run [idealAdd_skip_mem, idealAdd_skip_int, idealAdd_skip_move,
                    idealAdd_skip_addr, hpre.param0, hpre.param1, htid, hctaid, trunc64_idem,
                    h4, h8, hlt8, hus, trunc32_ofNat_lt (show g / 256 < 2 ^ 32 by omega),
                    trunc32_ofNat_lt (show g % 256 < 2 ^ 32 by omega), hshl8],
      rfl, rfl, rfl, rfl, ?_⟩
    simp only [facts, Holds, PTX.V5.Tactics.reduceToRegs, b32, b64, reg_load_0_addr, reg_param_1,
      regTid, regCta, and_true]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have hadd32 : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (256 * (g / 256))) +
        BitVec.ofNat 64 (g % 256))).toNat = g := by
      rw [trunc32_ofNat_lt (by omega)]
      simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 256 * (g / 256) < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show g % 256 < 2 ^ 64 by omega)]
      omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hadd32,
      Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show g * 4 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show A + 4 * g < 2 ^ 64 by omega)]
    omega
  have hrun := runPath_generic path_entry_0_ok hev
  exact ⟨t', V5.Core.run_rtg hrun, hAt⟩

/-! ### Site soundness & templates -/

private theorem site_ok (d : D) : ∃ ins, kernel.code[pcsVal.pc d.site]? = some ins ∧
    ins.op.isLocal = false ∧ Code.GuardTrue (facts A B L g d) ins.guard := by
  cases d.site with
  | input => exact checkSitesLinear_unguarded_at siteCert_ok (i := 0) rfl rfl _
  | share => exact checkSitesLinear_unguarded_at siteCert_ok (i := 1) rfl rfl _
  | bar => exact checkSitesLinear_unguarded_at siteCert_ok (i := 2) rfl rfl _
  | sum => exact checkSitesLinear_unguarded_at siteCert_ok (i := 3) rfl rfl _
  | out => exact checkSitesLinear_unguarded_at siteCert_ok (i := 4) rfl rfl _
  | exit => exact checkSitesLinear_unguarded_at siteCert_ok (i := 5) rfl rfl _

private theorem tstate_mk_over (t : TState) {pc : Nat} (hpc : t.pc = pc) (hf : t.fault = none)
    (r : Nat) (v : Value) :
    { setReg t r v with pc := t.pc + 1, sub := 0, acc := [] } =
      ⟨pc + 1, toRegsOver [(r, v)] t.regs, t.cf, 0, [], none⟩ := by
  rcases t with ⟨pc0, regs, cf, sub, acc, fault⟩
  subst hpc hf; rw [setReg_over]

private theorem tstate_next_over (t : TState) {pc : Nat} (hpc : t.pc = pc) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hf : t.fault = none) :
    PTX.next t = ⟨pc + 1, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  rcases t with ⟨pc0, regs, cf, sub, acc, fault⟩
  subst hpc hsub hacc hf
  simp only [PTX.next, TState.mk.injEq, and_true, true_and]
  funext r; rfl

private theorem sound (hpre : Pre L A B x mem0) (hg : g < L.threads) : (code A B L g).Sound where
  start := by
    obtain ⟨t, hr, ht⟩ := start hpre hg
    exact ⟨t, hr, ht, ⟨by simp [code], by simp [code], by simp [code]⟩⟩
  steps := fun d => ⟨fun _ => site_ok d, fun {t e u} ins h hi hc hf => by
    have hb := hpre.block
    have hS := hpre.sharedRange
    have hSal := hpre.sharedAlign
    have hrA := hpre.rangeA
    have haA := hpre.alignA
    have hrB := hpre.rangeB
    have haB := hpre.alignB
    have hcg : g / 256 < L.grid := by simp only [Launch.threads, hb] at hg; omega
    obtain ⟨s, v, i, acc, sm⟩ := d
    cases s with
    | input =>
      obtain ⟨hAreg, hBreg, hTid, hCta, -⟩ := h.2.2.2.2
      obtain ⟨bs, rfl, ho⟩ := site_load_global hc code_load_0 (d := reg_load_0_dst) (hsub := h.2.1)
        (hreg := hAreg) (ha := by omega) (hal := by dsimp [DType.width]; omega) (hf := hf)
      obtain rfl := Option.some.inj ho
      cases hv : rebuild 3 bs with
      | error f =>
        exact .inr ⟨by simp [code, next, hv],
          Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
      | ok w =>
        have hw4 : w.bytes = 4 := by
          have hm := tmpl_load_global (A := Prod) (L := L) (g := g) hc code_load_0
            (d := reg_load_0_dst) (hsub := h.2.1) (hreg := hAreg) (ha := by omega)
            (hal := by dsimp [DType.width]; omega)
          rw [hm] at hf
          obtain ⟨bs', hbl, heq, -⟩ := hf
          simp only [Event.mk.injEq, Kind.rd.injEq] at heq
          rw [heq.2.2] at hv
          rw [rebuild_bytes_eq_length 3 bs' w hv, hbl]; rfl
        rw [afterLoad_ok h.2.1 h.2.2.1 hv,
          tstate_mk_over t h.1 h.2.2.2.1 reg_load_0_dst w]
        have h2 : (truncBits 32 (BitVec.ofInt 64 2)).toNat = 2 := by decide
        have hlt2 : (32 ≤ 2) = false := by decide
        have hshl2 : truncBits 32 (BitVec.ofNat 64 (g % 256) <<< 2) =
            BitVec.ofNat 64 (4 * (g % 256)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [truncBits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show g % 256 < 2 ^ 64 by omega), Nat.shiftLeft_eq]
          omega
        have ⟨t', hev, hAt'⟩ : ∃ t', execPath Prod L g path_load_0_to_store_0
            ⟨pc_path_load_0_to_store_0, toRegsOver [(reg_load_0_dst, w)] t.regs, t.cf, 0, [],
              none⟩ = some t' ∧
            At t' (pcsVal.pc .share) (facts A B L g ⟨.share, w, i, acc, sm⟩) := by
          refine ⟨_, by dsimp only [path_load_0_to_store_0, path_entry_1]
                        pcc_run [idealAdd_skip_int, idealAdd_skip_move, hTid, h2, hlt2,
                          trunc32_ofNat_lt (show g % 256 < 2 ^ 32 by omega), hshl2, Nat.add_zero],
            rfl, rfl, rfl, rfl, ?_⟩
          simp only [facts, Holds, PTX.V5.Tactics.reduceToRegsOver, reg_store_0_addr,
            reg_store_0_val, reg_param_1, regTid, regCta, hBreg, hTid, hCta, b32, and_true]
          congr 2
          apply BitVec.eq_of_toNat_eq
          simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show L.sharedBase < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show L.sharedBase < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show 4 * (g % 256) < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show L.sharedBase + 4 * (g % 256) < 2 ^ 64 by omega)]
          omega
        have hrun := runPath_generic path_load_0_to_store_0_ok hev
        exact .inl (.inr ⟨⟨.share, w, i, acc, sm⟩, t', by simp [code, next, hv, hw4],
          V5.Core.run_rtg hrun, hAt', ⟨fun _ => hw4, by simp, by simp⟩⟩)
    | share =>
      obtain ⟨hSh, hVal, hBreg, hTid, hCta, -⟩ := h.2.2.2.2
      rcases site_store_shared hc code_store_0 (hsub := h.2.1) (hreg := hSh)
          (ha := by omega) (hal := by dsimp [DType.width]; omega) (hv := hVal) (hf := hf) with
        ⟨v', -, rfl, ho⟩ | ⟨f, hst, -, ho⟩
      · obtain rfl := Option.some.inj ho
        refine .inl (.inr ⟨⟨.bar, v, i, acc, sm⟩, _, by simp [code, next], .refl, ?_,
          ⟨by simp, by simp, by simp⟩⟩)
        refine ⟨by simp [afterStore, h.2.1, h.1]; rfl, by simp [afterStore, h.2.1]; rfl,
          by simpa [afterStore, h.2.1, code] using h.2.2.1,
          by simpa [afterStore, h.2.1] using h.2.2.2.1, ?_⟩
        have hregs : (afterStore t [.reg reg_store_0_val]).regs = t.regs := by
          unfold afterStore; split <;> rfl
        rw [hregs]
        exact ⟨hBreg, hTid, hCta, trivial⟩
      · cases ho
    | bar =>
      obtain ⟨hBreg, hTid, hCta, -⟩ := h.2.2.2.2
      obtain ⟨rfl, ho⟩ := site_bar_sync hc code_bar_0 (id := 0#64) (by rfl) (by decide) hf
      obtain rfl := Option.some.inj ho
      rw [tstate_next_over t h.1 h.2.1 h.2.2.1 h.2.2.2.1]
      have h0_32 : (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 := by decide
      have hg_32 : (truncBits 32 (BitVec.ofNat 64 (g % 256))).toNat = g % 256 := by
        rw [trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show g % 256 < 2 ^ 64 by omega)]
      by_cases hz : g % 256 = 0
      · have ⟨t', hev, hAt'⟩ : ∃ t', execPath Prod L g (path_bar_0_branch ++ path_entry_3)
            ⟨pc_path_bar_0_branch, toRegsOver [] t.regs, t.cf, 0, [], none⟩ = some t' ∧
            At t' (pcsVal.pc .sum) (facts A B L g ⟨.sum, v, 0, b32 0, 0⟩) := by
          refine ⟨_, by dsimp only [path_bar_0_branch, path_entry_2, path_entry_3]
                        pcc_run [idealAdd_skip_int, idealAdd_skip_move, idealAdd_skip_bra,
                          hTid, hg_32, h0_32, hz],
            rfl, rfl, rfl, rfl, ?_⟩
          simp only [facts, Holds, PTX.V5.Tactics.reduceToRegsOver, reg_load_1_addr,
            reg_store_1_val, regIdx, reg_param_1, regCta, hBreg, hCta, b32,
            trunc32_ofNat_lt (show L.sharedBase < 2 ^ 32 by omega), Nat.mul_zero, Nat.add_zero,
            and_true]
          exact ⟨trivial, trivial, by decide⟩
        have hrun :=
          runPath_generic (checkCodeTable_append path_bar_0_branch_ok path_entry_3_ok) hev
        exact .inl (.inr ⟨⟨.sum, v, 0, b32 0, 0⟩, t', by simp [code, next, hz],
          V5.Core.run_rtg hrun, hAt',
          ⟨by simp, fun _ => ⟨by simp, readEReal_of_valFloat valFloat_zero⟩, by simp⟩⟩)
      · have hne : ((g % 256 : Nat) : Int) ≠ ((0 : Nat) : Int) := by omega
        have hdec : decide (((g % 256 : Nat) : Int) ≠ ((0 : Nat) : Int)) = true :=
          decide_eq_true hne
        have ⟨t', hev, hAt'⟩ : ∃ t', execPath Prod L g path_bar_0_branch
            ⟨pc_path_bar_0_branch, toRegsOver [] t.regs, t.cf, 0, [], none⟩ = some t' ∧
            At t' (pcsVal.pc .exit) (facts A B L g ⟨.exit, v, i, acc, sm⟩) :=
          ⟨_, by dsimp only [path_bar_0_branch, path_entry_2]
                 pcc_run [idealAdd_skip_int, idealAdd_skip_bra, hTid, hg_32, h0_32, hdec],
            rfl, rfl, rfl, rfl, trivial⟩
        have hrun := runPath_generic path_bar_0_branch_ok hev
        exact .inl (.inr ⟨⟨.exit, v, i, acc, sm⟩, t', by simp [code, next, hz],
          V5.Core.run_rtg hrun, hAt', ⟨by simp, by simp, by simp⟩⟩)
    | sum =>
      obtain ⟨hi256, haccInv⟩ := hi.sum rfl
      simp only at hi256 haccInv
      obtain ⟨hSh, hAcc, hIdx, hBreg, hCta, -⟩ := h.2.2.2.2
      dsimp only at hSh hAcc hIdx
      obtain ⟨bs, rfl, ho⟩ := site_load_shared hc code_load_1 (d := reg_load_1_dst) (hsub := h.2.1)
        (hreg := hSh) (ha := by omega) (hal := by dsimp [DType.width]; omega) (hf := hf)
      obtain rfl := Option.some.inj ho
      cases hv : rebuild 3 bs with
      | error f =>
        exact .inr ⟨by simp [code, next, readVal, hv],
          Machine.dead_of_fault (f := f) (by simp [afterLoad, hv])⟩
      | ok w =>
        rw [afterLoad_ok h.2.1 h.2.2.1 hv]
        set t21 : TState := { setReg t reg_load_1_dst w with pc := t.pc + 1, sub := 0, acc := [] }
        have hpc21 : t21.pc = pc_path_load_1_branch := by simp [t21, h.1]; rfl
        have hf21 : t21.fault = none := by simpa [t21, setReg] using h.2.2.2.1
        have hacc21 : t21.regs reg_store_1_val = some acc := by simp [t21, setReg, hAcc]
        have hw21 : t21.regs reg_load_1_dst = some w := by simp [t21, setReg]
        cases hb : Assumption.readEReal .f32 w with
        | none =>
          obtain ⟨f, hdead⟩ := out_fadd_dead hpc21 hf21 hacc21 hw21 (by
            rintro ⟨_, _, _, _, h2, _⟩; rw [hb] at h2; cases h2)
          exact .inr ⟨by simp [code, next, readVal, hv, hb], Machine.dead_of_ub (f := f) hdead⟩
        | some eb =>
          cases eb with
          | error f =>
            obtain ⟨f', hdead⟩ := out_fadd_dead hpc21 hf21 hacc21 hw21 (by
              rintro ⟨_, _, _, _, h2, _⟩; rw [hb] at h2; cases h2)
            exact .inr ⟨by simp [code, next, readVal, hv, hb], Machine.dead_of_ub (f := f') hdead⟩
          | ok y =>
            cases hr : Assumption.addEReal sm y with
            | none =>
              obtain ⟨f, hdead⟩ := out_fadd_dead hpc21 hf21 hacc21 hw21 (by
                rintro ⟨x', y', r', h1, h2, h3⟩
                rw [haccInv] at h1; cases h1
                rw [hb] at h2; cases h2
                rw [hr] at h3; cases h3)
              exact .inr ⟨by simp [code, next, readVal, hv, hb, hr],
                Machine.dead_of_ub (f := f) hdead⟩
            | some r =>
              have hout := out_fadd_ok (L := L) (g := g) hpc21 hf21 hacc21 hw21 haccInv hb hr
              set t22 := PTX.next (setReg t21 reg_store_1_val (Assumption.erealValue .f32 r))
              have ht22 : t22 = ⟨22, toRegsOver [(reg_load_1_dst, w),
                  (reg_store_1_val, Assumption.erealValue .f32 r)] t.regs, t.cf, 0, [], none⟩ := by
                rcases t with ⟨pc0, regs, cf, sub, acc0, fault⟩
                have hpc0 : pc0 = pc_load_1 := h.1; have hf0 : fault = none := h.2.2.2.1
                subst hpc0 hf0
                simp only [t22, t21, PTX.next, setReg, TState.mk.injEq, and_true, true_and]
                funext reg
                simp only [toRegsOver, Function.update]
                by_cases h1 : reg = reg_store_1_val
                · subst h1; simp
                · by_cases h2 : reg = reg_load_1_dst
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              have htail_ok : checkCodeTable kernel path_entry_4.tail :=
                congrArg List.tail path_entry_4_ok
              have hadd_i : truncBits 32 (truncBits 32 (BitVec.ofNat 64 i) +
                  truncBits 32 (BitVec.ofInt 64 1)) = BitVec.ofNat 64 (i + 1) := by
                rw [trunc32_ofNat_lt (by omega),
                  show truncBits 32 (BitVec.ofInt 64 1) = 1#64 by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
                  Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega),
                  Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega)]
              have hadd_sh : truncBits 32 (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + 4 * i)) +
                  truncBits 32 (BitVec.ofInt 64 4)) =
                  BitVec.ofNat 64 (L.sharedBase + 4 * (i + 1)) := by
                rw [trunc32_ofNat_lt (by omega),
                  show truncBits 32 (BitVec.ofInt 64 4) = 4#64 by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show L.sharedBase + 4 * i < 2 ^ 64 by omega),
                  Nat.mod_eq_of_lt (show L.sharedBase + 4 * (i + 1) < 2 ^ 64 by omega),
                  Nat.mod_eq_of_lt (show L.sharedBase + 4 * i + 4 < 2 ^ 64 by omega),
                  Nat.mod_eq_of_lt (show L.sharedBase + 4 * i + 4 < 2 ^ 32 by omega)]
                omega
              have h256_32 : (truncBits 32 (BitVec.ofInt 64 256)).toNat = 256 := by decide
              have hi1_32 : (truncBits 32 (BitVec.ofNat 64 (i + 1))).toNat = i + 1 := by
                rw [trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)]
              by_cases hlt : i + 1 < 256
              · have hne : ((i + 1 : Nat) : Int) ≠ ((256 : Nat) : Int) := by omega
                have hdec : decide (((i + 1 : Nat) : Int) ≠ ((256 : Nat) : Int)) = true :=
                  decide_eq_true hne
                have ⟨t', hev, hAt'⟩ : ∃ t', execPath Prod L g path_entry_4.tail t22 = some t' ∧
                    At t' (pcsVal.pc .sum) (facts A B L g
                      ⟨.sum, v, i + 1, accOf r, r⟩) := by
                  rw [ht22]
                  refine ⟨_, by dsimp only [path_entry_4, List.tail]
                                pcc_run [idealAdd_skip_int, idealAdd_skip_bra, hIdx, hSh, hadd_i,
                                  hadd_sh, hi1_32, h256_32, hdec],
                    rfl, rfl, rfl, rfl, ?_⟩
                  simp only [facts, Holds, PTX.V5.Tactics.reduceToRegsOver, reg_load_1_addr,
                    reg_store_1_val, regIdx, reg_param_1, regCta, hBreg, hCta, b32, accOf,
                    and_self]
                  exact ⟨trivial, rfl, trivial⟩
                have hrun := runPath_generic htail_ok hev
                exact .inl (.inr ⟨⟨.sum, v, i + 1, accOf r, r⟩, t',
                  by simp [code, next, readVal, hv, hb, hr, hlt],
                  .head hout (V5.Core.run_rtg hrun), hAt',
                  ⟨by simp, fun _ => ⟨hlt, readEReal_erealValue r⟩, by simp⟩⟩)
              · have hi256eq : i + 1 = 256 := by omega
                have h4 : (truncBits 32 (BitVec.ofInt 64 4)).toNat = 4 := by decide
                have hus : (some IType.u == some IType.s) = false := rfl
                have hdiv32 : g / 256 < 2 ^ 32 := by
                  have := lt_of_lt_of_le hg hpre.threads32; omega
                have ⟨t', hev, hAt'⟩ : ∃ t', execPath Prod L g
                    (path_entry_4.tail ++ path_entry_5) t22 = some t' ∧
                    At t' (pcsVal.pc .out) (facts A B L g
                      ⟨.out, v, i + 1, accOf r, r⟩) := by
                  rw [ht22]
                  refine ⟨_, by dsimp only [path_entry_4, List.tail, path_entry_5]
                                pcc_run [idealAdd_skip_int, idealAdd_skip_bra, idealAdd_skip_addr,
                                  hIdx, hSh, hBreg, hCta, hadd_i, hadd_sh, hi1_32, h256_32,
                                  hi256eq, trunc64_idem, h4, hus],
                    rfl, rfl, rfl, rfl, ?_⟩
                  simp only [facts, Holds, PTX.V5.Tactics.reduceToRegsOver, reg_store_1_addr,
                    reg_store_1_val, b64, accOf, and_true]
                  refine ⟨?_, rfl⟩
                  congr 2
                  apply BitVec.eq_of_toNat_eq
                  rw [trunc32_ofNat_lt hdiv32]
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (show g / 256 < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (show g / 256 * 4 < 2 ^ 64 by omega),
                    Nat.mod_eq_of_lt (show B + 4 * (g / 256) < 2 ^ 64 by omega)]
                  omega
                have hrun := runPath_generic (checkCodeTable_append htail_ok path_entry_5_ok) hev
                exact .inl (.inr ⟨⟨.out, v, i + 1, accOf r, r⟩, t',
                  by simp [code, next, readVal, hv, hb, hr, hlt],
                  .head hout (V5.Core.run_rtg hrun), hAt',
                  ⟨by simp, by simp, fun _ => ⟨rfl, show i + 1 = 256 by omega⟩⟩⟩)
    | out =>
      obtain ⟨hBaddr, hAcc, -⟩ := h.2.2.2.2
      rcases site_store_global hc code_store_1 (hsub := h.2.1) (hreg := hBaddr)
          (ha := by omega) (hal := by dsimp [DType.width]; omega) (hv := hAcc) (hf := hf) with
        ⟨v', -, rfl, ho⟩ | ⟨f, -, -, ho⟩
      · obtain rfl := Option.some.inj ho
        exact .inl (.inr ⟨⟨.exit, v, i, acc, sm⟩, _, by simp [code, next], .refl,
          ⟨by simp [afterStore, h.2.1, h.1]; rfl, by simp [afterStore, h.2.1]; rfl,
            by simpa [afterStore, h.2.1, code] using h.2.2.1,
            by simpa [afterStore, h.2.1] using h.2.2.2.1, trivial⟩,
          ⟨by simp, by simp, by simp⟩⟩)
      · cases ho
    | exit => exact (site_ret_succ hc code_exit_0 hf).elim⟩

private theorem tmplOk (hpre : Pre L A B x mem0) (hg : g < L.threads) : (code A B L g).TmplOk := by
  intro d t ins hat hi hc f
  have hb := hpre.block
  have hS := hpre.sharedRange; have hSal := hpre.sharedAlign
  have hrA := hpre.rangeA; have haA := hpre.alignA
  have hrB := hpre.rangeB; have haB := hpre.alignB
  have hcg : g / 256 < L.grid := by simp only [Launch.threads, hb] at hg; omega
  obtain ⟨s, v, i, acc, sm⟩ := d
  cases s with
  | input =>
    rw [tmpl_load_global hc code_load_0 (d := reg_load_0_dst) (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.1) (ha := by omega) (hal := by dsimp [DType.width]; omega)]; simp
  | share =>
    rw [tmpl_store_shared hc code_store_0 (hsub := hat.2.1) (hreg := hat.2.2.2.2.1)
      (ha := by omega) (hal := by dsimp [DType.width]; omega) (hv := hat.2.2.2.2.2.1),
      storeValue_of_bytes (by dsimp [DType.width]; exact hi.share rfl)]; simp
  | bar =>
    rw [tmpl_bar_sync hc code_bar_0 (id := 0#64) (by rfl) (by decide)]; simp
  | sum =>
    have hi256 := (hi.sum rfl).1
    rw [tmpl_load_shared hc code_load_1 (d := reg_load_1_dst) (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.1) (ha := by omega) (hal := by dsimp [DType.width]; omega)]; simp
  | out =>
    have hacc := (hi.out rfl).1
    rw [tmpl_store_global hc code_store_1 (hsub := hat.2.1) (hreg := hat.2.2.2.2.1)
      (ha := by omega) (hal := by dsimp [DType.width]; omega) (hv := hat.2.2.2.2.2.1),
      hacc, storeValue_of_bytes (by dsimp [DType.width]; exact erealValue_bytes sm)]; simp
  | exit => rw [tmpl_ret hc code_exit_0]; simp

private theorem site_event (hpre : Pre L A B x mem0) (hg : g < L.threads) {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hat : (code A B L g).AtD d t)
    (hi : Inv d) (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e o) :
    SiteEvent pcsVal A B L g d e := by
  have hb := hpre.block
  have hS := hpre.sharedRange; have hSal := hpre.sharedAlign
  have hrA := hpre.rangeA; have haA := hpre.alignA
  have hrB := hpre.rangeB; have haB := hpre.alignB
  have hcg : g / 256 < L.grid := by simp only [Launch.threads, hb] at hg; omega
  obtain ⟨s, v, i, acc, sm⟩ := d
  cases s with
  | input =>
    obtain ⟨bs, rfl, -⟩ := site_load_global hc code_load_0 (d := reg_load_0_dst) (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.1) (ha := by omega) (hal := by dsimp [DType.width]; omega) (hf := hf)
    exact ⟨bs, rfl⟩
  | share =>
    rw [tmpl_store_shared hc code_store_0 (hsub := hat.2.1) (hreg := hat.2.2.2.2.1)
      (ha := by omega) (hal := by dsimp [DType.width]; omega) (hv := hat.2.2.2.2.2.1),
      storeValue_of_bytes (by dsimp [DType.width]; exact hi.share rfl)] at hf
    simpa [SiteEvent, SitePcs.pc, sh, hb, DType.width] using hf.1
  | bar => exact (site_bar_sync hc code_bar_0 (id := 0#64) (by rfl) (by decide) hf).1
  | sum =>
    have hi256 := (hi.sum rfl).1
    obtain ⟨bs, rfl, -⟩ := site_load_shared hc code_load_1 (d := reg_load_1_dst) (hsub := hat.2.1)
      (hreg := hat.2.2.2.2.1) (ha := by omega) (hal := by dsimp [DType.width]; omega) (hf := hf)
    exact ⟨bs, by simp [SitePcs.pc, sh, hb, DType.width]⟩
  | out =>
    have hacc := (hi.out rfl).1
    rw [tmpl_store_global hc code_store_1 (hsub := hat.2.1) (hreg := hat.2.2.2.2.1)
      (ha := by omega) (hal := by dsimp [DType.width]; omega) (hv := hat.2.2.2.2.2.1),
      hacc, storeValue_of_bytes (by dsimp [DType.width]; exact erealValue_bytes sm)] at hf
    simpa [SiteEvent, SitePcs.pc, gl, DType.width] using hf.1
  | exit => exact (site_ret hc code_exit_0 hf).1

/-! ### Run invariant & `thread_facts` export -/

private def RunFacts (A g : Nat) (d : D) (es : List Event) : Prop :=
  Inv d ∧ es.length = d.idx g ∧ ((d.site = .sum ∨ d.site = .out) → g % 256 = 0) ∧
  (d.site ≠ .input → ∃ bs, es[0]? =
    some ⟨pcsVal.load0, .rd { loc := gl (A + 4 * g), size := 4 } bs⟩ ∧ rebuild 3 bs = .ok d.v) ∧
  ((d.site = .sum ∨ d.site = .out) → d.s = ∑ j ∈ Finset.range d.i, rdVal es[3 + j]?)

private theorem runFacts_step (hpre : Pre L A B x mem0) (hg : g < L.threads) {d d' : D}
    {pre : List Event} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hJ : RunFacts A g d pre) (hat : (code A B L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next g d e = some (some d')) : RunFacts A g d' (pre ++ [e]) := by
  obtain ⟨hi, hlen, hz, hin, hsum⟩ := hJ
  have hev := site_event hpre hg hat hi hc hf
  obtain ⟨s, v, i, acc, sm⟩ := d
  cases s with
  | input =>
    obtain ⟨bs, rfl⟩ := hev
    have hnil : pre = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [next] at hn
    cases hv : rebuild 3 bs with
    | error f => simp [hv] at hn
    | ok w =>
      simp only [hv] at hn
      split_ifs at hn with hw
      cases hn
      exact ⟨⟨fun _ => hw, by simp, by simp⟩, rfl, by simp, fun _ => ⟨bs, rfl, hv⟩, by simp⟩
  | share =>
    cases hn
    refine ⟨⟨by simp, by simp, by simp⟩, by simp [hlen, D.idx], by simp, fun _ => ?_, by simp⟩
    obtain ⟨bs, h0, hv⟩ := hin (by simp)
    exact ⟨bs, by rw [List.getElem?_append_left (by simp [hlen, D.idx])]; exact h0, hv⟩
  | bar =>
    simp only [next] at hn
    split_ifs at hn with hg0
    · cases hn
      refine ⟨⟨by simp, fun _ => ⟨by simp, readEReal_of_valFloat valFloat_zero⟩, by simp⟩,
        by simp [hlen, D.idx], fun _ => hg0, fun _ => ?_, fun _ => by simp⟩
      obtain ⟨bs, h0, hv⟩ := hin (by simp)
      exact ⟨bs, by rw [List.getElem?_append_left (by simp [hlen, D.idx])]; exact h0, hv⟩
    · cases hn
      refine ⟨⟨by simp, by simp, by simp⟩, by simp [hlen, D.idx, hg0], by simp, fun _ => ?_,
        by simp⟩
      obtain ⟨bs, h0, hv⟩ := hin (by simp)
      exact ⟨bs, by rw [List.getElem?_append_left (by simp [hlen, D.idx])]; exact h0, hv⟩
  | sum =>
    obtain ⟨hi256, hacc⟩ := hi.sum rfl
    simp only at hi256 hacc
    obtain ⟨bs, rfl⟩ := hev
    simp only [next] at hn
    cases hy : readVal bs with
    | none => simp [hy] at hn
    | some y =>
      simp only [hy] at hn
      cases hr : Assumption.addEReal sm y with
      | none => simp [hr] at hn
      | some r =>
        simp only [hr] at hn
        have hlen' : pre.length = 3 + i := hlen
        have hs' : r = ∑ j ∈ Finset.range (i + 1), rdVal (pre ++ [⟨pcsVal.load1,
            .rd { loc := sh (g / 256) (L.sharedBase + 4 * i), size := 4 } bs⟩])[3 + j]? := by
          have hsr : r = sm + y := by
            have h2 : Assumption.addEReal sm y = some (sm + y) := by
              rw [Assumption.addEReal, ite_eq_right]
              intro hc; rw [Assumption.addEReal, ite_eq_left hc] at hr; cases hr
            rw [h2] at hr; exact (Option.some.inj hr).symm
          have hsum' : sm = ∑ j ∈ Finset.range i, rdVal pre[3 + j]? := hsum (.inl rfl)
          rw [hsr, Finset.sum_range_succ, hsum']
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [List.getElem?_append_left (by simp at hj; omega)]
          · rw [List.getElem?_append_right (by omega)]; simp [hlen', rdVal, hy]
        have hin' : ∃ bs', (pre ++ [⟨pcsVal.load1,
            .rd { loc := sh (g / 256) (L.sharedBase + 4 * i), size := 4 } bs⟩])[0]? =
            some ⟨pcsVal.load0, .rd { loc := gl (A + 4 * g), size := 4 } bs'⟩ ∧
              rebuild 3 bs' = .ok v := by
          obtain ⟨bs', h0, hv⟩ := hin (by simp)
          exact ⟨bs', by rw [List.getElem?_append_left (by omega)]; exact h0, hv⟩
        split_ifs at hn with hlt
        · cases hn
          exact ⟨⟨by simp, fun _ => ⟨hlt, readEReal_erealValue r⟩, by simp⟩,
            by simp [hlen', D.idx]; omega, fun _ => hz (.inl rfl), fun _ => hin', fun _ => hs'⟩
        · cases hn
          exact ⟨⟨by simp, by simp, fun _ => ⟨rfl, show i + 1 = 256 by omega⟩⟩,
            by simp [hlen', D.idx]; omega, fun _ => hz (.inl rfl), fun _ => hin', fun _ => hs'⟩
  | out =>
    cases hn
    have hg0 := hz (.inr rfl)
    refine ⟨⟨by simp, by simp, by simp⟩, by simp [hlen, D.idx, hg0], by simp, fun _ => ?_,
      by simp⟩
    obtain ⟨bs, h0, hv⟩ := hin (by simp)
    exact ⟨bs, by rw [List.getElem?_append_left (by simp [hlen, D.idx])]; exact h0, hv⟩
  | exit => simp [next] at hn

private theorem next_ne (g : Nat) (d : D) (e : Event) : next g d e ≠ some none := by
  obtain ⟨s, v, i, acc, sm⟩ := d
  cases s <;> simp only [next] <;> (repeat' split) <;> simp

private def siteRank (d : D) : Nat :=
  match d.site with
  | .input => 261 | .share => 260 | .bar => 259 | .sum => 3 + (255 - d.i) | .out => 2
  | .exit => 1

private theorem rank_step {d d' : D} {e : Event} (h : next g d e = some (some d')) :
    siteRank d' + (if e.counts then 1 else 0) ≤ siteRank d := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  obtain ⟨s, v, i, acc, sm⟩ := d
  cases s with
  | input =>
    simp only [next] at h
    split at h <;> try simp at h
    split at h <;> try simp at h
    obtain ⟨-, rfl⟩ := h; simp only [siteRank]; omega
  | share => cases h; simp only [siteRank]; omega
  | bar => simp only [next] at h; split_ifs at h <;> cases h <;> simp only [siteRank] <;> omega
  | sum =>
    simp only [next] at h
    split at h <;> try simp at h
    split at h <;> try simp at h
    split at h <;> try simp at h
    split_ifs at h <;> cases h <;> simp only [siteRank] <;> omega
  | out => cases h; simp only [siteRank]; omega
  | exit => simp [next] at h

private theorem noTma : kernel.NoTma := rfl
private theorem noShfl : kernel.NoShfl := rfl
private theorem noAtomic : kernel.NoAtomic := rfl

private theorem init_not_bar {g' : Nat} : ∀ ins,
    kernel.code[(code A B L g').pc (code A B L g').init]? = some ins → ins.op.isBar = false := by
  intro ins hc
  obtain rfl := Option.some.inj (hc.symm.trans code_load_0); rfl

private theorem ext_wf (X : Execution) (g' : Nat) : X.ExtWf Prod L mem0 g' := by
  intro _ _ _ a ha; obtain rfl := List.mem_singleton.mp ha; trivial

/-- **The thread facts of a consistent execution.** -/
def thread_facts (hpre : Pre L A B x mem0) {X : Execution}
    (hX : Consistent L kernel Prod mem0 X) : ThreadFacts pcs A B L mem0 X := by
  rw [pcs_eq]
  have hC : ∀ g < L.threads, (code A B L g).Sound := fun _ hg => sound hpre hg
  have ht : Frame.Tracked (code A B L) X := Frame.tracked_of_next fun g d e => next_ne g d e
  have hrf : ∀ {g k : Nat} {d : D}, g < L.threads →
      Frame.stateAt (code A B L) X g k = some (some d) → RunFacts A g d ((X.tr g).take k) := by
    intro g k d hg hσ
    have htr := (hC g hg).machine.produces (hX.thr g hg)
    have h0 : RunFacts A g { site := .input } [] :=
      ⟨⟨by simp, by simp, by simp⟩, rfl, by simp, by simp, by simp⟩
    exact Code.run_inv (hC g hg) htr (RunFacts A g) h0
      (fun {d d' pre e t ins o} hJ hat _ hc hf hn => runFacts_step hpre hg hJ hat hc hf hn) k d hσ
  exact
    { stateAt := Frame.stateAt (code A B L) X
      stateAt_zero := fun _ => Frame.stateAt_zero
      stateAt_none_le := fun {g j k} hjk h => by
        induction k with
        | zero =>
          obtain rfl : j = 0 := by omega
          exact h
        | succ k ih =>
          rcases Nat.lt_or_ge j (k + 1) with hlt | hge
          · have hk := ih (by omega)
            cases he : (X.tr g)[k]? with
            | none =>
              have hl : (X.tr g).length ≤ k := by simpa using he
              rw [Frame.stateAt_of_le (by omega), ← Frame.stateAt_of_le hl]; exact hk
            | some e => rw [Frame.stateAt_succ he, hk]; rfl
          · obtain rfl : j = k + 1 := by omega
            exact h
      tracked := ht
      state_cases := fun he => by
        rcases Frame.fired hC hX he with ⟨σ, _, hσ, -⟩ | h
        · cases σ with
          | none => exact absurd hσ (ht _ _ (Frame.lt_of_get hX he))
          | some d => exact .inl ⟨d, hσ⟩
        · exact .inr h
      inv := fun hg hσ => (hrf hg hσ).1
      event := fun hg he hσ => by
        obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Frame.fired_site hC hX he hσ
        exact site_event hpre hg hat hinv hc hf
      index := fun hg hk hσ => by
        have h := (hrf hg hσ).2.1
        rwa [List.length_take, Nat.min_eq_left hk] at h
      reducer := fun hg hσ => (hrf hg hσ).2.2.1
      input := fun {g k d} hg hσ hne => by
        obtain ⟨-, hlen, -, hin, -⟩ := hrf hg hσ
        obtain ⟨bs, h0, hv⟩ := hin hne
        have hk : 0 < k := by
          have : 0 < d.idx g := by
            obtain ⟨s, v, i, acc, sm⟩ := d
            cases s <;> simp [D.idx] at hne ⊢; split <;> omega
          rw [List.length_take] at hlen; omega
        refine ⟨bs, ?_, hv⟩
        rw [List.getElem?_take, ite_eq_left hk] at h0; exact h0
      sum := fun {g k d} hg hσ hs => by
        obtain ⟨hi, hlen, -, -, hsum⟩ := hrf hg hσ
        rw [hsum hs]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < d.i := Finset.mem_range.mp hj
        have hlt : 3 + j < k := by
          rw [List.length_take] at hlen
          rcases hs with hs | hs
          · simp only [D.idx, hs] at hlen; omega
          · have := (hi.out hs).2; simp only [D.idx, hs] at hlen; omega
        rw [List.getElem?_take, ite_eq_left hlt]; rfl
      dead := fun {g k} hg hk hσ => by
        obtain ⟨j, d, hj, hσj, hσj'⟩ := Frame.first_stop ht hg hσ
        obtain ⟨e, he⟩ : ∃ e, X.get (g, j) = some e :=
          ⟨_, List.getElem?_eq_getElem (show j < (X.tr g).length by omega)⟩
        refine ⟨j, d, e, hj, hσj, he, ?_⟩
        have hn : next g d e = none := by rw [Frame.stateAt_succ he, hσj] at hσj'; exact hσj'
        obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Frame.fired_site hC hX he hσj
        have hev := site_event hpre hg hat hinv hc hf
        obtain ⟨s, v, i, acc, sm⟩ := d
        cases s with
        | input =>
          obtain ⟨bs, rfl⟩ := hev
          exact .inr ⟨_, _, bs, rfl, .inl ⟨rfl, fun w hw hb => by simp [next, hw, hb] at hn⟩⟩
        | share => simp [next] at hn
        | bar => simp only [next] at hn; split_ifs at hn
        | sum =>
          obtain ⟨bs, rfl⟩ := hev
          refine .inr ⟨_, _, bs, rfl, .inr ⟨rfl, fun y hy => ?_⟩⟩
          simp only [next, hy] at hn
          cases hr : Assumption.addEReal sm y with
          | none => rfl
          | some r => simp only [hr] at hn; split_ifs at hn
        | out => simp [next] at hn
        | exit => exact .inl rfl
      ub := fun hg he => by
        rcases Code.ub_stopped (hC _ hg) (tmplOk hpre hg) (hX.thr _ hg) he with h | h
        · exact h
        · exact absurd h (ht _ _ hg)
      bar_aligned := by simp only [pcsVal, pc_bar_0]; decide +kernel
      noBarArrive := noBarArrive_of_flags (by decide +kernel : staticFlags.noBarArrive = true)
      count_le := fun g hg => by
        have h := Frame.count_le (C := code A B L) hC hX hg ht siteRank (fun _ => false) 0
          (fun _ _ _ _ _ _ _ hn => by simpa using rank_step hn)
        have hr : siteRank (code A B L g).init ≤ 261 := by simp [code, siteRank]
        simp only [Nat.zero_mul, Nat.add_zero] at h; omega
      plain_extends := fun hub {g} hp hbar =>
        Descent.plain_extends noTma noShfl noAtomic hC hX ht hub hp init_not_bar hbar (ext_wf X g) }

end

end PTX.Kernels.BlockSum.Proof

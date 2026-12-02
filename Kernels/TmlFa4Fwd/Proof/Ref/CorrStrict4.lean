-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
public import Kernels.TmlFa4Fwd.Data.Paths6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.RegisterFrame
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrictBase

public section

/-! ## The value-dependent sites -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site fv fRecip)
open PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Vals

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Tags after an explicit run that writes only `W`. -/
theorem envTyped_upd {new old : List (Nat × VTag)} {W : List Nat} {u t : TState}
    (hn : EnvTyped new t) (ho : EnvTyped old u) (hfr : ∀ r, r ∉ W → t.regs r = u.regs r) :
    EnvTyped (new ++ old.filter fun x => !W.contains x.1) t := by
  intro r tg hl
  rw [lookup_append] at hl
  cases h1 : new.lookup r with
  | some tg1 =>
    rw [h1] at hl
    cases hl
    exact hn r _ h1
  | none =>
    rw [h1] at hl
    simp only [Option.none_or] at hl
    rw [lookup_filter_key (q := fun r => !W.contains r)] at hl
    split at hl
    · rename_i hq
      simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
        beq_iff_eq] at hq
      rw [hfr r (fun hm => hq r hm rfl)]
      exact ho r tg hl
    · cases hl

theorem nw_not {s r : Nat} {ins : Instr}
    (h : (sAtC s).any (fun i => !(nwW i.op).contains r) = true)
    (hc : kernel.code[s]? = some ins) : r ∉ nwW ins.op := by
  cases hs : sAtC s with
  | none => rw [hs] at h; cases h
  | some i =>
    obtain rfl := ins_of hs hc
    rw [hs] at h
    simpa using h

/-- The reciprocal chain `setp.ne; selp; rcp` of a final stage. -/
theorem rcp_chain {L : Launch} {g pc dp ds dr sum : Nat} {x : ℝ} {t : TState}
    (hpc : t.pc = pc) (hge : 7746 ≤ pc) (hflt : t.fault = none)
    (h1 : kernel.code[pc]? = some ⟨none, .float (setpNeInstr dp sum)⟩)
    (h2 : kernel.code[pc + 1]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some ds],
      [.reg sum, .f32imm 1065353216, .reg dp]⟩⟩)
    (h3 : kernel.code[pc + 2]? = some ⟨none, .float (rcpInstr true dr ds)⟩)
    (hsum : t.regs sum = some (fv x)) (hdp : sum ≠ dp) (hds : dp ≠ ds) (hdr : dp ≠ dr) :
    ∃ t3 : TState, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t3 ∧
      t3.pc = pc + 3 ∧ t3.fault = none ∧
      EnvTyped [(dr, .float .f32), (dp, .pred)] t3 ∧
      (∀ r, r ∉ [dp, ds, dr] → t3.regs r = t.regs r) := by
  set b0 := Assumption.erealCompare .ne (x : EReal) (0 : ℝ) with hb0
  have s1 := tau_setp_f32_ne_zero (L := L) (g := g) (hpc ▸ hge) (hpc ▸ h1) hflt hsum
  set t1 := PTX.next (setReg t dp (.pred b0)) with ht1
  have hp1 : t1.pc = pc + 1 := by simp [t1, PTX.next, setReg, hpc]
  have s2 := tau_selp_f32 (L := L) (g := g) (d := ds) (p := dp) (a := .reg sum)
    (b := .f32imm 1065353216) (va := fv x) (vb := .bits 32 (BitVec.ofNat 64 1065353216))
    (bv := b0) (t := t1) (by omega) (hp1 ▸ h2) (by simpa [t1, PTX.next, setReg] using hflt)
    (by simp [t1, PTX.next, setReg])
    (by simp [t1, PTX.next, setReg, Function.update_of_ne hdp, readValue, readReg, hsum,
      pure, Except.pure])
    rfl rfl rfl rfl
  set va : Value := if b0 then fv x else .bits 32 (BitVec.ofNat 64 1065353216) with hva
  set t2 := PTX.next (setReg t1 ds va) with ht2
  have hp2 : t2.pc = pc + 2 := by simp [t2, PTX.next, setReg, hp1]
  have hx : valFloat .f32 va = .ok (recipV x) := by
    by_cases h0 : x = 0
    · have hb : b0 = false := by simp [b0, Assumption.erealCompare, h0]
      have hv : valFloat .f32 (b32 1065353216) = .ok ((1 : ℚ) : ℝ) :=
        valFloat_b32 (by decide +kernel) (by decide)
      simp only [va, hb, Bool.false_eq_true, ↓reduceIte]
      simpa [b32, recipV, h0] using hv
    · have hb : b0 = true := by simp [b0, Assumption.erealCompare, h0]
      simp only [va, hb, ↓reduceIte, recipV_of_ne h0]
      rfl
  have s3 := tau_rcp_of (L := L) (g := g) (d := dr) (a := ds) (x := x) (va := va) (t := t2)
    (by omega) (hp2 ▸ h3) (by simpa [t2, t1, PTX.next, setReg] using hflt)
    (by simp [t2, PTX.next, setReg]) hx
  refine ⟨PTX.next (setReg t2 dr (fv (fRecip x))), .head s1 (.head s2 (.single s3)),
    by change t2.pc + 1 = pc + 3; omega, by simpa [t2, t1, PTX.next, setReg] using hflt,
    ?_, ?_⟩
  · intro r tg hl
    have hm := mem_of_lookup hl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fv (fRecip x), by simp [PTX.next, setReg], fRecip x, rfl⟩
    · exact ⟨.pred b0, by simp [t2, t1, PTX.next, setReg, Function.update_of_ne hds,
        Function.update_of_ne hdr], b0, rfl⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨hr1, hr2, hr3⟩ := hr
    simp [t2, t1, PTX.next, setReg, Function.update_of_ne hr1, Function.update_of_ne hr2,
      Function.update_of_ne hr3]

theorem fsum_regs : Correction.fSumRegAt 0 = 6512 ∧ Correction.fSumRegAt 1 = 1653 := by
  constructor <;> kernel_rfl

theorem f_farr : ∀ st : Fin 2, nwS (Site.pc (.farr st)) startEnv = true := by decide +kernel

set_option maxRecDepth 4096 in
/-- **The landing of a final stage's arrival**: the reciprocal chain on the row sum. -/
theorem hand_farr (hp : Pre p L m) (st : Fin 2) (v : Correction.V) (kk : Fin 4) (e : Event) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.farr st, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc, hsub, hacc, hflt, hst, hsr⟩, hdat⟩ := ha
  have hse := startEnv_of hst
  unfold QC at hq
  rw [hpc] at hq
  refine land_nw (f_farr st) hc hpc hflt hq hse hf ?_
  intro u hpu hfu hin hfr
  fin_cases st
  · have h1 : t.regs 6512 = some (fv v.rs0) := by rw [← fsum_regs.1]; exact hdat.1
    obtain ⟨t3, hr3, hp3, hf3, ht3, hfr3⟩ := rcp_chain (L := L) (g := g) (pc := 8469)
      (dp := 739) (ds := 6514) (dr := 6515) (sum := 6512) (x := v.rs0) hpu (by decide) hfu
      (sAtC_kernel rfl) (sAtC_kernel rfl) (sAtC_kernel rfl)
      ((hfr 6512 (nw_not (s := 8468) (by decide +kernel) hc)).trans h1) (by decide) (by decide)
          (by decide)
    refine LandQ.of_rtg hr3 ?_
    have he := envTyped_upd ht3 hin hfr3
    exact LandQ.seg hp (lo := 8472) (n := 1) (envOut := qtab 8473)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hp3 hf3 he fun _ p0 f0 e0 _ =>
      LandQ.stop (pc := 8473) (by decide +kernel) (by decide +kernel) p0 f0 e0
  · have h1 : t.regs 1653 = some (fv v.rs1) := by rw [← fsum_regs.2]; exact hdat.2.2.2.1
    obtain ⟨t3, hr3, hp3, hf3, ht3, hfr3⟩ := rcp_chain (L := L) (g := g) (pc := 8765)
      (dp := 740) (ds := 6794) (dr := 6795) (sum := 1653) (x := v.rs1) hpu (by decide) hfu
      (sAtC_kernel rfl) (sAtC_kernel rfl) (sAtC_kernel rfl)
      ((hfr 1653 (nw_not (s := 8764) (by decide +kernel) hc)).trans h1) (by decide) (by decide)
          (by decide)
    refine LandQ.of_rtg hr3 ?_
    have he := envTyped_upd ht3 hin hfr3
    exact LandQ.seg hp (lo := 8768) (n := 1) (envOut := qtab 8769)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hp3 hf3 he fun _ p0 f0 e0 _ =>
      LandQ.stop (pc := 8769) (by decide +kernel) (by decide +kernel) p0 f0 e0

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## Explicit runs of the scheduler crossings -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Pcc
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard6
open PTX.Kernels.TmlFa4Fwd.Proof.Cert.Paths6

noncomputable section
set_option maxRecDepth 4096

theorem not_swExp2_of_ge {pc : Nat} (h : 7746 ≤ pc) : pc ∉ Assumptions.swExp2Sites := by
  intro hm
  have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7746 := by decide
  exact Nat.not_lt.mpr h (hlt pc hm)

theorem execLocalA_corr_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : 7746 ≤ t.pc) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) hop]
  rfl

theorem execInstr_all_eq_nil {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : 7746 ≤ t.pc) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  simp only [execInstr]
  split_ifs <;> try rfl
  cases guardHolds t ins.guard with
  | error _ => rfl
  | ok b =>
    cases b with
    | false => rfl
    | true => simp [execLocalA_corr_core hpc hop, execLocalA_nil]

theorem execPath_all_eq_nil {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (h : path.all (fun e => decide (7746 ≤ e.1) && Assumptions.coreOp e.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpc, hop⟩, hrest⟩ := h
    simp only [execPath]
    split_ifs with heq
    · rw [execInstr_all_eq_nil (heq ▸ hpc) hop]
      cases execInstr [] L g e.2 t with
      | none => rfl
      | some t' => exact ih hrest
    · rfl

theorem execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
    {c : Bool} {va vb : BitVec 64} (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t 32 a = .ok (.bits 32 va))
    (hb : readValue L g t 32 b = .ok (.bits 32 vb)) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp rfl]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, Value.bytes, pure, Except.pure]

theorem execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool} {va vb : BitVec 64}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok (.bits 32 va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok (.bits 32 vb))
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := execInstr_selp_b32 rfl hloc hp ha hb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

theorem execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
    {va vb : BitVec 64} {q : Int} (hf : t.fault = none)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g t 32 a = .ok va) (hb : readBits L g t 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q) :
    execInstr [] L g ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩ t =
      some (PTX.next (setReg t d (.bits 32 (intBits 32 q)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind, pure, Except.pure, intResult]

theorem execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
    {rest : List (Nat × Instr)} {m : List (Nat × Value)} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {t' : TState} {va vb : BitVec 64} {q : Int}
    (hpc : pc = pc0)
    (hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [a, b]⟩).isLocal = true)
    (ha : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 a = .ok va)
    (hb : readBits L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ 32 b = .ok vb)
    (hd : intDiv .s 32 va vb = .ok q)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits 32 (intBits 32 q)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.div, .int .s 32, false, [some d], [a, b]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := execInstr_div_s32_ok rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

theorem corr_mod32_mod64 (n : Nat) :
    n % 2 ^ 32 % 2 ^ 64 = n % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)

theorem corr_mod64_mod32_lit (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

theorem corr_mod32_mod64_lit (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

theorem corr_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, corr_mod32_mod64, Nat.mod_mod]

theorem corr_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, corr_mod32_mod64, Nat.mod_mod]

theorem corr_trunc32_ofNat (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (show 2 ^ 32 ∣ 2 ^ 64 by decide)]

theorem corr_trunc32_add_ofNat (a b : Nat) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 ((a + b) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, corr_mod32_mod64]
  have h1 : a % 2 ^ 64 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  have h2 : b % 2 ^ 64 % 2 ^ 32 = b % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  have h3 : (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 64 = a % 2 ^ 32 + b % 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3, ← Nat.add_mod]

theorem intDiv_of_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

theorem intDiv_of_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

theorem execPath_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

theorem code_of_checkCodeTable_getElem {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

theorem corr_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

theorem option_some_ite_true {α : Type _} {c : Prop} [Decidable c] {a b w : α}
    (hc : c) (h : some a = some w) : some (if c then a else b) = some w := by
  simpa [hc] using h

theorem option_some_ite_false {α : Type _} {c : Prop} [Decidable c] {a b w : α}
    (hc : ¬ c) (h : some b = some w) : some (if c then a else b) = some w := by
  simpa [hc] using h

theorem execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

theorem execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

theorem tstate_eta_none {t : TState} (h : t.fault = none) :
    t = ⟨t.pc, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  cases t with
  | mk pc regs cf sub acc fault =>
    cases h
    exact congrArg (fun r => TState.mk pc r cf sub acc none) (funext fun _ => rfl)

local macro "pcc_corr_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply option_some_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply option_some_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, corr_mod32_mod64, corr_mod64_mod32_lit, corr_mod32_mod64_lit,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  corr_trunc32_idem, corr_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply execPath_cons_selp
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readReg, PTX.V5.Tactics.reduceToRegsOver, PTX.V5.Cert.toRegsOver_nil,
             Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
             Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply execPath_cons_div_s32_ok
         (on_goal 1 => first | rfl | omega)
         (on_goal 1 => rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           simp only [PTX.readBits, PTX.readReg, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Cert.toRegsOver_nil, bind, Except.bind, pure, Except.pure, Nat.mod_mod,
             BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; rfl)
         (on_goal 1 =>
           (simp only [r32, i32, w32, b32, ctaW, headsW, paramW, laneW,
              scmp, scmpi, shl, shrs, sel, min32, mul32, add32, sub32, xor32, not32, sdiv, fdiv,
              corr_mod32_mod64, corr_trunc32_idem, corr_toSigned32_trunc, corr_trunc32_ite,
              Bool.false_eq_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat,
              Nat.reducePow, Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]; first | rfl | assumption))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "pcc_corr" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_all_eq_nil (by decide)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat pcc_corr_step [$ts,*])
    try rfl))

local macro "over_fresh" : tactic =>
  `(tactic| exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
    (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr))

theorem setReg_regs_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

theorem w10_nsr {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := setReg_regs_ne h

theorem w10_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

theorem w10_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

theorem w10_readBits_reg {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : ∃ bv, readBits L g t 32 (.reg r) = .ok bv :=
  ⟨_, by simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]; rfl⟩

theorem w10_readValue {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readValue L g t 32 (.reg r) = .ok (w32 x) := by
  simp [readValue, readReg, h, pure, Except.pure]


abbrev w10_r27 (x : BitVec 64) : BitVec 64 :=
  let r19 := shl x 8
  let k := paramW 800
  sel (scmp .gt .s (shrs r19 3) k) (sel (scmp .gt .s (shrs r19 4) k)
    (sel (scmp .gt .s (shrs r19 5) k) (sel (scmp .gt .s (shrs r19 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)

def kStart : List Nat :=
  [1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]

def kRowBase : List Nat := [1612, 1613, 1614]
def kRoleLane : List Nat := kRowBase ++ [1615, 1616]

def w10_keep : List Nat :=
  kStart ++ kRoleLane ++ [685, 7142, 1618, 7277, 7152, 5916]

private theorem w10_st1 {L : Launch} {g : Nat} {t : TState} {x cta r126 pv heads : BitVec 64}
    (hpc : t.pc = 7885) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h5916 : t.regs 5916 = some (w32 x)) (h1618 : t.regs 1618 = some (w32 cta))
    (h1623 : t.regs 1623 = some (w32 r126)) (h7275 : t.regs 7275 = some (w32 pv))
    (h7158 : t.regs 7158 = some (w32 (paramW 800)))
    (h7142 : t.regs 7142 = some (w32 heads)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_888.take 17) t = some t1 ∧
      t1.pc = 7902 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 5918 = some (w32 (sub32 cta (add32 r126 pv))) ∧
      t1.regs 5928 = some (w32 (min32 (w10_r27 x) heads)) ∧
      t1.regs 5929 = some (w32 (mul32 (min32 (w10_r27 x) heads) x)) ∧
      ∀ r ∈ w10_keep, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_888, hpc, hsub, hacc, h5916, h1618, h1623, h7275, h7158, h7142,
      w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by over_fresh⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

abbrev w10_fd (n d q : BitVec 64) : BitVec 64 :=
  add32 q (sel (scmp .ne .b n (mul32 d q) && scmpi .lt .s (xor32 d n) 0) (i32 (-1)) (i32 0))

private theorem w10_st2 {L : Launch} {g : Nat} {t : TState} {n1 d1 r28 q heads : BitVec 64}
    (hpc : t.pc = 7903) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h5918 : t.regs 5918 = some (w32 n1)) (h5929 : t.regs 5929 = some (w32 d1))
    (h5928 : t.regs 5928 = some (w32 r28)) (h5930 : t.regs 5930 = some (w32 q))
    (h7142 : t.regs 7142 = some (w32 heads)) :
    ∃ t1, execPath Assumptions.all L g ((Paths6.path_entry_888.drop 18).take 14) t = some t1 ∧
      t1.pc = 7917 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 5936 = some (w32 (sub32 n1 (mul32 (w10_fd n1 d1 q) d1))) ∧
      t1.regs 5937 = some (w32 (mul32 (w10_fd n1 d1 q) r28)) ∧
      t1.regs 5940 = some (w32 (sel (scmp .gt .s (add32 (mul32 (w10_fd n1 d1 q) r28) r28) heads)
        (sub32 heads (mul32 (w10_fd n1 d1 q) r28)) r28)) ∧
      ∀ r ∈ w10_keep, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_888, hpc, hsub, hacc, h5918, h5929, h5928, h5930, h7142,
      w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by over_fresh⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

theorem w10_rb {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (r32 x) := by
  simp [readBits, readReg, h, w32, r32, bind, Except.bind, pure, Except.pure]

theorem execPath_tau {L : Launch} {g : Nat} {t t' : TState} {path : List (Nat × Instr)}
    (hok : checkCodeTable kernel path) (h : execPath Assumptions.all L g path t = some t') :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' :=
  run_rtg (runPath_generic hok h)

theorem dst_tiles : dstRegAt 7780 = 7142 ∧ dstRegAt 7803 = 1618 ∧ dstRegAt 7870 = 1623 ∧
    dstRegAt 7881 = 7275 ∧ dstRegAt 7882 = 7158 ∧ dstRegAt 7768 = 685 ∧
    dstRegAt 7875 = 7277 ∧ dstRegAt 7883 = 7152 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem role_regs {L : Launch} {g : Nat} {t : TState} (h : RoleLaneRegs L g t) :
    (∃ x, t.regs 1612 = some (.bits 32 x)) ∧ (∃ x, t.regs 1613 = some (.bits 32 x)) ∧
    (∃ x, t.regs 1616 = some (.bits 32 x)) := by
  have e1 : dstRegAt 7748 = 1612 := by kernel_rfl
  have e2 : dstRegAt 7749 = 1613 := by kernel_rfl
  have e3 : dstRegAt 7755 = 1616 := by kernel_rfl
  obtain ⟨⟨h1, h2, -⟩, -, h3⟩ := h
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩

theorem checkCodeTable_take {path : List (Nat × Instr)} (h : checkCodeTable kernel path)
    (n : Nat) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]; exact congrArg (List.take n) h

theorem checkCodeTable_drop {path : List (Nat × Instr)} (h : checkCodeTable kernel path)
    (n : Nat) : checkCodeTable kernel (path.drop n) := by
  simp only [checkCodeTable, List.map_drop]; exact congrArg (List.drop n) h

theorem w9_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, Launch.oneDim_ctaidOf hp.cluster.2.2, Dim3.get]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

private theorem w11_tf_a {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 7802) (hflt : t.fault = none)
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7272 : t.regs 7272 = some (w32 x)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_866.take 2) t = some t1 ∧
      t1.pc = 7804 ∧ t1.fault = none ∧ t1.sub = t.sub ∧ t1.acc = t.acc ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 1618 = some (w32 (ctaW L g)) ∧
      t1.regs 7274 = some (w32 (mul32 x (headsW p))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_866, hpc, hflt, h7142, h7272, ctaW, mul32, w32, r32, i32,
      truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [ctaW, w32, corr_trunc32_ofNat]
    · simp [mul32, w32, r32, truncBits]

private theorem w11_tf_b {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 7804) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7274 : t.regs 7274 = some (w32 (mul32 x (headsW p))))
    (hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_866.drop 2) t = some t1 ∧
      t1.pc = 7864 ∧ t1.fault = none ∧ t1.sub = t.sub ∧ t1.acc = t.acc ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272, 1618, 7274] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 7273 = some (w32 (i32 0)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_866, hpc, hflt, h1618, h7274, hgt, scmp, w32, r32, i32,
      truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_⟩
    simp [w32, i32, corr_trunc32_ofNat]

private theorem w11_tf_c {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 7804) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7274 : t.regs 7274 = some (w32 (mul32 x (headsW p))))
    (hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_866.drop 2 ++ Paths6.path_entry_867)
        t = some t1 ∧
      t1.pc = 7810 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272, 1618] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 1619 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 7268 = some (w32 (mul32 x (headsW p))) ∧
      t1.regs 7273 = some (w32 (i32 0)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_866, Paths6.path_entry_867, hpc, hflt, h1618, h7274, hgt',
      scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_, ?_⟩
    · simp [ctaW, addi, w32, r32, i32, truncBits]
    · simp [mul32, w32, r32, truncBits]
    · simp [w32, i32, corr_trunc32_ofNat]

private theorem w11_tl_a {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7860) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7272 : t.regs 7272 = some (w32 x))
    (hle : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_880 ++ Paths6.path_entry_881) t =
        some t1 ∧
      t1.pc = 7810 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7273, 7270, 7271,
            7272] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7268 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_880, Paths6.path_entry_881, hpc, hflt, h1618, h7142, h7268,
      h7272, hle, mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_tl_b {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7860) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7272 : t.regs 7272 = some (w32 x))
    (hle' : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_880 ++ Paths6.path_entry_881) t =
        some t1 ∧
      t1.pc = 7864 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7273, 7270, 7271,
            7272] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7274 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_880, Paths6.path_entry_881, hpc, hflt, h1618, h7142, h7268,
      h7272, hle', mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_ts_b {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 9126) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7284 : t.regs 7284 = some (w32 x))
    (hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_1070 t = some t1 ∧
      t1.pc = 9187 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 7285 = some (w32 (i32 0)) ∧
      t1.regs 7286 = some (w32 (mul32 x (headsW p))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1070, hpc, hflt, h1618, h7143, h7284, hgt, scmp, mul32, w32,
      r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [w32, i32, corr_trunc32_ofNat]
    · simp [mul32, w32, r32, truncBits]

private theorem w11_ts_c {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 9126) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7284 : t.regs 7284 = some (w32 x))
    (hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1070 ++ Paths6.path_entry_1071) t =
        some t1 ∧
      t1.pc = 9133 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 1658 = some (w32 (addi (ctaW L g) 1)) ∧
      t1.regs 7280 = some (w32 (mul32 x (headsW p))) ∧
      t1.regs 7285 = some (w32 (i32 0)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1070, Paths6.path_entry_1071, hpc, hflt, h1618, h7143, h7284,
      hgt', scmp, mul32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_, ?_⟩
    · simp [ctaW, addi, w32, r32, i32, truncBits]
    · simp [mul32, w32, r32, truncBits]
    · simp [w32, i32, corr_trunc32_ofNat]

private theorem w11_tl2_a {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9183) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7284 : t.regs 7284 = some (w32 x))
    (hle : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1084 ++ Paths6.path_entry_1085) t =
        some t1 ∧
      t1.pc = 9133 ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7285, 7282, 7283,
            7284] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7280 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1084, Paths6.path_entry_1085, hpc, hflt, h1618, h7143, h7280,
      h7284, hle, mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem w11_tl2_b {p : Params} {L : Launch} {g : Nat} {x acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9183) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7284 : t.regs 7284 = some (w32 x))
    (hle' : scmp .le .s (mad32 x (headsW p) acc) (ctaW L g) = false) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1084 ++ Paths6.path_entry_1085) t =
        some t1 ∧
      t1.pc = 9187 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7285, 7282, 7283,
            7284] : List Nat), t1.regs r = t.regs r) ∧
      t1.regs 7286 = some (w32 (mad32 x (headsW p) acc)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1084, Paths6.path_entry_1085, hpc, hflt, h1618, h7143, h7280,
      h7284, hle', mad32, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_⟩
    simp [mad32, w32, r32, truncBits]

private theorem lhf_ge {p : Params} {L : Launch} {g : Nat} {grp : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p false) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_881) t =
        some t1 ∧ t1.pc = 7864 ∧ t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7270, 7271, 7272] : List Nat),
          t1.regs r = t.regs r) ∧
        t1.regs 7273 = some (w32 (min32 (addi grp 31) (batchOf p false))) ∧
        t1.regs 7274 = some (w32 (addi (ctaW L g) 1)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_881, hpc, hflt, hba, h1618, h1619,
      h7273, hge, hcl, batchOf, scmp, b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [min32, addi, batchOf, w32, r32, i32, truncBits, PTX.compare]
    · simp [addi, w32, r32, i32, truncBits]

private theorem lhf_lt {p : Params} {L : Launch} {g : Nat} {grp : BitVec 64} {t : TState}
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_868 t = some t1 ∧ t1.pc = 7815 ∧
        t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268, 7270, 7271,
          7272] : List Nat), t1.regs r = t.regs r) ∧
        t1.regs 1620 = some (w32 (addi grp 31)) ∧
        t1.regs 7273 = some (w32 (min32 (addi grp 31) (batchOf p false))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_868, hpc, hflt, hba, h1619, h7273, hge', batchOf, scmp, b32,
      w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [addi, w32, r32, i32, truncBits]
    · simp [min32, addi, batchOf, w32, r32, i32, truncBits, PTX.compare]

private theorem lht_ge {p : Params} {L : Launch} {g : Nat} {grp : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p true) = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1085) t =
        some t1 ∧ t1.pc = 9187 ∧ t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
          t1.regs r = t.regs r) ∧
        t1.regs 7285 = some (w32 (min32 (addi grp 31) (batchOf p true))) ∧
        t1.regs 7286 = some (w32 (addi (ctaW L g) 1)) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1085, hpc, hflt, h1618, h7153, h1658,
      h7285, hge, hcl, batchOf, paramW, scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
    · simp [addi, w32, r32, i32, truncBits]

private theorem lht_lt {p : Params} {L : Launch} {g : Nat} {grp : BitVec 64} {t : TState}
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_1072 t = some t1 ∧ t1.pc = 9138 ∧
        t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280, 7282, 7283,
          7284] : List Nat), t1.regs r = t.regs r) ∧
        t1.regs 1659 = some (w32 (addi grp 31)) ∧
        t1.regs 7285 = some (w32 (min32 (addi grp 31) (batchOf p true))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1072, hpc, hflt, h7153, h1658, h7285, hge', batchOf, paramW,
      scmp, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, by over_fresh, ?_, ?_⟩
    · simp [addi, w32, r32, i32, truncBits]
    · simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Pcc

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site D V w32 Data.code afterTiles coords dstRegAt)
open PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Pcc

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

set_option maxRecDepth 4096 in
/-- **The landing of the first pass's tile count**: the coordinate divisions are defined by the
value machine's step. -/
theorem hand_tiles (hp : Pre p L m) (v : V) (kk : Fin 4) (e : Event) (d' : D)
    (hn : (Data.code p L g).next ⟨.tiles false, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.tiles false, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, hsub0, hacc0, hflt0, hst, hsr⟩, -⟩ := ha
  have hse := startEnv_of hst
  obtain ⟨hrl, h685, h7142, h1618, h1623, -, -, h7277, h7275, h7152, h7158⟩ := hsr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := dst_tiles
  rw [e1] at h7142; rw [e2] at h1618; rw [e3] at h1623; rw [e4] at h7275
  rw [e5] at h7158; rw [e6] at h685; rw [e7] at h7277; rw [e8] at h7152
  have hk : kk = 0 := hi.elim id False.elim
  subst hk
  have hsub : t.sub = 0 := hsub0
  obtain ⟨md, a, b, c, recv, ok, rfl, rfl⟩ :=
    fires_sh (sh_of (s := 7884) (d := 5916) (by decide +kernel) hc) hf
  simp only [Data.code, Correction.succ] at hn
  split at hn
  rotate_left
  · cases hn
  rename_i x
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hn
  obtain ⟨d1, had, -⟩ := hn
  unfold afterTiles at had
  simp only at had
  split_ifs at had with hd1 hd2
  have hpcu : (PTX.next (setReg t 5916 (w32 x))).pc = 7885 := by
    change t.pc = 7884 at hpc0
    simp [PTX.next, setReg, hpc0]
  obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, h18_1, h28_1, h29_1, hfr1⟩ :=
    w10_st1 (L := L) (g := g) (x := x) hpcu hsub hacc0 hflt0 (by simp [PTX.next, setReg])
      ((w10_nsr (by decide)).trans h1618) ((w10_nsr (by decide)).trans h1623)
      ((w10_nsr (by decide)).trans h7275) ((w10_nsr (by decide)).trans h7158)
      ((w10_nsr (by decide)).trans h7142)
  obtain ⟨q1, hq1, hq1'⟩ := intDiv_of_divOk_true hd1
  have hdiv1 : execPath Assumptions.all L g [Paths6.path_entry_888[17]] t1 =
      some (PTX.next (setReg t1 5930 (w32 (sdiv (coords p L g { v.sc with nt := x }).n1
        (coords p L g { v.sc with nt := x }).d1)))) := by
    have h17 : Paths6.path_entry_888[17] = (7902, ⟨none, .int ⟨.div, .int .s 32, false,
        [some 5930], [.reg 5918, .reg 5929]⟩⟩) := rfl
    rw [h17, execPath_all_eq_nil (by decide)]
    simp only [execPath, hpc1, ↓reduceIte]
    rw [execInstr_div_s32_ok hf1 rfl (w10_rb h18_1) (w10_rb h29_1) hq1, hq1']
    rfl
  have hpcu1 : (PTX.next (setReg t1 5930 (w32 (sdiv (coords p L g
      { v.sc with nt := x }).n1 (coords p L g { v.sc with nt := x }).d1)))).pc = 7903 := by
    simp [PTX.next, setReg, hpc1]
  obtain ⟨t2, hx2, hpc2, hsub2, hacc2, hf2, h36_2, h37_2, h40_2, hfr2⟩ :=
    w10_st2 (L := L) (g := g) hpcu1 hsub1 hacc1 hf1 ((w10_nsr (by decide)).trans h18_1)
      ((w10_nsr (by decide)).trans h29_1) ((w10_nsr (by decide)).trans h28_1)
      (by simp only [PTX.next, setReg, Function.update_self]; rfl)
      ((w10_nsr (by decide)).trans ((hfr1 7142 (by decide)).trans
        ((w10_nsr (by decide)).trans h7142)))
  obtain ⟨q2, hq2, hq2'⟩ := intDiv_of_divOk_true hd2
  have hdiv2 : execPath Assumptions.all L g [Paths6.path_entry_888[32]] t2 =
      some (PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g { v.sc with nt := x }).n2
        (coords p L g { v.sc with nt := x }).d2)))) := by
    have h32 : Paths6.path_entry_888[32] = (7917, ⟨none, .int ⟨.div, .int .s 32, false,
        [some 5941], [.reg 5936, .reg 5940]⟩⟩) := rfl
    rw [h32, execPath_all_eq_nil (by decide)]
    simp only [execPath, hpc2, ↓reduceIte]
    rw [execInstr_div_s32_ok hf2 rfl (w10_rb h36_2) (w10_rb h40_2) hq2, hq2']
    rfl
  set t3 := PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g { v.sc with nt := x }).n2
    (coords p L g { v.sc with nt := x }).d2))) with ht3
  have hx : execPath Assumptions.all L g (Paths6.path_entry_888.take 33)
      (PTX.next (setReg t 5916 (w32 x))) = some t3 := by
    have hsp : Paths6.path_entry_888.take 33 = Paths6.path_entry_888.take 17 ++
        [Paths6.path_entry_888[17]] ++ (Paths6.path_entry_888.drop 18).take 14 ++
        [Paths6.path_entry_888[32]] := by rfl
    rw [hsp, execPath_append, execPath_append, execPath_append, hx1, Option.bind_some, hdiv1,
      Option.bind_some, hx2, Option.bind_some, hdiv2]
  have hrt := execPath_tau (execPath_take_ok Paths6.path_entry_888_ok) hx
  have p3 : t3.pc = 7918 := by simp [t3, PTX.next, setReg, hpc2]
  have f3 : t3.fault = none := by simpa [t3, PTX.next, setReg] using hf2
  have hk2 : ∀ r ∈ w10_keep, r ≠ 5930 → r ≠ 5941 → r ≠ 5916 → t3.regs r = t.regs r :=
    fun r hr h1 h2 h3 => (w10_nsr h2).trans ((hfr2 r hr).trans ((w10_nsr h1).trans
      ((hfr1 r hr).trans (w10_nsr h3))))
  obtain ⟨⟨x12, h12⟩, ⟨x13, h13⟩, ⟨x16, h16⟩⟩ := role_regs hrl
  have hE : EnvTyped [(5941, .bits 32), (5940, .bits 32), (5937, .bits 32), (5936, .bits 32),
      (5916, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64), prd 685,
      (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
      (7152, .bits 32)] t3 := by
    intro r tg hl
    have hm := mem_of_lookup hl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w32 (sdiv (coords p L g { v.sc with nt := x }).n2
        (coords p L g { v.sc with nt := x }).d2), by simp only [t3, PTX.next, setReg,
          Function.update_self], _, rfl⟩
    · exact ⟨_, (w10_nsr (by decide)).trans h40_2, _, rfl⟩
    · exact ⟨_, (w10_nsr (by decide)).trans h37_2, _, rfl⟩
    · exact ⟨_, (w10_nsr (by decide)).trans h36_2, _, rfl⟩
    · refine ⟨_, ?_, x, rfl⟩
      exact (w10_nsr (by decide)).trans ((hfr2 5916 (by decide)).trans
        ((w10_nsr (by decide)).trans ((hfr1 5916 (by decide)).trans
          (by simp [PTX.next, setReg]))))
    · obtain ⟨w, hw, hs'⟩ := hse 1062 (.bits 32) (by decide)
      exact ⟨w, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans hw, hs'⟩
    · obtain ⟨w, hw, hs'⟩ := hse 2535 (.bits 32) (by decide)
      exact ⟨w, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans hw, hs'⟩
    · obtain ⟨w, hw, hs'⟩ := hse 7502 (.bits 64) (by decide)
      exact ⟨w, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans hw, hs'⟩
    all_goals first
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h685, _, rfl⟩
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h1618, _, rfl⟩
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h16, _, rfl⟩
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h13, _, rfl⟩
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h12, _, rfl⟩
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h7277, _, rfl⟩
      | exact ⟨_, (hk2 _ (by decide) (by decide) (by decide) (by decide)).trans h7152, _, rfl⟩
  refine LandQ.of_rtg hrt ?_
  exact
    LandQ.seg hp (lo := 7918) (n := 34)
      (envOut := [prd 723, (1632, .bits 32), (1631, .bits 32), (1630, .bits 32),
        (1629, .bits 32), (9605, .bits 64), (7276, .bits 32), (7502, .bits 64), prd 685,
        (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p3 f3 hE fun _ p0 f0 e0 _ =>
      LandQ.gbra (pc := 7952) (pr := 723) (tgt := 9201) (neg := false)
        (uni := false) (by decide +kernel) (by decide +kernel)
        p0 f0 e0
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.stop (pc := 9201) (by decide +kernel) (by decide +kernel) p1 f1 e1
        )
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 7953) (n := 2)
          (envOut := [(8991, .bits 64), (1632, .bits 32), (1631, .bits 32), (1630, .bits 32),
            (1629, .bits 32), (9605, .bits 64), (7276, .bits 32), prd 685, (1618, .bits 32),
            (1616, .bits 32), (1613, .bits 32), (1612, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 7955) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## The LSE sites -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site D V w32 Data.code dstRegAt fv paramW)
open PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Vals (tau_setp_f32_ne_zero tau_lse_seq setReg_regs_ne)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Tags carried over a run that leaves their registers. -/
theorem envTyped_frame {Ein Eout : List (Nat × VTag)} {u t : TState}
    (he : envEntails Ein Eout = true) (h : EnvTyped Ein u)
    (hfr : ∀ r, (Eout.map Prod.fst).contains r = true → t.regs r = u.regs r) :
    EnvTyped Eout t := by
  have h2 := envEntails_sound he h
  intro r tg hl
  have hm := mem_of_lookup hl
  rw [hfr r (List.contains_iff_mem.mpr (List.mem_map_of_mem (f := Prod.fst) hm))]
  exact h2 r tg hl

theorem lse_regs : dstRegAt 8447 = 7134 ∧ Correction.fMaxRegAt 0 = 6513 ∧
    Correction.fMaxRegAt 1 = 1654 ∧ Correction.fNePredAt 0 = 739 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem f_lse : nwS 9073 startEnv = true ∧ nwS 9056 startEnv = true := by decide +kernel

set_option maxRecDepth 4096 in
/-- The row-1 LSE: from pc 9074 to the end of its crossing. -/
theorem lse1_land (hp : Pre p L m) {u : TState} {E : List (Nat × VTag)} {v : V}
    (hpc : u.pc = 9074) (hf : u.fault = none) (hrs : 0 ≤ v.rs1)
    (hsum : u.regs 1653 = some (fv v.rs1)) (hmax : u.regs 1654 = some (Correction.mxVal v.rm1))
    (hsc : u.regs 7134 = some (w32 (paramW p.scaleLog2Bits))) (hE : EnvTyped E u)
    (hent : envEntails E [(7077, .bits 32), (7506, .bits 64), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32)] = true) : LandQ L g u := by
  have hst := tau_setp_f32_ne_zero (L := L) (g := g) (d := 742) (by omega)
    (by rw [hpc]; exact sAtC_kernel rfl) hf hsum
  obtain ⟨t5, hr5, hp5, f5, -, hfr5⟩ := tau_lse_seq hp
    (t := PTX.next (setReg u 742 (.pred (Assumption.erealCompare .ne (v.rs1 : EReal) (0 : ℝ)))))
    (dLg := 7078) (dFma := 7079) (dMul := 7080) (dSel := 1656) (rSum := 1653) (rMax := 1654)
    (rPred := 742) (rs := v.rs1) (rm := v.rm1)
    (.inr (by simp [PTX.next, setReg, hpc])) hf hrs
    (by simp only [PTX.next, setReg, hpc]; exact sAtC_kernel rfl)
    (by simp only [PTX.next, setReg, hpc]; exact sAtC_kernel rfl)
    (by simp only [PTX.next, setReg, hpc]; exact sAtC_kernel rfl)
    (by simp only [PTX.next, setReg, hpc]; exact sAtC_kernel rfl)
    (by simp [PTX.next, setReg_regs_ne, hsum])
    (by simp [PTX.next, setReg_regs_ne, hmax])
    (by simp [PTX.next, setReg_regs_ne, hsc])
    (by simp [PTX.next, setReg]) ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
  have p5 : t5.pc = 9079 := by rw [hp5]; simp [PTX.next, setReg, hpc]
  have e5 := envTyped_frame hent hE (fun r hr => by
    simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hr
    rw [hfr5 r (by omega) (by omega) (by omega) (by omega)]
    simp only [PTX.next, setReg]
    rw [Function.update_of_ne (by omega)])
  refine LandQ.of_rtg (.head hst hr5) ?_
  exact
    LandQ.seg hp (lo := 9079) (n := 2)
      (envOut := [prd 743, (7506, .bits 64), prd 685, (1618, .bits 32),
        (1616, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p5 f5 e5 fun _ p0 f0 e0 _ =>
      LandQ.gbra (pc := 9081) (pr := 743) (tgt := 9083) (neg := false)
        (uni := false) (by decide +kernel) (by decide +kernel)
        p0 f0 e0
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 9083) (n := 3)
          (envOut := [(7279, .bits 32), prd 744, (7153, .bits 32), (7506, .bits 64),
            prd 685, (1618, .bits 32), (1616, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.gbra (pc := 9086) (pr := 744) (tgt := 9090) (neg := false)
            (uni := false) (by decide +kernel) (by decide +kernel)
            p2 f2 e2
            (fun _ p3 f3 r3 =>
            have e3 := envTyped_of_regs e2 r3
            LandQ.stop (pc := 9090) (by decide +kernel) (by decide +kernel) p3 f3 e3
            )
            (fun _ p3 f3 r3 =>
            have e3 := envTyped_of_regs e2 r3
            LandQ.seg hp (lo := 9087) (n := 2)
              (envOut := [(7153, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32)])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              p3 f3 e3 fun _ p4 f4 e4 _ =>
              LandQ.stop (pc := 9089) (by decide +kernel) (by decide +kernel) p4 f4 e4
            )
        )
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.stop (pc := 9082) (by decide +kernel) (by decide +kernel) p1 f1 e1
        )

set_option maxRecDepth 4096 in
/-- **The landing of the row-0 LSE store.** -/
theorem hand_lse0 (hp : Pre p L m) (v : V) (kk : Fin 4) (e : Event) (d' : D)
    (hn : (Data.code p L g).next ⟨.lse 0, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.lse 0, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, -, -, hflt0, hst, hsr⟩, hdat⟩ := ha
  have hse := startEnv_of hst
  have hrs : 0 ≤ v.rs1 := by
    by_contra h
    simp [Data.code, Correction.succ, h] at hn
  have hsc : t.regs 7134 = some (w32 (paramW p.scaleLog2Bits)) := by
    rw [← lse_regs.1]; exact hsr.2.2.1.1
  obtain ⟨-, h1, h2⟩ := hdat
  rw [fsum_regs.2] at h1
  rw [lse_regs.2.2.1] at h2
  unfold QC at hq
  rw [hpc0] at hq
  refine land_nw f_lse.1 hc hpc0 hflt0 hq hse hf ?_
  intro u hpu hfu hin hfr
  have hnw : nwW ins.op = [] := by
    obtain rfl := ins_of (s := 9073) rfl hc
    rfl
  rw [hnw] at hfr
  exact lse1_land hp hpu hfu hrs ((hfr 1653 (by simp)).trans h1) ((hfr 1654 (by simp)).trans h2)
    ((hfr 7134 (by simp)).trans hsc) hin (by decide +kernel)

/-- The LSE branch at pc 9072. -/
theorem fdone_g (hp : Pre p L m) {u : TState} {v : V} (hpc : u.pc = 9072)
    (hf : u.fault = none) (hrs : 0 ≤ v.rs1)
    (hsum : u.regs 1653 = some (fv v.rs1)) (hmax : u.regs 1654 = some (Correction.mxVal v.rm1))
    (hsc : u.regs 7134 = some (w32 (paramW p.scaleLog2Bits)))
    (hE : EnvTyped [prd 741, (7077, .bits 32), (7506, .bits 64), prd 685,
      (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32)] u) : LandQ L g u :=
  LandQ.gbra (pc := 9072) (pr := 741) (tgt := 9074) (neg := false) (uni := false)
    (by decide +kernel) (by decide +kernel) hpc hf hE
    (fun _ p3 f3 r3 => lse1_land hp p3 f3 hrs (by rw [r3]; exact hsum) (by rw [r3]; exact hmax)
      (by rw [r3]; exact hsc) (envTyped_of_regs hE r3) (by decide +kernel))
    (fun _ p3 f3 r3 => LandQ.stop (pc := 9073) (by decide +kernel) (by decide +kernel) p3 f3
      (envTyped_of_regs hE r3))

set_option maxRecDepth 4096 in
/-- The row-0 LSE and the crossing to pc 9072. -/
theorem fdone_mid (hp : Pre p L m) {u : TState} {v : V} (hpc : u.pc = 9061)
    (hf : u.fault = none) (hrs : 0 ≤ v.rs0 ∧ 0 ≤ v.rs1)
    (h6512 : u.regs 6512 = some (fv v.rs0)) (h6513 : u.regs 6513 = some (Correction.mxVal v.rm0))
    (h739 : u.regs 739 = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))))
    (h1653 : u.regs 1653 = some (fv v.rs1)) (h1654 : u.regs 1654 = some (Correction.mxVal v.rm1))
    (hsc : u.regs 7134 = some (w32 (paramW p.scaleLog2Bits)))
    (hE : EnvTyped [(9525, .bits 64), (7506, .bits 64), prd 685, (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32),
      (1635, .bits 32)] u) : LandQ L g u := by
  obtain ⟨t4, hr4, hp4, f4, -, hfr4⟩ := tau_lse_seq (L := L) (g := g) hp (t := u)
    (dLg := 7074) (dFma := 7075) (dMul := 7076) (dSel := 1655) (rSum := 6512) (rMax := 6513)
    (rPred := 739) (rs := v.rs0) (rm := v.rm0) (.inl hpc) hf hrs.1
    (by rw [hpc]; exact sAtC_kernel rfl) (by rw [hpc]; exact sAtC_kernel rfl)
    (by rw [hpc]; exact sAtC_kernel rfl) (by rw [hpc]; exact sAtC_kernel rfl)
    h6512 h6513 hsc h739 ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
  have p4 : t4.pc = 9065 := by rw [hp4, hpc]
  have e4 := envTyped_frame (Eout := [(9525, .bits 64), (7506, .bits 64), prd 685, (1618,
      .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32),
      (1635, .bits 32)]) (by decide +kernel) hE (fun r hr => by
    simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hr
    exact hfr4 r (by omega) (by omega) (by omega) (by omega))
  refine LandQ.of_rtg hr4 (LandQ.seg hp (lo := 9065) (n := 7)
    (envOut := [prd 741, (7077, .bits 32), (7506, .bits 64), prd 685,
      (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    p4 f4 e4 fun _ p2 f2 e2 fr2 => ?_)
  have k : ∀ r, r ∉ wrC 9065 7 → r ≠ 7074 → r ≠ 7075 → r ≠ 7076 → r ≠ 1655 →
      ∀ w, u.regs r = some w → _ = some w := fun r a b c d e' w hw =>
    (fr2 r a).trans ((hfr4 r b c d e').trans hw)
  exact fdone_g hp p2 f2 hrs.2
    (k 1653 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) _ h1653)
    (k 1654 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) _ h1654)
    (k 7134 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) _ hsc) e2

set_option maxRecDepth 4096 in
/-- **The landing of the second final stage's last arrival**: both LSE logarithms. -/
theorem hand_fdone (hp : Pre p L m) (v : V) (kk : Fin 4) (e : Event) (d' : D)
    (hn : (Data.code p L g).next ⟨.fdone 1 1, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.fdone 1 1, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, -, -, hflt0, hst, hsr⟩, hdat⟩ := ha
  have hse := startEnv_of hst
  have hrs : 0 ≤ v.rs0 ∧ 0 ≤ v.rs1 := by
    simp only [Data.code, Correction.succ] at hn
    split_ifs at hn with h
    · exact h
    · cases hn
  have hsc : t.regs 7134 = some (w32 (paramW p.scaleLog2Bits)) := by
    rw [← lse_regs.1]; exact hsr.2.2.1.1
  obtain ⟨h6512, h6513, h739, h1653, h1654⟩ := hdat
  rw [fsum_regs.1] at h6512
  rw [lse_regs.2.1] at h6513
  rw [lse_regs.2.2.2] at h739
  rw [fsum_regs.2] at h1653
  rw [lse_regs.2.2.1] at h1654
  unfold QC at hq
  rw [hpc0] at hq
  refine land_nw f_lse.2 hc hpc0 hflt0 hq hse hf ?_
  intro u hpu hfu hin hfr
  have hnw : nwW ins.op = [9521] := by
    obtain rfl := ins_of (s := 9056) rfl hc
    rfl
  rw [hnw] at hfr
  refine LandQ.seg hp (lo := 9057) (n := 4) (envOut := [(9525, .bits 64), (7506, .bits 64), prd 685,
      (1618, .bits 32),
      (1616, .bits 32), (1613, .bits 32), (1653, .float .f32), (5967, .bits 32),
      (1635, .bits 32)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hpu hfu hin fun _ p1 f1 e1 fr1 => ?_
  have k : ∀ r, r ∉ wrC 9057 4 → r ≠ 9521 → ∀ w, t.regs r = some w → _ = some w :=
    fun r a b w hw => (fr1 r a).trans ((hfr r (by simpa using b)).trans hw)
  exact fdone_mid hp p1 f1 hrs
    (k 6512 (by decide +kernel) (by decide) _ h6512) (k 6513 (by decide +kernel)
        (by decide) _ h6513)
    (k 739 (by decide +kernel) (by decide) _ h739) (k 1653 (by decide +kernel) (by decide) _ h1653)
    (k 1654 (by decide +kernel) (by decide) _ h1654) (k 7134 (by decide +kernel) (by decide) _ hsc)
    e1

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## The scheduler scans' totals -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Pcc

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem envTyped_append {A B : List (Nat × VTag)} {t : TState} (ha : EnvTyped A t)
    (hb : EnvTyped B t) : EnvTyped (A ++ B) t := by
  intro r tg hl
  rw [lookup_append] at hl
  cases h1 : A.lookup r with
  | some x => rw [h1] at hl; cases hl; exact ha r _ h1
  | none => rw [h1] at hl; exact hb r tg hl

theorem envTyped_out {Enew Ein Eold : List (Nat × VTag)} {keep : List Nat} {u t : TState}
    (hn : EnvTyped Enew t) (ho : EnvTyped Ein u) (he : envEntails Ein Eold = true)
    (hk : ∀ r ∈ keep, t.regs r = u.regs r)
    (hsub : (Eold.map Prod.fst).all (keep.contains ·) = true) : EnvTyped (Enew ++ Eold) t :=
  envTyped_append hn (envTyped_frame he ho fun r hr => hk r (by
    have := List.all_eq_true.mp hsub r (List.contains_iff_mem.mp hr)
    exact List.contains_iff_mem.mp this))

theorem envTyped_b32 {r1 r2 : Nat} {t : TState} {x y : BitVec 64}
    (h1 : t.regs r1 = some (.bits 32 x)) (h2 : t.regs r2 = some (.bits 32 y)) :
    EnvTyped [(r1, .bits 32), (r2, .bits 32)] t := by
  intro r tg hl
  have hm := mem_of_lookup hl
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h1, _, rfl⟩
  · exact ⟨_, h2, _, rfl⟩

theorem envTyped_b32_1 {r1 : Nat} {t : TState} {x : BitVec 64}
    (h1 : t.regs r1 = some (.bits 32 x)) : EnvTyped [(r1, .bits 32)] t :=
  envTyped_one h1 ⟨_, rfl⟩

theorem sub7864 (hp : Pre p L m) {u : TState} {E : List (Nat × VTag)}
    (hpc : u.pc = 7864) (hf : u.fault = none) (hE : EnvTyped E u)
    (hent : envEntails E [(7274, .bits 32), (7272, .bits 32), (1062, .bits 32), (2535, .bits 32),
        (7502, .bits 64),
      prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
      (7277, .bits 32), (7142, .bits 32), (7271, .bits 32), (7273,
          .bits 32)] = true) : LandQ L g u := by
  have e1 := envTyped_frame (u := u) (t := u) hent hE (fun _ _ => rfl)
  have p1 := hpc
  have f1 := hf
  exact
    LandQ.seg hp (lo := 7864) (n := 4)
      (envOut := [(7276, .bits 32), (9605, .bits 64), prd 784, prd 709,
        (7274, .bits 32), (7272, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64),
        prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
        (7277, .bits 32), (7142, .bits 32), (7271, .bits 32), (7273, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p1 f1 e1 fun _ p0 f0 e0 _ =>
      LandQ.gbra (pc := 7868) (pr := 709) (tgt := 7932) (neg := false)
        (uni := false) (by decide +kernel) (by decide +kernel)
        p0 f0 e0
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 7932) (n := 20)
          (envOut := [prd 723, (1632, .bits 32), (1631, .bits 32), (1630, .bits 32),
            (1629, .bits 32), (7276, .bits 32), (9605, .bits 64), (7502, .bits 64), prd 685,
            (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
            (7277, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.gbra (pc := 7952) (pr := 723) (tgt := 9201) (neg := false)
            (uni := false) (by decide +kernel) (by decide +kernel)
            p2 f2 e2
            (fun _ p3 f3 r3 =>
            have e3 := envTyped_of_regs e2 r3
            LandQ.stop (pc := 9201) (by decide +kernel) (by decide +kernel) p3 f3 e3
            )
            (fun _ p3 f3 r3 =>
            have e3 := envTyped_of_regs e2 r3
            LandQ.seg hp (lo := 7953) (n := 2)
              (envOut := [(8991, .bits 64), (1632, .bits 32), (1631, .bits 32), (1630, .bits 32),
                (1629, .bits 32), (7276, .bits 32), (9605, .bits 64), prd 685,
                (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32)])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              p3 f3 e3 fun _ p4 f4 e4 _ =>
              LandQ.stop (pc := 7955) (by decide +kernel) (by decide +kernel) p4 f4 e4
            )
        )
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 7869) (n := 4)
          (envOut := [(1623, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32),
            (1613, .bits 32), (1612, .bits 32), (7142, .bits 32), (7273, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 7873) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )

theorem sub7815 (hp : Pre p L m) {u : TState} {E : List (Nat × VTag)}
    (hpc : u.pc = 7815) (hf : u.fault = none) (hE : EnvTyped E u)
    (hent : envEntails E [(7273, .bits 32), (1620, .bits 32), (7268, .bits 32), (7506, .bits 64),
        prd 685,
      (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
      (7142, .bits 32), (1619, .bits 32)] = true) : LandQ L g u := by
  have e1 := envTyped_frame (u := u) (t := u) hent hE (fun _ _ => rfl)
  have p1 := hpc
  have f1 := hf
  exact
    LandQ.seg hp (lo := 7815) (n := 3)
      (envOut := [(7269, .bits 32), prd 696, (1621, .bits 32), (7273, .bits 32),
        (7268, .bits 32), (7506, .bits 64), prd 685, (1618, .bits 32), (1616, .bits 32),
        (1613, .bits 32), (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
        (7273, .bits 32), (7268, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p1 f1 e1 fun _ p0 f0 e0 _ =>
      LandQ.gbra (pc := 7818) (pr := 696) (tgt := 7822) (neg := false)
        (uni := false) (by decide +kernel) (by decide +kernel)
        p0 f0 e0
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 7822) (n := 1)
          (envOut := [prd 697, (7269, .bits 32), (1621, .bits 32), (7273, .bits 32),
            (7268, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
            (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (1619, .bits 32),
            (7273, .bits 32), (7268, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 7823) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 7819) (n := 2)
          (envOut := [(1621, .bits 32), (7273, .bits 32), (7268, .bits 32), prd 685,
            (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
            (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32),
            (7268, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 7821) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )

theorem sub9187 (hp : Pre p L m) {u : TState} {E : List (Nat × VTag)}
    (hpc : u.pc = 9187) (hf : u.fault = none) (hE : EnvTyped E u)
    (hent : envEntails E [(7286, .bits 32), (7284, .bits 32), (1618, .bits 32), (7283, .bits 32),
        (7143, .bits 32),
      (7153, .bits 32), (7285, .bits 32)] = true) : LandQ L g u := by
  have e1 := envTyped_frame (u := u) (t := u) hent hE (fun _ _ => rfl)
  have p1 := hpc
  have f1 := hf
  exact
    LandQ.seg hp (lo := 9187) (n := 2)
      (envOut := [prd 768, (7286, .bits 32), (7284, .bits 32), (1618, .bits 32),
        (7283, .bits 32), (7143, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p1 f1 e1 fun _ p0 f0 e0 _ =>
      LandQ.gbra (pc := 9189) (pr := 768) (tgt := 9201) (neg := false)
        (uni := false) (by decide +kernel) (by decide +kernel)
        p0 f0 e0
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.stop (pc := 9201) (by decide +kernel) (by decide +kernel) p1 f1 e1
        )
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 9190) (n := 4)
          (envOut := [])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 9194) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )

theorem sub9138 (hp : Pre p L m) {u : TState} {E : List (Nat × VTag)}
    (hpc : u.pc = 9138) (hf : u.fault = none) (hE : EnvTyped E u)
    (hent : envEntails E [(7285, .bits 32), (1659, .bits 32), (7280, .bits 32), (7506, .bits 64),
        (1618, .bits 32),
      (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), (1658,
          .bits 32)] = true) : LandQ L g u := by
  have e1 := envTyped_frame (u := u) (t := u) hent hE (fun _ _ => rfl)
  have p1 := hpc
  have f1 := hf
  exact
    LandQ.seg hp (lo := 9138) (n := 3)
      (envOut := [(7281, .bits 32), prd 755, (1660, .bits 32), (7285, .bits 32),
        (7280, .bits 32), (7506, .bits 64), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
        (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p1 f1 e1 fun _ p0 f0 e0 _ =>
      LandQ.gbra (pc := 9141) (pr := 755) (tgt := 9145) (neg := false)
        (uni := false) (by decide +kernel) (by decide +kernel)
        p0 f0 e0
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 9145) (n := 1)
          (envOut := [prd 756, (7281, .bits 32), (1660, .bits 32), (7285, .bits 32),
            (7280, .bits 32), (1618, .bits 32), (7143, .bits 32), (7153, .bits 32),
            (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 9146) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )
        (fun _ p1 f1 r1 =>
        have e1 := envTyped_of_regs e0 r1
        LandQ.seg hp (lo := 9142) (n := 2)
          (envOut := [(1660, .bits 32), (7285, .bits 32), (7280, .bits 32), (1618, .bits 32),
            (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), (1658, .bits 32),
            (7285, .bits 32), (7280, .bits 32)])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          p1 f1 e1 fun _ p2 f2 e2 _ =>
          LandQ.stop (pc := 9144) (by decide +kernel) (by decide +kernel) p2 f2 e2
        )

/-- **The loop head of the first pass's scan**: its back edge is not taken twice. -/
theorem loopA (hp : Pre p L m) (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    {u : TState} {E : List (Nat × VTag)} (hpc : u.pc = 7810) (hf : u.fault = none)
    (hE0 : EnvTyped E u) (hent : envEntails E [prd 685, (1618, .bits 32), (1616, .bits 32),
        (1613, .bits 32), (1612, .bits 32),
      (7502, .bits 64), (7277, .bits 32), (2535, .bits 32), (1062, .bits 32), (7142, .bits 32),
      (7271, .bits 32), (7272, .bits 32), (1619, .bits 32), (7268, .bits 32), (7506, .bits 64),
      (7273, .bits 32)] = true)
    (hba : u.regs 7277 = some (b32 p.batch)) (h1618 : u.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : u.regs 1619 = some (w32 (addi (ctaW L g) 1))) : LandQ L g u := by
  have hE := envTyped_frame (u := u) (t := u) hent hE0 (fun _ _ => rfl)
  obtain ⟨_, h7273, grp, hv⟩ := hE 7273 (.bits 32) (by decide)
  subst hv
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p false) = true
  · obtain ⟨t1, hx, p1, f1, hk, h73, h74⟩ := lhf_ge hcl hpc hf hba h1618 h1619 h7273 hge
    exact LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_868_ok
      Paths6.path_entry_881_ok) hx) (sub7864 hp p1 f1
        (envTyped_out (Eold := [(7272, .bits 32), (1062, .bits 32), (2535, .bits 32),
          (7502, .bits 64), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (7271, .bits 32)])
          (envTyped_b32 h73 h74) hE (by decide +kernel) hk (by decide +kernel))
        (by decide +kernel))
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false := by simpa using hge
    obtain ⟨t1, hx, p1, f1, hk, h20, h73⟩ := lhf_lt hpc hf hba h1619 h7273 hge'
    exact LandQ.of_rtg (execPath_tau Paths6.path_entry_868_ok hx) (sub7815 hp p1 f1
        (envTyped_out (Eold := [(7268, .bits 32), (7506, .bits 64), prd 685,
          (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
          (7277, .bits 32), (7142, .bits 32), (1619, .bits 32)])
          (envTyped_b32 h20 h73) hE (by decide +kernel) hk (by decide +kernel))
        (by decide +kernel))

/-- **The loop head of the second pass's scan.** -/
theorem loopB (hp : Pre p L m) (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    {u : TState} {E : List (Nat × VTag)} (hpc : u.pc = 9133) (hf : u.fault = none)
    (hE0 : EnvTyped E u) (hent : envEntails E [(1618, .bits 32), (7283, .bits 32), (7143,
        .bits 32), (7284, .bits 32), (7153, .bits 32),
      (1616, .bits 32), (1658, .bits 32), (7280, .bits 32), (7506, .bits 64), (7285, .bits 32)] =
      true)
    (h7153 : u.regs 7153 = some (w32 (paramW p.batch)))
    (h1618 : u.regs 1618 = some (w32 (ctaW L g)))
    (h1658 : u.regs 1658 = some (w32 (addi (ctaW L g) 1))) : LandQ L g u := by
  have hE := envTyped_frame (u := u) (t := u) hent hE0 (fun _ _ => rfl)
  obtain ⟨_, h7285, grp, hv⟩ := hE 7285 (.bits 32) (by decide)
  subst hv
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p true) = true
  · obtain ⟨t1, hx, p1, f1, hk, h85, h86⟩ := lht_ge hcl hpc hf h1618 h7153 h1658 h7285 hge
    exact LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1072_ok
      Paths6.path_entry_1085_ok) hx) (sub9187 hp p1 f1
        (envTyped_out (Eold := [(7284, .bits 32), (1618, .bits 32), (7283, .bits 32),
          (7143, .bits 32), (7153, .bits 32)])
          (envTyped_b32 h85 h86) hE (by decide +kernel) hk (by decide +kernel))
        (by decide +kernel))
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false := by simpa using hge
    obtain ⟨t1, hx, p1, f1, hk, h59, h85⟩ := lht_lt hpc hf h7153 h1658 h7285 hge'
    exact LandQ.of_rtg (execPath_tau Paths6.path_entry_1072_ok hx) (sub9138 hp p1 f1
        (envTyped_out (Eold := [(7280, .bits 32), (7506, .bits 64), (1618, .bits 32),
          (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), (1658, .bits 32)])
          (envTyped_b32 h59 h85) hE (by decide +kernel) hk (by decide +kernel))
        (by decide +kernel))

theorem dst_scan : dstRegAt 7745 = 7277 ∧ dstRegAt 7768 = 685 ∧ dstRegAt 7780 = 7142 ∧
    dstRegAt 7803 = 1618 ∧ dstRegAt 7807 = 1619 ∧ dstRegAt 7809 = 7268 ∧ dstRegAt 7812 = 7273 ∧
    dstRegAt 7767 = 7270 ∧ dstRegAt 7800 = 7271 ∧ dstRegAt 7948 = 7131 ∧ dstRegAt 9083 = 7153 ∧
    dstRegAt 9104 = 7143 ∧ dstRegAt 9092 = 7282 ∧ dstRegAt 9124 = 7283 ∧ dstRegAt 9130 = 1658 ∧
    dstRegAt 9132 = 7280 ∧ dstRegAt 9135 = 7285 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem f_tot : ∀ k, shS (Site.pc (.total k)) (wrE (Site.pc (.total k))).head! startEnv = true := by
  intro k; cases k <;> decide +kernel

theorem tot_tag {p : Params} {L : Launch} {g : Nat} {k : Epilogue.Scan} {v : V} {kk : Fin 4}
    {e : Event} {d' : D} (hn : (Data.code p L g).next ⟨.total k, v, kk⟩ e = some (some d')) :
    ∀ md a b c recv ok, e = ⟨Site.pc (.total k), .shfl md a b c recv ok⟩ →
      ∃ x, recv = .bits 32 x := by
  intro md a b c recv ok he
  subst he
  simp only [Data.code, Correction.succ] at hn
  exact word32_some hn

/-- **The landing of a loop pass's scan total.** -/
theorem hand_tloop (hp : Pre p L m) (hg : g < L.threads) (v : V) (kk : Fin 4) (e : Event)
    (d' : D) (hn : (Data.code p L g).next ⟨.total .loop, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.total .loop, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, -, -, hflt0, hst, -, hsc⟩, -⟩ := ha
  obtain ⟨h7277, -, h7142, h1618, h1619, h7268, -, -, -⟩ := hsc
  obtain ⟨e1, -, e3, e4, e5, e6, -⟩ := dst_scan
  rw [e1] at h7277; rw [e3] at h7142; rw [e4] at h1618; rw [e5] at h1619; rw [e6] at h7268
  have hse := startEnv_of hst
  have hcl := w9_cta_succ_le hp hg
  unfold QC at hq
  rw [hpc0] at hq
  refine land_sh (f_tot .loop) hc hpc0 hflt0 hq hse hf (tot_tag hn) ?_
  intro u hpu hfu hin hfr
  have hd : (wrE (Site.pc (.total .loop))).head! = 7272 := by decide +kernel
  have hu : ∀ r, r ≠ 7272 → u.regs r = t.regs r := fun r h => hfr r (by rw [hd]; simpa using h)
  obtain ⟨_, h72, x, hx⟩ := hin 7272 (.bits 32) (by decide +kernel)
  subst hx
  by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
  · obtain ⟨t1, hx1, p1, f1, hk, h68⟩ := w11_tl_a hpu hfu ((hu 1618 (by decide)).trans h1618)
      ((hu 7142 (by decide)).trans h7142) ((hu 7268 (by decide)).trans h7268) h72 hle
    refine LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_880_ok
      Paths6.path_entry_881_ok) hx1) (loopA hp hcl p1 f1
      (envTyped_out (Eold := [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (1612, .bits 32), (7502, .bits 64), (7277, .bits 32), (2535, .bits 32), (1062, .bits 32),
          (7142, .bits 32), (7271, .bits 32), (7272, .bits 32), (1619, .bits 32), (7506, .bits 64),
          (7273, .bits 32)])
        (envTyped_b32_1 h68) hin (by decide +kernel) hk (by decide +kernel))
      (by decide +kernel) ?_ ?_ ?_)
    · exact (hk 7277 (by decide)).trans ((hu 7277 (by decide)).trans h7277)
    · exact (hk 1618 (by decide)).trans ((hu 1618 (by decide)).trans h1618)
    · exact (hk 1619 (by decide)).trans ((hu 1619 (by decide)).trans h1619)
  · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by simpa using hle
    obtain ⟨t1, hx1, p1, -, -, f1, hk, h74⟩ := w11_tl_b hpu hfu
      ((hu 1618 (by decide)).trans h1618) ((hu 7142 (by decide)).trans h7142)
      ((hu 7268 (by decide)).trans h7268) h72 hle'
    exact LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_880_ok
      Paths6.path_entry_881_ok) hx1) (sub7864 hp p1 f1
      (envTyped_out (Eold := [(7272, .bits 32), (1062, .bits 32), (2535, .bits 32),
          (7502, .bits 64), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
          (1612, .bits 32), (7277, .bits 32), (7142, .bits 32), (7271, .bits 32),
          (7273, .bits 32)])
        (envTyped_b32_1 h74) hin (by decide +kernel) hk (by decide +kernel))
      (by decide +kernel))

/-- **The landing of the first pass's scan total.** -/
theorem hand_tfirst (hp : Pre p L m) (hg : g < L.threads) (v : V) (kk : Fin 4) (e : Event)
    (d' : D) (hn : (Data.code p L g).next ⟨.total .first, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.total .first, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, -, -, hflt0, hst, -, hsc⟩, -⟩ := ha
  obtain ⟨h7277, -, h7142, -, -⟩ := hsc
  obtain ⟨e1, -, e3, -⟩ := dst_scan
  rw [e1] at h7277; rw [e3] at h7142
  have hse := startEnv_of hst
  have hcl := w9_cta_succ_le hp hg
  unfold QC at hq
  rw [hpc0] at hq
  refine land_sh (f_tot .first) hc hpc0 hflt0 hq hse hf (tot_tag hn) ?_
  intro u hpu hfu hin hfr
  have hd : (wrE (Site.pc (.total .first))).head! = 7272 := by decide +kernel
  have hu : ∀ r, r ≠ 7272 → u.regs r = t.regs r := fun r h => hfr r (by rw [hd]; simpa using h)
  obtain ⟨_, h72, x, hx⟩ := hin 7272 (.bits 32) (by decide +kernel)
  subst hx
  obtain ⟨t0, hx0, p0, f0, -, -, hk0, h1618, h7274⟩ :=
    w11_tf_a hpu hfu ((hu 7142 (by decide)).trans h7142) h72
  have r0 := execPath_tau (checkCodeTable_take Paths6.path_entry_866_ok 2) hx0
  have E0 := envTyped_out (Eold := [prd 685, (1616, .bits 32), (1613, .bits 32),
          (1612, .bits 32), (7502, .bits 64), (7277, .bits 32), (2535, .bits 32), (1062, .bits 32),
          (7142, .bits 32), (7271, .bits 32), (7272, .bits 32), (7506, .bits 64)])
    (envTyped_b32 h1618 h7274) hin (by decide +kernel) hk0 (by decide +kernel)
  by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
  · obtain ⟨t1, hx1, p1, f1, -, -, hk1, h73⟩ := w11_tf_b p0 f0 h1618 h7274 hgt
    exact LandQ.of_rtg (r0.trans (execPath_tau (checkCodeTable_drop Paths6.path_entry_866_ok 2)
      hx1)) (sub7864 hp p1 f1 (envTyped_out (Eold := [(7274, .bits 32), (7272, .bits 32),
          (1062, .bits 32), (2535, .bits 32), (7502, .bits 64), prd 685, (1618, .bits 32),
          (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
          (7142, .bits 32), (7271, .bits 32)])
        (envTyped_b32_1 h73) E0 (by decide +kernel) hk1 (by decide +kernel))
      (by decide +kernel))
  · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by simpa using hgt
    obtain ⟨t1, hx1, p1, f1, hk1, h1619, h7268, h7273⟩ := w11_tf_c p0 f0 h1618 h7274 hgt'
    refine LandQ.of_rtg (r0.trans (execPath_tau (Step.checkCodeTable_append
      (checkCodeTable_drop Paths6.path_entry_866_ok 2) Paths6.path_entry_867_ok) hx1))
      (loopA hp hcl p1 f1 (envTyped_out (Eold := [prd 685, (1616, .bits 32), (1613, .bits 32),
          (1612, .bits 32), (7502, .bits 64), (7277, .bits 32), (2535, .bits 32), (1062, .bits 32),
          (7142, .bits 32), (7271, .bits 32), (7272, .bits 32), (7506, .bits 64), (1618, .bits 32)])
        (envTyped_append (envTyped_b32 h1619 h7268) (envTyped_b32_1 h7273)) E0
        (by decide +kernel) hk1 (by decide +kernel)) (by decide +kernel) ?_ ?_ h1619)
    · exact (hk1 7277 (by decide)).trans ((hk0 7277 (by decide)).trans
        ((hu 7277 (by decide)).trans h7277))
    · exact (hk1 1618 (by decide)).trans h1618

/-- **The landing of the second pass's scan total.** -/
theorem hand_tsecond (hp : Pre p L m) (hg : g < L.threads) (v : V) (kk : Fin 4) (e : Event)
    (d' : D) (hn : (Data.code p L g).next ⟨.total .second, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.total .second, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, -, -, hflt0, hst, -, hsc⟩, -⟩ := ha
  obtain ⟨h1618, -, h7153, h7143, -, -⟩ := hsc
  obtain ⟨-, -, -, e4, -, -, -, -, -, -, e11, e12, -⟩ := dst_scan
  rw [e4] at h1618; rw [e11] at h7153; rw [e12] at h7143
  have hse := startEnv_of hst
  have hcl := w9_cta_succ_le hp hg
  unfold QC at hq
  rw [hpc0] at hq
  refine land_sh (f_tot .second) hc hpc0 hflt0 hq hse hf (tot_tag hn) ?_
  intro u hpu hfu hin hfr
  have hd : (wrE (Site.pc (.total .second))).head! = 7284 := by decide +kernel
  have hu : ∀ r, r ≠ 7284 → u.regs r = t.regs r := fun r h => hfr r (by rw [hd]; simpa using h)
  obtain ⟨_, h84, x, hx⟩ := hin 7284 (.bits 32) (by decide +kernel)
  subst hx
  have g1618 := (hu 1618 (by decide)).trans h1618
  have g7143 := (hu 7143 (by decide)).trans h7143
  have g7153 := (hu 7153 (by decide)).trans h7153
  by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
  · obtain ⟨t1, hx1, p1, f1, hk1, h85, h86⟩ := w11_ts_b hpu hfu g1618 g7143 h84 hgt
    exact LandQ.of_rtg (execPath_tau Paths6.path_entry_1070_ok hx1) (sub9187 hp p1 f1
      (envTyped_out (Eold := [(7284, .bits 32), (1618, .bits 32), (7283, .bits 32),
          (7143, .bits 32), (7153, .bits 32)])
        (envTyped_b32 h85 h86) hin (by decide +kernel) hk1 (by decide +kernel))
      (by decide +kernel))
  · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by simpa using hgt
    obtain ⟨t1, hx1, p1, f1, hk1, h58, h80, h85⟩ := w11_ts_c hpu hfu g1618 g7143 h84 hgt'
    exact LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1070_ok
      Paths6.path_entry_1071_ok) hx1) (loopB hp hcl p1 f1
      (envTyped_out (Eold := [(1618, .bits 32), (7283, .bits 32), (7143, .bits 32),
          (7284, .bits 32), (7153, .bits 32), (1616, .bits 32), (7506, .bits 64)])
        (envTyped_append (envTyped_b32 h58 h80) (envTyped_b32_1 h85)) hin (by decide +kernel)
        hk1 (by decide +kernel))
      (by decide +kernel) ((hk1 7153 (by decide)).trans g7153)
      ((hk1 1618 (by decide)).trans g1618) h58)

/-- **The landing of a second loop pass's scan total.** -/
theorem hand_tloop2 (hp : Pre p L m) (hg : g < L.threads) (v : V) (kk : Fin 4) (e : Event)
    (d' : D) (hn : (Data.code p L g).next ⟨.total .loop2, v, kk⟩ e = some (some d')) :
    LocalUb.CorrStrict.CorrLandQ p L g QC ⟨.total .loop2, v, kk⟩ e := by
  unfold LocalUb.CorrStrict.CorrLandQ
  intro t u ins ha hi hc hq hf
  obtain ⟨⟨hpc0, -, -, hflt0, hst, -, hsc⟩, -⟩ := ha
  obtain ⟨h1618, -, h7153, h7143, h1658, h7280, -, -, -⟩ := hsc
  obtain ⟨-, -, -, e4, -, -, -, -, -, -, e11, e12, -, -, e15, e16, -⟩ := dst_scan
  rw [e4] at h1618; rw [e11] at h7153; rw [e12] at h7143; rw [e15] at h1658; rw [e16] at h7280
  have hse := startEnv_of hst
  have hcl := w9_cta_succ_le hp hg
  unfold QC at hq
  rw [hpc0] at hq
  refine land_sh (f_tot .loop2) hc hpc0 hflt0 hq hse hf (tot_tag hn) ?_
  intro u hpu hfu hin hfr
  have hd : (wrE (Site.pc (.total .loop2))).head! = 7284 := by decide +kernel
  have hu : ∀ r, r ≠ 7284 → u.regs r = t.regs r := fun r h => hfr r (by rw [hd]; simpa using h)
  obtain ⟨_, h84, x, hx⟩ := hin 7284 (.bits 32) (by decide +kernel)
  subst hx
  have g1618 := (hu 1618 (by decide)).trans h1618
  have g7143 := (hu 7143 (by decide)).trans h7143
  have g7153 := (hu 7153 (by decide)).trans h7153
  have g1658 := (hu 1658 (by decide)).trans h1658
  have g7280 := (hu 7280 (by decide)).trans h7280
  by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
  · obtain ⟨t1, hx1, p1, f1, hk1, h80⟩ := w11_tl2_a hpu hfu g1618 g7143 g7280 h84 hle
    exact LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1084_ok
      Paths6.path_entry_1085_ok) hx1) (loopB hp hcl p1 f1
      (envTyped_out (Eold := [(1618, .bits 32), (7283, .bits 32), (7143, .bits 32),
          (7284, .bits 32), (7153, .bits 32), (1616, .bits 32), (1658, .bits 32),
          (7506, .bits 64), (7285, .bits 32)])
        (envTyped_b32_1 h80) hin (by decide +kernel) hk1 (by decide +kernel))
      (by decide +kernel) ((hk1 7153 (by decide)).trans g7153)
      ((hk1 1618 (by decide)).trans g1618) ((hk1 1658 (by decide)).trans g1658))
  · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
      simpa using hle
    obtain ⟨t1, hx1, p1, -, -, f1, hk1, h86⟩ := w11_tl2_b hpu hfu g1618 g7143 g7280 h84 hle'
    exact LandQ.of_rtg (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1084_ok
      Paths6.path_entry_1085_ok) hx1) (sub9187 hp p1 f1
      (envTyped_out (Eold := [(7284, .bits 32), (1618, .bits 32), (7283, .bits 32),
          (7143, .bits 32), (7153, .bits 32), (7285, .bits 32)])
        (envTyped_b32_1 h86) hin (by decide +kernel) hk1 (by decide +kernel))
      (by decide +kernel))

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## The correction lanes' statement -/

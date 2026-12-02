-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
public import Kernels.TmlFa4Fwd.Data.Paths6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert Cert.Shard6 Cert.Paths6

noncomputable section
set_option maxRecDepth 4096

/-! ## 0. Post-event obligations with local-fault landings (`PostL`) -/

/-- `Step.Post` with `GoodF` landings. -/
@[expose] def PostL (C : SiteMachine .deferred kernel Assumptions.all L g) (d : C.D) (e : Event)
    (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ GoodF C d' t') ∨
  (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

theorem PostL.stop {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (h : C.next d e = some none) : PostL C d e u := .inl h

theorem PostL.lands {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} {path : List (Nat × Instr)} (hn : C.next d e = some (some d'))
    (ht : checkCodeTable kernel path) (hl : Step.Lands C path d' u) : PostL C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .inr (.inl ⟨d', path, t', hn, ht, hx, .inl ⟨ha, hi⟩⟩)

theorem PostL.here {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} (hn : C.next d e = some (some d')) (ha : C.AtD d' u)
    (hi : C.inv d') : PostL C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

private theorem PostL.dead {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (hn : C.next d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    PostL C d e u := .inr (.inr ⟨hn, hd⟩)

theorem PostL.fault {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    PostL C d e u :=
  .dead hn ⟨u, f, .refl, out_fault hf⟩

/-- `Step.stepAt_of_post` with `PostL`. -/
theorem stepAtL_of_post {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {ins : Instr} (hcode : kernel.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) → PostL C d e u) :
    StepAtL C d where
  site := fun _ => ⟨ins, hcode, hloc, hguard⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', path, t', hn, ht, hx, hg⟩ | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic ht hx), hg⟩)
    · exact .inr hd

/-! ## 1. Assumption transparency, parameter helpers, and semantic register anchors -/

private theorem not_swExp2_of_ge {pc : Nat} (h : 7746 ≤ pc) : pc ∉ Assumptions.swExp2Sites := by
  intro hm
  have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7746 := by decide
  exact Nat.not_lt.mpr h (hlt pc hm)

theorem execLocalA_corr_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : 7746 ≤ t.pc) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) hop]
  rfl

private theorem execInstr_all_eq_nil {L : Launch} {g : Nat} {ins : Instr} {t : TState}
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

private theorem execInstr_selp_b32 {L : Launch} {g d p : Nat} {a b : Opnd} {t : TState}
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

theorem post_dead_div {p : Params} {L : Launch} {g pc d ra rb : Nat} {d0 : Control.D}
    {e : Event} {u t1 : TState} {path : List (Nat × Instr)} {va vb : BitVec 64} {f : Fault}
    (hn : (Control.code p L g).next d0 e = none)
    (ht : checkCodeTable kernel path)
    (hx : execPath Assumptions.all L g path u = some t1)
    (hcode : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩⟩)
    (hpc : t1.pc = pc) (hflt : t1.fault = none) (hge : 7746 ≤ pc)
    (ha : readBits L g t1 32 (.reg ra) = .ok va)
    (hb : readBits L g t1 32 (.reg rb) = .ok vb)
    (hd : intDiv .s 32 va vb = .error f) :
    PostL (Control.code p L g) d0 e u := by
  refine PostL.dead hn ⟨t1, f, run_rtg (runPath_generic ht hx), ?_⟩
  apply out_of_execInstrOutcome_ub hcode hpc
  simp only [execInstrOutcome, hflt, guardHolds, pure, Except.pure]
  have hloc : (Op.int ⟨.div, .int .s 32, false, [some d], [.reg ra, .reg rb]⟩).isLocal = true := rfl
  simp only [hloc, ↓reduceIte]
  rw [execLocalA_corr_core (hpc ▸ hge) rfl]
  simp [execLocal, Op.rule, IntInstr.rule, execInt, intResult, DType.intLanes?, DType.width,
    ha, hb, hd, bind, Except.bind]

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

private theorem toString_two (n a b : Nat) (sa sb : Char) (hge : 10 ≤ n)
    (hd : n / 10 = a) (hm : n % 10 = b) (ha : a < 10) (hb : b < 10)
    (hca : Nat.digitChar a = sa) (hcb : Nat.digitChar b = sb) :
    toString n = String.singleton sa ++ String.singleton sb := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr hge, hd, hm,
    Nat.repr_of_lt ha, Nat.repr_of_lt hb, hca, hcb]

private theorem param_val_of {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    (i v : Nat) (s : String) (hv : (i, v) ∈ Params.scalarWords p) (hs : param i = s) :
    L.params s = some (BitVec.ofNat 64 v) :=
  hs ▸ (hp.values (i, v) hv).2

private theorem param12_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_12" = some (BitVec.ofNat 64 p.scaleLog2Bits) := by
  refine param_val_of hp 12 p.scaleLog2Bits _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 12 1 2 '1' '2' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)
  unfold param; rw [h]; rfl

theorem param17_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) := by
  refine param_val_of hp 17 p.heads _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 17 1 7 '1' '7' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_seven.mpr rfl)
  unfold param; rw [h]; rfl

theorem param19_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  refine param_val_of hp 19 p.batch _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 19 1 9 '1' '9' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_nine.mpr rfl)
  unfold param; rw [h]; rfl

theorem param22_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_22" = some (BitVec.ofNat 64 800) := by
  refine param_val_of hp 22 800 _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 22 2 2 '2' '2' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_two.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)
  unfold param; rw [h]; rfl

@[expose] def sAt (pc : Nat) : Option Instr := CodeLookup.shard6Instr pc

private def dstOfInstr (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some r :: _ => r | _ => 0
  | .int i => match i.dsts with | some r :: _ => r | _ => 0
  | .float f => match f.dsts with | some r :: _ => r | _ => 0
  | .cvt c => c.d
  | .warp w => match w.dsts with | some r :: _ => r | _ => 0
  | .mem m => match m.dsts with | some r :: _ => r | _ => 0
  | _ => 0

private theorem dstRegAt_eq {pc r : Nat} (h : (sAt pc).map dstOfInstr = some r) :
    dstRegAt pc = r := by
  unfold dstRegAt
  cases hi : sAt pc with
  | none => simp [hi] at h
  | some ins =>
    have hcode : CodeLookup.shard6Instr pc = some ins := hi
    rw [shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ hcode)]
    simp only [hi, Option.map_some, Option.some.injEq] at h
    exact h

@[expose] def dstTable : List (Nat × Nat) :=
  [(7745, 7277), (7748, 1612), (7749, 1613), (7750, 1614), (7751, 5868), (7753, 1615),
   (7755, 1616), (7757, 7267), (7760, 8988), (7767, 7270), (7768, 685), (7780, 7142),
   (7784, 5878), (7788, 5881), (7792, 5884), (7796, 5887), (7800, 7271), (7803, 1618),
   (7807, 1619), (7809, 7268), (7812, 7273), (7815, 1621), (7817, 7269), (7820, 8990),
   (7822, 697), (7846, 5899), (7849, 5902), (7852, 5905), (7855, 5908), (7870, 1623),
   (7872, 710), (7874, 1624), (7875, 7277), (7879, 5914), (7881, 7275), (7882, 7158),
   (7883, 7152), (7929, 7276), (7931, 9605), (7933, 1625), (7934, 1626), (7936, 1627),
   (7937, 1628), (7940, 1629), (7945, 1630), (7946, 1631), (7947, 1632), (7948, 7131),
   (7949, 1633), (7950, 7287), (7953, 8991), (7954, 8992), (7955, 1634), (7957, 1635),
   (7958, 8993), (7970, 5967), (7984, 1636), (7986, 5978), (7991, 1637), (7992, 1638),
   (7993, 1639), (7994, 1640), (7995, 1641), (7996, 1642), (7997, 1643), (7998, 1644),
   (7999, 1645), (8000, 1646), (8001, 1647), (8002, 1648), (8003, 1649), (8004, 1650),
   (8005, 7278), (8222, 6236), (8441, 6494), (8447, 7134), (8449, 6500), (8452, 6502),
   (8455, 6504), (8459, 6508), (8462, 6511), (8463, 6498), (8472, 6496), (8768, 6499),
   (9064, 1655), (9065, 7077), (9071, 7491), (9078, 1656), (9083, 7153), (9085, 7279),
   (9088, 9531), (9092, 7282), (9104, 7143), (9112, 7091), (9115, 7094), (9118, 7097),
   (9121, 7100), (9124, 7283), (9130, 1658), (9132, 7280), (9135, 7285), (9138, 1660),
   (9140, 7281), (9143, 9533), (9145, 756), (9169, 7112), (9172, 7115), (9175, 7118),
   (9178, 7121), (9188, 7287), (9193, 769), (9195, 1662), (9198, 7128),
   (7839, 703), (7840, 704), (7841, 705), (7842, 706), (7843, 707),
   (9105, 748), (9106, 749), (9107, 750), (9108, 751), (9109, 752),
   (9162, 762), (9163, 763), (9164, 764), (9165, 765), (9166, 766)]

private theorem dstTable_ok :
    dstTable.all (fun p => (sAt p.1).map dstOfInstr == some p.2) = true := by
  decide +kernel

theorem dstRegAt_mem {pc r : Nat} (h : (pc, r) ∈ dstTable) : dstRegAt pc = r := by
  have hall := List.all_eq_true.mp dstTable_ok (pc, r) h
  exact dstRegAt_eq (beq_iff_eq.mp hall)

theorem reg_of_dst {t : TState} {pc r : Nat} {v : Value}
    (h : t.regs (dstRegAt pc) = some v) (hr : (pc, r) ∈ dstTable := by decide) :
    t.regs r = some v :=
  dstRegAt_mem hr ▸ h

theorem rStart_eq :
    dstRegAt 35 = 1062 ∧ dstRegAt 133 = 1069 ∧ dstRegAt 131 = 2390 ∧
    dstRegAt 25 = 2535 ∧ dstRegAt 102 = 6495 ∧ dstRegAt 149 = 6497 ∧
    dstRegAt 11 = 7500 ∧ dstRegAt 10 = 7501 ∧ dstRegAt 12 = 7502 ∧
    dstRegAt 13 = 7503 ∧ dstRegAt 19 = 7506 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

theorem startRegs_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
    (h : StartRegs p L g t)
    (heq : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506] : List Nat),
      t'.regs r = t.regs r) : StartRegs p L g t' := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [StartRegs, rStart_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1, (heq _ (by simp)).trans h2,
    (heq _ (by simp)).trans h3, (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7, (heq _ (by simp)).trans h8,
    (heq _ (by simp)).trans h9, (heq _ (by simp)).trans h10⟩

/-! ## 2. V5 Havoc/Span crossing lemma over `Shard6.shardCode` -/

private theorem lg2_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (hr : Assumptions.lg2.localRule L g t op = some (.ok t')) : PTX.Proof.LocalFrame op t t' := by
  cases op with
  | float f =>
    unfold Assumptions.lg2 at hr
    dsimp only [bind, Option.bind] at hr
    cases hl : Assumptions.lg2Operands (.float f) with
    | none => rw [hl] at hr; cases hr
    | some p =>
      obtain ⟨d, a⟩ := p
      rw [hl] at hr; dsimp only at hr
      have hd : d ∈ PTX.Proof.writesRegs (.float f) := by
        unfold Assumptions.lg2Operands at hl
        rcases f with ⟨fop, ty, stys, cty, rnd, md, ftz, sat, relu, oob, nm, xs, am, dsts, srcs⟩
        cases fop <;> try cases hl
        cases dsts with
        | nil => cases hl
        | cons d0 ds =>
          cases d0 <;> try cases hl
          cases ds <;> try cases hl
          cases srcs with
          | nil => cases hl
          | cons s0 ss =>
            cases s0 <;> try cases hl
            cases ss <;> try cases hl
            dsimp only at hl
            split at hl <;> try cases hl
            simp [PTX.Proof.writesRegs]
      split at hr
      · cases hr
      · cases hrf : Assumption.readFinite t .f32 a with
        | none => simp [Assumption.bindRead, hrf] at hr
        | some ex =>
          cases ex with
          | error _ => simp [Assumption.bindRead, hrf] at hr
          | ok x =>
            simp only [Assumption.bindRead, hrf] at hr
            split at hr
            · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hr
              subst hr
              refine ⟨.inl rfl, rfl, rfl, rfl, fun r hne => ?_⟩
              exact Function.update_of_ne (fun h => hne (by subst h; exact hd)) _ _
            · cases hr
  | _ => cases hr

private theorem bf16_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (hr : Assumptions.bf16Convert.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  cases op with
  | cvt c =>
    unfold Assumptions.bf16Convert at hr
    dsimp only [bind, Option.bind] at hr
    cases hb : Assumptions.biasWidenOperands (.cvt c) with
    | some p =>
      obtain ⟨d, a⟩ := p
      rw [hb] at hr; dsimp only at hr
      have hd : d = c.d := by
        unfold Assumptions.biasWidenOperands at hb
        dsimp only at hb
        split at hb
        · split_ifs at hb; cases hb; rfl
        · cases hb
      split at hr
      · cases hr
      · cases hrf : Assumption.readFinite t .bf16 a with
        | none => simp [Assumption.bindRead, hrf] at hr
        | some ex =>
          cases ex with
          | error _ => simp [Assumption.bindRead, hrf] at hr
          | ok x =>
            simp only [Assumption.bindRead, hrf, pure, Except.pure, Option.some.injEq,
              Except.ok.injEq] at hr
            subst hr hd
            refine ⟨.inl rfl, rfl, rfl, rfl, fun r hne => ?_⟩
            exact Function.update_of_ne (fun h => hne (by subst h; simp [PTX.Proof.writesRegs])) _ _
    | none =>
      rw [hb] at hr; dsimp only at hr
      cases hp : Assumptions.probPackOperands (.cvt c) with
      | none => rw [hp] at hr; cases hr
      | some p =>
        obtain ⟨d, a, b⟩ := p
        rw [hp] at hr; dsimp only at hr
        have hd : d = c.d := by
          unfold Assumptions.probPackOperands at hp
          dsimp only at hp
          split at hp
          · split_ifs at hp; cases hp; rfl
          · cases hp
        split at hr
        · cases hr
        · cases hrf1 : Assumption.readFinite t .f32 a with
          | none => simp [Assumption.bindRead, hrf1] at hr
          | some ex1 =>
            cases ex1 with
            | error _ => simp [Assumption.bindRead, hrf1] at hr
            | ok x =>
              cases hrf2 : Assumption.readFinite t .f32 b with
              | none => simp [Assumption.bindRead, hrf1, hrf2] at hr
              | some ex2 =>
                cases ex2 with
                | error _ => simp [Assumption.bindRead, hrf1, hrf2] at hr
                | ok y =>
                  simp only [Assumption.bindRead, hrf1, hrf2, pure, Except.pure, Option.some.injEq,
                    Except.ok.injEq] at hr
                  subst hr hd
                  refine ⟨.inl rfl, rfl, rfl, rfl, fun r hne => ?_⟩
                  exact Function.update_of_ne
                    (fun h => hne (by subst h; simp [PTX.Proof.writesRegs])) _ _
  | _ => cases hr

private theorem rulesFrame_all : PTX.Proof.RulesFrame Assumptions.all := by
  intro a ha L g t op t' hr
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PTX.Proof.idealReal_frame hr
  · exact PTX.Proof.approxExact_frame hr
  · exact lg2_frame hr
  · exact bf16_frame hr
  all_goals cases hr

/-- Whether `ins` is an unguarded, non-branching local instruction preserving `keep`. -/
@[expose] def safeLocal (keep : List Nat) (ins : Instr) : Bool :=
  match ins with
  | ⟨none, op⟩ =>
    let nonBra := match op with | .bra .. | .brx .. => false | _ => true
    nonBra && op.isLocal && (PTX.Proof.writesRegs op).all (!keep.contains ·)
  | _ => false

private theorem segFreePc_all {pc : Nat} (h : 7746 ≤ pc) :
    PTX.V5.Core.SegFreePc Assumptions.all pc := by
  intro a ha L g t hpc
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [Assumptions.swExp2, hpc, not_swExp2_of_ge h]

/-- Cross a straight-line span `[a, b)` in `Shard6` preserving all registers in `keep`, or hit UB
(which `Control.code`'s `.deferred` mode allows directly). -/
theorem spanCross {L : Launch} {g a b : Nat} {keep : List Nat}
    (ha : 7746 ≤ a) (hab : a ≤ b) (hb : b ≤ 9206)
    (hchk : ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal keep) = true)
    {t : TState} (hpc : t.pc = a) (hf : t.fault = none) :
    (∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      t'.pc = b ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      ∀ r ∈ keep, t'.regs r = t.regs r) ∨
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      FaultAt kernel Assumptions.all L g t' := by
  induction hn : b - a generalizing a t with
  | zero =>
    have heq : a = b := by omega
    subst heq
    exact .inl ⟨t, .refl, hpc, rfl, rfl, hf, fun _ _ => rfl⟩
  | succ k ih =>
    have hlt : a - 7744 < Shard6.shardCode.length := by
      have : 1462 ≤ Shard6.shardCode.length := by decide +kernel
      omega
    have hcons : (Shard6.shardCode.drop (a - 7744)).take (k + 1) =
        Shard6.shardCode[a - 7744] :: (Shard6.shardCode.drop (a + 1 - 7744)).take k := by
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons,
        show a - 7744 + 1 = a + 1 - 7744 by omega]
    rw [hn, hcons, List.all_cons, Bool.and_eq_true] at hchk
    obtain ⟨hsafe, hrest⟩ := hchk
    have hcode : kernel.code[a]? = some Shard6.shardCode[a - 7744] := by
      have h1 := PTX.V5.Cert.codeSlice_getElem? Shard6.shardCode_ok hlt
      simpa only [show 7744 + (a - 7744) = a by omega] using h1
    cases hins : Shard6.shardCode[a - 7744] with
    | mk gd op =>
      rw [hins] at hsafe hcode
      cases gd with
      | some _ => simp [safeLocal] at hsafe
      | none =>
        simp only [safeLocal, Bool.and_eq_true] at hsafe
        obtain ⟨⟨hnonBra, hloc⟩, hwr⟩ := hsafe
        have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode hpc hf hloc
        cases he : execLocalA Assumptions.all L g t op with
        | error f =>
          have h1 : execInstrOutcome Assumptions.all L g ⟨none, op⟩ t = some (.ub f) := by
            simp [execInstrOutcome, hf, guardHolds, pure, Except.pure, hloc, he]
          exact .inr ⟨t, .refl, ⟨f, out_of_execInstrOutcome_ub hcode hpc h1⟩,
            .inr ⟨_, by rw [hpc]; exact hcode, .inl hloc⟩⟩
        | ok u =>
          rw [he] at hstep
          have hfr := PTX.Proof.execLocalA_frame rulesFrame_all he
            (segFreePc_all (hpc ▸ ha))
          have hupc : u.pc = a + 1 := by
            rcases hfr.pc with h1 | h2
            · cases op <;> simp [PTX.Proof.nextPc] at hnonBra h1 <;> omega
            · cases op <;> simp [PTX.Proof.BrxTarget] at hnonBra h2
          have huf : u.fault = none := hfr.fault.trans hf
          have hk : b - (a + 1) = k := by omega
          rw [← hk] at hrest
          rcases ih (a := a + 1) (by omega) (by omega) hrest hupc huf hk with
            ⟨t', hrt, hpc', hsub', hacc', hf', hregs'⟩ | hdead
          · refine .inl ⟨t', .head hstep hrt, hpc', hsub'.trans hfr.sub, hacc'.trans hfr.acc,
              hf', fun r hr => (hregs' r hr).trans (hfr.regs r fun hm => ?_)⟩
            have := List.all_eq_true.mp hwr r hm
            simp at this
            exact this hr
          · obtain ⟨s, hrt, hub⟩ := hdead
            exact .inr ⟨s, .head hstep hrt, hub⟩

/-! ## 3. Generic event-site firing helpers (for both `shape` and `stepAt`) -/

private theorem sb_addi {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {k : Int}
    (h0 : 0 ≤ k) (hk : k < 1024) :
    addi (BitVec.ofNat 64 L.sharedBase) k = BitVec.ofNat 64 (L.sharedBase + k.toNat) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hk' : (k % (2 ^ 64 : Nat)).toNat = k.toNat := by omega
  omega

private theorem mbarLoc_bl {p : Params} {L : Launch} {m : Mem0} {g r k : Nat} {off : Int}
    {t : TState} (hp : Pre p L m) (h0 : 0 ≤ off) (hko : k + off.toNat < 1024)
    (h8 : (k + off.toNat) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + k))) :
    mbarLoc L g t r off = .ok (bl L g (k + off.toNat)) := by
  have hs := hp.shared
  have h1 : L.sharedBase + k < 2 ^ 32 := by omega
  have h2 : L.sharedBase + k + off.toNat < 2 ^ 32 := by omega
  have halign : (L.sharedBase + (k + off.toNat)) % 8 = 0 := by omega
  have hoff : (off % (2 ^ 64 : Nat)).toNat = off.toNat := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, readBits, bind, Except.bind,
    pure, Except.pure, bl]
  have hsum :
      (truncBits 32
        (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + k)) + BitVec.ofInt 64 off)).toNat =
        L.sharedBase + (k + off.toNat) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, hoff]
    omega
  rw [hsum]
  simp [halign]

private theorem nb_val (x : BitVec 64) (n : Nat) (hn : n ≤ 7) :
    (addi (andi x 3) n).toNat = (andi x 3).toNat + n := by
  have h : (andi x 3).toNat ≤ 3 := by
    simp only [andi, r32, i32, BitVec.toNat_and]
    exact Nat.and_le_right.trans (by decide)
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  generalize (andi x 3).toNat = a at h ⊢
  have : ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat = n := by omega
  rw [this]; omega

private theorem nb_lt (x : BitVec 64) (n : Nat) (hn : n ≤ 7) :
    (truncBits 32 (addi (andi x 3) n)).toNat < 16 := by
  have h : (andi x 3).toNat ≤ 3 := by
    simp only [andi, r32, i32, BitVec.toNat_and]
    exact Nat.and_le_right.trans (by decide)
  have h2 := nb_val x n hn
  generalize addi (andi x 3) n = y at h2 ⊢
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem nb_trunc (x : BitVec 64) (n : Nat) (hn : n ≤ 7) :
    truncBits 32 (addi (andi x 3) n) = addi (andi x 3) n := by
  have h : (andi x 3).toNat ≤ 3 := by
    simp only [andi, r32, i32, BitVec.toNat_and]
    exact Nat.and_le_right.trans (by decide)
  have h2 := nb_val x n hn
  generalize addi (andi x 3) n = y at h2 ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]; omega

private theorem fires_ofExec_cont {pc : Nat} {r : Exec Tmpl} {e : Event} {u : TState}
    (hf : Fires pc (ofExec r) e (some u)) : ∃ m, r = .ok m ∧ Fires pc m e (some u) := by
  cases r with
  | error f => simp [ofExec, Fires] at hf
  | ok m => exact ⟨m, rfl, hf⟩

private theorem fires_ofExec_or_ub {pc : Nat} {r : Exec Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc (ofExec r) e o) :
    (∃ m, r = .ok m ∧ Fires pc m e o) ∨ ∃ f, e.kind = .ub f := by
  cases r with
  | error f => simp [ofExec, Fires] at hf; exact .inr ⟨f, by rw [hf.1]⟩
  | ok m => exact .inl ⟨m, rfl, hf⟩

private theorem all_clusterScopeMbar (pc : Nat) :
    Assumptions.all.any (·.clusterScopeMbar pc) = false := by
  simp [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, Assumptions.idealArith,
    Assumptions.approx, Assumptions.lg2, Assumptions.bf16Convert, Assumptions.swExp2,
    Assumptions.pollAgree, Assumptions.commitOrder, Assumptions.tcLdDataflow,
    Assumptions.delayedTmem, Assumptions.inputReadOnly, Assumption.segmentExact,
    Assumption.pollAgreeAt, Assumption.commitOrderAt, Assumption.tcLdDataflowAt]

/-- Any weak scalar load fires either `.rd` or `.ub`. -/
private theorem fires_load_rdOrUb {L : Launch} {g pc b bw : Nat} {sp : Space} {t : TState}
    {a : MemAccess} {e : Event} {o : Option TState}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) : rdOrUb e := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp only [heff, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) a.regs.length t.sub with
    | error f => simp only [ha, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
    | ok acc =>
      simp only [ha, Fires] at hf
      obtain ⟨bs, -, he, -⟩ := hf
      exact .inl ⟨acc, bs, congrArg Event.kind he⟩

/-- Any continuing weak scalar 32-bit load writes `afterLoad t [d] bs`. -/
theorem fires_load32_cont {L : Launch} {g pc b bw d : Nat} {sp : Space} {t u : TState}
    {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hd : a.regs = [d])
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t [d] bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hd] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp only [heff, Fires] at hf; cases hf.2
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) ([d] : List Nat).length t.sub with
    | error f => simp only [ha, Fires] at hf; cases hf.2
    | ok acc =>
      simp only [ha, Fires] at hf
      obtain ⟨bs, -, he, ho⟩ := hf
      exact ⟨acc, bs, he, Option.some.inj ho⟩

/-- Any weak store fires either `.wr` or `.ub`. -/
private theorem fires_store_wrOrUb {L : Launch} {g pc b bw : Nat} {sp : Space} {t : TState}
    {a : MemAccess} {e : Event} {o : Option TState}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) :
    (∃ acc bs, e.kind = .wr acc bs) ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakStore hr hs hb hk hsem] at hf
  simp only [storeTmpl, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp only [heff, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) a.srcs.length t.sub with
    | error f => simp only [ha, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
    | ok acc =>
      simp only [ha] at hf
      cases hs' : a.srcs[t.sub]? with
      | none => simp only [hs', Fires] at hf; exact .inr ⟨.typeMismatch, congrArg Event.kind hf.1⟩
      | some opnd =>
        simp only [hs'] at hf
        cases hrv : readValue L g t a.elem.width opnd with
        | error f => simp only [hrv, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
        | ok rv =>
          simp only [hrv] at hf
          cases hsv : storeValue a.elem.width rv with
          | error f => simp only [hsv, Fires] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
          | ok v =>
            simp only [hsv, Fires] at hf; exact .inl ⟨acc, v.toBytes, congrArg Event.kind hf.1⟩

/-- Any continuing weak store lands at `afterStore t a.srcs`. -/
theorem fires_store_cont {L : Launch} {g pc b bw : Nat} {sp : Space} {t u : TState}
    {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    u = afterStore t a.srcs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakStore hr hs hb hk hsem] at hf
  simp only [storeTmpl, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp [heff, Fires] at hf
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) a.srcs.length t.sub with
    | error f => simp [ha, Fires] at hf
    | ok acc =>
      simp only [ha] at hf
      cases hs' : a.srcs[t.sub]? with
      | none => simp [hs', Fires] at hf
      | some opnd =>
        simp only [hs'] at hf
        cases hrv : readValue L g t a.elem.width opnd with
        | error f => simp [hrv, Fires] at hf
        | ok rv =>
          simp only [hrv] at hf
          cases hsv : storeValue a.elem.width rv with
          | error f => simp [hsv, Fires] at hf
          | ok v => simp only [hsv, Fires] at hf; exact Option.some.inj hf.2

/-- Any continuing CTA-local `mbarArrive` lands at `PTX.next (mbarStateDest t stDst)`. -/
theorem fires_mbarArrive_cont {L : Launch} {g pc r : Nat} {off : Int}
    {tx cnt : Opnd} {rel : Bool} {sc : MbarScope} {stDst : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive r off tx cnt false rel sc stDst)) e (some u)) :
    u = PTX.next (mbarStateDest t stDst) := by
  simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, widenMbarScope,
    all_clusterScopeMbar] at hf
  obtain ⟨m, hm, hfm⟩ := fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure] at hm
  cases hloc : mbarLoc L g t r off with
  | error f => simp [hloc] at hm
  | ok l =>
    simp only [hloc] at hm
    cases htx : readBits L g t 32 tx with
    | error f => simp [htx] at hm
    | ok txv =>
      simp only [htx] at hm
      cases hc : readBits L g t 32 cnt with
      | error f => simp [hc] at hm
      | ok cv =>
        simp only [hc, Except.ok.injEq] at hm; subst hm
        exact Option.some.inj hfm.2

/-- Any continuing `barSyncN` lands at `PTX.next t`. -/
theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {id cnt : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN id cnt al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases hi : readBits L g t 32 id with
  | error f => simp only [hi, Fires] at hf; cases hf.2
  | ok iv =>
    simp only [hi] at hf
    by_cases h16 : 16 ≤ iv.toNat
    · simp only [h16, ↓reduceIte, Fires] at hf; cases hf.2
    · simp only [h16, ↓reduceIte] at hf
      cases hc : readBits L g t 32 cnt with
      | error f => simp only [hc, Fires] at hf; cases hf.2
      | ok cv =>
        simp only [hc] at hf
        by_cases hok : cv.toNat % 32 = 0 ∧ (BarMode.sync = BarMode.arrive → cv.toNat ≠ 0)
        · simp only [hok, Fires] at hf; exact Option.some.inj hf.2
        · simp only [hok, ↓reduceIte, Fires] at hf; cases hf.2

/-- Any continuing `mbarWait` produces `.wait` and sets the predicate register `dst`. -/
theorem fires_mbarWait_cont {L : Launch} {g pc dst r : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait dst r off par acq sc)) e (some u)) :
    ∃ l pv ok, e = ⟨pc, .wait l (pv % 2) ok acq sc⟩ ∧
      u = PTX.next (setReg t dst (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope, all_clusterScopeMbar] at hf
  obtain ⟨m, hm, hfm⟩ := fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure] at hm
  cases hloc : mbarLoc L g t r off with
  | error f => simp [hloc] at hm
  | ok l =>
    simp only [hloc] at hm
    cases hp : readBits L g t 32 par with
    | error f => simp [hp] at hm
    | ok pv =>
      simp only [hp, Except.ok.injEq] at hm; subst hm
      obtain ⟨ok, he, ho⟩ := hfm
      exact ⟨l, pv.toNat, ok, he, Option.some.inj ho⟩

/-- Any continuing `vote.ballot.b32` produces `.vote` and writes the ballot register `dst`. -/
theorem fires_ballot_cont {L : Launch} {g pc dst p : Nat}
    {t u : TState} {e : Event} (hb32 : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg p],
        some (.imm (-1))⟩)) e (some u)) :
    ∃ pred b, e = ⟨pc, .vote (2 ^ 32 - 1) pred b⟩ ∧
      u = PTX.next (setReg t dst (.bits 32 (BitVec.ofNat 64 b.toNat))) := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, hb32] at hf
  cases hr : readReg t p with
  | error f => simp only [readPred, hr, Fires] at hf; cases hf.2
  | ok pv =>
    cases pv with
    | pred b =>
      simp only [readPred, hr, Bool.bne_false, Fires] at hf
      obtain ⟨bal, he, ho⟩ := hf
      exact ⟨b, bal, he, Option.some.inj ho⟩
    | _ => simp only [readPred, hr, Fires] at hf; cases hf.2

/-- Split `tcTmpl` for `tcLd ... .s32x32b none` into `.ub` or `.tcLd`. -/
private theorem tcTmpl_tcLd_cases {L : Launch} {g ta : Nat} {ds : List Nat} {t : TState} :
    (∃ f, tcTmpl L g t (.tcLd ds ta .s32x32b none) = .ub f) ∨
    ∃ a, tcTmpl L g t (.tcLd ds ta .s32x32b none) =
      .tcLd a ds.length .s32x32b (fun vals => setRegs (PTX.next t) ds vals) := by
  simp only [tcTmpl]
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte]
    by_cases hcnt : TcShape.s32x32b.countOk ds.length = true
    · simp only [hcnt, ↓reduceIte]
      cases hrb : readBits L g t 32 (.reg ta) with
      | error f => exact .inl ⟨f, by simp [bind, Except.bind, ofExec]⟩
      | ok a =>
        by_cases hok : tcDataAddressOk L g .s32x32b a.toNat = true
        · refine .inr ⟨a.toNat, ?_⟩
          simp [hok, bind, Except.bind, pure, Except.pure, ofExec, ldResult]
        · exact .inl ⟨.noRule, by
            simp [hok, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
    · exact .inl ⟨.noRule, by
        simp [hcnt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
  · exact .inl ⟨.noRule, by
      simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩

/-- Continuing `tcLd` without `tcLdWait` writes `setRegs (PTX.next t) ds vals`. -/
theorem fires_tcLd_noWait_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals .s32x32b)⟩ ∧
      u = setRegs (PTX.next t) ds vals := by
  rw [eventTmpl_tcLd_noWait hw] at hf
  rcases tcTmpl_tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with
    ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; simp [Fires] at hf
  · rw [h] at hf; obtain ⟨vals, hlen, he, ho⟩ := hf
    exact ⟨a, vals, hlen, he, Option.some.inj ho⟩

/-- Continuing `tcLd` with `tcLdWait` at `sub = 0` sets `sub := 1` without advancing pc. -/
theorem fires_tcLd_wait0_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals .s32x32b)⟩ ∧
      u = { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 } := by
  rw [tc_ld_load_tmpl hw hsub] at hf
  rcases tcTmpl_tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with
    ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; simp [Tmpl.thenWaitLd, Fires] at hf
  · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
    obtain ⟨vals, hlen, he, ho⟩ := hf
    exact ⟨a, vals, hlen, he, Option.some.inj ho⟩

/-- Continuing `tcLd` with `tcLdWait` at `sub = 1` fires `.tc .waitLd` and resets `sub`. -/
theorem fires_tcLd_wait1_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 1)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    e = ⟨pc, .tc .waitLd⟩ ∧ u = { PTX.next t with sub := 0 } := by
  rw [tc_ld_wait_tmpl hw (by omega)] at hf
  exact ⟨hf.1, Option.some.inj hf.2⟩

/-- Any continuing `tcSt` without `tcStWaitLd` hook lands at `PTX.next t`. -/
theorem fires_tcSt_noWait_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e (some u)) :
    ∃ a vs, e = ⟨pc, .tc (.st a vs .s32x32b)⟩ ∧ u = PTX.next t := by
  rw [eventTmpl_tcSt_noWait hw] at hf
  simp only [tcTmpl] at hf
  obtain ⟨m, hm, hfm⟩ := fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
  split_ifs at hm
  · cases hr : readBits L g t 32 (.reg ta) with
    | error f => simp [hr] at hm
    | ok a =>
      simp only [hr] at hm
      split_ifs at hm
      · cases hvs : ss.mapM (readValue L g t 32) with
        | error f => simp [hvs] at hm
        | ok vs =>
          simp only [hvs] at hm
          split_ifs at hm
          · cases hm; exact ⟨a.toNat, vs, hfm.1, Option.some.inj hfm.2⟩

/-! ## Section 4: Event-shape lemmas and `Control.shape` -/

/-! ### Uniform indexed site-code lookups over `Shard6` -/

theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins :=
  shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)

private def rldCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let pc := (Site.rld st c).pc
  match sAt pc with
  | some ⟨none, .tcLd _ _ .s32x32b none⟩ => Assumptions.all.any (·.tcLdWait pc)
  | _ => false

private theorem rldCheck_all : ∀ (st : Fin 2) (c : Fin 8), rldCheck st c = true := by
  decide +kernel

theorem rld_code (st : Fin 2) (c : Fin 8) :
    ∃ ds ta, kernel.code[(Site.rld st c).pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) = true := by
  have hck := rldCheck_all st c
  unfold rldCheck at hck
  cases h : sAt (Site.rld st c).pc with
  | none => simp [h] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [h] at hck
      | none =>
        cases op with
        | tcLd ds ta sh red =>
          cases sh <;> cases red <;> simp only [h, Bool.false_eq_true] at hck
          exact ⟨ds, ta, sAt_kernel h, hck⟩
        | _ => simp [h] at hck

private def rstCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let pc := (Site.rst st c).pc
  match sAt pc with
  | some ⟨none, .tcSt _ _ .s32x32b⟩ => !(Assumptions.all.any (·.tcStWaitLd pc))
  | _ => false

private theorem rstCheck_all : ∀ (st : Fin 2) (c : Fin 8), rstCheck st c = true := by
  decide +kernel

theorem rst_code (st : Fin 2) (c : Fin 8) :
    ∃ ta ss, kernel.code[(Site.rst st c).pc]? = some ⟨none, .tcSt ta ss .s32x32b⟩ ∧
      Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc) = false := by
  have hck := rstCheck_all st c
  unfold rstCheck at hck
  cases h : sAt (Site.rst st c).pc with
  | none => simp [h] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [h] at hck
      | none =>
        cases op with
        | tcSt ta ss sh =>
          cases sh <;> simp only [h, Bool.false_eq_true] at hck
          exact ⟨ta, ss, sAt_kernel h, Bool.not_eq_true' _ |>.mp hck⟩
        | _ => simp [h] at hck

private def fldCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let pc := (Site.fld st j).pc
  match sAt pc with
  | some ⟨none, .tcLd _ _ .s32x32b none⟩ => !(Assumptions.all.any (·.tcLdWait pc))
  | _ => false

private theorem fldCheck_all : ∀ (st : Fin 2) (j : Fin 16), fldCheck st j = true := by
  decide +kernel

theorem fld_code (st : Fin 2) (j : Fin 16) :
    ∃ ds ta, kernel.code[(Site.fld st j).pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.fld st j).pc) = false := by
  have hck := fldCheck_all st j
  unfold fldCheck at hck
  cases h : sAt (Site.fld st j).pc with
  | none => simp [h] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [h] at hck
      | none =>
        cases op with
        | tcLd ds ta sh red =>
          cases sh <;> cases red <;> simp only [h, Bool.false_eq_true] at hck
          exact ⟨ds, ta, sAt_kernel h, Bool.not_eq_true' _ |>.mp hck⟩
        | _ => simp [h] at hck

private def rwaitCheck (st : Fin 2) : Bool :=
  match sAt (Site.rwait st).pc with
  | some ⟨none, .tcWaitSt⟩ => true
  | _ => false

private theorem rwaitCheck_all : ∀ (st : Fin 2), rwaitCheck st = true := by decide +kernel

theorem rwait_code (st : Fin 2) :
    kernel.code[(Site.rwait st).pc]? = some ⟨none, .tcWaitSt⟩ := by
  have hck := rwaitCheck_all st
  unfold rwaitCheck at hck
  cases h : sAt (Site.rwait st).pc with
  | none => simp [h] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [h] at hck
      | none =>
        cases op <;> simp [h] at hck
        exact sAt_kernel h

private def fwlCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let pc := (Site.fwl st j).pc
  match sAt pc with
  | some ⟨none, .tcWaitLd⟩ => true
  | _ => false

private theorem fwlCheck_all : ∀ (st : Fin 2) (j : Fin 16), fwlCheck st j = true := by
  decide +kernel

theorem fwl_code (st : Fin 2) (j : Fin 16) :
    kernel.code[(Site.fwl st j).pc]? = some ⟨none, .tcWaitLd⟩ := by
  have hck := fwlCheck_all st j
  unfold fwlCheck at hck
  cases h : sAt (Site.fwl st j).pc with
  | none => simp [h] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [h] at hck
      | none =>
        cases op <;> simp [h] at hck
        exact sAt_kernel h

private def fstCheck (st : Fin 2) (j : Fin 16) (h : Fin 2) : Bool :=
  let pc := (Site.fst st j h).pc
  match sAt pc with
  | some ⟨none, .mem a⟩ =>
    decide (a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧ a.kind = .store ∧
      a.sem = .weak) &&
      match a.addr.base with | .reg _ _ => true | _ => false
  | _ => false

private theorem fstCheck_all : ∀ (st : Fin 2) (j : Fin 16) (h : Fin 2), fstCheck st j h = true := by
  decide +kernel

theorem fst_code (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    ∃ a b bw, kernel.code[(Site.fst st j h).pc]? = some ⟨none, .mem a⟩ ∧
      a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧
      a.addr.base = .reg b bw ∧ a.kind = .store ∧ a.sem = .weak := by
  have hck := fstCheck_all st j h
  unfold fstCheck at hck
  cases hc : sAt (Site.fst st j h).pc with
  | none => simp [hc] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [hc] at hck
      | none =>
        cases op with
        | mem a =>
          simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hck
          cases hb : a.addr.base with
          | reg b bw =>
            exact ⟨a, b, bw, sAt_kernel hc, hck.1.1, hck.1.2.1, hb, hck.1.2.2.1, hck.1.2.2.2⟩
          | _ => simp [hb] at hck
        | _ => simp [hc] at hck

/-! ### Exact event-shape combinators -/

private theorem shape_mbarArrive_cta {L : Launch} {g pc base cnt : Nat} {off : Int}
    {state : Option Nat} {t : TState} {e : Event} {o : Option TState} {m : Loc}
    (hm : mbarLoc L g t base off = .ok m)
    (hc : t.regs cnt = some (w32 (i32 1)))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive base off (.imm 0) (.reg cnt) false true .cta state)) e o) :
    e.kind = .arrive m 0 1 true .cta := by
  have hbt : readBits L g t 32 (.imm 0) = .ok (BitVec.ofNat 64 0) :=
    readBits_imm (L := L) (g := g) (t := t) (by decide)
  have hbc : readBits L g t 32 (.reg cnt) = .ok (BitVec.ofNat 64 1) := by
    simp only [readBits, readReg, hc, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
    rfl
  simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, hm, hbt, hbc, bind, Except.bind,
    pure, Except.pure, ofExec, widenMbarScope, all_clusterScopeMbar, Fires] at hf
  simpa using congrArg Event.kind hf.1

private theorem shape_mbarWait_cta {L : Launch} {g pc p base par : Nat} (q : Nat) {off : Int}
    {t : TState} {e : Event} {o : Option TState} {m : Loc}
    (hm : mbarLoc L g t base off = .ok m)
    (hq : q < 2)
    (hp : t.regs par = some (w32 (i32 q)))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait p base off (.reg par) true .cta)) e o) :
    ∃ ok, e.kind = .wait m q ok true .cta := by
  have hpar : readBits L g t 32 (.reg par) = .ok (BitVec.ofNat 64 q) := by
    simp only [readBits, readReg, hp, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl <;> rfl
  simp only [eventTmpl, tmaTmpl, hm, hpar, bind, Except.bind, pure, Except.pure, ofExec,
    widenMbarScope, all_clusterScopeMbar, Bool.false_eq_true, ↓reduceIte, Fires] at hf
  obtain ⟨ok, he, _⟩ := hf
  refine ⟨ok, ?_⟩
  have hmod : (BitVec.ofNat 64 q).toNat % 2 = q := by
    simp only [BitVec.toNat_ofNat]; omega
  have hk : e.kind = .wait m ((BitVec.ofNat 64 q).toNat % 2) ok true .cta :=
    congrArg Event.kind he
  rwa [hmod] at hk

private theorem shape_barSync_nb {L : Launch} {g pc idr : Nat} {k : Fin 2}
    {t : TState} {e : Event} {o : Option TState}
    (hb : L.block = 512)
    (hr : t.regs idr = some (w32 (nbW L g k)))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.barSyncN (.reg idr) (.imm 64) true)) e o) :
    e.kind = .bar (nbW L g k).toNat (some 64) .sync := by
  have hlt : (truncBits 32 (nbW L g k)).toNat < 16 := by
    fin_cases k
    · exact nb_lt _ 3 (by omega)
    · exact nb_lt _ 7 (by omega)
  have htr : truncBits 32 (nbW L g k) = nbW L g k := by
    fin_cases k
    · exact nb_trunc _ 3 (by omega)
    · exact nb_trunc _ 7 (by omega)
  have hid : readBits L g t 32 (.reg idr) = .ok (nbW L g k) := by
    simp only [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]
    rw [htr]
  have hn : readBits L g t 32 (.imm 64) = .ok (BitVec.ofNat 64 64) :=
    readBits_imm (L := L) (g := g) (t := t) (by decide)
  have hnotle : ¬ (16 ≤ (nbW L g k).toNat) := by rw [← htr]; omega
  simp only [eventTmpl, barTmpl, hid, hn, hnotle, hb, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, or_self, Fires] at hf
  exact congrArg Event.kind hf.1

private theorem shape_shfl_b32 {L : Launch} {g pc dst src : Nat} {mode : ShflMode}
    {bOp cOp : Opnd} {sv bv cv : BitVec 64} {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0)
    (hs : t.regs src = some (w32 sv))
    (hb : readBits L g t 32 bOp = .ok bv)
    (hc : readBits L g t 32 cOp = .ok cv)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl mode, some (.int .b 32), [some dst], [.reg src, bOp, cOp],
        some (.imm (-1))⟩)) e o) :
    ∃ recv ok, e.kind = .shfl mode (.bits 32 sv) bv.toNat cv.toNat recv ok := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  have hmask : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 := by decide
  have ha : readValue L g t 32 (.reg src) = .ok (w32 sv) := by
    simp only [readValue, readReg, hs]
    rfl
  have hbytes : (w32 sv).bytes = 4 := rfl
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, shflTmpl, hm, ha, hb, hc, hmask, hb32, hbytes,
    List.head?_nil, Option.join_none, Fires] at hf
  obtain ⟨recv, ok, he, _⟩ := hf
  exact ⟨recv, ok, congrArg Event.kind he⟩

private theorem shape_shfl_b32_imm {L : Launch} {g pc dst src b c : Nat} {mode : ShflMode}
    {sv : BitVec 64} {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0) (hs : t.regs src = some (w32 sv))
    (hb : b < 2 ^ 32 := by decide) (hc : c < 2 ^ 32 := by decide)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl mode, some (.int .b 32), [some dst], [.reg src, .imm b, .imm c],
        some (.imm (-1))⟩)) e o) :
    ∃ recv ok, e.kind = .shfl mode (.bits 32 sv) b c recv ok := by
  have hrb := shape_shfl_b32 hb32 hs (readBits_imm hb) (readBits_imm hc) hf
  rw [toNat_ofNat_lt (show b < 2 ^ 64 by omega), toNat_ofNat_lt (show c < 2 ^ 64 by omega)] at hrb
  exact hrb

private theorem shape_shfl_b32_reg {L : Launch} {g pc dst src br c : Nat} {mode : ShflMode}
    {sv bv : BitVec 64} {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0) (hs : t.regs src = some (w32 sv))
    (hbr : t.regs br = some (w32 bv))
    (hc : c < 2 ^ 32 := by decide)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.shfl mode, some (.int .b 32), [some dst], [.reg src, .reg br, .imm c],
        some (.imm (-1))⟩)) e o) :
    ∃ recv ok, e.kind = .shfl mode (.bits 32 sv) (truncBits 32 bv).toNat c recv ok := by
  have hb : readBits L g t 32 (.reg br) = .ok (truncBits 32 bv) := by
    simp only [readBits, readReg, hbr, w32, bind, Except.bind, pure, Except.pure]
  have hrb := shape_shfl_b32 hb32 hs hb (readBits_imm hc) hf
  rw [toNat_ofNat_lt (show c < 2 ^ 64 by omega)] at hrb
  exact hrb

private theorem shape_ballot_pred {L : Launch} {g pc dst p : Nat} {pv : Bool}
    {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0) (hp : t.regs p = some (.pred pv))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg p],
        some (.imm (-1))⟩)) e o) :
    ∃ b, e.kind = .vote (2 ^ 32 - 1) pv b := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  have hmask : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 := by decide
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, readPred, readReg, hp, hmask, hb32,
    Bool.bne_false, and_self, ↓reduceIte, bind, Except.bind, pure, Except.pure, Fires] at hf
  obtain ⟨b, he, _⟩ := hf
  exact ⟨b, congrArg Event.kind he⟩

private theorem shape_tcLd_or_ub {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t : TState} {e : Event} {o : Option TState}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o) :
    (∃ a vals sh, e.kind = .tc (.ld a vals sh)) ∨ ∃ f, e.kind = .ub f := by
  rw [eventTmpl_tcLd_noWait hw] at hf
  rcases tcTmpl_tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; exact .inr ⟨f, congrArg Event.kind hf.1⟩
  · rw [h] at hf; obtain ⟨vals, _, he, _⟩ := hf
    exact .inl ⟨a, vals, .s32x32b, congrArg Event.kind he⟩

private theorem shape_tcLd_wait_or_ub {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t : TState} {e : Event} {o : Option TState}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e o) :
    (∃ a vals sh, e.kind = .tc (.ld a vals sh)) ∨ ∃ f, e.kind = .ub f := by
  rw [tc_ld_load_tmpl hw hsub] at hf
  rcases tcTmpl_tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
    exact .inr ⟨f, congrArg Event.kind hf.1⟩
  · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
    obtain ⟨vals, _, he, _⟩ := hf
    exact .inl ⟨a, vals, .s32x32b, congrArg Event.kind he⟩

private theorem shape_tcSt_or_ub {L : Launch} {g pc ta : Nat} {ss : List Opnd}
    {t : TState} {e : Event} {o : Option TState}
    (hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o) :
    (∃ a vals sh, e.kind = .tc (.st a vals sh)) ∨ ∃ f, e.kind = .ub f := by
  rw [eventTmpl_tcSt_noWait hw] at hf
  simp only [tcTmpl] at hf
  rcases fires_ofExec_or_ub hf with ⟨m, hm, hfm⟩ | ⟨f, he⟩
  · simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
    split_ifs at hm
    · cases hr : readBits L g t 32 (.reg ta) with
      | error f => simp [hr] at hm
      | ok a =>
        simp only [hr] at hm
        split_ifs at hm
        · cases hvs : ss.mapM (readValue L g t 32) with
          | error f => simp [hvs] at hm
          | ok vs =>
            simp only [hvs] at hm
            split_ifs at hm
            · cases hm
              exact .inl ⟨a.toNat, vs, .s32x32b, congrArg Event.kind hfm.1⟩
  · exact .inr ⟨f, he⟩

private theorem shape_tcWaitLd {L : Launch} {g pc : Nat}
    {t : TState} {e : Event} {o : Option TState}
    (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitLd) e o) :
    e.kind = .tc .waitLd := by
  simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
  exact congrArg Event.kind hf.1

private theorem shape_tcWaitSt {L : Launch} {g pc : Nat}
    {t : TState} {e : Event} {o : Option TState}
    (hb : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t .tcWaitSt) e o) :
    e.kind = .tc .waitSt := by
  simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
  exact congrArg Event.kind hf.1

/-! ### `Control.shape` -/

private theorem mbarLoc_bl0_b32 {p : Params} {L : Launch} {m : Mem0} {g r k : Nat} {t : TState}
    (hp : Pre p L m) (hr : t.regs r = some (b32 (L.sharedBase + k)))
    (h8 : k % 8 = 0 := by decide) (hlim : k ≤ 256 := by decide) :
    mbarLoc L g t r 0 = .ok (bl L g k) := by
  simpa using mbarLoc_bl hp (off := 0) (k := k) (by omega) (by omega) (by omega) hr

private theorem mbarLoc_bl0 {p : Params} {L : Launch} {m : Mem0} {g r k : Nat} {t : TState}
    (hp : Pre p L m) (hr : t.regs r = some (sbi L k))
    (h8 : k % 8 = 0 := by decide) (hlim : k ≤ 256 := by decide) :
    mbarLoc L g t r 0 = .ok (bl L g k) := by
  rw [sbi, sb_addi hp (k := k) (by omega) (by omega)] at hr
  exact mbarLoc_bl0_b32 hp hr h8 hlim

private theorem mbarLoc_bl_base {p : Params} {L : Launch} {m : Mem0} {g r k : Nat} {t : TState}
    (hp : Pre p L m) (hr : t.regs r = some (b32 L.sharedBase))
    (h8 : k % 8 = 0 := by decide) (hlim : k ≤ 256 := by decide) :
    mbarLoc L g t r k = .ok (bl L g k) := by
  have hr' : t.regs r = some (b32 (L.sharedBase + 0)) := by simpa using hr
  simpa using mbarLoc_bl hp (off := k) (k := 0) (by omega) (by omega) (by omega) hr'

/-- Any non-UB `vote.ballot.b32` produces `.vote`. -/
private theorem shape_ballot_nonUb {L : Launch} {g pc dst p : Nat}
    {t : TState} {e : Event} {o : Option TState} (hb32 : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg p],
        some (.imm (-1))⟩)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ pred b, e.kind = .vote (2 ^ 32 - 1) pred b := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, hb32] at hf
  cases hr : readReg t p with
  | error f => simp only [readPred, hr, Fires] at hf; exact (hub f (congrArg Event.kind hf.1)).elim
  | ok pv =>
    cases pv with
    | pred b =>
      simp only [readPred, hr, Bool.bne_false, Fires] at hf
      obtain ⟨bal, he, _⟩ := hf
      exact ⟨b, bal, congrArg Event.kind he⟩
    | _ =>
      simp only [readPred, hr, Fires] at hf
      exact (hub .typeMismatch (congrArg Event.kind hf.1)).elim

/-- The shape of a fired event, with the no-UB premise needed only at `.rvote`. -/
private theorem shape_gen {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : (∃ st, d.site = .rvote st) → ∀ f, e.kind ≠ .ub f) :
    Control.Ev p L g d e := by
  obtain ⟨hpc, hsub, _, _, hst, hsr⟩ := hat
  obtain ⟨s, v, k⟩ := d
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  cases s with
  | setmax =>
    obtain ⟨inst, he, _⟩ := site_set_max_reg hc Shard6.code_setMaxReg_4 (by decide) hf
    exact ⟨false, 64, inst, congrArg Event.kind he⟩
  | bar1 =>
    have hid : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := readBits_imm (by decide)
    have hn : readBits L g t 32 (.imm 416) = .ok (BitVec.ofNat 64 416) := readBits_imm (by decide)
    have hb := site_bar_sync_n hc Shard6.code_bar_14 hid (by decide) hn (by decide) hf
    dsimp only [Control.Ev, Correction.Ev, Control.D.scheduler]
    simpa [hp.block, BitVec.toNat_ofNat] using congrArg Event.kind hb.1
  | arr j =>
    fin_cases j
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_18)
      dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl_base hp (rStart_eq.2.2.2.1 ▸ hst.2.2.2.1)
      · exact reg_of_dst hsr.2.2
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_19)
      dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl_base hp (rStart_eq.2.2.2.1 ▸ hst.2.2.2.1)
      · exact reg_of_dst hsr.2.2.2
  | word sc =>
    cases sc
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_87)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_88)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_98)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_99)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | down sc =>
    cases sc
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_338)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_345)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_354)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_361)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
  | up sc j =>
    cases sc <;> fin_cases j
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_339)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_340)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_341)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_342)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_343)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_346)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_347)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_348)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_349)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_350)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_355)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_356)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_357)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_358)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_359)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_362)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_363)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_364)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_365)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_366)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2.2) (hf := hf)
  | total sc =>
    cases sc
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_344)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_351)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_360)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_367)
      exact shape_shfl_b32_imm hb32 (reg_of_dst hsr.2.2.2.2.2.2.2.2.2) (hf := hf)
  | vote late =>
    cases late
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_8)
      exact shape_ballot_pred hb32 (reg_of_dst hsr.2.2.2.2.1) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_11)
      exact shape_ballot_pred hb32 (reg_of_dst hsr.2.2.2.1) hf
  | pre late =>
    cases late
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_352)
      exact shape_shfl_b32_reg hb32 (reg_of_dst hsr.2.2.2.2.2.2.1)
        (reg_of_dst hsr.2.2.2.2.2.2.2.2.1) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_368)
      exact shape_shfl_b32_reg hb32 (reg_of_dst hsr.2.2.2.1) (reg_of_dst hsr.2.2.2.2.2.1)
        (hf := hf)
  | tiles late =>
    cases late
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_353)
      exact shape_shfl_b32_reg hb32 (reg_of_dst hsr.2.2.2.2.2.1)
        (reg_of_dst hsr.2.2.2.2.2.2.1) (hf := hf)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_shfl_369)
      exact shape_shfl_b32_reg hb32 (reg_of_dst hsr.2.2.1) (reg_of_dst hsr.2.2.2.1) (hf := hf)
  | q0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_89)
    exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | q1 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_90)
    exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | uk =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_91)
    exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | nb j =>
    fin_cases j
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_15)
      exact shape_barSync_nb (k := 0) hp.block (reg_of_dst hsr.2.1.2.2.2.1) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_16)
      exact shape_barSync_nb (k := 1) hp.block (reg_of_dst hsr.2.1.2.2.2.2.1) hf
  | free =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_20)
    dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
    refine shape_mbarArrive_cta ?_ ?_ hf
    · exact mbarLoc_bl0_b32 hp (rStart_eq.2.1 ▸ hst.2.1)
    · exact reg_of_dst hsr.2.2.2.2.2.2
  | rbar st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_17)
      exact shape_barSync_nb (k := 0) hp.block (reg_of_dst hsr.2.1.2.2.2.1) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_18)
      exact shape_barSync_nb (k := 1) hp.block (reg_of_dst hsr.2.1.2.2.2.2.1) hf
  | rscale st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | rvote st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_9)
      exact shape_ballot_nonUb hb32 hf (hub ⟨_, rfl⟩)
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_10)
      exact shape_ballot_nonUb hb32 hf (hub ⟨_, rfl⟩)
  | rld st c =>
    obtain ⟨ds, ta, hcode, hw⟩ := rld_code st c
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    have hk : k = 0 := hinv.elim id False.elim
    subst hk
    exact shape_tcLd_wait_or_ub (hpc ▸ hw) hsub hf
  | rldw st c =>
    obtain ⟨ds, ta, hcode, hw⟩ := rld_code st c
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    by_cases hz : t.sub = 0
    · exact .inr (shape_tcLd_wait_or_ub (hpc ▸ hw) hz hf)
    · rw [tc_ld_wait_tmpl (hpc ▸ hw) hz] at hf
      exact .inl (congrArg Event.kind hf.1)
  | rst st c =>
    obtain ⟨ta, ss, hcode, hw⟩ := rst_code st c
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact shape_tcSt_or_ub (hpc ▸ hw) hf
  | rwait st =>
    obtain rfl := Option.some.inj (hc.symm.trans (rwait_code st))
    exact .inl (shape_tcWaitSt hb32 hf)
  | rarr st a =>
    fin_cases st <;> fin_cases a <;>
      dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_21)
      have h1 := hsr.2.2.2.2.2.2; simp only [↓reduceIte] at h1
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.1.1.2.2)
      · exact reg_of_dst h1
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_22)
      have h1 := hsr.2.2.2.2.2.2; simp only [↓reduceIte] at h1
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.2.1.2.2.2.2.2.2.1)
      · exact reg_of_dst h1
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_23)
      have h1 := hsr.2.2.2.2.2.2; simp only [Nat.one_ne_zero, ↓reduceIte] at h1
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.1.2.1)
      · exact reg_of_dst h1
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_24)
      have h1 := hsr.2.2.2.2.2.2; simp only [Nat.one_ne_zero, ↓reduceIte] at h1
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0_b32 hp (rStart_eq.2.1 ▸ hst.2.1)
      · exact reg_of_dst h1
  | farr0 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_25)
    dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
    refine shape_mbarArrive_cta ?_ ?_ hf
    · exact mbarLoc_bl0 hp (reg_of_dst hsr.2.1.2.2.2.2.2.2.1)
    · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
  | fbar st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_19)
      exact shape_barSync_nb (k := 0) hp.block (reg_of_dst hsr.2.1.2.2.2.1) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_20)
      exact shape_barSync_nb (k := 1) hp.block (reg_of_dst hsr.2.1.2.2.2.2.1) hf
  | fsum st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | fmax st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
      exact fires_load_rdOrUb rfl rfl rfl rfl rfl rfl hf
  | farr st =>
    fin_cases st <;> dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_26)
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0_b32 hp (rStart_eq.2.1 ▸ hst.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_29)
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.2.1.2.2.2.2.2.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
  | fw st a =>
    fin_cases st <;> fin_cases a <;>
      dsimp only [Control.Ev, Correction.Ev, pollOff, pollPar, Control.D.scheduler]
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_43)
      refine shape_mbarWait_cta 0 ?_ (by decide) ?_ hf
      · exact mbarLoc_bl0_b32 hp (rStart_eq.2.2.2.2.1 ▸ hst.2.2.2.2.1)
      · exact reg_of_dst hsr.2.2.2.2.2.2.1
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_44)
      refine shape_mbarWait_cta 1 ?_ (by decide) ?_ hf
      · exact mbarLoc_bl0_b32 hp (rStart_eq.2.2.2.2.2.1 ▸ hst.2.2.2.2.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_45)
      refine shape_mbarWait_cta 0 ?_ (by decide) ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst (hsr.2.2.2.2.2.2.2 rfl))
      · exact reg_of_dst hsr.2.2.2.2.2.2.1
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_46)
      refine shape_mbarWait_cta 1 ?_ (by decide) ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.2.1.2.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
  | fld st j =>
    obtain ⟨ds, ta, hcode, hw⟩ := fld_code st j
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact shape_tcLd_or_ub (hpc ▸ hw) hf
  | fwl st j =>
    obtain rfl := Option.some.inj (hc.symm.trans (fwl_code st j))
    exact shape_tcWaitLd hb32 hf
  | fst st j h =>
    obtain ⟨a, b, bw, hcode, hr, hs, hb, hk, hsem⟩ := fst_code st j h
    obtain rfl := Option.some.inj (hc.symm.trans hcode)
    exact fires_store_wrOrUb hr hs hb hk hsem hf
  | fence st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_3)
      simp only [eventTmpl, Fires] at hf
      exact ⟨_, _, congrArg Event.kind hf.1⟩
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_4)
      simp only [eventTmpl, Fires] at hf
      exact ⟨_, _, congrArg Event.kind hf.1⟩
  | fdone st a =>
    fin_cases st <;> fin_cases a <;>
      dsimp only [Control.Ev, Correction.Ev, arrOff, Control.D.scheduler]
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_27)
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.1.1.2.2)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_28)
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0_b32 hp (rStart_eq.2.2.1 ▸ hst.2.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_30)
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.1.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_31)
      refine shape_mbarArrive_cta ?_ ?_ hf
      · exact mbarLoc_bl_base hp (rStart_eq.2.2.2.1 ▸ hst.2.2.2.1)
      · exact reg_of_dst hsr.2.2.1.2.2.2.2.2.2
  | lse h =>
    fin_cases h
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
      exact fires_store_wrOrUb rfl rfl rfl rfl rfl hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_81)
      exact fires_store_wrOrUb rfl rfl rfl rfl rfl hf
  | wend late =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_47)
    cases late <;> dsimp only [Control.Ev, Correction.Ev, pollOff, pollPar, Control.D.scheduler]
    · refine shape_mbarWait_cta 1 ?_ (by decide) ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.1)
      · exact reg_of_dst hsr.2
    · refine shape_mbarWait_cta 0 ?_ (by decide) ?_ hf
      · exact mbarLoc_bl0 hp (reg_of_dst hsr.1)
      · exact reg_of_dst hsr.2
  | barEnd late =>
    have hid : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := readBits_imm (by decide)
    have hn : readBits L g t 32 (.imm 416) = .ok (BitVec.ofNat 64 416) := readBits_imm (by decide)
    have hba := site_bar_arrive hc Shard6.code_bar_21 hid (by decide) hn (by decide) (by decide) hf
    exact .inl (by simpa [hp.block, BitVec.toNat_ofNat] using congrArg Event.kind hba.1)
  | exit late =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_exit_0)
    simp only [eventTmpl, Fires] at hf
    exact congrArg Event.kind hf.1

/-- Every event fired by the correction control machine has the shape given by `Control.Ev`
(with `∀ f, e.kind ≠ .ub f` needed only at `.rvote`, where the control machine abstracts the
rescale predicate). -/
theorem shapeProof {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    Control.Ev p L g d e :=
  shape_gen hp hat hinv hc hf fun _ => hub

/-- **The shape of a fired event without the no-UB premise**, at every site but `.rvote`. -/
theorem shape_noUbProof {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : ∀ st, d.site ≠ .rvote st) :
    Control.Ev p L g d e :=
  shape_gen hp hat hinv hc hf fun ⟨st, h⟩ => absurd h (hs st)

/-- **A rescale ballot fires no undefined behaviour** when its predicate register holds a
predicate. -/
theorem rvote_noUbProof {L : Launch} {g pc dst q : Nat} {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0) {b : Bool} (hq : t.regs q = some (.pred b))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg q],
        some (.imm (-1))⟩)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, readPred, readReg, hq, hb32,
    Bool.bne_false, bind, Except.bind, pure, Except.pure, Fires] at hf
  obtain ⟨bal, he, _⟩ := hf
  intro f h
  subst he
  cases h

/-! ## Section 5: Control `stepAt` -/

/-! ### Keep-lists, frame helpers, and span-to-step combinator -/

@[expose] def kStart : List Nat :=
  [1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]

@[expose] def kRowBase : List Nat := [1612, 1613, 1614]
@[expose] def kRoleLane : List Nat := kRowBase ++ [1615, 1616]
@[expose] def kTile : List Nat :=
  [685, 1618, 7131, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 7276, 9605]
@[expose] def kRound : List Nat :=
  [1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 7278]
@[expose] def kReq : List Nat := [1634, 1635, 5967]
@[expose] def kFinalCtrl : List Nat := [7134, 6500, 6502, 6504, 6508, 6511, 6498]
@[expose] def kRescaleAll : List Nat := kStart ++ kRoleLane ++ kTile ++ kRound ++ kReq
@[expose] def kFinalAll : List Nat := kStart ++ kRoleLane ++ kTile ++ kFinalCtrl ++ kReq ++ [6496]

@[expose] def fldTcRegs : Fin 2 → List Nat
  | 0 => [1629, 6533, 6552, 6571, 6590, 6607, 6624, 6641,
          6658, 6675, 6692, 6709, 6726, 6743, 6760, 6777]
  | 1 => [1633, 6813, 6832, 6851, 6870, 6887, 6904, 6921,
          6938, 6955, 6972, 6989, 7006, 7023, 7040, 7057]

@[expose] def fstMemRegs : Fin 2 → List Nat
  | 0 => [6511, 6528, 6534, 6547, 6553, 6566, 6572, 6585]
  | 1 => [6508, 6808, 6814, 6827, 6833, 6846, 6852, 6865]

@[expose] def kFinalChunk (st : Fin 2) : List Nat :=
  kFinalAll ++ fldTcRegs st ++ fstMemRegs st

theorem reg_frame {t t' : TState} {pc r : Nat} {v : Value}
    (h : t.regs (dstRegAt pc) = some v) (heq : t'.regs r = t.regs r)
    (hr : (pc, r) ∈ dstTable := by decide) : t'.regs (dstRegAt pc) = some v := by
  rw [dstRegAt_mem hr, heq, ← dstRegAt_mem hr]; exact h

theorem rowBase_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : RowBaseRegs L g t) (heq : ∀ r ∈ kRowBase, t'.regs r = t.regs r) :
    RowBaseRegs L g t' :=
  ⟨reg_frame h.1 (heq 1612 (by decide)),
   reg_frame h.2.1 (heq 1613 (by decide)),
   reg_frame h.2.2 (heq 1614 (by decide))⟩

theorem roleLane_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : RoleLaneRegs L g t) (heq : ∀ r ∈ kRoleLane, t'.regs r = t.regs r) :
    RoleLaneRegs L g t' :=
  ⟨rowBase_frame h.1 (fun r hr => heq r (List.mem_append_left _ hr)),
   reg_frame h.2.1 (heq 1615 (by decide)),
   reg_frame h.2.2 (heq 1616 (by decide))⟩

theorem tileRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (h : TileRegs p L g v t) (heq : ∀ r ∈ kTile, t'.regs r = t.regs r) :
    TileRegs p L g v t' :=
  ⟨reg_frame h.1 (heq 685 (by decide)),
   reg_frame h.2.1 (heq 1618 (by decide)),
   reg_frame h.2.2.1 (heq 7131 (by decide)),
   reg_frame h.2.2.2.1 (heq 1625 (by decide)),
   reg_frame h.2.2.2.2.1 (heq 1626 (by decide)),
   reg_frame h.2.2.2.2.2.1 (heq 1627 (by decide)),
   reg_frame h.2.2.2.2.2.2.1 (heq 1628 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.1 (heq 1629 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.1 (heq 1630 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.1 (heq 1631 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.1 (heq 1632 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.1 (heq 1633 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.2.1 (heq 7276 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.2.2 (heq 9605 (by decide))⟩

theorem roundRegs_frame {L : Launch} {g : Nat} {trip : BitVec 64} {t t' : TState}
    (h : RoundRegs L g trip t) (heq : ∀ r ∈ kRound, t'.regs r = t.regs r) :
    RoundRegs L g trip t' :=
  ⟨reg_frame h.1 (heq 1637 (by decide)),
   reg_frame h.2.1 (heq 1638 (by decide)),
   reg_frame h.2.2.1 (heq 1639 (by decide)),
   reg_frame h.2.2.2.1 (heq 1640 (by decide)),
   reg_frame h.2.2.2.2.1 (heq 1641 (by decide)),
   reg_frame h.2.2.2.2.2.1 (heq 1642 (by decide)),
   reg_frame h.2.2.2.2.2.2.1 (heq 1643 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.1 (heq 1644 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.1 (heq 1645 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.1 (heq 1646 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.1 (heq 1647 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.1 (heq 1648 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.2.1 (heq 1649 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (heq 1650 (by decide)),
   reg_frame h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (heq 7278 (by decide))⟩

theorem finalCtrl_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
    (h : FinalControlRegs p L g t) (heq : ∀ r ∈ kFinalCtrl, t'.regs r = t.regs r) :
    FinalControlRegs p L g t' :=
  ⟨reg_frame h.1 (heq 7134 (by decide)),
   reg_frame h.2.1 (heq 6500 (by decide)),
   reg_frame h.2.2.1 (heq 6502 (by decide)),
   reg_frame h.2.2.2.1 (heq 6504 (by decide)),
   reg_frame h.2.2.2.2.1 (heq 6508 (by decide)),
   reg_frame h.2.2.2.2.2.1 (heq 6511 (by decide)),
   reg_frame h.2.2.2.2.2.2 (heq 6498 (by decide))⟩

theorem checkCodeTable_take {path : List (Nat × Instr)} (h : checkCodeTable kernel path)
    (n : Nat) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]; exact congrArg (List.take n) h

theorem checkCodeTable_drop {path : List (Nat × Instr)} (h : checkCodeTable kernel path)
    (n : Nat) : checkCodeTable kernel (path.drop n) := by
  simp only [checkCodeTable, List.map_drop]; exact congrArg (List.drop n) h

theorem execPath_tau {L : Launch} {g : Nat} {t t' : TState} {path : List (Nat × Instr)}
    (hok : checkCodeTable kernel path) (h : execPath Assumptions.all L g path t = some t') :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' :=
  run_rtg (runPath_generic hok h)

theorem step_of_span {p : Params} {L : Launch} {g a b : Nat} {keep : List Nat}
    {d d' : Control.D} {e : Event} {u : TState}
    (hnext : (Control.code p L g).next d e = some (some d'))
    (ha : 7746 ≤ a) (hab : a ≤ b) (hb : b ≤ 9206)
    (hchk : ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal keep) = true)
    (hpc : u.pc = a) (hf : u.fault = none) (hinv : (Control.code p L g).inv d')
    (hat : ∀ t', t'.pc = b → t'.sub = u.sub → t'.acc = u.acc → t'.fault = none →
      (∀ r ∈ keep, t'.regs r = u.regs r) → Control.AtD p L g d' t') :
    ((Control.code p L g).next d e = some none ∨
      ∃ d'' t', (Control.code p L g).next d e = some (some d'') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        GoodF (Control.code p L g) d'' t') ∨
    ((Control.code p L g).next d e = none ∧
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u) := by
  rcases spanCross (L := L) (g := g) ha hab hb hchk hpc hf with
    ⟨t', htau, hpc', hsub', hacc', hf', hregs⟩ | ⟨t', htau, hout⟩
  · exact .inl (.inr ⟨d', t', hnext, htau, .inl ⟨hat t' hpc' hsub' hacc' hf' hregs, hinv⟩⟩)
  · exact .inl (.inr ⟨d', t', hnext, htau, .inr hout⟩)

theorem setReg_regs_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

theorem setRegs_skel (t : TState) (ds : List Nat) (vals : List Value) :
    (setRegs t ds vals).pc = t.pc ∧ (setRegs t ds vals).sub = t.sub ∧
    (setRegs t ds vals).acc = t.acc ∧ (setRegs t ds vals).fault = t.fault := by
  induction ds generalizing t vals with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons d ds ih =>
    cases vals with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons v vals =>
      simp only [setRegs]
      exact ih (setReg t d v) vals

theorem setRegs_regs_notMem {t : TState} {ds : List Nat} {vals : List Value} {r : Nat}
    (h : r ∉ ds) : (setRegs t ds vals).regs r = t.regs r := by
  induction ds generalizing t vals with
  | nil => rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vals =>
      simp only [setRegs]
      have hne : r ≠ d := fun he => h (by subst he; exact .head _)
      rw [ih (fun hm => h (.tail _ hm)), setReg_regs_ne hne]

theorem afterLoad_ok {t : TState} {d : Nat} {bs : List (Option Byte)} {v : Value}
    (hsub : t.sub = 0) (hacc : t.acc = []) (hrb : rebuild 3 bs = .ok v) :
    afterLoad t [d] bs = PTX.next (setReg t d v) := by
  simp [afterLoad, hsub, hacc, hrb, setRegs, PTX.next, setReg]

theorem afterLoad_err {t : TState} {d : Nat} {bs : List (Option Byte)} {f : Fault}
    (hsub : t.sub = 0) (hacc : t.acc = []) (hrb : rebuild 3 bs = .error f) :
    (afterLoad t [d] bs).fault = some f := by
  simp [afterLoad, hsub, hacc, hrb]

theorem afterStore_eq {t : TState} {ss : List Opnd} (hlen : ss.length = 4)
    (hk : t.sub < 3) :
    afterStore t ss = { t with sub := t.sub + 1 } := by
  simp only [afterStore, hlen]; split_ifs <;> [rfl; omega]

theorem afterStore_last {t : TState} {ss : List Opnd} (hlen : ss.length = 4)
    (hk : t.sub = 3) :
    afterStore t ss = { PTX.next t with sub := 0 } := by
  simp only [afterStore, hlen, hk]; rfl

theorem afterStore_one {t : TState} {s : Opnd} (hk : t.sub = 0) :
    afterStore t [s] = { PTX.next t with sub := 0 } := by
  simp only [afterStore, List.length_singleton, hk]; rfl

theorem mbarStateDest_regs_ne {t : TState} (stDst : Option Nat) {r : Nat}
    (h : ∀ d, stDst = some d → r ≠ d) :
    (mbarStateDest t stDst).regs r = t.regs r := by
  cases stDst with
  | none => rfl
  | some d => exact Function.update_of_ne (h d rfl) none t.regs

private theorem mbarStateDest_fields {t : TState} {stDst : Option Nat} :
    (mbarStateDest t stDst).pc = t.pc ∧ (mbarStateDest t stDst).sub = t.sub ∧
    (mbarStateDest t stDst).acc = t.acc ∧ (mbarStateDest t stDst).fault = t.fault := by
  cases stDst <;> simp [mbarStateDest]

theorem exec_path919 {p : Params} {L : Launch} {m : Mem0} {g : Nat} {t : TState}
    (hp : Pre p L m) (hpc : t.pc = 8447) (hflt : t.fault = none)
    (htid : t.regs 1612 = some (w32 (tidW L g)))
    (hst0 : t.regs 1630 = some (w32 (stg0 L g)))
    (hst1 : t.regs 1631 = some (w32 (stg1 L g)))
    (hodd : t.regs 1632 = some (w32 (andi (tidW L g) 1))) :
    ∃ t', execPath Assumptions.all L g Paths6.path_entry_919 t = some t' ∧
      t'.pc = 8464 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      FinalControlRegs p L g t' ∧
      ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967], t'.regs r = t.regs r := by
  have hp12 := param12_eq hp
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_919, hpc, hflt, hp12, htid, hst0, hst1, hodd,
      w32, i32, r32, addi, andi, shru, xor32, scmpi, sel, paramW, truncBits]
  · rfl
  · rfl
  · rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstRegAt_mem (r := 7134) (by decide)]
      simp [w32, paramW, truncBits]
    · rw [dstRegAt_mem (r := 6500) (by decide)]
      simp [w32, sel, scmpi, i32, r32, truncBits, PTX.compare]
    · rw [dstRegAt_mem (r := 6502) (by decide)]
      simp [w32, sel, scmpi, andi, i32, r32, truncBits, PTX.compare]
    · rw [dstRegAt_mem (r := 6504) (by decide)]
      simp [w32, sel, scmpi, andi, i32, r32, truncBits, PTX.compare]
    · rw [dstRegAt_mem (r := 6508) (by decide)]
      simp [w32, xor32, andi, shru, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 6511) (by decide)]
      simp [w32, xor32, andi, shru, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 6498) (by decide)]
      simp [w32, i32, truncBits]
  · over_fresh
theorem w7_readBits_mask32 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]
theorem w7_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]
theorem lanePred_frame {L : Launch} {g pc0 r0 r1 r2 r3 r4 : Nat} {t t' : TState}
    (h : LanePredRegs L g pc0 t)
    (h0 : (pc0, r0) ∈ dstTable := by decide) (h1 : (pc0 + 1, r1) ∈ dstTable := by decide)
    (h2 : (pc0 + 2, r2) ∈ dstTable := by decide) (h3 : (pc0 + 3, r3) ∈ dstTable := by decide)
    (h4 : (pc0 + 4, r4) ∈ dstTable := by decide)
    (heq : ∀ r ∈ ([r0, r1, r2, r3, r4] : List Nat), t'.regs r = t.regs r) :
    LanePredRegs L g pc0 t' :=
  ⟨reg_frame (r := r0) h.1 (heq r0 (by simp)) h0,
   reg_frame (r := r1) h.2.1 (heq r1 (by simp)) h1,
   reg_frame (r := r2) h.2.2.1 (heq r2 (by simp)) h2,
   reg_frame (r := r3) h.2.2.2.1 (heq r3 (by simp)) h3,
   reg_frame (r := r4) h.2.2.2.2 (heq r4 (by simp)) h4⟩
private theorem w7_up_first0 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first 0, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_339 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, htl, hpart⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 7270) (by decide)] at htl
  change t.regs (dstRegAt 7767) = some (w32 (partialAt L g v.sc 0)) at hpart
  rw [dstRegAt_mem (r := 7270) (by decide)] at hpart
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7270) = .ok (w32 (partialAt L g v.sc 0)) := by
    simp [readValue, readReg, hpart, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_339
    Shard6.code_shfl_339 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7781 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_861)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32]; rfl)
        Paths6.path_entry_861_ok ?_
      dsimp only [Lands]
      rw [w7_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_861, hpc, hsub, hacc0, hpart, htl, hlane0, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7277) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
        · rw [dstRegAt_mem (r := 685) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
        · rw [dstRegAt_mem (r := 7270) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact htl
        · show _ = some (w32 (ps1 (laneW L g) (partialAt L g v.sc 0) x))
          rw [dstRegAt_mem (r := 5878) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp [ps1, sel, scmpi, PTX.compare, laneW, i32, r32, truncBits]
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])
private theorem w7_up_first1 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first 1, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_340 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, htl, hpart⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 7270) (by decide)] at htl
  change t.regs (dstRegAt 7784) = some (w32 (partialAt L g v.sc 1)) at hpart
  rw [dstRegAt_mem (r := 5878) (by decide)] at hpart
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 5878) = .ok (w32 (partialAt L g v.sc 1)) := by
    simp [readValue, readReg, hpart, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_340
    Shard6.code_shfl_340 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 2) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7785 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_862)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32]; rfl)
        Paths6.path_entry_862_ok ?_
      dsimp only [Lands]
      rw [w7_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_862, hpc, hsub, hacc0, hpart, htl, hlane0, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7277) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
        · rw [dstRegAt_mem (r := 685) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
        · rw [dstRegAt_mem (r := 7270) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact htl
        · show _ = some (w32 (psk (laneW L g) (partialAt L g v.sc 1) x 1))
          rw [dstRegAt_mem (r := 5881) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp [psk, sel, scmpi, PTX.compare, laneW, i32, r32, truncBits]
          split_ifs <;> first | rfl | omega
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])
private theorem w7_up_first2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first 2, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_341 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, htl, hpart⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 7270) (by decide)] at htl
  change t.regs (dstRegAt 7788) = some (w32 (partialAt L g v.sc 2)) at hpart
  rw [dstRegAt_mem (r := 5881) (by decide)] at hpart
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 5881) = .ok (w32 (partialAt L g v.sc 2)) := by
    simp [readValue, readReg, hpart, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_341
    Shard6.code_shfl_341 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 4) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7789 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_863)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32]; rfl)
        Paths6.path_entry_863_ok ?_
      dsimp only [Lands]
      rw [w7_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_863, hpc, hsub, hacc0, hpart, htl, hlane0, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7277) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
        · rw [dstRegAt_mem (r := 685) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
        · rw [dstRegAt_mem (r := 7270) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact htl
        · show _ = some (w32 (psk (laneW L g) (partialAt L g v.sc 2) x 3))
          rw [dstRegAt_mem (r := 5884) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp [psk, sel, scmpi, PTX.compare, laneW, i32, r32, truncBits]
          split_ifs <;> first | rfl | omega
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])
private theorem w7_up_first3 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first 3, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_342 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, htl, hpart⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 7270) (by decide)] at htl
  change t.regs (dstRegAt 7792) = some (w32 (partialAt L g v.sc 3)) at hpart
  rw [dstRegAt_mem (r := 5884) (by decide)] at hpart
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 5884) = .ok (w32 (partialAt L g v.sc 3)) := by
    simp [readValue, readReg, hpart, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_342
    Shard6.code_shfl_342 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 8) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7793 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_864)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32]; rfl)
        Paths6.path_entry_864_ok ?_
      dsimp only [Lands]
      rw [w7_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_864, hpc, hsub, hacc0, hpart, htl, hlane0, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7277) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
        · rw [dstRegAt_mem (r := 685) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
        · rw [dstRegAt_mem (r := 7270) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact htl
        · show _ = some (w32 (psk (laneW L g) (partialAt L g v.sc 3) x 7))
          rw [dstRegAt_mem (r := 5887) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp [psk, sel, scmpi, PTX.compare, laneW, i32, r32, truncBits]
          split_ifs <;> first | rfl | omega
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])
private theorem w7_up_first4 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first 4, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_343 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, htl, hpart⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 7270) (by decide)] at htl
  change t.regs (dstRegAt 7796) = some (w32 (partialAt L g v.sc 4)) at hpart
  rw [dstRegAt_mem (r := 5887) (by decide)] at hpart
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 5887) = .ok (w32 (partialAt L g v.sc 4)) := by
    simp [readValue, readReg, hpart, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_343
    Shard6.code_shfl_343 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 16) (by decide)) (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7797 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_865)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32]; rfl)
        Paths6.path_entry_865_ok ?_
      dsimp only [Lands]
      rw [w7_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_865, hpc, hsub, hacc0, hpart, htl, hlane0, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7277) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
        · rw [dstRegAt_mem (r := 685) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
        · rw [dstRegAt_mem (r := 7270) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver]; exact htl
        · rw [dstRegAt_mem (r := 7271) (by decide)]
          show _ = some (w32 (psk (laneW L g) (partialAt L g v.sc 4) x 15))
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp [psk, sel, scmpi, PTX.compare, laneW, i32, r32, truncBits]
          split_ifs <;> first | rfl | omega
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])
theorem stepAt_up_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first j, v, k⟩ := by
  fin_cases j
  · exact w7_up_first0 hp v k
  · exact w7_up_first1 hp v k
  · exact w7_up_first2 hp v k
  · exact w7_up_first3 hp v k
  · exact w7_up_first4 hp v k
end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

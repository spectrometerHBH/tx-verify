-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Lemmas.Register.RegisterFrame
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases

public section

/-! # Pure-PCC v5.3 correction control refinement (`Ref/CorrectionControlV5.lean`)

Proves `Control.stepAt` and `Control.shape` for all sites of the four correction warps
(pcs 7746..9205, all inside `Cert.Shard6`), with zero `Lemmas.Flow` imports and zero `sorry`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert Cert.Shard6 Cert.Paths6

noncomputable section
set_option maxRecDepth 4096

/-! ## 0. Post-event obligations with local-fault landings (`PostL`) -/

/-- `Step.Post` with `GoodF` landings. -/
private def PostL (C : SiteMachine .deferred kernel Assumptions.all L g) (d : C.D) (e : Event)
    (u : TState) : Prop :=
  C.next d e = some none ∨
  (∃ d' path t', C.next d e = some (some d') ∧ checkCodeTable kernel path ∧
    execPath Assumptions.all L g path u = some t' ∧ GoodF C d' t') ∨
  (C.next d e = none ∧ UbEnd kernel Assumptions.all L g u)

private theorem PostL.stop {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (h : C.next d e = some none) : PostL C d e u := .inl h

private theorem PostL.lands {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} {path : List (Nat × Instr)} (hn : C.next d e = some (some d'))
    (ht : checkCodeTable kernel path) (hl : Step.Lands C path d' u) : PostL C d e u := by
  obtain ⟨t', hx, ha, hi⟩ := hl
  exact .inr (.inl ⟨d', path, t', hn, ht, hx, .inl ⟨ha, hi⟩⟩)

private theorem PostL.here {C : SiteMachine .deferred kernel Assumptions.all L g} {d d' : C.D}
    {e : Event} {u : TState} (hn : C.next d e = some (some d')) (ha : C.AtD d' u)
    (hi : C.inv d') : PostL C d e u :=
  .lands (path := []) hn checkCodeTable_nil ⟨u, rfl, ha, hi⟩

private theorem PostL.dead {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} (hn : C.next d e = none) (hd : UbEnd kernel Assumptions.all L g u) :
    PostL C d e u := .inr (.inr ⟨hn, hd⟩)

private theorem PostL.fault {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {e : Event} {u : TState} {f : Fault} (hn : C.next d e = none) (hf : u.fault = some f) :
    PostL C d e u :=
  .dead hn ⟨u, f, .refl, out_fault hf⟩

/-- `Step.stepAt_of_post` with `PostL`. -/
private theorem stepAtL_of_post {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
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

private theorem execLocalA_corr_core {L : Launch} {g : Nat} {t : TState} {op : Op}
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

private theorem execPath_all_eq_nil {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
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

private theorem execPath_cons_selp {L : Launch} {g pc pc0 sub d p : Nat} {a b : Opnd}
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

private theorem execInstr_div_s32_ok {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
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

private theorem execPath_cons_div_s32_ok {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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

private theorem corr_mod32_mod64 (n : Nat) :
    n % 2 ^ 32 % 2 ^ 64 = n % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)

private theorem corr_mod64_mod32_lit (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

private theorem corr_mod32_mod64_lit (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

private theorem corr_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, corr_mod32_mod64, Nat.mod_mod]

private theorem corr_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, corr_mod32_mod64, Nat.mod_mod]

private theorem corr_trunc32_ofNat (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (show 2 ^ 32 ∣ 2 ^ 64 by decide)]

private theorem corr_trunc32_add_ofNat (a b : Nat) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 ((a + b) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, corr_mod32_mod64]
  have h1 : a % 2 ^ 64 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  have h2 : b % 2 ^ 64 % 2 ^ 32 = b % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  have h3 : (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 64 = a % 2 ^ 32 + b % 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3, ← Nat.add_mod]

private theorem intDiv_of_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private theorem intDiv_of_divOk_false {x y : BitVec 64} (h : divOk x y = false) :
    ∃ f, intDiv .s 32 (r32 x) (r32 y) = .error f := by
  unfold divOk divOkAux at h
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => simp [hd] at h
  | error f => exact ⟨f, rfl⟩

private theorem execPath_take_ok {path : List (Nat × Instr)} {n : Nat}
    (h : checkCodeTable kernel path) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]
  exact congrArg (List.take n) h

private theorem code_of_checkCodeTable_getElem {path : List (Nat × Instr)} {i : Nat}
    (ht : checkCodeTable kernel path) (hi : i < path.length) :
    kernel.code[path[i].1]? = some path[i].2 := by
  have h := congrArg (fun l => l[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
  exact Option.some.inj h

private theorem post_dead_div {p : Params} {L : Launch} {g pc d ra rb : Nat} {d0 : Control.D}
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

private theorem corr_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem option_some_ite_true {α : Type _} {c : Prop} [Decidable c] {a b w : α}
    (hc : c) (h : some a = some w) : some (if c then a else b) = some w := by
  simpa [hc] using h

private theorem option_some_ite_false {α : Type _} {c : Prop} [Decidable c] {a b w : α}
    (hc : ¬ c) (h : some b = some w) : some (if c then a else b) = some w := by
  simpa [hc] using h

private theorem execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem tstate_eta_none {t : TState} (h : t.fault = none) :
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

private theorem param17_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) := by
  refine param_val_of hp 17 p.heads _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 17 1 7 '1' '7' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_seven.mpr rfl)
  unfold param; rw [h]; rfl

private theorem param19_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_19" = some (BitVec.ofNat 64 p.batch) := by
  refine param_val_of hp 19 p.batch _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 19 1 9 '1' '9' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_nine.mpr rfl)
  unfold param; rw [h]; rfl

private theorem param22_eq {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_22" = some (BitVec.ofNat 64 800) := by
  refine param_val_of hp 22 800 _ (by simp [Params.scalarWords]) ?_
  have h := toString_two 22 2 2 '2' '2' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_two.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)
  unfold param; rw [h]; rfl

private def sAt (pc : Nat) : Option Instr := shardInstr Shard6.shardCode Shard6.basePc pc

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
    rw [shard_code Shard6.shardCode_ok hi]
    simp only [hi, Option.map_some, Option.some.injEq] at h
    exact h

private def dstTable : List (Nat × Nat) :=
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

private theorem dstRegAt_mem {pc r : Nat} (h : (pc, r) ∈ dstTable) : dstRegAt pc = r := by
  have hall := List.all_eq_true.mp dstTable_ok (pc, r) h
  exact dstRegAt_eq (beq_iff_eq.mp hall)

private theorem reg_of_dst {t : TState} {pc r : Nat} {v : Value}
    (h : t.regs (dstRegAt pc) = some v) (hr : (pc, r) ∈ dstTable := by decide) :
    t.regs r = some v :=
  dstRegAt_mem hr ▸ h

private theorem rStart_eq :
    dstRegAt 35 = 1062 ∧ dstRegAt 133 = 1069 ∧ dstRegAt 131 = 2390 ∧
    dstRegAt 25 = 2535 ∧ dstRegAt 102 = 6495 ∧ dstRegAt 149 = 6497 ∧
    dstRegAt 11 = 7500 ∧ dstRegAt 10 = 7501 ∧ dstRegAt 12 = 7502 ∧
    dstRegAt 13 = 7503 ∧ dstRegAt 19 = 7506 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kernel_rfl

private theorem startRegs_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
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
private def safeLocal (keep : List Nat) (ins : Instr) : Bool :=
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
private theorem spanCross {L : Launch} {g a b : Nat} {keep : List Nat}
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
private theorem fires_load32_cont {L : Launch} {g pc b bw d : Nat} {sp : Space} {t u : TState}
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
private theorem fires_store_cont {L : Launch} {g pc b bw : Nat} {sp : Space} {t u : TState}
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
private theorem fires_mbarArrive_cont {L : Launch} {g pc r : Nat} {off : Int}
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
private theorem fires_barSyncN_cont {L : Launch} {g pc : Nat} {id cnt : Opnd} {al : Bool}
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
private theorem fires_mbarWait_cont {L : Launch} {g pc dst r : Nat} {off : Int} {par : Opnd}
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
private theorem fires_ballot_cont {L : Launch} {g pc dst p : Nat}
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
private theorem fires_tcLd_noWait_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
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
private theorem fires_tcLd_wait0_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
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
private theorem fires_tcLd_wait1_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 1)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    e = ⟨pc, .tc .waitLd⟩ ∧ u = { PTX.next t with sub := 0 } := by
  rw [tc_ld_wait_tmpl hw (by omega)] at hf
  exact ⟨hf.1, Option.some.inj hf.2⟩

/-- Any continuing `tcSt` without `tcStWaitLd` hook lands at `PTX.next t`. -/
private theorem fires_tcSt_noWait_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd}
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

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins :=
  shard_code Shard6.shardCode_ok h

private def rldCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let pc := (Site.rld st c).pc
  match sAt pc with
  | some ⟨none, .tcLd _ _ .s32x32b none⟩ => Assumptions.all.any (·.tcLdWait pc)
  | _ => false

private theorem rldCheck_all : ∀ (st : Fin 2) (c : Fin 8), rldCheck st c = true := by
  decide +kernel

private theorem rld_code (st : Fin 2) (c : Fin 8) :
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

private theorem rst_code (st : Fin 2) (c : Fin 8) :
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

private theorem fld_code (st : Fin 2) (j : Fin 16) :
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

private theorem rwait_code (st : Fin 2) :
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

private theorem fwl_code (st : Fin 2) (j : Fin 16) :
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

private theorem fst_code (st : Fin 2) (j : Fin 16) (h : Fin 2) :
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
theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : Control.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Control.AtD p L g d t)
    (hinv : (Control.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    Control.Ev p L g d e :=
  shape_gen hp hat hinv hc hf fun _ => hub

/-- **The shape of a fired event without the no-UB premise**, at every site but `.rvote`. -/
theorem shape_noUb {p : Params} {L : Launch} {m : Mem0} {g : Nat}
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
theorem rvote_noUb {L : Launch} {g pc dst q : Nat} {t : TState} {e : Event} {o : Option TState}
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

private def kStart : List Nat :=
  [1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]

private def kRowBase : List Nat := [1612, 1613, 1614]
private def kRoleLane : List Nat := kRowBase ++ [1615, 1616]
private def kTile : List Nat :=
  [685, 1618, 7131, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 7276, 9605]
private def kRound : List Nat :=
  [1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 7278]
private def kReq : List Nat := [1634, 1635, 5967]
private def kFinalCtrl : List Nat := [7134, 6500, 6502, 6504, 6508, 6511, 6498]
private def kRescaleAll : List Nat := kStart ++ kRoleLane ++ kTile ++ kRound ++ kReq
private def kFinalAll : List Nat := kStart ++ kRoleLane ++ kTile ++ kFinalCtrl ++ kReq ++ [6496]

private def fldTcRegs : Fin 2 → List Nat
  | 0 => [1629, 6533, 6552, 6571, 6590, 6607, 6624, 6641,
          6658, 6675, 6692, 6709, 6726, 6743, 6760, 6777]
  | 1 => [1633, 6813, 6832, 6851, 6870, 6887, 6904, 6921,
          6938, 6955, 6972, 6989, 7006, 7023, 7040, 7057]

private def fstMemRegs : Fin 2 → List Nat
  | 0 => [6511, 6528, 6534, 6547, 6553, 6566, 6572, 6585]
  | 1 => [6508, 6808, 6814, 6827, 6833, 6846, 6852, 6865]

private def kFinalChunk (st : Fin 2) : List Nat :=
  kFinalAll ++ fldTcRegs st ++ fstMemRegs st

private theorem reg_frame {t t' : TState} {pc r : Nat} {v : Value}
    (h : t.regs (dstRegAt pc) = some v) (heq : t'.regs r = t.regs r)
    (hr : (pc, r) ∈ dstTable := by decide) : t'.regs (dstRegAt pc) = some v := by
  rw [dstRegAt_mem hr, heq, ← dstRegAt_mem hr]; exact h

private theorem rowBase_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : RowBaseRegs L g t) (heq : ∀ r ∈ kRowBase, t'.regs r = t.regs r) :
    RowBaseRegs L g t' :=
  ⟨reg_frame h.1 (heq 1612 (by decide)),
   reg_frame h.2.1 (heq 1613 (by decide)),
   reg_frame h.2.2 (heq 1614 (by decide))⟩

private theorem roleLane_frame {L : Launch} {g : Nat} {t t' : TState}
    (h : RoleLaneRegs L g t) (heq : ∀ r ∈ kRoleLane, t'.regs r = t.regs r) :
    RoleLaneRegs L g t' :=
  ⟨rowBase_frame h.1 (fun r hr => heq r (List.mem_append_left _ hr)),
   reg_frame h.2.1 (heq 1615 (by decide)),
   reg_frame h.2.2 (heq 1616 (by decide))⟩

private theorem tileRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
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

private theorem roundRegs_frame {L : Launch} {g : Nat} {trip : BitVec 64} {t t' : TState}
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

private theorem finalCtrl_frame {p : Params} {L : Launch} {g : Nat} {t t' : TState}
    (h : FinalControlRegs p L g t) (heq : ∀ r ∈ kFinalCtrl, t'.regs r = t.regs r) :
    FinalControlRegs p L g t' :=
  ⟨reg_frame h.1 (heq 7134 (by decide)),
   reg_frame h.2.1 (heq 6500 (by decide)),
   reg_frame h.2.2.1 (heq 6502 (by decide)),
   reg_frame h.2.2.2.1 (heq 6504 (by decide)),
   reg_frame h.2.2.2.2.1 (heq 6508 (by decide)),
   reg_frame h.2.2.2.2.2.1 (heq 6511 (by decide)),
   reg_frame h.2.2.2.2.2.2 (heq 6498 (by decide))⟩

private theorem checkCodeTable_take {path : List (Nat × Instr)} (h : checkCodeTable kernel path)
    (n : Nat) : checkCodeTable kernel (path.take n) := by
  simp only [checkCodeTable, List.map_take]; exact congrArg (List.take n) h

private theorem checkCodeTable_drop {path : List (Nat × Instr)} (h : checkCodeTable kernel path)
    (n : Nat) : checkCodeTable kernel (path.drop n) := by
  simp only [checkCodeTable, List.map_drop]; exact congrArg (List.drop n) h

private theorem execPath_tau {L : Launch} {g : Nat} {t t' : TState} {path : List (Nat × Instr)}
    (hok : checkCodeTable kernel path) (h : execPath Assumptions.all L g path t = some t') :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' :=
  run_rtg (runPath_generic hok h)

private theorem step_of_span {p : Params} {L : Launch} {g a b : Nat} {keep : List Nat}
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

private theorem setReg_regs_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

private theorem setRegs_skel (t : TState) (ds : List Nat) (vals : List Value) :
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

private theorem setRegs_regs_notMem {t : TState} {ds : List Nat} {vals : List Value} {r : Nat}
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

private theorem afterLoad_ok {t : TState} {d : Nat} {bs : List (Option Byte)} {v : Value}
    (hsub : t.sub = 0) (hacc : t.acc = []) (hrb : rebuild 3 bs = .ok v) :
    afterLoad t [d] bs = PTX.next (setReg t d v) := by
  simp [afterLoad, hsub, hacc, hrb, setRegs, PTX.next, setReg]

private theorem afterLoad_err {t : TState} {d : Nat} {bs : List (Option Byte)} {f : Fault}
    (hsub : t.sub = 0) (hacc : t.acc = []) (hrb : rebuild 3 bs = .error f) :
    (afterLoad t [d] bs).fault = some f := by
  simp [afterLoad, hsub, hacc, hrb]

private theorem afterStore_eq {t : TState} {ss : List Opnd} (hlen : ss.length = 4)
    (hk : t.sub < 3) :
    afterStore t ss = { t with sub := t.sub + 1 } := by
  simp only [afterStore, hlen]; split_ifs <;> [rfl; omega]

private theorem afterStore_last {t : TState} {ss : List Opnd} (hlen : ss.length = 4)
    (hk : t.sub = 3) :
    afterStore t ss = { PTX.next t with sub := 0 } := by
  simp only [afterStore, hlen, hk]; rfl

private theorem afterStore_one {t : TState} {s : Opnd} (hk : t.sub = 0) :
    afterStore t [s] = { PTX.next t with sub := 0 } := by
  simp only [afterStore, List.length_singleton, hk]; rfl

private theorem mbarStateDest_regs_ne {t : TState} (stDst : Option Nat) {r : Nat}
    (h : ∀ d, stDst = some d → r ≠ d) :
    (mbarStateDest t stDst).regs r = t.regs r := by
  cases stDst with
  | none => rfl
  | some d => exact Function.update_of_ne (h d rfl) none t.regs

private theorem mbarStateDest_fields {t : TState} {stDst : Option Nat} :
    (mbarStateDest t stDst).pc = t.pc ∧ (mbarStateDest t stDst).sub = t.sub ∧
    (mbarStateDest t stDst).acc = t.acc ∧ (mbarStateDest t stDst).fault = t.fault := by
  cases stDst <;> simp [mbarStateDest]

/-! ### Group A: Start sites (`setmax`, `bar1`, `arr 0`, `arr 1`) -/

private theorem stepAt_setmax {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.setmax, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_setMaxReg_4, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨inst, he, ho⟩ := site_set_max_reg hc Shard6.code_setMaxReg_4 (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  refine .inl (.inr ⟨⟨.bar1, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
    hat.2.2.2.2.2⟩

private theorem stepAt_bar1 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.bar1, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_bar_14 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hu := fires_barSyncN_cont hf
  subst hu
  refine PostL.lands (path := Paths6.path_entry_854) rfl Paths6.path_entry_854_ok ?_
  have hpc : (PTX.next t).pc = 7748 := by simp [PTX.next, hat.1, Site.pc]
  have hflt : (PTX.next t).fault = none := hat.2.2.2.1
  have hsb : (PTX.next t).regs 2535 = some (b32 L.sharedBase) :=
    rStart_eq.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.1
  have hbatch : (PTX.next t).regs 7277 = some (b32 p.batch) :=
    reg_of_dst hat.2.2.2.2.2
  apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
  · pcc_corr [Paths6.path_entry_854, hpc, hflt, hsb, b32, w32, sbW, tidW, rowW, sbi,
      truncBits, addi, andi, r32, i32]
  · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, ?_, ?_, ?_, ?_⟩
    · exact startRegs_frame hat.2.2.2.2.1 (by over_fresh)
    · refine ⟨?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1612) (by decide)]
        simp [w32, tidW, corr_trunc32_ofNat]
      · rw [dstRegAt_mem (r := 1613) (by decide)]
        simp [w32, rowW, tidW, andi, r32, i32, corr_trunc32_ofNat]
      · rw [dstRegAt_mem (r := 1614) (by decide)]
        simp [sbi, sbW, addi, r32, i32]
        simpa [Nat.reducePow] using (corr_trunc32_add_ofNat L.sharedBase 96).symm
    · rw [dstRegAt_mem (r := 7277) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver, toRegsOver_nil] using hbatch
    · rw [dstRegAt_mem (r := 5868) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]

private theorem stepAt_arr {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (j : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.arr j, v, k⟩ := by
  fin_cases j
  · refine stepAtL_of_post Shard6.code_mbarArrive_18 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_mbarArrive_cont hf; subst hu
    refine PostL.lands (path := Paths6.path_entry_855) rfl Paths6.path_entry_855_ok ?_
    have hpc : (PTX.next (mbarStateDest t (some 8985))).pc = 7753 := by
      simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next (mbarStateDest t (some 8985))).fault = none := hat.2.2.2.1
    have hsb : (PTX.next (mbarStateDest t (some 8985))).regs 2535 = some (b32 L.sharedBase) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 8985) (fun d hd => by cases hd; decide)]
      exact rStart_eq.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_855, hpc, hflt, hsb, b32, sbi, w32, sbW, addi, r32, i32]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact startRegs_frame hat.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (mbarStateDest_regs_ne (some 8985) (fun d hd => by cases hd; fin_cases hr <;> decide)))
      · exact rowBase_frame hat.2.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (mbarStateDest_regs_ne (some 8985) (fun d hd => by cases hd; fin_cases hr <;> decide)))
      · rw [dstRegAt_mem (r := 1615) (by decide)]
        simp only [PTX.V5.Tactics.reduceToRegsOver, sbi, sbW, addi, r32, i32
          ]
      · exact reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          exact mbarStateDest_regs_ne (r := 7277) (some 8985) (fun d hd => by cases hd; decide))
      · exact reg_frame (pc := 7751) (r := 5868) hat.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]
          exact mbarStateDest_regs_ne (r := 5868) (some 8985) (fun d hd => by cases hd; decide))
  · refine stepAtL_of_post Shard6.code_mbarArrive_19 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc : (PTX.next (mbarStateDest t (some 8986))).pc = 7755 := by
      simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next (mbarStateDest t (some 8986))).fault = none := hat.2.2.2.1
    have hbatch : (PTX.next (mbarStateDest t (some 8986))).regs 7277 = some (b32 p.batch) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 8986) (fun d hd => by cases hd; decide)]
      exact reg_of_dst hat.2.2.2.2.2.2.2.1
    have hcuq : (PTX.next (mbarStateDest t (some 8986))).regs 7506 = some (b64 p.cuQBase) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 8986) (fun d hd => by cases hd; decide)]
      exact rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
    by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
    · refine PostL.lands (path := Paths6.path_entry_856)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, passStart, D.ite, scAt, hgt, D.mk', Control.erase]; rfl)
        Paths6.path_entry_856_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_856, hpc, hflt, hbatch,
          b32, w32, laneW, paramW, scmp, r32, i32, truncBits, hgt]
      · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 8986)
                (fun d hd => by cases hd; fin_cases hr <;> decide)))
        · refine ⟨rowBase_frame hat.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (mbarStateDest_regs_ne (some 8986)
                  (fun d hd => by cases hd; fin_cases hr <;> decide))),
            reg_frame (pc := 7753) (r := 1615) hat.2.2.2.2.2.2.1 (by
              simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
              exact mbarStateDest_regs_ne (r := 1615) (some 8986)
                (fun d hd => by cases hd; decide)),
            by rw [dstRegAt_mem (r := 1616) (by decide)]
               simp [w32, laneW, corr_trunc32_ofNat]⟩
        · exact reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.2.1 (by
            simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
            exact mbarStateDest_regs_ne (r := 7277) (some 8986) (fun d hd => by cases hd; decide))
        · rw [dstRegAt_mem (r := 7267) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
    · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by
        cases h : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) <;> simp_all
      refine PostL.lands (path := Paths6.path_entry_856 ++ Paths6.path_entry_857)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, passStart, D.ite, hgt', D.mk', Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_856_ok Paths6.path_entry_857_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_856, Paths6.path_entry_857, hpc, hflt, hbatch, hcuq,
          b32, b64, w32, laneW, paramW, scmp, addrU, r32, i32, truncBits, hgt']
      · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 8986)
                (fun d hd => by cases hd; fin_cases hr <;> decide)))
        · refine ⟨rowBase_frame hat.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (mbarStateDest_regs_ne (some 8986)
                  (fun d hd => by cases hd; fin_cases hr <;> decide))),
            reg_frame (pc := 7753) (r := 1615) hat.2.2.2.2.2.2.1 (by
              simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
              exact mbarStateDest_regs_ne (r := 1615) (some 8986)
                (fun d hd => by cases hd; decide)),
            by rw [dstRegAt_mem (r := 1616) (by decide)]
               simp [w32, laneW,
                 corr_trunc32_ofNat]⟩
        · exact reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.2.1 (by
            simp only [PTX.V5.Tactics.reduceToRegsOver, PTX.next]
            exact mbarStateDest_regs_ne (r := 7277) (some 8986) (fun d hd => by cases hd; decide))
        · rw [dstRegAt_mem (r := 8988) (by decide)]
          simp [addrU, laneW, r32, i32,
            truncBits]

/-! ### Group B: Rescale loop (`rbar`, `rscale`, `rvote`, `rld`, `rldw`, `rst`, `rwait`, `rarr`) -/

private def rldDstDisjoint (st : Fin 2) (c : Fin 8) : Bool :=
  match sAt (Site.rld st c).pc with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ => kRescaleAll.all (!ds.contains ·)
  | _ => false

private theorem rldDstDisjoint_all : ∀ (st : Fin 2) (c : Fin 8), rldDstDisjoint st c = true := by
  decide +kernel

private def rldwSpanCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let a := rldPc st c + 1
  let b := rstPc st c
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal kRescaleAll)

private theorem rldwSpanCheck_all : ∀ (st : Fin 2) (c : Fin 8), rldwSpanCheck st c = true := by
  decide +kernel

private theorem stepAt_rbar {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rbar st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_17, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_17)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.rscale 0, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_18, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_18)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.rscale 1, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2⟩

private theorem rescaleSiteRegs_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (hst : StartRegs p L g t)
    (hsr : RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ RoundRegs L g v.trip t ∧
      t.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
      t.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
      t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)))
    (heq : ∀ r ∈ kRescaleAll, t'.regs r = t.regs r) :
    StartRegs p L g t' ∧
    RoleLaneRegs L g t' ∧ TileRegs p L g v t' ∧ RoundRegs L g v.trip t' ∧
    t'.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
    t'.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
    t'.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)) := by
  refine ⟨startRegs_frame hst (fun r hr => heq r (by fin_cases hr <;> decide)),
    roleLane_frame hsr.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
    tileRegs_frame hsr.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
    roundRegs_frame hsr.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
    reg_frame hsr.2.2.2.1 (heq 1634 (by decide)),
    reg_frame hsr.2.2.2.2.1 (heq 1635 (by decide)),
    reg_frame hsr.2.2.2.2.2 (heq 5967 (by decide))⟩

private theorem stepAt_rscale {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rscale st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_load_92, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.rvote 0, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      refine step_of_span (a := 8008) (b := 8009) (keep := kRescaleAll) rfl
        (by decide) (by decide) (by decide) (by decide +kernel)
        (by simp [PTX.next, setReg, hat.1, Site.pc]) hat.2.2.2.1 (.inl rfl)
        (fun t' hpc' hsub' hacc' hf' hregs => ?_)
      have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
        (hregs r hr).trans (setReg_regs_ne (by fin_cases hr <;> decide)))
      exact ⟨hpc', hsub'.trans hat.2.1, hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_load_93, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.rvote 1, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      refine step_of_span (a := 8227) (b := 8228) (keep := kRescaleAll) rfl
        (by decide) (by decide) (by decide) (by decide +kernel)
        (by simp [PTX.next, setReg, hat.1, Site.pc]) hat.2.2.2.1 (.inl rfl)
        (fun t' hpc' hsub' hacc' hf' hregs => ?_)
      have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
        (hregs r hr).trans (setReg_regs_ne (by fin_cases hr <;> decide)))
      exact ⟨hpc', hsub'.trans hat.2.1, hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2⟩

private theorem stepAt_rld {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (c : Fin 8) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rld st c, v, k⟩ := by
  obtain ⟨ds, ta, hcode, hw⟩ := rld_code st c
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨a, vals, _, rfl, rfl⟩ := fires_tcLd_wait0_cont (hat.1 ▸ hw) hat.2.1 hf
  have hdisj : ∀ r ∈ kRescaleAll, r ∉ ds := by
    have hck := rldDstDisjoint_all st c
    unfold rldDstDisjoint at hck
    cases hs : sAt (Site.rld st c).pc with
    | none => simp [hs] at hck
    | some ins' =>
      have heq := Option.some.inj ((sAt_kernel hs).symm.trans hcode)
      subst heq
      simp only [hs, List.all_eq_true, Bool.not_eq_true'] at hck
      intro r hr hmem
      have h1 := hck r hr
      simp [hmem] at h1
  have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
    setRegs_regs_notMem (t := PTX.next t) (vals := vals) (hdisj r hr))
  refine .inl (.inr ⟨⟨.rldw st c, v, 1⟩, _, rfl, .refl, .inl ⟨?_, .inr rfl⟩⟩)
  exact ⟨hat.1, rfl, (setRegs_skel (PTX.next t) ds vals).2.2.1.trans hat.2.2.1,
    (setRegs_skel (PTX.next t) ds vals).2.2.2.trans hat.2.2.2.1, hfr.1, hfr.2⟩

private theorem stepAt_rldw {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (c : Fin 8) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rldw st c, v, k⟩ := by
  obtain ⟨ds, ta, hcode, hw⟩ := rld_code st c
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  rcases hi with rfl | rfl
  · exact .inl (.inl rfl)
  · obtain rfl := Option.some.inj (hc.symm.trans hcode)
    obtain ⟨rfl, rfl⟩ := fires_tcLd_wait1_cont (hat.1 ▸ hw) hat.2.1 hf
    have ha : 7746 ≤ rldPc st c + 1 := by simp only [rldPc]; split <;> omega
    have hab : rldPc st c + 1 ≤ rstPc st c := by simp only [rstPc]; split <;> omega
    have hb : rstPc st c ≤ 9206 := by simp only [rstPc, rldPc]; split <;> omega
    refine step_of_span (a := rldPc st c + 1) (b := rstPc st c) (keep := kRescaleAll) rfl
      ha hab hb (rldwSpanCheck_all st c) (by simp [PTX.next, hat.1, Site.pc])
      hat.2.2.2.1 (.inl rfl) (fun t' hpc' hsub' hacc' hf' hregs => ?_)
    have hfr := rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 hregs
    exact ⟨hpc', hsub', hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2⟩

private theorem stepAt_rst {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (c : Fin 8) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rst st c, v, k⟩ := by
  obtain ⟨ta, ss, hcode, hw⟩ := rst_code st c
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨a, vs, rfl, rfl⟩ := fires_tcSt_noWait_cont (hat.1 ▸ hw) hf
  by_cases h7 : c.val = 7
  · have hpc : (PTX.next t).pc = (Site.rwait st).pc := by
      fin_cases st <;> simp [PTX.next, hat.1, Site.pc, rstPc, rldPc, h7]
    refine .inl (.inr ⟨⟨.rwait st, v, 0⟩, PTX.next t, ?_, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, h7, D.mk', Control.erase]
    · exact ⟨hpc, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
  · have hpc : (PTX.next t).pc = (Site.rld st (c + 1)).pc := by
      fin_cases st <;> fin_cases c <;> simp_all [PTX.next, hat.1, Site.pc, rstPc, rldPc]
    refine .inl (.inr ⟨⟨.rld st (c + 1), v, 0⟩, PTX.next t, ?_, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, h7, D.mk', Control.erase]
    · exact ⟨hpc, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩

private theorem stepAt_rwait {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rwait st, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases st
  · refine stepAtL_of_post (rwait_code 0) rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    simp only [eventTmpl, tcTmpl, hb32, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
    obtain ⟨rfl, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine PostL.lands (path := Paths6.path_entry_906) rfl Paths6.path_entry_906_ok ?_
    have hpc : (PTX.next t).pc = 8222 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_906, hpc, hflt, w32, i32]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        tileRegs_frame hat.2.2.2.2.2.2.1 (by over_fresh),
        roundRegs_frame hat.2.2.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl), ?_⟩
      simp only [↓reduceIte]; rw [dstRegAt_mem (r := 6236) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]
  · refine stepAtL_of_post (rwait_code 1) rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    simp only [eventTmpl, tcTmpl, hb32, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
    obtain ⟨rfl, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine PostL.lands (path := Paths6.path_entry_917) rfl Paths6.path_entry_917_ok ?_
    have hpc : (PTX.next t).pc = 8441 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_917, hpc, hflt, w32, i32]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        tileRegs_frame hat.2.2.2.2.2.2.1 (by over_fresh),
        roundRegs_frame hat.2.2.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl), ?_⟩
      simp only [Nat.one_ne_zero, ↓reduceIte]
      rw [dstRegAt_mem (r := 6494) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]

/-! ### Group D (tail): `wend`, `barEnd`, `exit` -/

private theorem stepAt_wend {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.wend late, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_mbarWait_47 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
  cases ok
  · refine PostL.lands (path := Paths6.path_entry_1090 ++ Paths6.path_entry_1091)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_1090_ok Paths6.path_entry_1091_ok) ?_
    have hpc : (PTX.next (setReg t 9892 (.pred false))).pc = 9202 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 9892 (.pred false))).fault = none := hat.2.2.2.1
    have h9892 : (PTX.next (setReg t 9892 (.pred false))).regs 9892 = some (.pred false) := by
      simp [PTX.next, setReg]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_1090, Paths6.path_entry_1091, hpc, hflt, h9892]
    · refine ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hat.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide))),
        reg_frame (pc := 7948) (r := 7131) hat.2.2.2.2.2.1 (by
          simp [toRegsOver_nil]),
        reg_frame (pc := 7950) (r := 7287) hat.2.2.2.2.2.2 (by
          simp [toRegsOver_nil])⟩
  · refine PostL.lands (path := Paths6.path_entry_1090)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.mk', Control.erase]; rfl)
      Paths6.path_entry_1090_ok ?_
    have hpc : (PTX.next (setReg t 9892 (.pred true))).pc = 9202 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 9892 (.pred true))).fault = none := hat.2.2.2.1
    have h9892 : (PTX.next (setReg t 9892 (.pred true))).regs 9892 = some (.pred true) := by
      simp [PTX.next, setReg]
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_1090, hpc, hflt, h9892]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide))),
        reg_frame (pc := 7948) (r := 7131) hat.2.2.2.2.2.1 (by
          simp [toRegsOver_nil]),
        reg_frame (pc := 7950) (r := 7287) hat.2.2.2.2.2.2 (by
          simp [toRegsOver_nil])⟩

private theorem stepAt_barEnd {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.barEnd late, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_bar_21, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hid : readBits L g t 32 (.imm 2) = .ok (BitVec.ofNat 64 2) := readBits_imm (by decide)
  have hn : readBits L g t 32 (.imm 416) = .ok (BitVec.ofNat 64 416) := readBits_imm (by decide)
  obtain ⟨_, ho⟩ := site_bar_arrive hc Shard6.code_bar_21 hid (by decide) hn (by decide)
    (by decide) hf
  obtain rfl := Option.some.inj ho.symm
  refine .inl (.inr ⟨⟨.exit late, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
    hat.2.2.2.2.2⟩

private theorem stepAt_exit {p : Params} {L : Launch} {g : Nat}
    (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.exit late, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_exit_0, rfl, rfl⟩, ?_⟩
  intro t e u ins _ _ hc hf
  obtain ⟨_, ho⟩ := site_ret hc Shard6.code_exit_0 hf
  cases ho

/-! ### Group B (rest): `rvote`, `rarr` -/

private theorem w1_scmpi_bal (bal : BitVec 32) :
    scmpi .eq .b (BitVec.setWidth 64 bal) 0 = decide (bal.toNat = 0) := by
  have := bal.isLt
  simp [scmpi, PTX.compare, r32, i32, truncBits, BitVec.toNat_setWidth]
  omega

private theorem w1_and7 {a b c d e f g h : Prop} (h1 : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g)
    (h2 : h) : a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h2⟩

private theorem stepAt_rvote {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rvote st, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases st
  · refine stepAtL_of_post Shard6.code_vote_9 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
    have htpc : t.pc = 8009 := hat.1
    have hpc : (PTX.next (setReg t 5979 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).pc = 8010 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 5979 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).fault = none :=
      hat.2.2.2.1
    have hbal : (PTX.next (setReg t 5979 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).regs 5979 =
        some (.bits 32 (BitVec.ofNat 64 bal.toNat)) := by simp [PTX.next, setReg]
    have hm :
        bal.toNat % 18446744073709551616 % 4294967296 % 18446744073709551616 = bal.toNat := by
      have := bal.isLt; omega
    have hi0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
    have ht0 : truncBits 32 (0#64) = 0#64 := by decide
    have hd : ((bal.toNat : ℤ) = ((0 : ℕ) : ℤ)) ↔ bal.toNat = 0 := by omega
    by_cases hz : bal.toNat = 0
    · have h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_897 ++ Paths6.path_entry_906)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_897_ok Paths6.path_entry_906_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_897, Paths6.path_entry_906, hpc, hflt, hbal, htpc, hm, hz, hi0,
          ht0, hd, decide_true, truncBits, w32, i32]
      · refine ⟨rfl, hat.2.1.trans rfl, hat.2.2.1, rfl, w1_and7 ?_ ?_⟩
        · exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide)))
        rw [dstRegAt_mem (pc := 8222) (r := 6236) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_897)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0']; rfl)
        Paths6.path_entry_897_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_897, hpc, hflt, hbal, htpc, hm, hz, hi0, ht0, hd,
          decide_true, truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide)))
  · refine stepAtL_of_post Shard6.code_vote_10 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
    have htpc : t.pc = 8228 := hat.1
    have hpc : (PTX.next (setReg t 6237 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).pc = 8229 := by
      simp [PTX.next, setReg, hat.1, Site.pc]
    have hflt : (PTX.next (setReg t 6237 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).fault = none :=
      hat.2.2.2.1
    have hbal : (PTX.next (setReg t 6237 (.bits 32 (BitVec.ofNat 64 bal.toNat)))).regs 6237 =
        some (.bits 32 (BitVec.ofNat 64 bal.toNat)) := by simp [PTX.next, setReg]
    have hm :
        bal.toNat % 18446744073709551616 % 4294967296 % 18446744073709551616 = bal.toNat := by
      have := bal.isLt; omega
    have hi0 : (BitVec.ofInt 64 0).toNat = 0 := by decide
    have ht0 : truncBits 32 (0#64) = 0#64 := by decide
    have hd : ((bal.toNat : ℤ) = ((0 : ℕ) : ℤ)) ↔ bal.toNat = 0 := by omega
    by_cases hz : bal.toNat = 0
    · have h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_908 ++ Paths6.path_entry_917)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_908_ok Paths6.path_entry_917_ok) ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_908, Paths6.path_entry_917, hpc, hflt, hbal, htpc, hm, hz, hi0,
          ht0, hd, decide_true, truncBits, w32, i32]
      · refine ⟨rfl, hat.2.1.trans rfl, hat.2.2.1, rfl, w1_and7 ?_ ?_⟩
        · exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide)))
        rw [dstRegAt_mem (pc := 8441) (r := 6494) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
    · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by simp [w1_scmpi_bal, hz]
      refine PostL.lands (path := Paths6.path_entry_908)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase, afterVote, D.mk', D.ite, h0']; rfl)
        Paths6.path_entry_908_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_908, hpc, hflt, hbal, htpc, hm, hz, hi0, ht0, hd,
          decide_true, truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        exact rescaleSiteRegs_frame hat.2.2.2.2.1 hat.2.2.2.2.2 (fun r hr =>
          (toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
            (setReg_regs_ne (by fin_cases hr <;> decide)))

private theorem exec_path919 {p : Params} {L : Launch} {m : Mem0} {g : Nat} {t : TState}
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

private theorem stepAt_rarr {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st j : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.rarr st j, v, k⟩ := by
  fin_cases st <;> fin_cases j
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_21, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_21)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hfr := rescaleSiteRegs_frame (t' := PTX.next (mbarStateDest t (some 9124))) hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => mbarStateDest_regs_ne (some 9124) (fun d hd => by
        cases hd; fin_cases hr <;> decide))
    refine .inl (.inr ⟨⟨.rarr 0 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    refine ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, ?_⟩
    have h6236 := hat.2.2.2.2.2.2.2.2.2.2.2
    simp only [Fin.val_zero, ↓reduceIte] at h6236 ⊢
    exact reg_frame (pc := 8222) (r := 6236) h6236
      (mbarStateDest_regs_ne (r := 6236) (some 9124) (fun d hd => by cases hd; decide))
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_22, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_22)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hfr := rescaleSiteRegs_frame (t' := PTX.next (mbarStateDest t (some 9125))) hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => mbarStateDest_regs_ne (some 9125) (fun d hd => by
        cases hd; fin_cases hr <;> decide))
    refine .inl (.inr ⟨⟨.rbar 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_23, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_23)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hfr := rescaleSiteRegs_frame (t' := PTX.next (mbarStateDest t (some 9255))) hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => mbarStateDest_regs_ne (some 9255) (fun d hd => by
        cases hd; fin_cases hr <;> decide))
    refine .inl (.inr ⟨⟨.rarr 1 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    refine ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, ?_⟩
    have h6494 := hat.2.2.2.2.2.2.2.2.2.2.2
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at h6494 ⊢
    exact reg_frame (pc := 8441) (r := 6494) h6494
      (mbarStateDest_regs_ne (r := 6494) (some 9255) (fun d hd => by cases hd; decide))
  · refine stepAtL_of_post Shard6.code_mbarArrive_24 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc : (PTX.next (mbarStateDest t (some 9256))).pc = 8444 := by
      simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next (mbarStateDest t (some 9256))).fault = none := hat.2.2.2.1
    have htrip : (PTX.next (mbarStateDest t (some 9256))).regs 7278 = some (w32 v.trip) := by
      rw [PTX.next, mbarStateDest_regs_ne (some 9256) (fun d hd => by cases hd; decide)]
      exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases hne : scmpi .ne .b (addi v.trip 1) (-1) = true
    · refine PostL.lands (path := Paths6.path_entry_918)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, roundEnd, D.ite, hne, D.mk', Control.erase, V.scheduler]; rfl)
        Paths6.path_entry_918_ok ?_
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_918, hpc, hflt, htrip,
          w32, addi, scmpi, r32, i32, truncBits, hne]
      · have hrd := hat.2.2.2.2.2.2.2.1
        refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256)
                (fun d hd => by cases hd; fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256)
                (fun d hd => by cases hd; fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256)
                (fun d hd => by cases hd; fin_cases hr <;> decide))),
          ⟨reg_frame (pc := 7991) (r := 1637) hrd.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7992) (r := 1638) hrd.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7993) (r := 1639) hrd.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7994) (r := 1640) hrd.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7995) (r := 1641) hrd.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7996) (r := 1642) hrd.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7997) (r := 1643) hrd.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7998) (r := 1644) hrd.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 7999) (r := 1645) hrd.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8000) (r := 1646) hrd.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8001) (r := 1647) hrd.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8002) (r := 1648) hrd.2.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8003) (r := 1649) hrd.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           reg_frame (pc := 8004) (r := 1650) hrd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
             simp [toRegsOver_nil, PTX.next, mbarStateDest]),
           by rw [dstRegAt_mem (r := 7278) (by decide)]
              simp [w32, addi, r32, i32, truncBits]⟩,
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil, PTX.next, mbarStateDest]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil, PTX.next, mbarStateDest]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil, PTX.next, mbarStateDest])⟩
    · have hne' : scmpi .ne .b (addi v.trip 1) (-1) = false := by
        cases h : scmpi .ne .b (addi v.trip 1) (-1) <;> simp_all
      obtain ⟨u1, h918, hpc1, hsub1, hacc1, hflt1, hu1_eq⟩ :
          ∃ u1, execPath Assumptions.all L g Paths6.path_entry_918
            (PTX.next (mbarStateDest t (some 9256))) = some u1 ∧
            u1.pc = 8447 ∧ u1.sub = 0 ∧ u1.acc = [] ∧ u1.fault = none ∧
            ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967], u1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_918, hpc, hflt, htrip,
            w32, addi, scmpi, r32, i32, truncBits, hne']
        iterate 4 rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (mbarStateDest_regs_ne (some 9256) (fun d hd => by cases hd; fin_cases hr <;> decide))
      obtain ⟨t', h919, hpc', hsub', hacc', hflt', hfc, hfr'⟩ := exec_path919 (g := g) (t := u1) hp
        hpc1 hflt1
        (by rw [hu1_eq 1612 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.1.1.1)
        (by rw [hu1_eq 1630 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1)
        (by rw [hu1_eq 1631 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
        (by rw [hu1_eq 1632 (by decide)]
            exact reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1)
      refine PostL.lands (path := Paths6.path_entry_918 ++ Paths6.path_entry_919)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, roundEnd, D.ite, hne', D.mk', Control.erase, V.scheduler]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_918_ok Paths6.path_entry_919_ok) ?_
      refine ⟨t', ?_, ?_, .inl rfl⟩
      · rw [execPath_append, h918, Option.bind_some]; exact h919
      · have heq : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967],
            t'.regs r = t.regs r := fun r hr => (hfr' r hr).trans (hu1_eq r hr)
        refine ⟨hpc', hsub'.trans hsub1, hacc'.trans hacc1, hflt',
          startRegs_frame hat.2.2.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
          hfc, reg_frame hat.2.2.2.2.2.2.2.2.1 (heq 1634 (by decide)),
          reg_frame hat.2.2.2.2.2.2.2.2.2.1 (heq 1635 (by decide)),
          reg_frame hat.2.2.2.2.2.2.2.2.2.2.1 (heq 5967 (by decide)), by simp⟩

/-! ### Group C: Final loop (`farr0`, `fbar`, `fsum`, `fmax`, `farr`, `fw`, `fld`, `fwl`, `fst`,
`fence`, `fdone`) and LSE (`lse`) -/

private theorem finalBase_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (hst : StartRegs p L g t)
    (hsr : RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
      t.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
      t.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
      t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)))
    (heq : ∀ r ∈ kFinalAll, t'.regs r = t.regs r) :
    StartRegs p L g t' ∧
    RoleLaneRegs L g t' ∧ TileRegs p L g v t' ∧ FinalControlRegs p L g t' ∧
    t'.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
    t'.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
    t'.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)) :=
  ⟨startRegs_frame hst (fun r hr => heq r (by fin_cases hr <;> decide)),
   roleLane_frame hsr.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   tileRegs_frame hsr.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   finalCtrl_frame hsr.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   reg_frame hsr.2.2.2.1 (heq 1634 (by decide)),
   reg_frame hsr.2.2.2.2.1 (heq 1635 (by decide)),
   reg_frame hsr.2.2.2.2.2 (heq 5967 (by decide))⟩

private theorem tcAddrRegAt_fld_mem (st : Fin 2) (j : Fin 16) :
    tcAddrRegAt (fldPc st j) ∈ fldTcRegs st := by
  fin_cases st <;> fin_cases j <;> decide +kernel

private theorem memAddrRegAt_fst_mem (st : Fin 2) (j : Fin 4) (h : Fin 2) :
    memAddrRegAt (Site.pc (.fst st ⟨j.val, by omega⟩ h)) ∈ fstMemRegs st := by
  fin_cases st <;> fin_cases j <;> fin_cases h <;> decide +kernel

private theorem finalChunkAddrs_frame {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {afterSt0 : Bool} {t t' : TState}
    (h : FinalChunkAddrs L g st j afterSt0 t)
    (heq : ∀ r ∈ kFinalChunk st, t'.regs r = t.regs r) :
    FinalChunkAddrs L g st j afterSt0 t' := by
  have htc : ∀ k : Fin 16, t'.regs (tcAddrRegAt (fldPc st k)) = t.regs (tcAddrRegAt (fldPc st k)) :=
    fun k => heq _ (List.mem_append_left _ (List.mem_append_right _ (tcAddrRegAt_fld_mem st k)))
  have hmem : ∀ (k : Fin 16) (hk : k.val < 4) (h' : Fin 2),
      t'.regs (memAddrRegAt (Site.pc (.fst st k h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k h'))) :=
    fun k hk h' => heq _ (List.mem_append_right _ (memAddrRegAt_fst_mem st ⟨k.val, hk⟩ h'))
  refine ⟨fun hj => by rw [htc j]; exact h.1 hj,
    fun hj => by rw [hmem 1 (by decide) 0]; exact h.2.1 hj,
    fun hj => by rw [hmem 2 (by decide) 0]; exact h.2.2.1 hj,
    fun hj => by rw [hmem 3 (by decide) 0]; exact h.2.2.2.1 hj,
    fun hj => by rw [hmem 0 (by decide) 1]; exact h.2.2.2.2.1 hj,
    fun hj => by rw [hmem 1 (by decide) 1]; exact h.2.2.2.2.2.1 hj,
    fun hj => by rw [hmem 2 (by decide) 1]; exact h.2.2.2.2.2.2.1 hj,
    fun hj => by rw [hmem 3 (by decide) 1]; exact h.2.2.2.2.2.2.2 hj⟩

private theorem tau_add32_imm {L : Launch} {g dst src : Nat} {imm : Int} {x : BitVec 64}
    {t : TState} (hge : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .int ⟨.add, .int .s 32, false,
      [some dst], [.reg src, .imm imm]⟩⟩)
    (hflt : t.fault = none) (hsrc : t.regs src = some (w32 x)) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t dst (w32 (addi x imm)))) := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt rfl
  have he : execLocalA Assumptions.all L g t (.int ⟨.add, .int .s 32, false,
      [some dst], [.reg src, .imm imm]⟩) =
      .ok (PTX.next (setReg t dst (w32 (addi x imm)))) := by
    rw [execLocalA_corr_core hge rfl]
    simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
      readValue, readReg, hsrc, readBits, readReg, w32, addi, r32, i32, truncBits, bind,
      Except.bind, pure, Except.pure, setReg, PTX.next,
      BitVec.toNat_ofNat, Nat.reducePow]
  rwa [he] at hstep

private theorem tau_add32_reg {L : Launch} {g dst s1 s2 : Nat} {x y : BitVec 64}
    {t : TState} (hge : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .int ⟨.add, .int .s 32, false,
      [some dst], [.reg s1, .reg s2]⟩⟩)
    (hflt : t.fault = none) (hs1 : t.regs s1 = some (w32 x)) (hs2 : t.regs s2 = some (w32 y)) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t dst (w32 (add32 x y)))) := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt rfl
  have he : execLocalA Assumptions.all L g t (.int ⟨.add, .int .s 32, false,
      [some dst], [.reg s1, .reg s2]⟩) =
      .ok (PTX.next (setReg t dst (w32 (add32 x y)))) := by
    rw [execLocalA_corr_core hge rfl]
    simp [execLocal, Op.rule, IntInstr.rule, execInt, DType.width,
      readValue, readReg, hs1, hs2, readBits, readReg, w32, add32, r32, truncBits, bind,
      Except.bind, pure, Except.pure, setReg, PTX.next,
      BitVec.toNat_ofNat, Nat.reducePow]
  rwa [he] at hstep

private def w2_kBase : List Nat := kStart ++ kRoleLane ++ kTile ++ kFinalCtrl ++ kReq

private theorem w2_finalBase_frame {p : Params} {L : Launch} {g : Nat} {v : V} {t t' : TState}
    (hst : StartRegs p L g t)
    (hsr : RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
      t.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
      t.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
      t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)))
    (heq : ∀ r ∈ w2_kBase, t'.regs r = t.regs r) :
    StartRegs p L g t' ∧
    RoleLaneRegs L g t' ∧ TileRegs p L g v t' ∧ FinalControlRegs p L g t' ∧
    t'.regs (dstRegAt 7955) = some (w32 v.sc.c0) ∧
    t'.regs (dstRegAt 7957) = some (w32 (sub32 v.sc.c1 v.sc.c0)) ∧
    t'.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g v.sc) 8)) :=
  ⟨startRegs_frame hst (fun r hr => heq r (by fin_cases hr <;> decide)),
   roleLane_frame hsr.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   tileRegs_frame hsr.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   finalCtrl_frame hsr.2.2.1 (fun r hr => heq r (by fin_cases hr <;> decide)),
   reg_frame hsr.2.2.2.1 (heq 1634 (by decide)),
   reg_frame hsr.2.2.2.2.1 (heq 1635 (by decide)),
   reg_frame hsr.2.2.2.2.2 (heq 5967 (by decide))⟩

private theorem stepAt_farr0 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.farr0, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_25, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_25)
  have hu := fires_mbarArrive_cont hf; subst hu
  have hfr := finalBase_frame (t' := PTX.next (mbarStateDest t (some 9257))) hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => mbarStateDest_regs_ne (some 9257)
      (fun d hd => by cases hd; fin_cases hr <;> decide))
  refine .inl (.inr ⟨⟨.fbar 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
  exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
    hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
    hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩

private theorem stepAt_fbar {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fbar st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_19, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_19)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.fsum 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1, by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_bar_20, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_20)
    have hu := fires_barSyncN_cont hf; subst hu
    refine .inl (.inr ⟨⟨.fsum 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inl rfl))))⟩

private theorem stepAt_fsum {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fsum st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_load_94, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.fmax 0, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 6512 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 6512) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.fmax 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_load_96, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.fmax 1, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 1653 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 1653) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.fmax 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        fun _ => reg_frame (pc := 8472) (r := 6496)
          (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inl rfl))))))
          (setReg_regs_ne (t := t) (v := val) (r := 6496) (d := 1653) (by decide))⟩

private theorem stepAt_fmax {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fmax st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_load_95, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.farr 0, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 6513 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 6513) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.farr 0, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_load_97, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
    obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f =>
      exact .inl (.inr ⟨⟨.farr 1, v, 0⟩, _, rfl, .refl,
        .inr (faultAt_of_fault (afterLoad_err hat.2.1 hat.2.2.1 hrb))⟩)
    | ok val =>
      rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
      have hfr := finalBase_frame (t' := PTX.next (setReg t 1654 val)) hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => setReg_regs_ne (d := 1654) (by fin_cases hr <;> decide))
      refine .inl (.inr ⟨⟨.farr 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
      exact ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1,
        hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        fun _ => reg_frame (pc := 8472) (r := 6496)
          (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
          (setReg_regs_ne (t := t) (v := val) (r := 6496) (d := 1654) (by decide))⟩

private theorem stepAt_farr {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.farr st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_26, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_26)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc0 : (PTX.next (mbarStateDest t (some 9258))).pc = 8469 := by
      simp [PTX.next, mbarStateDest, hat.1, Site.pc]
    rcases spanCross (L := L) (g := g) (a := 8469) (b := 8472) (keep := w2_kBase)
      (by decide) (by decide) (by decide) (by decide +kernel) hpc0 hat.2.2.2.1 with
      ⟨t1, htau1, hpc1, hsub1, hacc1, hf1, hregs1⟩ | ⟨t1, htau1, hout1⟩
    · obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, h6496, hfr2⟩ :
          ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_920.drop 3) t1 = some t2 ∧
            t2.pc = 8473 ∧ t2.sub = t1.sub ∧ t2.acc = t1.acc ∧ t2.fault = none ∧
            t2.regs (dstRegAt 8472) = some (w32 (i32 0)) ∧
            ∀ r ∈ w2_kBase, t2.regs r = t1.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tstate_eta_none hf1]
          pcc_corr [Paths6.path_entry_920, hpc1, hf1, w32, i32]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · rw [dstRegAt_mem (r := 6496) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
        · over_fresh
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_920_ok 3) hpath
      refine .inl (.inr ⟨⟨.fw 0 0, v, 0⟩, t2, rfl, htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := w2_finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => (hfr2 r hr).trans ((hregs1 r hr).trans
          (mbarStateDest_regs_ne (some 9258) (fun d hd => by cases hd; fin_cases hr <;> decide))))
      exact ⟨hpc2, hsub2.trans (hsub1.trans hat.2.1),
        hacc2.trans (hacc1.trans hat.2.2.1), hf2,
        hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
        hfr.2.2.2.2.2.2, h6496, by simp⟩
    · exact .inl (.inr ⟨⟨.fw 0 0, v, 0⟩, t1, rfl, htau1, .inr hout1⟩)
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_29, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_29)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hpc0 : (PTX.next (mbarStateDest t (some 9390))).pc = 8765 := by
      simp [PTX.next, mbarStateDest, hat.1, Site.pc]
    rcases spanCross (L := L) (g := g) (a := 8765) (b := 8768) (keep := 6496 :: kFinalAll)
      (by decide) (by decide) (by decide) (by decide +kernel) hpc0 hat.2.2.2.1 with
      ⟨t1, htau1, hpc1, hsub1, hacc1, hf1, hregs1⟩ | ⟨t1, htau1, hout1⟩
    · have hsb : t1.regs 2535 = some (b32 L.sharedBase) := by
        rw [hregs1 2535 (by decide), PTX.next,
          mbarStateDest_regs_ne (r := 2535) (some 9390) (fun d hd => by cases hd; decide)]
        exact rStart_eq.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.1
      obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, h6499, hfr2⟩ :
          ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_989.drop 3) t1 = some t2 ∧
            t2.pc = 8769 ∧ t2.sub = t1.sub ∧ t2.acc = t1.acc ∧ t2.fault = none ∧
            t2.regs (dstRegAt 8768) = some (sbi L 152) ∧
            ∀ r ∈ 6496 :: kFinalAll, t2.regs r = t1.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tstate_eta_none hf1]
          pcc_corr [Paths6.path_entry_989, hpc1, hf1, hsb, b32, sbi, w32, sbW, addi, r32, i32,
            truncBits]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · rw [dstRegAt_mem (r := 6499) (by decide)]
          simp only [PTX.V5.Tactics.reduceToRegsOver, sbi, sbW, addi, r32,
            i32]
          congr 2
        · over_fresh
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_989_ok 3) hpath
      refine .inl (.inr ⟨⟨.fw 1 0, v, 0⟩, t2, rfl, htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => (hfr2 r (.tail _ hr)).trans ((hregs1 r (.tail _ hr)).trans
          (mbarStateDest_regs_ne (some 9390) (fun d hd => by cases hd; fin_cases hr <;> decide))))
      exact ⟨hpc2, hsub2.trans (hsub1.trans hat.2.1),
        hacc2.trans (hacc1.trans hat.2.2.1), hf2,
        hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
        hfr.2.2.2.2.2.2,
        reg_frame (pc := 8472) (r := 6496)
          (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
          ((hfr2 6496 (.head _)).trans ((hregs1 6496 (.head _)).trans
            (mbarStateDest_regs_ne (r := 6496) (some 9390) (fun d hd => by cases hd; decide)))),
        fun _ => h6499⟩
    · exact .inl (.inr ⟨⟨.fw 1 0, v, 0⟩, t1, rfl, htau1, .inr hout1⟩)

private theorem stepAt_fw {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st w : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fw st w, v, k⟩ := by
  fin_cases st <;> fin_cases w
  · refine stepAtL_of_post Shard6.code_mbarWait_43 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · refine PostL.lands (path := Paths6.path_entry_921 ++ Paths6.path_entry_922)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_921_ok Paths6.path_entry_922_ok) ?_
      have hpc : (PTX.next (setReg t 9888 (.pred false))).pc = 8474 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9888 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9888 (.pred false))).regs 9888 = some (.pred false) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_921, Paths6.path_entry_922, hpc, hflt, hpr]
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]), by simp⟩
    · refine PostL.lands (path := Paths6.path_entry_921)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, D.mk', Control.erase]; rfl)
        Paths6.path_entry_921_ok ?_
      have hpc : (PTX.next (setReg t 9888 (.pred true))).pc = 8474 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9888 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9888 (.pred true))).regs 9888 = some (.pred true) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_921, hpc, hflt, hpr]
      · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]), by simp⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarWait_44, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_44)
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · have hpc : (PTX.next (setReg t 9889 (.pred false))).pc = 8477 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9889 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9889 (.pred false))).regs 9889 = some (.pred false) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_923 ++ Paths6.path_entry_924)
            (PTX.next (setReg t 9889 (.pred false))) = some t1 ∧
            t1.pc = 8476 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_923, Paths6.path_entry_924, hpc, hflt, hpr]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau := execPath_tau
        (Step.checkCodeTable_append Paths6.path_entry_923_ok Paths6.path_entry_924_ok) hpath
      refine .inl (.inr ⟨⟨.fw 0 1, v, 0⟩, t1, by
          simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, Control.erase], htau,
        .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => hfr1 r (.tail _ hr))
      exact ⟨hpc1, hsub1, hacc1, hf1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
        hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hfr1 6496 (.head _)), by simp⟩
    · have hpc : (PTX.next (setReg t 9889 (.pred true))).pc = 8477 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9889 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9889 (.pred true))).regs 9889 = some (.pred true) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g Paths6.path_entry_923
            (PTX.next (setReg t 9889 (.pred true))) = some t1 ∧
            t1.pc = 8479 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_923, hpc, hflt, hpr]
        · exact rfl
        · exact hat.2.1
        · exact hat.2.2.1
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau1 := execPath_tau Paths6.path_entry_923_ok hpath
      rcases spanCross (L := L) (g := g) (a := 8479) (b := 8480) (keep := 6496 :: kFinalAll)
        (by decide) (by decide) (by decide) (by decide +kernel) hpc1 hf1 with
        ⟨t', htau2, hpc', hsub', hacc', hf', hregs'⟩ | ⟨t', htau2, hout⟩
      · refine .inl (.inr ⟨⟨.fld 0 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
        have hfr := finalBase_frame hat.2.2.2.2.1
          ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
           hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
          (fun r hr => (hregs' r (.tail _ hr)).trans (hfr1 r (.tail _ hr)))
        refine ⟨hpc', hsub'.trans hsub1, hacc'.trans hacc1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
          hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
          reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
            ((hregs' 6496 (.head _)).trans (hfr1 6496 (.head _))), ?_⟩
        refine ⟨by omega, by omega, by omega, by omega, by simp, by simp, by simp, by simp⟩
      · exact .inl (.inr ⟨⟨.fld 0 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inr hout⟩)
  · refine stepAtL_of_post Shard6.code_mbarWait_45 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · refine PostL.lands (path := Paths6.path_entry_990 ++ Paths6.path_entry_991)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_990_ok Paths6.path_entry_991_ok) ?_
      have hpc : (PTX.next (setReg t 9890 (.pred false))).pc = 8770 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9890 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9890 (.pred false))).regs 9890 = some (.pred false) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_990, Paths6.path_entry_991, hpc, hflt, hpr]
      · refine ⟨rfl, rfl, rfl, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          fun _ => reg_frame (pc := 8768) (r := 6499) (hat.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (by
            simp [toRegsOver_nil])⟩
    · refine PostL.lands (path := Paths6.path_entry_990)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, D.mk', Control.erase]; rfl)
        Paths6.path_entry_990_ok ?_
      have hpc : (PTX.next (setReg t 9890 (.pred true))).pc = 8770 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9890 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9890 (.pred true))).regs 9890 = some (.pred true) := by
        simp [PTX.next, setReg]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_990, hpc, hflt, hpr]
      · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          finalCtrl_frame hat.2.2.2.2.2.2.2.1 (fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))),
          reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          reg_frame (pc := 8472) (r := 6496) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by
            simp [toRegsOver_nil]),
          fun _ => reg_frame (pc := 8768) (r := 6499) (hat.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (by
            simp [toRegsOver_nil])⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarWait_46, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_46)
    obtain ⟨l, pv, ok, rfl, rfl⟩ := fires_mbarWait_cont hf
    cases ok
    · have hpc : (PTX.next (setReg t 9891 (.pred false))).pc = 8773 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9891 (.pred false))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9891 (.pred false))).regs 9891 = some (.pred false) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_992 ++ Paths6.path_entry_993)
            (PTX.next (setReg t 9891 (.pred false))) = some t1 ∧
            t1.pc = 8772 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: 6499 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_992, Paths6.path_entry_993, hpc, hflt, hpr]
        · exact rfl
        · exact rfl
        · exact rfl
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau := execPath_tau
        (Step.checkCodeTable_append Paths6.path_entry_992_ok Paths6.path_entry_993_ok) hpath
      refine .inl (.inr ⟨⟨.fw 1 1, v, 0⟩, t1, by
          simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, Control.erase], htau,
        .inl ⟨?_, .inl rfl⟩⟩)
      have hfr := finalBase_frame hat.2.2.2.2.1
        ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
         hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
        (fun r hr => hfr1 r (.tail _ (.tail _ hr)))
      exact ⟨hpc1, hsub1, hacc1, hf1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
        hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
        reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hfr1 6496 (.head _)),
        fun _ => reg_frame (hat.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (hfr1 6499 (.tail _ (.head _)))⟩
    · have hpc : (PTX.next (setReg t 9891 (.pred true))).pc = 8773 := by
        simp [PTX.next, setReg, hat.1, Site.pc]
      have hflt : (PTX.next (setReg t 9891 (.pred true))).fault = none := hat.2.2.2.1
      have hpr : (PTX.next (setReg t 9891 (.pred true))).regs 9891 = some (.pred true) := by
        simp [PTX.next, setReg]
      obtain ⟨t1, hpath, hpc1, hsub1, hacc1, hf1, hfr1⟩ :
          ∃ t1, execPath Assumptions.all L g Paths6.path_entry_992
            (PTX.next (setReg t 9891 (.pred true))) = some t1 ∧
            t1.pc = 8775 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            ∀ r ∈ 6496 :: kFinalAll, t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_992, hpc, hflt, hpr]
        · exact rfl
        · exact hat.2.1
        · exact hat.2.2.1
        · exact rfl
        · exact fun r hr =>
            (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_nil]; decide +kernel) r hr)).trans
              (setReg_regs_ne (by fin_cases hr <;> decide))
      have htau1 := execPath_tau Paths6.path_entry_992_ok hpath
      rcases spanCross (L := L) (g := g) (a := 8775) (b := 8776) (keep := 6496 :: kFinalAll)
        (by decide) (by decide) (by decide) (by decide +kernel) hpc1 hf1 with
        ⟨t', htau2, hpc', hsub', hacc', hf', hregs'⟩ | ⟨t', htau2, hout⟩
      · refine .inl (.inr ⟨⟨.fld 1 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inl ⟨?_, .inl rfl⟩⟩)
        have hfr := finalBase_frame hat.2.2.2.2.1
          ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
           hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
          (fun r hr => (hregs' r (.tail _ hr)).trans (hfr1 r (.tail _ hr)))
        refine ⟨hpc', hsub'.trans hsub1, hacc'.trans hacc1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
          hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
          reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
            ((hregs' 6496 (.head _)).trans (hfr1 6496 (.head _))), ?_⟩
        refine ⟨by omega, by omega, by omega, by omega, by simp, by simp, by simp, by simp⟩
      · exact .inl (.inr ⟨⟨.fld 1 0, v, 0⟩, t', by
            simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, D.mk', Control.erase],
          htau1.trans htau2, .inr hout⟩)

private abbrev w3_fwlPc (st : Fin 2) (j : Fin 16) : Nat := (Site.fwl st j).pc

private abbrev w3_fstPc (st : Fin 2) (j : Fin 16) (h : Fin 2) : Nat := (Site.fst st j h).pc

private def fldDstDisjoint (st : Fin 2) (j : Fin 16) : Bool :=
  match sAt (fldPc st j) with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ =>
    (kFinalChunk st).all (fun r => !ds.contains r)
  | _ => false

private theorem fldDstDisjoint_all : ∀ (st : Fin 2) (j : Fin 16), fldDstDisjoint st j = true := by
  decide +kernel

private def fldSpanCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let a := fldPc st j + 1
  let b := w3_fwlPc st j
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal (kFinalChunk st))

private theorem fldSpanCheck_all : ∀ (st : Fin 2) (j : Fin 16), fldSpanCheck st j = true := by
  decide +kernel

private def fwlSpanCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let a := w3_fwlPc st j + 1
  let b := w3_fstPc st j 0
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal (kFinalChunk st))

private theorem fwlSpanCheck_all : ∀ (st : Fin 2) (j : Fin 16), fwlSpanCheck st j = true := by
  decide +kernel

private theorem stepAt_fld {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (j : Fin 16) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fld st j, v, k⟩ := by
  obtain ⟨ds, ta, hcode, hw⟩ := fld_code st j
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨a, vals, _, rfl, rfl⟩ := fires_tcLd_noWait_cont (hat.1 ▸ hw) hf
  have hdisj : ∀ r ∈ kFinalChunk st, r ∉ ds := by
    have hck := fldDstDisjoint_all st j
    unfold fldDstDisjoint at hck
    cases hs : sAt (fldPc st j) with
    | none => simp [hs] at hck
    | some ins' =>
      have heq := Option.some.inj ((sAt_kernel hs).symm.trans hcode)
      subst heq
      simp only [hs, List.all_eq_true, Bool.not_eq_true'] at hck
      intro r hr hmem; have h1 := hck r hr; simp [hmem] at h1
  have ha : 7746 ≤ fldPc st j + 1 := by fin_cases st <;> fin_cases j <;> decide
  have hab : fldPc st j + 1 ≤ w3_fwlPc st j := by fin_cases st <;> fin_cases j <;> decide
  have hb : w3_fwlPc st j ≤ 9206 := by fin_cases st <;> fin_cases j <;> decide
  have hpc0 : (setRegs (PTX.next t) ds vals).pc = fldPc st j + 1 := by
    rw [(setRegs_skel (PTX.next t) ds vals).1]; simp [PTX.next, hat.1, Site.pc]
  have hf0 : (setRegs (PTX.next t) ds vals).fault = none :=
    (setRegs_skel (PTX.next t) ds vals).2.2.2.trans hat.2.2.2.1
  refine step_of_span (a := fldPc st j + 1) (b := w3_fwlPc st j) (keep := kFinalChunk st) rfl
    ha hab hb (fldSpanCheck_all st j) hpc0 hf0 (.inl rfl)
    (fun t' hpc' hsub' hacc' hf' hregs => ?_)
  have heq : ∀ r ∈ kFinalChunk st, t'.regs r = t.regs r := fun r hr =>
    (hregs r hr).trans (setRegs_regs_notMem (t := PTX.next t) (vals := vals) (hdisj r hr))
  have hfr := finalBase_frame hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => heq r (List.mem_append_left _ (List.mem_append_left _ hr)))
  exact ⟨hpc', hsub'.trans ((setRegs_skel _ _ _).2.1.trans hat.2.1),
    hacc'.trans ((setRegs_skel _ _ _).2.2.1.trans hat.2.2.1), hf', hfr.1,
    hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
    reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
      (heq 6496 (List.mem_append_left _ (List.mem_append_left _ (by decide)))),
    finalChunkAddrs_frame hat.2.2.2.2.2.2.2.2.2.2.2.2 heq⟩

private theorem stepAt_fwl {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (j : Fin 16) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fwl st j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcode := fwl_code st j
  refine ⟨fun _ => ⟨_, hcode, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tcTmpl, hb32, ↓reduceIte, pure, Except.pure, ofExec, Fires] at hf
  obtain ⟨rfl, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
  have ha : 7746 ≤ w3_fwlPc st j + 1 := by fin_cases st <;> fin_cases j <;> decide
  have hab : w3_fwlPc st j + 1 ≤ w3_fstPc st j 0 := by fin_cases st <;> fin_cases j <;> decide
  have hb : w3_fstPc st j 0 ≤ 9206 := by fin_cases st <;> fin_cases j <;> decide
  refine step_of_span (a := w3_fwlPc st j + 1) (b := w3_fstPc st j 0) (keep := kFinalChunk st) rfl
    ha hab hb (fwlSpanCheck_all st j) (by simp [PTX.next, hat.1, Site.pc])
    hat.2.2.2.1 (.inl rfl) (fun t' hpc' hsub' hacc' hf' hregs => ?_)
  have hfr := finalBase_frame hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => hregs r (List.mem_append_left _ (List.mem_append_left _ hr)))
  exact ⟨hpc', hsub'.trans hat.2.1, hacc'.trans hat.2.2.1, hf', hfr.1,
    hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
    reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
      (hregs 6496 (List.mem_append_left _ (List.mem_append_left _ (by decide)))),
    finalChunkAddrs_frame hat.2.2.2.2.2.2.2.2.2.2.2.2 hregs⟩

private def fstH0SpanCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let a := if j.val < 4 then w3_fstPc st j 0 + 2 else w3_fstPc st j 0 + 1
  let b := w3_fstPc st j 1
  ((Shard6.shardCode.drop (a - 7744)).take (b - a)).all (safeLocal (kFinalChunk st))

private theorem fstH0SpanCheck_all : ∀ (st : Fin 2) (j : Fin 16), fstH0SpanCheck st j = true := by
  decide +kernel

private def w3_addRR (pc dst s1 s2 : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg a, .reg b]⟩⟩ =>
    d == dst && a == s1 && b == s2
  | _ => false

private theorem w3_addRR_code {pc dst s1 s2 : Nat} (h : w3_addRR pc dst s1 s2 = true) :
    kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      [.reg s1, .reg s2]⟩⟩ := by
  unfold w3_addRR at h
  split at h
  · rename_i d a b heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact sAt_kernel heq
  · simp at h

private def w3_addRI (pc dst s1 : Nat) (imm : Int) : Bool :=
  match sAt pc with
  | some ⟨none, .int ⟨.add, .int .s 32, false, [some d], [.reg a, .imm i]⟩⟩ =>
    d == dst && a == s1 && i == imm
  | _ => false

private theorem w3_addRI_code {pc dst s1 : Nat} {imm : Int} (h : w3_addRI pc dst s1 imm = true) :
    kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      [.reg s1, .imm imm]⟩⟩ := by
  unfold w3_addRI at h
  split at h
  · rename_i d a i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact sAt_kernel heq
  · simp at h

private theorem w3_pcs : ∀ (st : Fin 2) (j : Fin 16),
    7746 ≤ w3_fstPc st j 0 ∧ w3_fstPc st j 0 + 2 ≤ w3_fstPc st j 1 ∧
    w3_fstPc st j 1 + 3 ≤ 9206 := by
  decide +kernel

private theorem fstH0AddCheck_all : ∀ (st : Fin 2) (j : Fin 16), j.val < 4 →
    w3_addRR (w3_fstPc st j 0 + 1) (memAddrRegAt (Site.pc (.fst st j 1)))
      (memAddrRegAt (Site.pc (.fst st j 0))) 6500 = true := by
  decide +kernel

private theorem fstH1TmCheck_all : ∀ (st : Fin 2) (j : Fin 16), j.val < 15 →
    w3_addRI (w3_fstPc st j 1 + 1) (tcAddrRegAt (fldPc st (j + 1))) 1629
      ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int) = true ∧
    (Site.fld st (j + 1)).pc = w3_fstPc st j 1 + (if j.val < 3 then 3 else 2) := by
  decide +kernel

private theorem fstH1MemCheck_all : ∀ (st : Fin 2) (j : Fin 16), j.val < 3 →
    w3_addRR (w3_fstPc st j 1 + 2) (memAddrRegAt (Site.pc (.fst st (j + 1) 0)))
      (memAddrRegAt (Site.pc (.fst st (if j.val = 2 then 2 else 0) 0)))
      (if j.val = 1 then 6504 else 6502) = true := by
  decide +kernel

private theorem memAddrRegAt_fst00 (st : Fin 2) :
    memAddrRegAt (Site.pc (.fst st 0 0)) = if st.val = 0 then 6511 else 6508 := by
  fin_cases st <;> decide +kernel

private theorem fst_h0_dst_ne : ∀ (st : Fin 2) (j : Fin 16), j.val < 4 →
    (∀ r ∈ kFinalAll, r ≠ memAddrRegAt (Site.pc (.fst st j 1))) ∧
    (∀ k : Fin 16, tcAddrRegAt (fldPc st k) ≠ memAddrRegAt (Site.pc (.fst st j 1))) ∧
    (∀ (k : Fin 16) (h' : Fin 2), k.val < 4 → (k.val ≠ j.val ∨ h' ≠ 1) →
      memAddrRegAt (Site.pc (.fst st k h')) ≠ memAddrRegAt (Site.pc (.fst st j 1))) := by
  decide +kernel

private theorem fst_h1_tm_dst_ne : ∀ (st : Fin 2) (j : Fin 16), j.val < 15 →
    (∀ r ∈ kFinalAll, r ≠ tcAddrRegAt (fldPc st (j + 1))) ∧
    (∀ (k : Fin 16) (h' : Fin 2), k.val < 4 →
      memAddrRegAt (Site.pc (.fst st k h')) ≠ tcAddrRegAt (fldPc st (j + 1))) := by
  decide +kernel

private theorem fst_h1_mem_dst_ne : ∀ (st : Fin 2) (j : Fin 16), j.val < 3 →
    (∀ r ∈ kFinalAll, r ≠ memAddrRegAt (Site.pc (.fst st (j + 1) 0))) ∧
    tcAddrRegAt (fldPc st (j + 1)) ≠ memAddrRegAt (Site.pc (.fst st (j + 1) 0)) ∧
    (∀ (k : Fin 16) (h' : Fin 2), k.val < 4 → (k.val ≠ j.val + 1 ∨ h' ≠ 0) →
      memAddrRegAt (Site.pc (.fst st k h')) ≠ memAddrRegAt (Site.pc (.fst st (j + 1) 0))) := by
  decide +kernel

private def w3_fstLen (st : Fin 2) (j : Fin 16) (h : Fin 2) : Bool :=
  match sAt (Site.fst st j h).pc with
  | some ⟨none, .mem a⟩ => a.srcs.length == 4
  | _ => false

private theorem w3_fstLen_all : ∀ st j h, w3_fstLen st j h = true := by decide +kernel

private theorem w3_fst_len {st : Fin 2} {j : Fin 16} {h : Fin 2} {a : MemAccess}
    (hc : kernel.code[(Site.fst st j h).pc]? = some ⟨none, .mem a⟩) : a.srcs.length = 4 := by
  have hck := w3_fstLen_all st j h
  unfold w3_fstLen at hck
  cases hs : sAt (Site.fst st j h).pc with
  | none => simp [hs] at hck
  | some ins =>
    rw [hs] at hck
    obtain rfl := Option.some.inj ((sAt_kernel hs).symm.trans hc)
    simpa using hck

private abbrev W3Res (p : Params) (L : Launch) (g : Nat) (d : Control.D) (e : Event)
    (u : TState) : Prop :=
  ((Control.code p L g).next d e = some none ∨
      ∃ d' t', (Control.code p L g).next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
        GoodF (Control.code p L g) d' t') ∨
    ((Control.code p L g).next d e = none ∧
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u)

private theorem w3_h0_src {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {t : TState} (hj4 : j.val < 4)
    (hat : Control.AtD p L g ⟨.fst st j 0, v, k⟩ t) :
    ∃ xv, t.regs (memAddrRegAt (Site.pc (.fst st j 0))) = some (w32 xv) ∧
      (j.val = 0 → xv = FinalStageBase L g st) ∧
      (j.val = 1 → xv = add32 (FinalStageBase L g st)
        (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) ∧
      (j.val = 2 → xv = add32 (FinalStageBase L g st)
        (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))) ∧
      (j.val = 3 → xv = add32 (add32 (FinalStageBase L g st)
        (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
        (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) := by
  have hca := hat.2.2.2.2.2.2.2.2.2.2.2.2
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with hj | hj | hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    refine ⟨FinalStageBase L g st, ?_, fun _ => rfl, by omega, by omega, by omega⟩
    rw [memAddrRegAt_fst00]
    fin_cases st
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.2.1
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.1
  · obtain rfl : j = 1 := Fin.ext hj
    exact ⟨_, hca.2.1 (by decide), by omega, fun _ => rfl, by omega, by omega⟩
  · obtain rfl : j = 2 := Fin.ext hj
    exact ⟨_, hca.2.2.1 (by decide), by omega, by omega, fun _ => rfl, by omega⟩
  · obtain rfl : j = 3 := Fin.ext hj
    exact ⟨_, hca.2.2.2.1 (by decide), by omega, by omega, by omega, fun _ => rfl⟩

private theorem w3_fca_h0 {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {t t' : TState}
    {xv : BitVec 64} (hj4 : j.val < 4) (hca : FinalChunkAddrs L g st j false t)
    (hkeep : ∀ r ∈ kFinalChunk st, r ≠ memAddrRegAt (Site.pc (.fst st j 1)) →
      t'.regs r = t.regs r)
    (hdst : t'.regs (memAddrRegAt (Site.pc (.fst st j 1))) = some (w32 (add32 xv
      (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16))))))
    (hx0 : j.val = 0 → xv = FinalStageBase L g st)
    (hx1 : j.val = 1 → xv = add32 (FinalStageBase L g st)
      (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32))))
    (hx2 : j.val = 2 → xv = add32 (FinalStageBase L g st)
      (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
    (hx3 : j.val = 3 → xv = add32 (add32 (FinalStageBase L g st)
      (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
      (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) :
    FinalChunkAddrs L g st j true t' := by
  obtain ⟨_, hne2, hne3⟩ := fst_h0_dst_ne st j hj4
  have htc : ∀ k' : Fin 16, t'.regs (tcAddrRegAt (fldPc st k')) =
      t.regs (tcAddrRegAt (fldPc st k')) := fun k' =>
    hkeep _ (List.mem_append_left _ (List.mem_append_right _ (tcAddrRegAt_fld_mem st k')))
      (hne2 k')
  have hm : ∀ (k' : Fin 16) (h' : Fin 2), k'.val < 4 → (k'.val ≠ j.val ∨ h' ≠ 1) →
      t'.regs (memAddrRegAt (Site.pc (.fst st k' h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k' h'))) := fun k' h' hk hn =>
    hkeep _ (List.mem_append_right _ (memAddrRegAt_fst_mem st ⟨k'.val, hk⟩ h'))
      (hne3 k' h' hk hn)
  refine ⟨fun hj => by rw [htc j]; exact hca.1 hj,
    fun hj => by rw [hm 1 0 (by decide) (.inr (by decide))]; exact hca.2.1 hj,
    fun hj => by rw [hm 2 0 (by decide) (.inr (by decide))]; exact hca.2.2.1 hj,
    fun hj => by rw [hm 3 0 (by decide) (.inr (by decide))]; exact hca.2.2.2.1 hj,
    fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · by_cases h : j.val = 0
    · obtain rfl : j = 0 := Fin.ext h
      rw [hdst, hx0 rfl]
    · rw [hm 0 1 (by decide) (.inl (by simp only [Fin.val_zero]; omega))]
      exact hca.2.2.2.2.1 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))
  · by_cases h : j.val = 1
    · obtain rfl : j = 1 := Fin.ext h
      rw [hdst, hx1 rfl]
    · rw [hm 1 1 (by decide) (.inl (fun he => h (he.symm.trans rfl)))]
      exact hca.2.2.2.2.2.1 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))
  · by_cases h : j.val = 2
    · obtain rfl : j = 2 := Fin.ext h
      rw [hdst, hx2 rfl]
    · rw [hm 2 1 (by decide) (.inl (fun he => h (he.symm.trans rfl)))]
      exact hca.2.2.2.2.2.2.1 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))
  · by_cases h : j.val = 3
    · obtain rfl : j = 3 := Fin.ext h
      rw [hdst, hx3 rfl]
    · rw [hm 3 1 (by decide) (.inl (fun he => h (he.symm.trans rfl)))]
      exact hca.2.2.2.2.2.2.2 (.inr (by rcases hj with ⟨h1, _⟩ | h1 <;> omega))

private theorem w3_fst_h0_lt4 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (hj4 : j.val < 4)
    (hat : Control.AtD p L g ⟨.fst st j 0, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 0, v, k⟩ e { PTX.next t with sub := 0 } := by
  obtain ⟨hne1, -, -⟩ := fst_h0_dst_ne st j hj4
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hadd := w3_addRR_code (fstH0AddCheck_all st j hj4)
  have hpc1 : ({ PTX.next t with sub := 0 } : TState).pc = w3_fstPc st j 0 + 1 :=
    congrArg (· + 1) hat.1
  have hd1 : t.regs 6500 =
      some (w32 (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16)))) :=
    reg_of_dst hat.2.2.2.2.2.2.2.1.2.1
  obtain ⟨xv, hxv, hx0, hx1, hx2, hx3⟩ := w3_h0_src hj4 hat
  have htau1 := tau_add32_reg (L := L) (g := g) (t := { PTX.next t with sub := 0 })
    (by rw [hpc1]; omega) (by rw [hpc1]; exact hadd) hat.2.2.2.1 hxv hd1
  have hchk := fstH0SpanCheck_all st j
  simp only [fstH0SpanCheck, hj4, ↓reduceIte] at hchk
  have hnext : (Control.code p L g).next ⟨.fst st j 0, v, k⟩ e =
      some (some ⟨.fst st j 1, v, 0⟩) := by
    simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, D.mk', Control.erase]
  rcases spanCross (L := L) (g := g) (a := w3_fstPc st j 0 + 2) (b := w3_fstPc st j 1)
    (keep := kFinalChunk st) (by omega) hp1 (by omega) hchk
    (t := PTX.next (setReg { PTX.next t with sub := 0 } (memAddrRegAt (Site.pc (.fst st j 1)))
      (w32 (add32 xv (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16)))))))
    (by show ({ PTX.next t with sub := 0 } : TState).pc + 1 = _; omega)
    hat.2.2.2.1 with ⟨t', htau2, hpc', hsub', hacc', hf', hregs'⟩ | ⟨t', htau2, hout⟩
  · refine .inl (.inr ⟨⟨.fst st j 1, v, 0⟩, t', hnext, .head htau1 htau2,
      .inl ⟨?_, .inl rfl⟩⟩)
    have hkeep : ∀ r ∈ kFinalChunk st, r ≠ memAddrRegAt (Site.pc (.fst st j 1)) →
        t'.regs r = t.regs r := fun r hr hne =>
      (hregs' r hr).trans (setReg_regs_ne (t := { PTX.next t with sub := 0 }) hne)
    have hfA : ∀ r ∈ kFinalAll, t'.regs r = t.regs r := fun r hr =>
      hkeep r (List.mem_append_left _ (List.mem_append_left _ hr)) (hne1 r hr)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hfA
    have hdst : t'.regs (memAddrRegAt (Site.pc (.fst st j 1))) = some (w32 (add32 xv
        (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16))))) := by
      rw [hregs' _ (List.mem_append_right _ (memAddrRegAt_fst_mem st ⟨j.val, hj4⟩ 1))]
      simp [PTX.next, setReg]
    exact ⟨hpc', hsub', hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
      hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hfA 6496 (by decide)),
      w3_fca_h0 hj4 hat.2.2.2.2.2.2.2.2.2.2.2.2 hkeep hdst hx0 hx1 hx2 hx3⟩
  · exact .inl (.inr ⟨⟨.fst st j 1, v, 0⟩, t', hnext, .head htau1 htau2, .inr hout⟩)

private theorem w3_fst_h0_ge4 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (hj4 : ¬ j.val < 4)
    (hat : Control.AtD p L g ⟨.fst st j 0, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 0, v, k⟩ e { PTX.next t with sub := 0 } := by
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hchk := fstH0SpanCheck_all st j
  simp only [fstH0SpanCheck, hj4, ↓reduceIte] at hchk
  have hnext : (Control.code p L g).next ⟨.fst st j 0, v, k⟩ e =
      some (some ⟨.fst st j 1, v, 0⟩) := by
    simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, D.mk', Control.erase]
  refine step_of_span (a := w3_fstPc st j 0 + 1) (b := w3_fstPc st j 1)
    (keep := kFinalChunk st) hnext (by omega) (by omega) (by omega) hchk
    (congrArg (· + 1) hat.1) hat.2.2.2.1 (.inl rfl)
    (fun t' hpc' hsub' hacc' hf' hregs => ?_)
  have hfr := finalBase_frame hat.2.2.2.2.1
    ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
    (fun r hr => hregs r (List.mem_append_left _ (List.mem_append_left _ hr)))
  have hca := finalChunkAddrs_frame hat.2.2.2.2.2.2.2.2.2.2.2.2 hregs
  refine ⟨hpc', hsub', hacc'.trans hat.2.2.1, hf', hfr.1, hfr.2.1, hfr.2.2.1,
    hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
    reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1
      (hregs 6496 (List.mem_append_left _ (List.mem_append_left _ (by decide)))), ?_⟩
  exact ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1,
    fun _ => hca.2.2.2.2.1 (.inr (by omega)),
    fun _ => hca.2.2.2.2.2.1 (.inr (by omega)),
    fun _ => hca.2.2.2.2.2.2.1 (.inr (by omega)),
    fun _ => hca.2.2.2.2.2.2.2 (.inr (by omega))⟩

private theorem w3_val_succ {j : Fin 16} (hj : j.val < 15) : (j + 1).val = j.val + 1 := by
  rw [Fin.val_add]; simp only [Fin.val_one]; omega

private theorem w3_cond {a n : Nat} (h : (a + 1 = n ∧ false = true) ∨ a + 1 ≥ n + 1) :
    (a = n ∧ true = true) ∨ a ≥ n + 1 := by
  rcases h with ⟨_, h⟩ | h
  · cases h
  · by_cases h' : a = n
    · exact .inl ⟨h', rfl⟩
    · exact .inr (by omega)

private theorem w3_fca_h1 {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {t t' : TState}
    (hj : j.val < 15) (hca : FinalChunkAddrs L g st j true t)
    (htm : t'.regs (tcAddrRegAt (fldPc st (j + 1))) =
      some (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int))))
    (hm : ∀ (k' : Fin 16) (h' : Fin 2), k'.val < 4 → (k'.val ≠ j.val + 1 ∨ h' ≠ 0) →
      t'.regs (memAddrRegAt (Site.pc (.fst st k' h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k' h'))))
    (hnew : j.val < 3 → t'.regs (memAddrRegAt (Site.pc (.fst st (j + 1) 0))) =
      some (w32 (if j.val = 0 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))
        else if j.val = 1 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))
        else add32 (add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))))) :
    FinalChunkAddrs L g st (j + 1) false t' := by
  have hJ := w3_val_succ hj
  refine ⟨fun _ => ?_, fun hj' => ?_, fun hj' => ?_, fun hj' => ?_,
    fun hj' => ?_, fun hj' => ?_, fun hj' => ?_, fun hj' => ?_⟩
  · rw [htm, hJ]
    fin_cases st
    · simp
    · congr 3
  · by_cases h : j.val = 0
    · rw [show (1 : Fin 16) = j + 1 from Fin.ext (by rw [hJ, h]; rfl), hnew (by omega)]
      simp [h]
    · rw [hm 1 0 (by decide) (.inl (by simp only [Fin.val_one]; omega))]
      exact hca.2.1 (by omega)
  · by_cases h : j.val = 1
    · rw [show (2 : Fin 16) = j + 1 from Fin.ext (by rw [hJ, h]; rfl), hnew (by omega)]
      simp [h]
    · rw [hm 2 0 (by decide) (.inl (fun he => h (by have := he.symm; simp at this; omega)))]
      exact hca.2.2.1 (by omega)
  · by_cases h : j.val = 2
    · rw [show (3 : Fin 16) = j + 1 from Fin.ext (by rw [hJ, h]; rfl), hnew (by omega)]
      simp [h]
    · rw [hm 3 0 (by decide) (.inl (fun he => h (by have := he.symm; simp at this; omega)))]
      exact hca.2.2.2.1 (by omega)
  · rw [hm 0 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.1 (w3_cond hj')
  · rw [hm 1 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.2.1 (w3_cond hj')
  · rw [hm 2 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.2.2.1 (w3_cond hj')
  · rw [hm 3 1 (by decide) (.inr (by decide))]
    rw [hJ] at hj'; exact hca.2.2.2.2.2.2.2 (w3_cond hj')

private theorem w3_regs1 {t : TState} {a r : Nat} {va : Value} (h : r ≠ a) :
    (PTX.next (setReg t a va)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne h]

private theorem w3_regs1_self {t : TState} {a : Nat} {va : Value} :
    (PTX.next (setReg t a va)).regs a = some va := by
  simp [PTX.next, setReg]

private theorem w3_regs2 {t : TState} {a b r : Nat} {va vb : Value} (ha : r ≠ a) (hb : r ≠ b) :
    (PTX.next (setReg (PTX.next (setReg t a va)) b vb)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne ha, Function.update_of_ne hb]

private theorem w3_h1_core {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t u : TState} (hlt : ¬ k.val < 3) (hj : j.val < 15)
    (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t)
    (hrun : Relation.ReflTransGen (Tau kernel Assumptions.all L g)
      { PTX.next t with sub := 0 } u)
    (hpc : u.pc = (Site.fld st (j + 1)).pc) (hsub : u.sub = 0) (hacc : u.acc = t.acc)
    (hf : u.fault = none) (hA : ∀ r ∈ kFinalAll, u.regs r = t.regs r)
    (htm : u.regs (tcAddrRegAt (fldPc st (j + 1))) =
      some (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int))))
    (hm : ∀ (k' : Fin 16) (h' : Fin 2), k'.val < 4 → (k'.val ≠ j.val + 1 ∨ h' ≠ 0) →
      u.regs (memAddrRegAt (Site.pc (.fst st k' h'))) =
      t.regs (memAddrRegAt (Site.pc (.fst st k' h'))))
    (hnew : j.val < 3 → u.regs (memAddrRegAt (Site.pc (.fst st (j + 1) 0))) =
      some (w32 (if j.val = 0 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))
        else if j.val = 1 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))
        else add32 (add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))))) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have h15 : ¬ j.val = 15 := by omega
  refine .inl (.inr ⟨⟨.fld st (j + 1), v, 0⟩, u, ?_, hrun, .inl ⟨?_, .inl rfl⟩⟩)
  · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, h15, D.mk', Control.erase]
  · have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hA
    exact ⟨hpc, hsub, hacc.trans hat.2.2.1, hf, hfr.1, hfr.2.1, hfr.2.2.1,
      hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      reg_frame hat.2.2.2.2.2.2.2.2.2.2.2.1 (hA 6496 (by decide)),
      w3_fca_h1 hj hat.2.2.2.2.2.2.2.2.2.2.2.2 htm hm hnew⟩

private theorem w3_fst_h1_last {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (h15 : j.val = 15)
    (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have hpc : ({ PTX.next t with sub := 0 } : TState).pc = (Site.fence st).pc := by
    show t.pc + 1 = _
    rw [hat.1]
    obtain rfl : j = 15 := Fin.ext h15
    fin_cases st <;> rfl
  refine .inl (.inr ⟨⟨.fence st, v, 0⟩, { PTX.next t with sub := 0 }, ?_, .refl,
    .inl ⟨?_, .inl rfl⟩⟩)
  · simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
      Control.V.scheduler, hlt, h15, D.mk', Control.erase]
  · exact ⟨hpc, rfl, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => hat.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem w3_h1_lt3_gen {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} {X Y : BitVec 64} (hlt : ¬ k.val < 3)
    (hj3 : j.val < 3) (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t)
    (hX : t.regs (memAddrRegAt (Site.pc (.fst st (if j.val = 2 then 2 else 0) 0))) =
      some (w32 X))
    (hY : t.regs (if j.val = 1 then 6504 else 6502) = some (w32 Y))
    (hXY : add32 X Y = if j.val = 0 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))
        else if j.val = 1 then add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))
        else add32 (add32 (FinalStageBase L g st)
          (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))))
          (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have hj : j.val < 15 := by omega
  obtain ⟨hcodeTm, hfpc⟩ := fstH1TmCheck_all st j hj
  obtain ⟨hA1, hM1⟩ := fst_h1_tm_dst_ne st j hj
  obtain ⟨hA2, hT2, hM2⟩ := fst_h1_mem_dst_ne st j hj3
  have hmc := w3_addRR_code (fstH1MemCheck_all st j hj3)
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hpc1 : ({ PTX.next t with sub := 0 } : TState).pc = w3_fstPc st j 1 + 1 :=
    congrArg (· + 1) hat.1
  have htm0 : t.regs 1629 = some (w32 (tm0 L g)) :=
    reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have htau1 := tau_add32_imm (L := L) (g := g) (t := { PTX.next t with sub := 0 })
    (by rw [hpc1]; omega) (by rw [hpc1]; exact w3_addRI_code hcodeTm) hat.2.2.2.1 htm0
  have hs1k : (if j.val = 2 then (2 : Fin 16) else 0).val < 4 := by split <;> decide
  have hs2A : (if j.val = 1 then 6504 else 6502) ∈ kFinalAll := by split <;> decide
  have hpc2 : (PTX.next (setReg { PTX.next t with sub := 0 } (tcAddrRegAt (fldPc st (j + 1)))
      (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int))))).pc =
      w3_fstPc st j 1 + 2 := by
    show ({ PTX.next t with sub := 0 } : TState).pc + 1 = _
    omega
  have htau2 := tau_add32_reg (L := L) (g := g)
    (t := PTX.next (setReg { PTX.next t with sub := 0 } (tcAddrRegAt (fldPc st (j + 1)))
      (w32 (addi (tm0 L g) ((st.val * 128 + 8 * (j.val + 1) : Nat) : Int)))))
    (by rw [hpc2]; omega) (by rw [hpc2]; exact hmc)
    hat.2.2.2.1 ((w3_regs1 (hM1 _ 0 hs1k)).trans hX) ((w3_regs1 (hA1 _ hs2A)).trans hY)
  refine w3_h1_core hlt hj hat (.head htau1 (.head htau2 .refl)) ?_ rfl rfl hat.2.2.2.1
    (fun r hr => w3_regs2 (hA1 r hr) (hA2 r hr)) ?_
    (fun k' h' hk hn => w3_regs2 (hM1 k' h' hk) (hM2 k' h' hk hn))
    (fun _ => w3_regs1_self.trans (by rw [hXY]))
  · rw [hfpc]; simp only [hj3, ↓reduceIte]
    show ({ PTX.next t with sub := 0 } : TState).pc + 1 + 1 = _
    omega
  · exact (w3_regs1 hT2).trans w3_regs1_self

private theorem w3_fst_h1_lt3 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (hj3 : j.val < 3)
    (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have h00 : t.regs (memAddrRegAt (Site.pc (.fst st 0 0))) =
      some (w32 (FinalStageBase L g st)) := by
    rw [memAddrRegAt_fst00]
    fin_cases st
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.2.1
    · exact reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.2.1
  have hd2 : t.regs 6502 =
      some (w32 (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) :=
    reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.1
  have hd4 : t.regs 6504 =
      some (w32 (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))) :=
    reg_of_dst hat.2.2.2.2.2.2.2.1.2.2.2.1
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    exact w3_h1_lt3_gen hlt hj3 hat h00 hd2 rfl
  · obtain rfl : j = 1 := Fin.ext hj
    exact w3_h1_lt3_gen hlt hj3 hat h00 hd4 rfl
  · obtain rfl : j = 2 := Fin.ext hj
    exact w3_h1_lt3_gen hlt hj3 hat (hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)) hd2 rfl

private theorem w3_fst_h1_ge3 {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {v : V} {k : Fin 4} {e : Event} {t : TState} (hlt : ¬ k.val < 3) (h15 : ¬ j.val = 15)
    (hj3 : ¬ j.val < 3) (hat : Control.AtD p L g ⟨.fst st j 1, v, k⟩ t) :
    W3Res p L g ⟨.fst st j 1, v, k⟩ e { PTX.next t with sub := 0 } := by
  have hj : j.val < 15 := by omega
  obtain ⟨hcodeTm, hfpc⟩ := fstH1TmCheck_all st j hj
  obtain ⟨hA1, hM1⟩ := fst_h1_tm_dst_ne st j hj
  obtain ⟨hp0, hp1, hp2⟩ := w3_pcs st j
  have hpc1 : ({ PTX.next t with sub := 0 } : TState).pc = w3_fstPc st j 1 + 1 :=
    congrArg (· + 1) hat.1
  have htm0 : t.regs 1629 = some (w32 (tm0 L g)) :=
    reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have htau1 := tau_add32_imm (L := L) (g := g) (t := { PTX.next t with sub := 0 })
    (by rw [hpc1]; omega) (by rw [hpc1]; exact w3_addRI_code hcodeTm) hat.2.2.2.1 htm0
  refine w3_h1_core hlt hj hat (.head htau1 .refl) ?_ rfl rfl hat.2.2.2.1
    (fun r hr => w3_regs1 (hA1 r hr)) w3_regs1_self
    (fun k' h' hk _ => w3_regs1 (hM1 k' h' hk)) (fun h => absurd h hj3)
  rw [hfpc]; simp only [hj3, ↓reduceIte]
  show ({ PTX.next t with sub := 0 } : TState).pc + 1 = _
  omega

private theorem stepAt_fst {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (j : Fin 16) (h : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fst st j h, v, k⟩ := by
  obtain ⟨a, b, bw, hcode, hru, hsp, hb, hk', hsem⟩ := fst_code st j h
  have hlen := w3_fst_len hcode
  refine ⟨fun _ => ⟨_, hcode, by simp [Op.isLocal, hk'], rfl⟩, ?_⟩
  intro t e u ins hat _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu := fires_store_cont hru hsp hb hk' hsem hf; subst hu
  by_cases hlt : k.val < 3
  · have hst := afterStore_eq hlen (hat.2.1.symm ▸ hlt)
    refine .inl (.inr ⟨⟨.fst st j h, v, ⟨k.val + 1, by omega⟩⟩, afterStore t a.srcs, ?_,
      .refl, .inl ⟨?_, .inr (by simp [Site.midOk])⟩⟩)
    · simp only [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, hlt, ↓reduceIte, Control.erase, Option.map_some, Option.some.injEq]
      congr 2
      exact Fin.ext (by simp [Fin.val_add]; omega)
    · rw [hst]
      exact ⟨hat.1, by simp [hat.2.1], hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2⟩
  · have hk3 : k.val = 3 := by omega
    have hst := afterStore_last hlen (hat.2.1.trans hk3)
    rw [hst]
    fin_cases h
    · by_cases hj4 : j.val < 4
      · exact w3_fst_h0_lt4 hlt hj4 hat
      · exact w3_fst_h0_ge4 hlt hj4 hat
    · by_cases h15 : j.val = 15
      · exact w3_fst_h1_last hlt h15 hat
      · by_cases hj3 : j.val < 3
        · exact w3_fst_h1_lt3 hlt hj3 hat
        · exact w3_fst_h1_ge3 hlt h15 hj3 hat

private theorem stepAt_fence {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fence st, v, k⟩ := by
  fin_cases st
  · refine ⟨fun _ => ⟨_, Shard6.code_fence_3, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_3)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine .inl (.inr ⟨⟨.fdone 0 0, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => hat.2.2.2.2.2.2.2.2.2.2.2 (.inl rfl)⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_fence_4, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_4)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    refine .inl (.inr ⟨⟨.fdone 1 0, v, 0⟩, PTX.next t, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1,
      hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
      hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1, by simp⟩

private theorem exec_lateEntry {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : D}
    {t : TState}
    (hp : Pre p L m) (hpc : t.pc = 9083) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (htl : TileRegs p L g d.v t) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (Control.code p L g) (Control.erase (passStart p L g true d.scheduler)) t' := by
  have hp19 := param19_eq hp
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) :=
    rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hst.2.2.2.2.2.2.2.2.2.2
  by_cases hgt : scmp .gt .s (laneW L g) (paramW p.batch) = true
  · obtain ⟨t', hpath, hpc', hsub', hacc', hf', h7153, h7279, hfr⟩ :
        ∃ t', execPath Assumptions.all L g Paths6.path_entry_1060 t = some t' ∧
          t'.pc = 9090 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
          t'.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
          t'.regs (dstRegAt 9085) = some (w32 (i32 0)) ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile, t'.regs r = t.regs r := by
      apply Exists.intro
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tstate_eta_none hflt]
        pcc_corr [Paths6.path_entry_1060, hpc, hflt, hp19, hlane, w32, paramW, i32, r32,
          scmp, truncBits, hgt]
      · rfl
      · rfl
      · rfl
      · rfl
      · rw [dstRegAt_mem (r := 7153) (by decide)]
        simp [w32, paramW, truncBits]
      · rw [dstRegAt_mem (r := 7279) (by decide)]
        simp [w32, i32]; rfl
      · over_fresh
    refine ⟨t', execPath_tau Paths6.path_entry_1060_ok hpath, .inl ?_⟩
    simp only [passStart, ↓reduceIte, D.ite, scAt, hgt, D.mk', Control.erase]
    refine ⟨?_, .inl trivial⟩
    exact ⟨hpc', hsub'.trans hsub, hacc'.trans hacc, hf',
      startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)),
      roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)),
      reg_frame htl.1 (hfr 685 (by decide)),
      reg_frame htl.2.1 (hfr 1618 (by decide)),
      reg_frame htl.2.2.1 (hfr 7131 (by decide)), h7153, h7279⟩
  · have hgt' : scmp .gt .s (laneW L g) (paramW p.batch) = false := by
      cases h : scmp .gt .s (laneW L g) (paramW p.batch) <;> simp_all
    obtain ⟨t', hpath, hpc', hsub', hacc', hf', h7153, h9531, hfr⟩ :
        ∃ t', execPath Assumptions.all L g
            (Paths6.path_entry_1060 ++ Paths6.path_entry_1061) t = some t' ∧
          t'.pc = 9089 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
          t'.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
          t'.regs (dstRegAt 9088) = some (addrU p.cuQBase (laneW L g)) ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile, t'.regs r = t.regs r := by
      apply Exists.intro
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tstate_eta_none hflt]
        pcc_corr [Paths6.path_entry_1060, Paths6.path_entry_1061, hpc, hflt, hp19, hlane, hcuq,
          w32, b64, paramW, i32, r32, scmp, addrU, truncBits, hgt']
      · rfl
      · simp [hsub]
      · simp [hacc]
      · rfl
      · rw [dstRegAt_mem (r := 7153) (by decide)]
        simp [w32, paramW, truncBits]
      · rw [dstRegAt_mem (r := 9531) (by decide)]
        simp [addrU, laneW, r32,
          i32, truncBits]
      · over_fresh
    refine ⟨t', execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1060_ok
      Paths6.path_entry_1061_ok) hpath, .inl ?_⟩
    simp only [passStart, ↓reduceIte, D.ite, hgt', Bool.false_eq_true, D.mk',
      Control.erase]
    refine ⟨?_, .inl trivial⟩
    exact ⟨hpc', hsub'.trans hsub, hacc'.trans hacc, hf',
      startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)),
      roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)),
      reg_frame htl.1 (hfr 685 (by decide)),
      reg_frame htl.2.1 (hfr 1618 (by decide)),
      reg_frame htl.2.2.1 (hfr 7131 (by decide)), h7153, h9531⟩

private theorem w4_ge_addi (R X : BitVec 64) (n : Int) :
    decide (toSigned 32 (BitVec.ofNat 64 ((BitVec.ofNat 64 (X.toNat % 4294967296) +
      BitVec.ofNat 64 ((BitVec.ofInt 64 n).toNat % 4294967296)).toNat % 4294967296 %
        18446744073709551616 % 4294967296)) ≤
      toSigned 32 (BitVec.ofNat 64 (R.toNat % 4294967296))) =
    scmp .ge .s R (addi X n) := by
  simp only [scmp, addi, r32, i32, truncBits, PTX.compare, BitVec.toNat_ofNat, Nat.reducePow,
    ge_iff_le]

private theorem w4_path1059_fall {L : Launch} {g : Nat} {t1 : TState} {R X : BitVec 64}
    (hpc1 : t1.pc = 9079) (hf1 : t1.fault = none)
    (hrow : t1.regs 1613 = some (w32 R)) (hrem1 : t1.regs 7077 = some (w32 X))
    (hsk' : scmp .ge .s R (addi X (-128)) = false) :
    ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_1059.drop 5) t1 = some t2 ∧
      t2.pc = 9082 ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
      ∀ r ∈ 7077 :: 7491 :: kFinalAll, t2.regs r = t1.regs r := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hf1]
    pcc_corr [Paths6.path_entry_1059, hpc1, hf1, hrow, hrem1, w32, w4_ge_addi, hsk']
  · rfl
  · rfl
  · rfl
  · rfl
  · over_fresh

private theorem w4_path1059_take {L : Launch} {g : Nat} {t1 : TState} {R X : BitVec 64}
    (hpc1 : t1.pc = 9079) (hf1 : t1.fault = none)
    (hrow : t1.regs 1613 = some (w32 R)) (hrem1 : t1.regs 7077 = some (w32 X))
    (hsk : scmp .ge .s R (addi X (-128)) = true) :
    ∃ t2, execPath Assumptions.all L g (Paths6.path_entry_1059.drop 5) t1 = some t2 ∧
      t2.pc = 9083 ∧ t2.sub = t1.sub ∧ t2.acc = t1.acc ∧ t2.fault = none ∧
      ∀ r ∈ kStart ++ kRoleLane ++ kTile, t2.regs r = t1.regs r := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hf1]
    pcc_corr [Paths6.path_entry_1059, hpc1, hf1, hrow, hrem1, w32, w4_ge_addi, hsk]
  · rfl
  · rfl
  · rfl
  · rfl
  · over_fresh

private theorem exec_secondSpan {p : Params} {L : Launch} {m : Mem0} {g : Nat} {d : D}
    {t : TState}
    (hp : Pre p L m) (hpc : t.pc = 9074) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (htl : TileRegs p L g d.v t) (hfc : FinalControlRegs p L g t)
    (hlse : t.regs (dstRegAt 9071) = some (.bits 64 (lseAddr p L g d.v.scheduler)))
    (hrem : t.regs (dstRegAt 9065) =
      some (w32 (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)))) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (Control.code p L g) (Control.erase (afterLse p L g d.scheduler 0)) t' := by
  rcases spanCross (L := L) (g := g) (a := 9074) (b := 9079)
    (keep := 7077 :: 7491 :: kFinalAll) (by decide) (by decide) (by decide) (by decide +kernel)
    hpc hflt with ⟨t1, htau1, hpc1, hsub1, hacc1, hf1, hregs1⟩ | ⟨t1, htau1, hout⟩
  · have hrow : t1.regs 1613 = some (w32 (rowW L g)) := by
      rw [hregs1 1613 (by decide)]; exact reg_of_dst hrl.1.2.1
    have hrem1 : t1.regs 7077 =
        some (w32 (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8))) := by
      rw [hregs1 7077 (.head _)]; exact reg_of_dst hrem
    by_cases hsk : scmp .ge .s (rowW L g)
        (addi (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)) (-128)) = true
    · obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, hfr2⟩ :=
        w4_path1059_take (L := L) (g := g) hpc1 hf1 hrow hrem1 hsk
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_1059_ok 5) hpath
      have hfr : ∀ r ∈ kStart ++ kRoleLane ++ kTile, t2.regs r = t.regs r := fun r hr =>
        (hfr2 r hr).trans (hregs1 r (by fin_cases hr <;> decide))
      obtain ⟨t3, htau3, hgood⟩ := exec_lateEntry (d := d) hp hpc2
        (hsub2.trans (hsub1.trans hsub)) (hacc2.trans (hacc1.trans hacc)) hf2
        (startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)))
        (roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)))
        (tileRegs_frame htl (fun r hr => hfr r (by fin_cases hr <;> decide)))
      refine ⟨t3, (htau1.trans htau2).trans htau3, ?_⟩
      have he : afterLse p L g d.scheduler 0 = passStart p L g true d.scheduler := by
        simp only [afterLse, D.ite, D.scheduler, Control.V.scheduler]
        exact ite_eq_left_iff.mpr (fun h => absurd hsk h)
      rw [he]; exact hgood
    · have hsk' : scmp .ge .s (rowW L g)
          (addi (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)) (-128)) =
          false := by
        cases h : scmp .ge .s (rowW L g)
          (addi (sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)) (-128)) <;>
          simp_all
      obtain ⟨t2, hpath, hpc2, hsub2, hacc2, hf2, hfr2⟩ :=
        w4_path1059_fall (L := L) (g := g) hpc1 hf1 hrow hrem1 hsk'
      have htau2 := execPath_tau (checkCodeTable_drop Paths6.path_entry_1059_ok 5) hpath
      refine ⟨t2, htau1.trans htau2, .inl ?_⟩
      have hfr : ∀ r ∈ 7077 :: 7491 :: kFinalAll, t2.regs r = t.regs r := fun r hr =>
        (hfr2 r hr).trans (hregs1 r hr)
      have he : afterLse p L g d.scheduler 0 = D.mk' (.lse 1) d.scheduler.v := by
        simp only [afterLse, D.ite, D.scheduler, Control.V.scheduler]
        simp [hsk']
      rw [he]
      refine ⟨⟨hpc2, hsub2, hacc2, hf2,
        startRegs_frame hst (fun r hr => hfr r (by fin_cases hr <;> decide)),
        roleLane_frame hrl (fun r hr => hfr r (by fin_cases hr <;> decide)),
        tileRegs_frame htl (fun r hr => hfr r (by fin_cases hr <;> decide)),
        finalCtrl_frame hfc (fun r hr => hfr r (by fin_cases hr <;> decide)),
        reg_frame hlse (hfr 7491 (by decide)), reg_frame hrem (hfr 7077 (by decide))⟩,
        .inl rfl⟩
  · exact ⟨t1, htau1, .inr hout⟩

private theorem w4_i2 : (truncBits 32 (BitVec.ofInt 64 2)).toNat = 2 := by decide

private theorem w4_path1058_head {p : Params} {L : Launch} {g : Nat} {t0 : TState}
    {c0 hd : BitVec 64}
    (hpc0 : t0.pc = 9057) (hf0 : t0.fault = none)
    (hc0 : t0.regs 1634 = some (w32 c0)) (hhd : t0.regs 9605 = some (.bits 64 hd))
    (hstr : t0.regs 7501 = some (b64 p.lseStride)) (hbase : t0.regs 7500 = some (b64 p.lseBase)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1058.take 4) t0 = some t1 ∧
      t1.pc = 9061 ∧ t1.sub = t0.sub ∧ t1.acc = t0.acc ∧ t1.fault = none ∧
      t1.regs 9525 = some (.bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 p.lseBase) +
          truncBits 64 (if 2 ≥ 64 then 0 else
            truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64 hd *
              truncBits 64 (BitVec.ofNat 64 p.lseStride) +
              truncBits 64 (truncBits 64
                (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 c0))))) <<< 2))))) ∧
      ∀ r ∈ kFinalAll, t1.regs r = t0.regs r := by
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hf0]
    pcc_corr [Paths6.path_entry_1058, hpc0, hf0, hc0, hhd, hstr, hbase, w32, b64]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [w4_i2]
    simp [PTX.V5.Core.truncBits_idem]
  · over_fresh

private theorem w4_path1058_tail {L : Launch} {g : Nat} {t2 : TState}
    {base lim0 ro8 row : BitVec 64} {b : Bool}
    (hpc2 : t2.pc = 9065) (hf2 : t2.fault = none) (hs2 : t2.sub = 0) (ha2 : t2.acc = [])
    (hc10 : t2.regs 1635 = some (w32 lim0)) (hro : t2.regs 5967 = some (w32 ro8))
    (hrow : t2.regs 1613 = some (w32 row)) (h9525 : t2.regs 9525 = some (.bits 64 base))
    (hsk : scmp .ge .s row (sub32 lim0 ro8) = b) :
    ∃ t3, execPath Assumptions.all L g (Paths6.path_entry_1058.drop 8) t2 = some t3 ∧
      t3.pc = (if b then 9074 else 9073) ∧ t3.sub = 0 ∧ t3.acc = [] ∧
      t3.fault = none ∧
      t3.regs 7491 = some (.bits 64 (truncBits 64 (truncBits 64 base +
        truncBits 64 (if 2 ≥ 64 then 0
        else truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64
          (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 ro8))) |||
            truncBits 64 (truncBits 64 (truncBits 32 row))) <<< 2))))) ∧
      t3.regs 7077 = some (w32 (sub32 lim0 ro8)) ∧
      ∀ r ∈ kFinalAll, t3.regs r = t2.regs r := by
  cases b
  all_goals
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tstate_eta_none hf2]
      pcc_corr [Paths6.path_entry_1058, hpc2, hf2, hc10, hro, hrow, h9525, w32]
    · rfl
    · first | rfl | exact hs2
    · first | rfl | exact ha2
    · rfl
    · simp only [w4_i2]
      simp [PTX.V5.Core.truncBits_idem]
    · simp
    · over_fresh

private theorem w4_mbar_frame {t : TState} {d : Nat} {keep : List Nat}
    (h : keep.all (fun r => r != d) = true) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := by
  intro r hr
  exact mbarStateDest_regs_ne (some d) (fun d' hd => by
    cases hd; have := List.all_eq_true.mp h r hr; simpa using this)

private theorem w4_lseAddr_eq {p : Params} {L : Launch} {g : Nat} {v : V} :
    truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 p.lseBase) +
          truncBits 64 (if 2 ≥ 64 then 0 else
            truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64 (headW p L g v.sc) *
              truncBits 64 (BitVec.ofNat 64 p.lseStride) +
              truncBits 64 (truncBits 64
                (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 v.sc.c0))))) <<< 2)))) +
      truncBits 64 (if 2 ≥ 64 then 0
        else truncBits 64 (truncBits 64 (truncBits 64 (truncBits 64
          (cvtIntBits false IType.s 64 IType.s 32 (truncBits 32 (shl (rowOff p L g v.sc) 8)))) |||
            truncBits 64 (truncBits 64 (truncBits 32 (rowW L g)))) <<< 2))) =
    lseAddr p L g v.scheduler := by
  simp [lseAddr, V.scheduler, PTX.V5.Core.truncBits_idem]

private theorem w4_fdone11 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fdone 1 1, v, k⟩ := by
  refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_31, rfl, rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_31)
  have hu := fires_mbarArrive_cont hf; subst hu
  have hm := w4_mbar_frame (t := t) (d := 9521) (keep := kFinalAll) (by decide)
  have hpc0 : (PTX.next (mbarStateDest t (some 9521))).pc = 9057 := by
    simp [PTX.next, mbarStateDest, hat.1, Site.pc]
  have hsub0 : (PTX.next (mbarStateDest t (some 9521))).sub = 0 := by
    simp [PTX.next, hat.2.1]
  have hacc0 : (PTX.next (mbarStateDest t (some 9521))).acc = [] := by
    simp [PTX.next, hat.2.2.1]
  have hflt0 : (PTX.next (mbarStateDest t (some 9521))).fault = none := by
    simp [PTX.next, hat.2.2.2.1]
  obtain ⟨t1, hpath1, hpc1, hsub1, hacc1, hf1, h9525, hfr1⟩ :=
    w4_path1058_head (L := L) (g := g) (p := p) hpc0 hflt0
      ((hm 1634 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.1))
      ((hm 9605 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2))
      ((hm 7501 (by decide)).trans (rStart_eq.2.2.2.2.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.2.1))
      ((hm 7500 (by decide)).trans (rStart_eq.2.2.2.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.1))
  have htau1 := execPath_tau (checkCodeTable_take Paths6.path_entry_1058_ok 4) hpath1
  rcases spanCross (L := L) (g := g) (a := 9061) (b := 9065) (keep := 9525 :: kFinalAll)
    (by decide) (by decide) (by decide) (by decide +kernel) hpc1 hf1 with
    ⟨t2, htau2, hpc2, hsub2, hacc2, hf2, hregs2⟩ | ⟨t2, htau2, hout⟩
  · have hfr2 : ∀ r ∈ kFinalAll, t2.regs r = t.regs r := fun r hr =>
      (hregs2 r (.tail _ hr)).trans ((hfr1 r hr).trans (hm r hr))
    have hc10 : t2.regs 1635 = some (w32 (sub32 v.sc.c1 v.sc.c0)) :=
      (hfr2 1635 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2.1)
    have hro : t2.regs 5967 = some (w32 (shl (rowOff p L g v.sc) 8)) :=
      (hfr2 5967 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2.2.1)
    have hrow : t2.regs 1613 = some (w32 (rowW L g)) :=
      (hfr2 1613 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.1.1.2.1)
    obtain ⟨t3, hpath3, hpc3, hsub3, hacc3, hf3, h7491, h7077, hfr3⟩ :=
      w4_path1058_tail (L := L) (g := g) hpc2 hf2 (hsub2.trans (hsub1.trans hsub0))
        (hacc2.trans (hacc1.trans hacc0)) hc10 hro hrow
        ((hregs2 9525 (.head _)).trans h9525) rfl
    have htau3 := execPath_tau (checkCodeTable_drop Paths6.path_entry_1058_ok 8) hpath3
    have hfb3 := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩
      (fun r hr => (hfr3 r hr).trans (hfr2 r hr))
    have h7491' : t3.regs (dstRegAt 9071) = some (.bits 64 (lseAddr p L g v.scheduler)) := by
      rw [dstRegAt_mem (r := 7491) (by decide), h7491, ← w4_lseAddr_eq]
    have h7077' : t3.regs (dstRegAt 9065) =
        some (w32 (sub32 (sub32 v.sc.c1 v.sc.c0) (shl (rowOff p L g v.sc) 8))) := by
      rw [dstRegAt_mem (r := 7077) (by decide), h7077]
    cases hsk : scmp .ge .s (rowW L g) (sub32 (sub32 v.sc.c1 v.sc.c0) (shl (rowOff p L g v.sc) 8))
    · rw [hsk] at hpc3
      have he : erase (afterFinal p L g (D.scheduler ⟨.fdone 1 1, v, 0⟩)) =
          ⟨.lse 0, v, 0⟩ := by
        simp only [afterFinal, D.ite, D.scheduler, V.scheduler, hsk, Bool.false_eq_true,
          ↓reduceIte, D.mk', Control.erase]
      refine .inl (.inr ⟨_, t3, rfl, (htau1.trans htau2).trans htau3, ?_⟩)
      rw [he]
      exact .inl ⟨⟨hpc3, hsub3, hacc3, hf3, hfb3.1, hfb3.2.1, hfb3.2.2.1, hfb3.2.2.2.1, h7491',
        h7077'⟩, .inl rfl⟩
    · rw [hsk] at hpc3
      obtain ⟨t4, htau4, hgood⟩ := exec_secondSpan (d := ⟨.fdone 1 1, v, 0⟩) hp hpc3
        hsub3 hacc3 hf3 hfb3.1 hfb3.2.1 hfb3.2.2.1 hfb3.2.2.2.1 h7491' h7077'
      refine .inl (.inr ⟨_, t4, rfl, ((htau1.trans htau2).trans htau3).trans htau4, ?_⟩)
      have he : afterFinal p L g (D.scheduler ⟨.fdone 1 1, v, 0⟩) =
          afterLse p L g (D.scheduler ⟨.fdone 1 1, v, 0⟩) 0 := by
        simp only [afterFinal, afterLse, D.ite, D.scheduler, V.scheduler, hsk, ↓reduceIte]
      rw [he]; exact hgood
  · exact .inl (.inr ⟨_, t2, rfl, htau1.trans htau2, .inr hout⟩)

private theorem stepAt_fdone {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st j : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.fdone st j, v, k⟩ := by
  fin_cases st <;> fin_cases j
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_27, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_27)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hm := w4_mbar_frame (t := t) (d := 9388) (keep := kFinalAll) (by decide)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hm
    refine .inl (.inr ⟨⟨.fdone 0 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      fun _ => reg_frame (pc := 8472) (r := 6496)
        (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inl rfl))) (hm 6496 (by decide))⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_28, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_28)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hm := w4_mbar_frame (t := t) (d := 9389) (keep := kFinalAll) (by decide)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hm
    refine .inl (.inr ⟨⟨.fbar 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2,
      fun _ => reg_frame (pc := 8472) (r := 6496)
        (hat.2.2.2.2.2.2.2.2.2.2.2 (.inr (.inr (.inl rfl)))) (hm 6496 (by decide))⟩
  · refine ⟨fun _ => ⟨_, Shard6.code_mbarArrive_30, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_30)
    have hu := fires_mbarArrive_cont hf; subst hu
    have hm := w4_mbar_frame (t := t) (d := 9520) (keep := kFinalAll) (by decide)
    have hfr := finalBase_frame hat.2.2.2.2.1
      ⟨hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1,
       hat.2.2.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.2.2.1⟩ hm
    refine .inl (.inr ⟨⟨.fdone 1 1, v, 0⟩, _, rfl, .refl, .inl ⟨?_, .inl rfl⟩⟩)
    exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
      hat.2.1, hat.2.2.1, hat.2.2.2.1, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
      hfr.2.2.2.2.1, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, by simp⟩
  · exact w4_fdone11 hp v k

private theorem stepAt_lse {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (i : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.lse i, v, k⟩ := by
  fin_cases i
  · refine ⟨fun _ => ⟨_, Shard6.code_store_80, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
    have hu := fires_store_cont rfl rfl rfl rfl rfl hf; subst hu
    rw [afterStore_one hat.2.1]
    obtain ⟨t', htau, hgood⟩ := exec_secondSpan (d := ⟨.lse 0, v, 0⟩)
      (t := { PTX.next t with sub := 0 }) hp (by simp [PTX.next, hat.1, Site.pc]) rfl
      hat.2.2.1 hat.2.2.2.1
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.1
      hat.2.2.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2.2
    exact .inl (.inr ⟨_, t', rfl, htau, hgood⟩)
  · refine ⟨fun _ => ⟨_, Shard6.code_store_81, rfl, rfl⟩, ?_⟩
    intro t e u ins hat hi hc hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_81)
    have hu := fires_store_cont rfl rfl rfl rfl rfl hf; subst hu
    rw [afterStore_one hat.2.1]
    obtain ⟨t', htau, hgood⟩ := exec_lateEntry (d := ⟨.lse 1, v, 0⟩)
      (t := { PTX.next t with sub := 0 }) hp (by simp [PTX.next, hat.1, Site.pc]) rfl
      hat.2.2.1 hat.2.2.2.1
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1
    exact .inl (.inr ⟨_, t', rfl, htau, hgood⟩)

/-! ### Group D (request & round entry): `q0`, `q1`, `uk`, `nb`, `free` -/

private theorem stepAt_q0 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.q0, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_load_89 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, hrb])
      (afterLoad_err hat.2.1 hat.2.2.1 hrb)
  | ok val =>
    rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine PostL.here
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, hrb, word32, Control.erase]; rfl) ?_ (.inl rfl)
        have hfr : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [8991, 8992],
            (PTX.next (setReg t 1634 (w32 x))).regs r = t.regs r := fun r hr =>
          setReg_regs_ne (by fin_cases hr <;> decide)
        refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc], hat.2.1, hat.2.2.1, hat.2.2.2.1,
          startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
          roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
          tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
          reg_frame (pc := 7953) (r := 8991) hat.2.2.2.2.2.2.2.1 (hfr 8991 (by decide)),
          reg_frame (pc := 7954) (r := 8992) hat.2.2.2.2.2.2.2.2 (hfr 8992 (by decide)),
          by rw [dstRegAt_mem (r := 1634) (by decide)]; simp [PTX.next, setReg, w32]⟩
      · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hrb, word32])

private theorem stepAt_q1 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.q1, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_load_90 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, hrb])
      (afterLoad_err hat.2.1 hat.2.2.1 hrb)
  | ok val =>
    rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        have hfr0 : ∀ r, r ≠ 5958 → (PTX.next (setReg t 5958 (.bits 32 x))).regs r = t.regs r :=
          fun r hr => setReg_regs_ne hr
        have hpc : (PTX.next (setReg t 5958 (.bits 32 x))).pc = 7957 := by
          simp [PTX.next, setReg, hat.1, Site.pc]
        have hsub : (PTX.next (setReg t 5958 (.bits 32 x))).sub = 0 := hat.2.1
        have hacc : (PTX.next (setReg t 5958 (.bits 32 x))).acc = [] := hat.2.2.1
        have hflt : (PTX.next (setReg t 5958 (.bits 32 x))).fault = none := hat.2.2.2.1
        have h5958 : (PTX.next (setReg t 5958 (.bits 32 x))).regs 5958 = some (w32 x) := by
          simp [PTX.next, setReg]
        generalize PTX.next (setReg t 5958 (.bits 32 x)) = t1 at hfr0 hpc hsub hacc hflt h5958 ⊢
        have h1634 : t1.regs 1634 = some (w32 v.sc.c0) :=
          (hfr0 _ (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2)
        have h7503 : t1.regs 7503 = some (b64 p.usedKBase) := (hfr0 _ (by decide)).trans
          (rStart_eq.2.2.2.2.2.2.2.2.2.1 ▸ hat.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)
        have h8991 : t1.regs 8991 = some (wideS (chosen v.sc)) :=
          (hfr0 _ (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.1)
        refine PostL.lands (path := Paths6.path_entry_891)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, hrb, word32, Control.erase]; rfl)
          Paths6.path_entry_891_ok ?_
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_891, hpc, hflt, h5958, h1634, h7503, h8991, b64, w32]
        · refine ⟨rfl, hsub, hacc, rfl,
            startRegs_frame hat.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (hfr0 r (by fin_cases hr <;> decide))),
            roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (hfr0 r (by fin_cases hr <;> decide))),
            tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
              (toRegsOver_of_fresh (List.all_eq_true.mp
                (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
                (hfr0 r (by fin_cases hr <;> decide))),
            reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.2.2 (by
              simp only [PTX.V5.Tactics.reduceToRegsOver]
              exact hfr0 1634 (by decide)),
            by rw [dstRegAt_mem (r := 1635) (by decide)]
               simp [w32, sub32, r32, truncBits],
            by rw [dstRegAt_mem (r := 8993) (by decide)]
               simp only [PTX.V5.Tactics.reduceToRegsOver, addrS,
                 PTX.V5.Core.truncBits_idem, Nat.reduceMul]⟩
      · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hrb, word32])

private def w5_ukK : List Nat := kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5959]

private theorem w5_uk_p1 {L : Launch} {g : Nat} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 5959 = some (w32 x)) :
    ∃ m1, execPath Assumptions.all L g (Paths6.path_entry_892.take 10)
      ⟨7960, regs, cf, 0, [], none⟩ = some ⟨7970, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      toRegsOver m1 regs 5966 = some (w32 (ceil128 x)) ∧
      (∀ r ∈ w5_ukK, toRegsOver m1 regs r = regs r) := by
  have hregs : (⟨7960, regs, cf, 0, [], none⟩ : TState) =
      ⟨7960, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.take]
    pcc_corr [hx]
  · simp only [toRegsOver_cons,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      PTX.V5.Core.truncBits_idem, PTX.compare, BitVec.ofInt_ofNat,
      ge_iff_le, gt_iff_lt,
      ceil128, add32, shru, shrs, sel, scmpi, scmp, andi, r32, i32, w32]
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem w5_uk_p2 {L : Launch} {g : Nat} {x r c : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 5959 = some (w32 x)) (hr : regs 7276 = some (w32 r))
    (hc : regs 1635 = some (w32 c)) :
    ∃ m2, execPath Assumptions.all L g ((Paths6.path_entry_892.drop 10).take 4)
      ⟨7970, regs, cf, 0, [], none⟩ = some ⟨7974, toRegsOver m2 regs, cf, 0, [], none⟩ ∧
      toRegsOver m2 regs 5967 = some (w32 (shl r 8)) ∧
      toRegsOver m2 regs 5970 = some (w32 (addi (sub32 (add32 (shl r 8) x) c) 256)) ∧
      (∀ r ∈ w5_ukK ++ [5966], toRegsOver m2 regs r = regs r) := by
  have hregs : (⟨7970, regs, cf, 0, [], none⟩ : TState) =
      ⟨7970, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.drop, List.take]
    pcc_corr [hx, hr, hc]
  · simp only [toRegsOver_cons,
      beq_self_eq_true, ↓reduceIte,
      BitVec.ofInt_ofNat,
      ge_iff_le,
      shl, r32,
      i32, w32]
  · simp only [toRegsOver_cons,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      PTX.V5.Core.truncBits_idem, BitVec.ofInt_ofNat,
      ge_iff_le,
      add32, sub32, addi, shl, r32,
      i32, w32]
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem w5_uk_p4 {L : Launch} {g : Nat} {a b : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (ha : regs 5966 = some (w32 a)) (hb : regs 5977 = some (w32 b)) :
    ∃ m4, execPath Assumptions.all L g (Paths6.path_entry_892.drop 24)
      ⟨7984, regs, cf, 0, [], none⟩ = some ⟨7985, toRegsOver m4 regs, cf, 0, [], none⟩ ∧
      toRegsOver m4 regs 1636 = some (w32 (min32 a b)) ∧
      (∀ r ∈ w5_ukK ++ [5967], toRegsOver m4 regs r = regs r) := by
  have hregs : (⟨7984, regs, cf, 0, [], none⟩ : TState) =
      ⟨7984, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.drop]
    pcc_corr [ha, hb]
  · simp only [toRegsOver_cons,
      beq_self_eq_true, ↓reduceIte,
      PTX.compare,


      min32, r32,
      w32]
    try rfl
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem w5_uk_p3 {L : Launch} {g : Nat} {x : BitVec 64}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hx : regs 5970 = some (w32 x)) :
    ∃ m1, execPath Assumptions.all L g ((Paths6.path_entry_892.drop 14).take 10)
      ⟨7974, regs, cf, 0, [], none⟩ = some ⟨7984, toRegsOver m1 regs, cf, 0, [], none⟩ ∧
      toRegsOver m1 regs 5977 = some (w32 (ceil128 x)) ∧
      (∀ r ∈ w5_ukK ++ [5966, 5967], toRegsOver m1 regs r = regs r) := by
  have hregs : (⟨7974, regs, cf, 0, [], none⟩ : TState) =
      ⟨7974, toRegsOver [] regs, cf, 0, [], none⟩ := rfl
  rw [hregs]
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · dsimp only [Paths6.path_entry_892, List.drop, List.take]
    pcc_corr [hx]
  · simp only [toRegsOver_cons,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      PTX.V5.Core.truncBits_idem, PTX.compare, BitVec.ofInt_ofNat,
      ge_iff_le, gt_iff_lt,
      ceil128, add32, shru, shrs, sel, scmpi, scmp, andi, r32, i32, w32]
  · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
      (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)

private theorem stepAt_uk {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.uk, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_load_91 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨acc, bs, rfl, rfl⟩ := fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
  cases hrb : rebuild 3 bs with
  | error f =>
    exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, hrb])
      (afterLoad_err hat.2.1 hat.2.2.1 hrb)
  | ok val =>
    rw [afterLoad_ok hat.2.1 hat.2.2.1 hrb]
    cases val with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        have hfr : ∀ r, r ≠ 5959 → (PTX.next (setReg t 5959 (.bits 32 x))).regs r = t.regs r :=
          fun r hr => setReg_regs_ne hr
        have hpc : (PTX.next (setReg t 5959 (.bits 32 x))).pc = 7960 := by
          simp [PTX.next, setReg, hat.1, Site.pc]
        have hsub : (PTX.next (setReg t 5959 (.bits 32 x))).sub = 0 := hat.2.1
        have hacc : (PTX.next (setReg t 5959 (.bits 32 x))).acc = [] := hat.2.2.1
        have hflt : (PTX.next (setReg t 5959 (.bits 32 x))).fault = none := hat.2.2.2.1
        have h5959 : (PTX.next (setReg t 5959 (.bits 32 x))).regs 5959 = some (w32 x) := by
          simp [PTX.next, setReg]
        generalize PTX.next (setReg t 5959 (.bits 32 x)) = t1 at hfr hpc hsub hacc hflt h5959 ⊢
        obtain ⟨pc1, regs, cf, sub1, acc1, fault1⟩ := t1
        simp only at hpc hsub hacc hflt h5959 hfr; subst hpc hsub hacc hflt
        have h7276 : regs 7276 = some (w32 (rowOff p L g v.sc)) := (hfr _ (by decide)).trans
          (reg_of_dst (pc := 7929) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)
        have h1635 : regs 1635 = some (w32 (sub32 v.sc.c1 v.sc.c0)) :=
          (hfr _ (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.1)
        obtain ⟨m1, hx1, hc1, hf1⟩ := w5_uk_p1 (L := L) (g := g) (cf := cf) h5959
        obtain ⟨m2, hx2, h5967, h5970, hf2⟩ := w5_uk_p2 (L := L) (g := g) (cf := cf)
          ((hf1 5959 (by decide)).trans h5959) ((hf1 7276 (by decide)).trans h7276)
          ((hf1 1635 (by decide)).trans h1635)
        obtain ⟨m3, hx3, hc3, hf3⟩ := w5_uk_p3 (L := L) (g := g) (cf := cf) h5970
        obtain ⟨m4, hx4, hmin, hf4⟩ := w5_uk_p4 (L := L) (g := g) (cf := cf)
          ((hf3 5966 (by decide)).trans ((hf2 5966 (by decide)).trans hc1)) hc3
        have hsplit : Paths6.path_entry_892 = Paths6.path_entry_892.take 10 ++
            ((Paths6.path_entry_892.drop 10).take 4 ++
              ((Paths6.path_entry_892.drop 14).take 10 ++ Paths6.path_entry_892.drop 24)) := by
          rfl
        have hK : ∀ r ∈ w5_ukK,
            toRegsOver m4 (toRegsOver m3 (toRegsOver m2 (toRegsOver m1 regs))) r = regs r :=
          fun r hr => (hf4 r (List.mem_append_left _ hr)).trans
            ((hf3 r (List.mem_append_left _ hr)).trans
              ((hf2 r (List.mem_append_left _ hr)).trans (hf1 r hr)))
        refine PostL.lands (path := Paths6.path_entry_892)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, hrb, word32, D.mk', Control.erase]; rfl)
          Paths6.path_entry_892_ok ?_
        refine ⟨_, by rw [hsplit, execPath_append, hx1, Option.bind_some, execPath_append, hx2,
          Option.bind_some, execPath_append, hx3, Option.bind_some, hx4], ?_, .inl rfl⟩
        refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hat.2.2.2.2.1 (fun r hr =>
              (hK r (by fin_cases hr <;> decide)).trans (hfr r (by fin_cases hr <;> decide))),
            roleLane_frame hat.2.2.2.2.2.1 (fun r hr =>
              (hK r (by fin_cases hr <;> decide)).trans (hfr r (by fin_cases hr <;> decide))),
            tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr =>
              (hK r (by fin_cases hr <;> decide)).trans (hfr r (by fin_cases hr <;> decide))),
            reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1
              ((hK 1634 (by decide)).trans (hfr 1634 (by decide))),
            reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1
              ((hK 1635 (by decide)).trans (hfr 1635 (by decide))),
            by rw [dstRegAt_mem (r := 1636) (by decide)]; exact hmin,
            by rw [dstRegAt_mem (r := 5967) (by decide)]
               exact (hf4 5967 (by decide)).trans ((hf3 5967 (by decide)).trans h5967)⟩
      · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, hrb, word32, hbw])
    | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hrb, word32])

private theorem stepAt_free {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.free, v, k⟩ := by
  refine stepAtL_of_post Shard6.code_mbarArrive_20 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hu := fires_mbarArrive_cont hf; subst hu
  refine PostL.here (d' := (⟨.nb 1, v, 0⟩ : Control.D)) rfl ?_ (.inl rfl)
  have hfr : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
      (PTX.next (mbarStateDest t (some 8994))).regs r = t.regs r := fun r hr =>
    mbarStateDest_regs_ne (some 8994) (fun d hd => by cases hd; fin_cases hr <;> decide)
  exact ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc],
    hat.2.1, hat.2.2.1, hat.2.2.2.1,
    startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
    roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
    tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr r (by fin_cases hr <;> decide)),
    reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (hfr 1634 (by decide)),
    reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (hfr 1635 (by decide)),
    reg_frame (pc := 7984) (r := 1636) hat.2.2.2.2.2.2.2.2.2.1 (hfr 1636 (by decide)),
    reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2.1 (hfr 5967 (by decide))⟩

private theorem w5_exec895 {L : Launch} {g : Nat} {t : TState} {b : BitVec 64}
    (hpc : t.pc = 7991) (hflt : t.fault = none)
    (h1629 : t.regs 1629 = some (w32 (tm0 L g))) (h1636 : t.regs 1636 = some (w32 b)) :
    ∃ t', execPath Assumptions.all L g Paths6.path_entry_895 t = some t' ∧
      t'.pc = 8006 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      RoundRegs L g (neg32 b) t' ∧
      ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
        t'.regs r = t.regs r := by
  obtain ⟨x, hx⟩ : ∃ x, tm0 L g = x := ⟨_, rfl⟩
  rw [hx] at h1629
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_895, hpc, hflt, h1629, h1636, w32, i32, r32, addi, neg32,
      truncBits]
  · rfl
  · rfl
  · rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstRegAt_mem (r := 1637) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1638) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1639) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1640) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1641) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1642) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1643) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1644) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1645) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1646) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1647) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1648) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1649) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 1650) (by decide), hx]; simp [w32, addi, i32, r32, truncBits]
    · rw [dstRegAt_mem (r := 7278) (by decide)]; simp [w32, neg32, r32, truncBits]
  · over_fresh

private theorem stepAt_nb {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (i : Fin 2) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.nb i, v, k⟩ := by
  fin_cases i
  · refine stepAtL_of_post Shard6.code_bar_15 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_barSyncN_cont hf; subst hu
    refine PostL.lands (path := Paths6.path_entry_893) rfl Paths6.path_entry_893_ok ?_
    have hpc : (PTX.next t).pc = 7986 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · pcc_corr [Paths6.path_entry_893, hpc, hflt, w32, i32]
    · exact ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        tileRegs_frame hat.2.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7984) (r := 1636) hat.2.2.2.2.2.2.2.2.2.1 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (by
          simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl),
        by rw [dstRegAt_mem (r := 5978) (by decide)]
           simp [w32, i32, corr_trunc32_ofNat]⟩
  · refine stepAtL_of_post Shard6.code_bar_16 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have hu := fires_barSyncN_cont hf; subst hu
    have hpc : (PTX.next t).pc = 7989 := by simp [PTX.next, hat.1, Site.pc]
    have hflt : (PTX.next t).fault = none := hat.2.2.2.1
    have hblk : (PTX.next t).regs 1636 = some (w32 (blocks p L g v.scheduler)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.1
    by_cases hlt : scmpi .lt .s (blocks p L g v.scheduler) 2 = true
    · refine PostL.lands (path := Paths6.path_entry_894 ++ Paths6.path_entry_919)
        (d' := (⟨.farr0, v, 0⟩ : Control.D))
        (by simp only [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          enterRounds, D.ite, hlt]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_894_ok Paths6.path_entry_919_ok) ?_
      have h894 : ∃ t1, execPath Assumptions.all L g Paths6.path_entry_894 (PTX.next t) = some t1 ∧
          t1.pc = 8447 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967], t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_894, hpc, hflt, hblk, scmpi, w32, r32, i32, truncBits, hlt]
        · rfl
        · exact hat.2.1
        · exact hat.2.2.1
        · rfl
        · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)
      obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1⟩ := h894
      have htid1 : t1.regs 1612 = some (w32 (tidW L g)) := by
        rw [hfr1 1612 (by decide)]; exact reg_of_dst hat.2.2.2.2.2.1.1.1
      have hst01 : t1.regs 1630 = some (w32 (stg0 L g)) := by
        rw [hfr1 1630 (by decide)]
        exact reg_of_dst (pc := 7945) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
      have hst11 : t1.regs 1631 = some (w32 (stg1 L g)) := by
        rw [hfr1 1631 (by decide)]
        exact reg_of_dst (pc := 7946) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1
      have hod1 : t1.regs 1632 = some (w32 (andi (tidW L g) 1)) := by
        rw [hfr1 1632 (by decide)]
        exact reg_of_dst (pc := 7947) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨t2, hx2, hpc2, hsub2, hacc2, hf2, hfc2, hfr2⟩ :=
        exec_path919 hp hpc1 hf1 htid1 hst01 hst11 hod1
      refine ⟨t2, by rw [execPath_append, hx1, Option.bind_some, hx2], ?_, .inl rfl⟩
      have hfr12 : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 5967],
          t2.regs r = t.regs r := fun r hr => (hfr2 r hr).trans (hfr1 r hr)
      exact ⟨hpc2, hsub2.trans hsub1, hacc2.trans hacc1, hf2,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        hfc2,
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (hfr12 1634 (by decide)),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (hfr12 1635 (by decide)),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (hfr12 5967 (by decide)),
        fun h => by rcases h with h | h | h | h | h | h | h <;> cases h⟩
    · have hlt' : scmpi .lt .s (blocks p L g v.scheduler) 2 = false := by
        cases h : scmpi .lt .s (blocks p L g v.scheduler) 2 <;> simp_all
      refine PostL.lands (path := Paths6.path_entry_894 ++ Paths6.path_entry_895)
        (d' := (⟨.rbar 0, { v with trip := neg32 (blocks p L g v.scheduler) }, 0⟩ : Control.D))
        (by simp only [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          enterRounds, D.ite, hlt']; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_894_ok Paths6.path_entry_895_ok) ?_
      have h894 : ∃ t1, execPath Assumptions.all L g Paths6.path_entry_894 (PTX.next t) = some t1 ∧
          t1.pc = 7991 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
            t1.regs r = t.regs r := by
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · pcc_corr [Paths6.path_entry_894, hpc, hflt, hblk, scmpi, w32, r32, i32, truncBits,
            hlt']
        · rfl
        · simp
        · simp
        · rfl
        · exact fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp
            (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)
      obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1⟩ := h894
      have h1629 : t1.regs 1629 = some (w32 (tm0 L g)) := (hfr1 1629 (by decide)).trans
        (reg_of_dst (pc := 7940) hat.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1)
      have h1636 : t1.regs 1636 = some (w32 (blocks p L g v.scheduler)) :=
        (hfr1 1636 (by decide)).trans (reg_of_dst hat.2.2.2.2.2.2.2.2.2.1)
      obtain ⟨t2, hx2, hpc2, hsub2, hacc2, hf2, hrr2, hfr2⟩ := w5_exec895 hpc1 hf1 h1629 h1636
      refine ⟨t2, by rw [execPath_append, hx1, Option.bind_some, hx2], ?_, .inl rfl⟩
      have hfr12 : ∀ r ∈ kStart ++ kRoleLane ++ kTile ++ [1634, 1635, 1636, 5967],
          t2.regs r = t.regs r := fun r hr => (hfr2 r hr).trans (hfr1 r hr)
      exact ⟨hpc2, hsub2.trans hsub1, hacc2.trans hacc1, hf2,
        startRegs_frame hat.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        roleLane_frame hat.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        tileRegs_frame hat.2.2.2.2.2.2.1 (fun r hr => hfr12 r (by fin_cases hr <;> decide)),
        hrr2,
        reg_frame (pc := 7955) (r := 1634) hat.2.2.2.2.2.2.2.1 (hfr12 1634 (by decide)),
        reg_frame (pc := 7957) (r := 1635) hat.2.2.2.2.2.2.2.2.1 (hfr12 1635 (by decide)),
        reg_frame (pc := 7970) (r := 5967) hat.2.2.2.2.2.2.2.2.2.2 (hfr12 5967 (by decide))⟩

/-! ### Group D (scheduler scan): `word`, `vote`, `pre`, `tiles` -/

private theorem w6_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem w6_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem w6_fires_load32_cont {L : Launch} {g pc d r bw : Nat} {off : Int}
    {a : MemAccess} {t u : TState} {e : Event} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u))
    (hsub : t.sub = 0) (hacc : t.acc = []) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    ∃ acc bs, e.kind = .rd acc bs ∧
      (match rebuild 3 bs with
       | .ok v => u = PTX.next (setReg t d v)
       | .error f => u = { t with fault := some f }) := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [w6_if_pos hal] at hf
    simp only [Fires] at hf
    cases hf.2
  · rw [w6_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, hu⟩ := hf
    refine ⟨_, bs, by rw [he], ?_⟩
    cases hrb : rebuild 3 bs with
    | ok v =>
      simp only [afterLoad, hrb, hsub, hacc, List.nil_append, List.length_singleton,
        Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, setRegs, setReg, Option.some.injEq] at hu
      rcases t with ⟨tpc, tregs, tcf, tsub, tacc, tflt⟩
      simp only at hsub hacc hu ⊢; subst hsub; subst hacc; exact hu
    | error f =>
      simp only [afterLoad, hrb, Option.some.injEq] at hu
      exact hu

private theorem w6_nsr {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := setReg_regs_ne h

private theorem w6_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem stepAt_word {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (_hp : Pre p L m) (sc : Epilogue.Scan) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.word sc, v, k⟩ := by
  cases sc with
  | first =>
    refine stepAtL_of_post Shard6.code_load_87 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_87] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 8988 = some (addrU p.cuQBase (laneW L g)) :=
      reg_of_dst hat.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.here
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl) ?_ (.inl rfl)
          refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, hat.2.2.1, hat.2.2.2.1,
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            roleLane_frame hat.2.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            reg_frame (pc := 7745) (r := 7277) hat.2.2.2.2.2.2.1 (w6_nsr (by decide)),
            by rw [dstRegAt_mem (r := 7267) (by decide)]; simp [PTX.next, setReg, w32]⟩
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])
  | loop =>
    refine stepAtL_of_post Shard6.code_load_88 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_88] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 8990 = some (addrS p.cuQBase (reqOf L g v.sc.grp)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.lands (path := Paths6.path_entry_871)
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl)
            Paths6.path_entry_871_ok ?_
          have hpc : (PTX.next (setReg t 7269 (w32 x))).pc = 7822 := by
            simp [PTX.next, setReg, hat.1, Site.pc]
          have hflt : (PTX.next (setReg t 7269 (w32 x))).fault = none := hat.2.2.2.1
          have hlane : (PTX.next (setReg t 7269 (w32 x))).regs 1616 = some (w32 (laneW L g)) := by
            rw [PTX.next, setReg_regs_ne (by decide)]; exact reg_of_dst hat.2.2.2.2.2.1.2.2
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · have htpc : t.pc = 7821 := hat.1
            have hl : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hat.2.2.2.2.2.1.2.2
            rw [w6_execPath_next_setReg hat.2.2.2.1]
            pcc_corr [Paths6.path_entry_871, htpc, hl, w32, r32, i32, truncBits]
          · have hsr := hat.2.2.2.2.2.2
            refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (by over_fresh),
              roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
              reg_frame (pc := 7745) (r := 7277) hsr.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7768) (r := 685) hsr.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7780) (r := 7142) hsr.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7803) (r := 1618) hsr.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7807) (r := 1619) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7815) (r := 1621) hsr.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7809) (r := 7268) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7812) (r := 7273) hsr.2.2.2.2.2.2.2.1
                (toRegsOver_of_fresh rfl), ?_, ?_⟩
            · rw [dstRegAt_mem (r := 697) (by decide)]
              simp [scmpi, laneW, r32, i32,
                truncBits, corr_mod32_mod64_lit, PTX.compare]
            · rw [dstRegAt_mem (r := 7269) (by decide)]
              simp [w32]
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])
  | second =>
    refine stepAtL_of_post Shard6.code_load_98 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_98] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 9531 = some (addrU p.cuQBase (laneW L g)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.here
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl) ?_ (.inl rfl)
          have hsr := hat.2.2.2.2.2.2
          refine ⟨by simp [PTX.next, setReg, hat.1, Site.pc],
            hat.2.1, hat.2.2.1, hat.2.2.2.1,
            startRegs_frame hat.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            roleLane_frame hat.2.2.2.2.2.1
              (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
            reg_frame (pc := 7768) (r := 685) hsr.1 (w6_nsr (by decide)),
            reg_frame (pc := 7803) (r := 1618) hsr.2.1 (w6_nsr (by decide)),
            reg_frame (pc := 7948) (r := 7131) hsr.2.2.1 (w6_nsr (by decide)),
            reg_frame (pc := 9083) (r := 7153) hsr.2.2.2.1 (w6_nsr (by decide)),
            by rw [dstRegAt_mem (r := 7279) (by decide)]; simp [PTX.next, setReg, w32]⟩
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])
  | loop2 =>
    refine stepAtL_of_post Shard6.code_load_99 rfl rfl ?_
    intro t e u hat hi hf
    dsimp only [Shard6.instr_load_99] at hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    have haddr : t.regs 9533 = some (addrS p.cuQBase (reqOf L g v.sc.grp)) :=
      reg_of_dst hat.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, bs, he, hcont⟩ := w6_fires_load32_cont hf hat.2.1 hat.2.2.1 haddr
    cases hrb : rebuild 3 bs with
    | error f =>
      rw [hrb] at hcont
      exact PostL.fault (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, he, hrb]) (by rw [hcont])
    | ok val =>
      rw [hrb] at hcont; subst hcont
      cases val with
      | bits bw x =>
        by_cases hbw : bw = 32
        · subst hbw
          refine PostL.lands (path := Paths6.path_entry_1075)
            (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
              Control.V.scheduler, he, hrb, word32, Control.erase]; rfl)
            Paths6.path_entry_1075_ok ?_
          apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
          · have htpc : t.pc = 9144 := hat.1
            have hl : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hat.2.2.2.2.2.1.2.2
            rw [w6_execPath_next_setReg hat.2.2.2.1]
            pcc_corr [Paths6.path_entry_1075, htpc, hl, w32, r32, i32, truncBits]
          · have hsr := hat.2.2.2.2.2.2
            refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
          startRegs_frame hat.2.2.2.2.1 (by over_fresh),
              roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
              reg_frame (pc := 7803) (r := 1618) hsr.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 7948) (r := 7131) hsr.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9083) (r := 7153) hsr.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9104) (r := 7143) hsr.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9130) (r := 1658) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9138) (r := 1660) hsr.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9132) (r := 7280) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
              reg_frame (pc := 9135) (r := 7285) hsr.2.2.2.2.2.2.2.1
                (toRegsOver_of_fresh rfl), ?_, ?_⟩
            · rw [dstRegAt_mem (r := 756) (by decide)]
              simp [scmpi, laneW, r32, i32,
                truncBits, corr_mod32_mod64_lit, PTX.compare]
            · rw [dstRegAt_mem (r := 7281) (by decide)]
              simp [w32]
        · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, he, hrb, word32, hbw])
      | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
          Control.D.scheduler, Control.V.scheduler, he, hrb, word32])

private theorem w6_mod (x : BitVec 64) :
    x.toNat % 4294967296 % 18446744073709551616 = (truncBits 32 x).toNat := by
  rw [truncBits_toNat]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toNat (show 4294967296 > 0 by decide); omega)

local macro "w6_look" : tactic => `(tactic| (
  dsimp only
  simp only [toRegsOver_cons_self, toRegsOver_cons_of_ne, Nat.reduceBEq, w6_mod]))

private theorem w6_vote_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.vote false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_vote_8 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
  have htpc : t.pc = 7873 := hat.1
  have hsr := hat.2.2.2.2.2.2
  have hgx : t.regs 7273 = some (w32 v.sc.gx) := reg_of_dst hsr.2.2.2.2.2.1
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true
  · refine PostL.lands (path := Paths6.path_entry_884 ++ Paths6.path_entry_887)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0, Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_884_ok Paths6.path_entry_887_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_884, Paths6.path_entry_887, htpc, hgx, hp19, hp22,
        popc, scmpi, w32, r32, i32, truncBits, h0, BitVec.ofNat_toNat]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7768) (r := 685) hsr.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7780) (r := 7142) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7803) (r := 1618) hsr.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7870) (r := 1623) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7767) (r := 7270) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1624) (by decide)]
        w6_look
      · rw [dstRegAt_mem (r := 7277) (by decide)]
        w6_look
        refine (congrArg (fun z : BitVec 64 => some (Value.bits 32
          (BitVec.ofNat 64 (z.toNat % 4294967296)))) (BitVec.add_comm _ _)).trans ?_
        rfl
      · rw [dstRegAt_mem (r := 7275) (by decide)]
        simp [w32, i32, truncBits]
      · rw [dstRegAt_mem (r := 7152) (by decide)]
        simp [paramW, w32, truncBits]
      · rw [dstRegAt_mem (r := 7158) (by decide)]
        simp [paramW, w32, truncBits]
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by
      cases h : scmpi .eq .b (BitVec.setWidth 64 bal) 0 <;> simp_all
    refine PostL.lands (path := Paths6.path_entry_884 ++ Paths6.path_entry_885)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0', D.mk', Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_884_ok Paths6.path_entry_885_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_884, Paths6.path_entry_885, htpc, hgx,
        popc, scmpi, w32, r32, i32, truncBits, h0', BitVec.ofNat_toNat]
    · refine ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7768) (r := 685) hsr.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7780) (r := 7142) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7803) (r := 1618) hsr.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7870) (r := 1623) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7767) (r := 7270) hsr.2.2.2.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 7800) (r := 7271) hsr.2.2.2.2.2.2.2 (toRegsOver_of_fresh rfl),
        ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1624) (by decide)]
        w6_look
      · rw [dstRegAt_mem (r := 5914) (by decide)]
        w6_look
        rfl
      · rw [dstRegAt_mem (r := 7277) (by decide)]
        w6_look
        refine (congrArg (fun z : BitVec 64 => some (Value.bits 32
          (BitVec.ofNat 64 (z.toNat % 4294967296)))) (BitVec.add_comm _ _)).trans ?_
        rfl

private theorem w6_vote_true {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.vote true, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_vote_11 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨pred, bal, rfl, rfl⟩ := fires_ballot_cont hb32 hf
  have htpc : t.pc = 9194 := hat.1
  have hsr := hat.2.2.2.2.2.2
  by_cases h0 : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = true
  · refine PostL.lands (path := Paths6.path_entry_1088)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0, Control.erase]; rfl)
      Paths6.path_entry_1088_ok ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_1088, htpc, popc, scmpi, w32, r32, i32, truncBits, h0,
        BitVec.ofNat_toNat]
    · refine ⟨rfl, hat.2.1, hat.2.2.1, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7948) (r := 7131) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 9092) (r := 7282) hsr.2.2.2.1 (toRegsOver_of_fresh rfl), ?_,
        reg_frame (pc := 9188) (r := 7287) hsr.2.2.2.2.2 (toRegsOver_of_fresh rfl)⟩
      rw [dstRegAt_mem (r := 1662) (by decide)]
      w6_look
  · have h0' : scmpi .eq .b (BitVec.setWidth 64 bal) 0 = false := by
      cases h : scmpi .eq .b (BitVec.setWidth 64 bal) 0 <;> simp_all
    refine PostL.lands (path := Paths6.path_entry_1088 ++ Paths6.path_entry_1089)
      (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
        Control.V.scheduler, D.ite, h0', D.mk', Control.erase]; rfl)
      (Step.checkCodeTable_append Paths6.path_entry_1088_ok Paths6.path_entry_1089_ok) ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · rw [w6_execPath_next_setReg hat.2.2.2.1]
      pcc_corr [Paths6.path_entry_1088, Paths6.path_entry_1089, htpc,
        popc, scmpi, w32, r32, i32, truncBits, h0', BitVec.ofNat_toNat]
    · refine ⟨rfl, rfl, rfl, rfl,
        startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hat.2.2.2.2.2.1 (by over_fresh),
        reg_frame (pc := 7948) (r := 7131) hsr.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 9092) (r := 7282) hsr.2.2.2.1 (toRegsOver_of_fresh rfl),
        reg_frame (pc := 9124) (r := 7283) hsr.2.2.2.2.1 (toRegsOver_of_fresh rfl), ?_, ?_,
        reg_frame (pc := 9188) (r := 7287) hsr.2.2.2.2.2 (toRegsOver_of_fresh rfl)⟩
      · rw [dstRegAt_mem (r := 1662) (by decide)]
        w6_look
      · rw [dstRegAt_mem (r := 7128) (by decide)]
        w6_look
        rfl

private theorem stepAt_vote {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.vote late, v, k⟩ := by
  cases late
  · exact w6_vote_false hp v k
  · exact w6_vote_true hp v k

private theorem w10_nsr {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := setReg_regs_ne h

private theorem w10_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

private theorem w10_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem w10_readBits_reg {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : ∃ bv, readBits L g t 32 (.reg r) = .ok bv :=
  ⟨_, by simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]; rfl⟩

private theorem w10_readValue {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readValue L g t 32 (.reg r) = .ok (w32 x) := by
  simp [readValue, readReg, h, pure, Except.pure]

local macro "w10_fresh" : term =>
  `(toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide))

private theorem w10_pre_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.pre false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp19 := param19_eq hp
  have hp22 := param22_eq hp
  refine stepAtL_of_post Shard6.code_shfl_352 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h685, h7142, h1618, h1623, h7270, h7271,
    h1624, h5914, h7277⟩ := hat
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 7271) (by decide)] at h7271
  rw [dstRegAt_mem (r := 5914) (by decide)] at h5914
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h5914
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_352
    Shard6.code_shfl_352 w10_mask (by decide) hb32 (w10_readValue h7271) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7880 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      refine PostL.lands (path := Paths6.path_entry_886 ++ Paths6.path_entry_887)
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32, Control.erase]; rfl)
        (Step.checkCodeTable_append Paths6.path_entry_886_ok Paths6.path_entry_887_ok) ?_
      dsimp only [Lands]
      rw [w10_execPath_next_setReg hflt0]
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [Paths6.path_entry_886, Paths6.path_entry_887, hpc, hsub, hacc0, h7142,
          hp19, hp22, w32, r32, i32, truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact reg_frame (r := 685) h685 w10_fresh
        · rw [dstRegAt_mem (r := 7142) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7142
        · exact reg_frame (r := 1618) h1618 w10_fresh
        · exact reg_frame (r := 1623) h1623 w10_fresh
        · exact reg_frame (r := 7270) h7270 w10_fresh
        · exact reg_frame (r := 1624) h1624 w10_fresh
        · exact reg_frame (r := 7277) h7277 w10_fresh
        · rw [dstRegAt_mem (r := 7275) (by decide)]
          simp [mul32, headsW, w32, r32, truncBits]
        · rw [dstRegAt_mem (r := 7152) (by decide)]
          simp [paramW, w32, truncBits]
        · rw [dstRegAt_mem (r := 7158) (by decide)]
          simp [paramW, w32, truncBits]
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w10_tiles_true {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.tiles true, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_369 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h7131, h7282, h1662, h7287⟩ := hat
  rw [dstRegAt_mem (r := 7282) (by decide)] at h7282
  rw [dstRegAt_mem (r := 1662) (by decide)] at h1662
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h1662
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_369
    Shard6.code_shfl_369 w10_mask (by decide) hb32 (w10_readValue h7282) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.here
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl) ?_ (.inl rfl)
      exact ⟨by simp [PTX.next, setReg, hpc0, Site.pc], hsub0, hacc0, hflt0,
        startRegs_frame hst (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
        reg_frame (r := 7131) h7131 (w10_nsr (by decide)),
        (by rw [dstRegAt_mem (r := 7287) (by decide +kernel)] at h7287 ⊢
            rw [w10_nsr (by decide)]; exact h7287)⟩
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler])

private abbrev w10_r27 (x : BitVec 64) : BitVec 64 :=
  let r19 := shl x 8
  let k := paramW 800
  sel (scmp .gt .s (shrs r19 3) k) (sel (scmp .gt .s (shrs r19 4) k)
    (sel (scmp .gt .s (shrs r19 5) k) (sel (scmp .gt .s (shrs r19 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)

private def w10_keep : List Nat :=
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

private abbrev w10_fd (n d q : BitVec 64) : BitVec 64 :=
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

private theorem w10_st3 {L : Launch} {g : Nat} {t : TState}
    {x n2 d2 r37 q ch ba : BitVec 64}
    (hpc : t.pc = 7918) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h5916 : t.regs 5916 = some (w32 x))
    (h5936 : t.regs 5936 = some (w32 n2)) (h5940 : t.regs 5940 = some (w32 d2))
    (h5937 : t.regs 5937 = some (w32 r37)) (h5941 : t.regs 5941 = some (w32 q))
    (h7277 : t.regs 7277 = some (w32 ch)) (h7152 : t.regs 7152 = some (w32 ba)) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_888.drop 33) t = some t1 ∧
      t1.pc = 7932 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 7276 = some (w32 (add32 x (not32 (w10_fd n2 d2 q)))) ∧
      t1.regs 9605 = some (.bits 64 (truncBits 64 (cvtIntBits false .s 64 .s 32
        (truncBits 32 (sub32 (add32 n2 r37) (mul32 (w10_fd n2 d2 q) d2)))))) ∧
      t1.regs 784 = some (.pred (scmp .lt .s ch ba)) ∧
      ∀ r ∈ w10_keep, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_888, hpc, hsub, hacc, h5916, h5936, h5940, h5937, h5941,
      h7277, h7152, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, by over_fresh⟩
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private def w10_keep2 : List Nat := kStart ++ kRoleLane ++ [685, 1618, 7276, 9605]

private theorem w10_st4_lt {p : Params} {L : Launch} {g : Nat} {t : TState} {ch ba : BitVec 64}
    (hpc : t.pc = 7932) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase))
    (h7502 : t.regs 7502 = some (b64 p.cuQBase))
    (h1612 : t.regs 1612 = some (w32 (tidW L g))) (h1613 : t.regs 1613 = some (w32 (rowW L g)))
    (h7277 : t.regs 7277 = some (w32 ch))
    (h784 : t.regs 784 = some (.pred (scmp .lt .s ch ba))) (hlt : scmp .lt .s ch ba = true) :
    ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_889 ++ Paths6.path_entry_890) t =
        some t1 ∧
      t1.pc = 7955 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 7131 = some (sbi L 232) ∧ t1.regs 1625 = some (w32 (nb0W L g)) ∧
      t1.regs 1626 = some (w32 (nb1W L g)) ∧ t1.regs 1627 = some (w32 (statW L g)) ∧
      t1.regs 1628 = some (sbi L 200) ∧ t1.regs 1629 = some (w32 (tm0 L g)) ∧
      t1.regs 1630 = some (w32 (stg0 L g)) ∧ t1.regs 1631 = some (w32 (stg1 L g)) ∧
      t1.regs 1632 = some (w32 (andi (tidW L g) 1)) ∧ t1.regs 1633 = some (w32 (tm1 L g)) ∧
      t1.regs 8991 = some (wideS ch) ∧ t1.regs 8992 = some (addrS p.cuQBase ch) ∧
      ∀ r ∈ w10_keep2, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_889, Paths6.path_entry_890, hpc, hsub, hacc, h1062, h2535,
      h7502, h1612, h1613, h7277, h784, hlt, b32, b64, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by over_fresh⟩
    on_goal 12 => simp [addrS, truncBits]
    all_goals simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private theorem w10_st4_ge {L : Launch} {g : Nat} {t : TState} {ch ba : BitVec 64}
    (hpc : t.pc = 7932) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (h1062 : t.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : t.regs 2535 = some (b32 L.sharedBase))
    (h1612 : t.regs 1612 = some (w32 (tidW L g))) (h1613 : t.regs 1613 = some (w32 (rowW L g)))
    (h784 : t.regs 784 = some (.pred (scmp .lt .s ch ba))) (hlt : scmp .lt .s ch ba = false) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_889 t = some t1 ∧
      t1.pc = 9201 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 7131 = some (sbi L 232) ∧ t1.regs 7287 = some (w32 (i32 1)) ∧
      ∀ r ∈ kStart, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · rw [tstate_eta_none hflt]
    pcc_corr [Paths6.path_entry_889, hpc, hsub, hacc, h1062, h2535, h1612, h1613, h784, hlt,
      b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, by over_fresh⟩
    all_goals simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl

private theorem w10_dst {t : TState} {pc r : Nat} {v : Value} (h : t.regs r = some v)
    (hr : (pc, r) ∈ dstTable := by decide) : t.regs (dstRegAt pc) = some v :=
  (dstRegAt_mem hr).symm ▸ h

private theorem w10_mem : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7277, 7152],
    r ∈ w10_keep ∧ r ≠ 5916 ∧ r ≠ 5930 ∧ r ≠ 5941 := by decide

private theorem w10_mem2 : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618],
    r ∈ w10_keep2 ∧ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7277, 7152] := by decide

private theorem w10_rb {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (r32 x) := by
  simp [readBits, readReg, h, w32, r32, bind, Except.bind, pure, Except.pure]

private theorem w10_tiles_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.tiles false, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_353 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h685, h7142, h1618, h1623, h7270, h1624,
    h7277, h7275, h7152, h7158⟩ := hat
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 1623) (by decide)] at h1623
  rw [dstRegAt_mem (r := 7270) (by decide)] at h7270
  rw [dstRegAt_mem (r := 1624) (by decide)] at h1624
  rw [dstRegAt_mem (r := 7277) (by decide)] at h7277
  rw [dstRegAt_mem (r := 7275) (by decide)] at h7275
  rw [dstRegAt_mem (r := 7152) (by decide)] at h7152
  rw [dstRegAt_mem (r := 7158) (by decide)] at h7158
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h1624
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_353
    Shard6.code_shfl_353 w10_mask (by decide) hb32 (w10_readValue h7270) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpcu : (PTX.next (setReg t 5916 (w32 x))).pc = 7885 := by
        simp [PTX.next, setReg, hpc0, Site.pc]
      obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, h18_1, h28_1, h29_1, hfr1⟩ :=
        w10_st1 (L := L) (g := g) (x := x) hpcu hsub0 hacc0 hflt0 (by simp [PTX.next, setReg])
          ((w10_nsr (by decide)).trans h1618) ((w10_nsr (by decide)).trans h1623)
          ((w10_nsr (by decide)).trans h7275) ((w10_nsr (by decide)).trans h7158)
          ((w10_nsr (by decide)).trans h7142)
      cases hd1 : divOk (coords p L g { v.sc with nt := x }).n1
          (coords p L g { v.sc with nt := x }).d1 with
      | false =>
        obtain ⟨f1, hf1'⟩ := intDiv_of_divOk_false hd1
        exact post_dead_div (by simp [Control.code, Control.succ, Correction.succ,
            Control.D.scheduler, Control.V.scheduler, afterTiles, hd1])
          (execPath_take_ok Paths6.path_entry_888_ok) hx1
          (code_of_checkCodeTable_getElem Paths6.path_entry_888_ok (i := 17) (by decide))
          hpc1 hf1 (by decide) (w10_rb h18_1) (w10_rb h29_1) hf1'
      | true =>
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
        have hx12 : execPath Assumptions.all L g (Paths6.path_entry_888.take 32)
            (PTX.next (setReg t 5916 (w32 x))) = some t2 := by
          have hsp : Paths6.path_entry_888.take 32 = Paths6.path_entry_888.take 17 ++
              [Paths6.path_entry_888[17]] ++ (Paths6.path_entry_888.drop 18).take 14 := by rfl
          rw [hsp, execPath_append, execPath_append, hx1, Option.bind_some, hdiv1,
            Option.bind_some, hx2]
        cases hd2 : divOk (coords p L g { v.sc with nt := x }).n2
            (coords p L g { v.sc with nt := x }).d2 with
        | false =>
          obtain ⟨f2, hf2'⟩ := intDiv_of_divOk_false hd2
          exact post_dead_div (by simp [Control.code, Control.succ, Correction.succ,
              Control.D.scheduler, Control.V.scheduler, afterTiles, hd1, hd2])
            (execPath_take_ok Paths6.path_entry_888_ok) hx12
            (code_of_checkCodeTable_getElem Paths6.path_entry_888_ok (i := 32) (by decide))
            hpc2 hf2 (by decide) (w10_rb h36_2) (w10_rb h40_2) hf2'
        | true =>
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
          have hpcu2 : (PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g
              { v.sc with nt := x }).n2 (coords p L g { v.sc with nt := x }).d2)))).pc =
                7918 := by
            simp [PTX.next, setReg, hpc2]
          have hk2 : ∀ r ∈ w10_keep, r ≠ 5930 → r ≠ 5941 →
              (PTX.next (setReg t2 5941 (w32 (sdiv (coords p L g { v.sc with nt := x }).n2
                (coords p L g { v.sc with nt := x }).d2)))).regs r =
              (PTX.next (setReg t 5916 (w32 x))).regs r := fun r hr h1 h2 =>
            (w10_nsr h2).trans ((hfr2 r hr).trans ((w10_nsr h1).trans (hfr1 r hr)))
          obtain ⟨t3, hx3, hpc3, hsub3, hacc3, hf3, h7276_3, h9605_3, h784_3, hfr3⟩ :=
            w10_st3 (L := L) (g := g) (x := x) hpcu2 hsub2 hacc2 hf2
              ((hk2 5916 (by decide) (by decide) (by decide)).trans
                (by simp only [PTX.next, setReg, Function.update_self]))
              ((w10_nsr (by decide)).trans h36_2) ((w10_nsr (by decide)).trans h40_2)
              ((w10_nsr (by decide)).trans h37_2)
              (by simp only [PTX.next, setReg, Function.update_self]; rfl)
              ((hk2 7277 (by decide) (by decide) (by decide)).trans
                ((w10_nsr (by decide)).trans h7277))
              ((hk2 7152 (by decide) (by decide) (by decide)).trans
                ((w10_nsr (by decide)).trans h7152))
          have hT : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7277, 7152],
              t3.regs r = t.regs r := fun r hr =>
            have ⟨hk, h1, h2, h3⟩ := w10_mem r hr
            (hfr3 r hk).trans ((hk2 r hk h2 h3).trans (w10_nsr h1))
          have hx888 : execPath Assumptions.all L g Paths6.path_entry_888
              (PTX.next (setReg t 5916 (w32 x))) = some t3 := by
            have hsp : Paths6.path_entry_888 = Paths6.path_entry_888.take 32 ++
                [Paths6.path_entry_888[32]] ++ Paths6.path_entry_888.drop 33 := by rfl
            rw [hsp, execPath_append, execPath_append, hx12, Option.bind_some, hdiv2,
              Option.bind_some, hx3]
          have h1062 : t3.regs 1062 = some (b32 (g % L.block / 32)) :=
            (hT 1062 (by decide)).trans (rStart_eq.1 ▸ hst.1)
          have h2535 : t3.regs 2535 = some (b32 L.sharedBase) :=
            (hT 2535 (by decide)).trans (rStart_eq.2.2.2.1 ▸ hst.2.2.2.1)
          have h1612 : t3.regs 1612 = some (w32 (tidW L g)) :=
            (hT 1612 (by decide)).trans (reg_of_dst hrl.1.1)
          have h1613 : t3.regs 1613 = some (w32 (rowW L g)) :=
            (hT 1613 (by decide)).trans (reg_of_dst hrl.1.2.1)
          cases hlt : scmp .lt .s (chosen v.sc) (paramW p.batch) with
          | true =>
            have h7502 : t3.regs 7502 = some (b64 p.cuQBase) :=
              (hT 7502 (by decide)).trans
                (rStart_eq.2.2.2.2.2.2.2.2.1 ▸ hst.2.2.2.2.2.2.2.2.1)
            obtain ⟨t4, hx4, hpc4, hsub4, hacc4, hf4, h7131, h1625, h1626, h1627, h1628, h1629,
              h1630, h1631, h1632, h1633, h8991, h8992, hfr4⟩ :=
              w10_st4_lt (p := p) hpc3 hsub3 hacc3 hf3 h1062 h2535 h7502 h1612 h1613
                ((hT 7277 (by decide)).trans h7277) h784_3 hlt
            have hT4 : ∀ r ∈ kStart ++ kRoleLane ++ [685, 1618], t4.regs r = t.regs r :=
              fun r hr => have ⟨h1, h2⟩ := w10_mem2 r hr; (hfr4 r h1).trans (hT r h2)
            refine PostL.lands (path := Paths6.path_entry_888 ++ Paths6.path_entry_889 ++
                Paths6.path_entry_890)
              (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
                Control.V.scheduler, afterTiles, hd1, hd2, hlt, D.ite, Control.erase]; rfl)
              (Step.checkCodeTable_append (Step.checkCodeTable_append
                Paths6.path_entry_888_ok Paths6.path_entry_889_ok) Paths6.path_entry_890_ok)
              ⟨t4, ?_, ?_, .inl rfl⟩
            · rw [execPath_append, execPath_append, hx888, Option.bind_some, ← execPath_append]
              exact hx4
            · exact ⟨hpc4, hsub4, hacc4, hf4,
                startRegs_frame hst (fun r hr => hT4 r (List.mem_append_left _
                  (List.mem_append_left _ hr))),
                roleLane_frame hrl (fun r hr => hT4 r (List.mem_append_left _
                  (List.mem_append_right _ hr))),
                ⟨reg_frame (r := 685) h685 (hT4 685 (by decide)),
                 w10_dst ((hT4 1618 (by decide)).trans h1618),
                 w10_dst h7131, w10_dst h1625, w10_dst h1626, w10_dst h1627, w10_dst h1628,
                 w10_dst h1629, w10_dst h1630, w10_dst h1631, w10_dst h1632, w10_dst h1633,
                 w10_dst ((hfr4 7276 (by decide)).trans h7276_3),
                 w10_dst ((hfr4 9605 (by decide)).trans h9605_3)⟩,
                w10_dst h8991, w10_dst h8992⟩
          | false =>
            obtain ⟨t4, hx4, hpc4, hsub4, hacc4, hf4, h7131, h7287, hfr4⟩ :=
              w10_st4_ge hpc3 hsub3 hacc3 hf3 h1062 h2535 h1612 h1613 h784_3 hlt
            refine PostL.lands (path := Paths6.path_entry_888 ++ Paths6.path_entry_889)
              (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
                Control.V.scheduler, afterTiles, hd1, hd2, hlt, D.ite, Control.erase]; rfl)
              (Step.checkCodeTable_append Paths6.path_entry_888_ok Paths6.path_entry_889_ok)
              ⟨t4, ?_, ?_, .inl rfl⟩
            · rw [execPath_append, hx888, Option.bind_some]
              exact hx4
            · exact ⟨hpc4, hsub4, hacc4, hf4,
                startRegs_frame hst (fun r hr => (hfr4 r hr).trans (hT r (List.mem_append_left _
                  (List.mem_append_left _ hr)))),
                w10_dst h7131, w10_dst h7287⟩
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler])

private theorem w10_pre_true_post {p : Params} {L : Launch} {g : Nat} {v : V} {t u : TState}
    {e : Event} (hb32 : L.block % 32 = 0)
    (hpc0 : t.pc = Site.pc (.pre true)) (hsub0 : t.sub = 0) (hacc0 : t.acc = [])
    (hflt0 : t.fault = none) (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h7131 : t.regs (dstRegAt 7948) = some (sbi L 232))
    (h7282 : t.regs (dstRegAt 9092) = some (w32 v.sc.tl))
    (h7283 : t.regs (dstRegAt 9124) = some (w32 (prefixD L g v.sc)))
    (h1662 : t.regs (dstRegAt 9195) = some (w32 (popc v.sc.bal)))
    (h7128 : t.regs (dstRegAt 9198) = some (w32 (addi (popc v.sc.bal) (-1))))
    (h7287 : t.regs (dstRegAt 9188) = some (w32 (i32 0)))
    (hf : Fires (Site.pc (.pre true)) (eventTmpl Assumptions.all L g t Shard6.instr_shfl_368.op)
      e (some u)) :
    PostL (Control.code p L g) ⟨.pre true, v, 0⟩ e u := by
  rw [dstRegAt_mem (r := 7283) (by decide)] at h7283
  rw [dstRegAt_mem (r := 7128) (by decide +kernel)] at h7128
  obtain ⟨bv, hvb⟩ := w10_readBits_reg (L := L) (g := g) h7128
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_368
    Shard6.code_shfl_368 w10_mask (by decide) hb32 (w10_readValue h7283) rfl hvb
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.here
        (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
          Control.V.scheduler, word32, Control.erase]; rfl) ?_ (.inl rfl)
      exact ⟨by simp [PTX.next, setReg, hpc0, Site.pc], hsub0, hacc0, hflt0,
        startRegs_frame hst (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
        roleLane_frame hrl (fun r hr => setReg_regs_ne (by fin_cases hr <;> decide)),
        reg_frame (r := 7131) h7131 (w10_nsr (by decide)),
        reg_frame (r := 7282) h7282 (w10_nsr (by decide)),
        reg_frame (r := 1662) h1662 (w10_nsr (by decide)) (by decide +kernel),
        reg_frame (r := 7287) h7287 (w10_nsr (by decide)) (by decide +kernel)⟩
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem stepAt_pre {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.pre late, v, k⟩ := by
  cases late with
  | false => exact w10_pre_false hp v k
  | true =>
    have hb32 : L.block % 32 = 0 := by rw [hp.block]
    refine stepAtL_of_post Shard6.code_shfl_368 rfl rfl ?_
    intro t e u hat hi hf
    have hk : k = 0 := hi.elim id False.elim; subst hk
    obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h7131, h7282, h7283, h1662, h7128, h7287⟩ := hat
    exact w10_pre_true_post hb32 hpc0 hsub0 hacc0 hflt0 hst hrl h7131 h7282 h7283 h1662 h7128
      h7287 hf

private theorem corr_min_3_32 : min 3 32 = 3 := rfl
private theorem corr_min_4_32 : min 4 32 = 4 := rfl
private theorem corr_min_5_32 : min 5 32 = 5 := rfl
private theorem corr_min_6_32 : min 6 32 = 6 := rfl

private theorem stepAt_tiles {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (late : Bool) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.tiles late, v, k⟩ := by
  cases late with
  | false => exact w10_tiles_false hp v k
  | true => exact w10_tiles_true hp v k

private theorem lParam17 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    L.params "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
      ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
      trbf16gmemalign16o1i64div8_0_param_17" = some (BitVec.ofNat 64 p.heads) :=
  param17_eq hp

private theorem corr_min_31_32 : min 31 32 = 31 := rfl
private theorem corr_not_le_32_24 : ¬ (32 ≤ 24) := by decide
private theorem corr_not_ge_24_32 : ¬ (24 ≥ 32) := by decide

private theorem w7_readBits_mask32 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

private theorem w7_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem w7_down_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .first, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp17 := param17_eq hp
  refine stepAtL_of_post Shard6.code_shfl_338 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hbatch0, hw0⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hbatch0
  rw [dstRegAt_mem (r := 7267) (by decide)] at hw0
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7267) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw0, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_338 Shard6.code_shfl_338
    w7_readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7762 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipFirst p L g = true
      · refine PostL.lands (path := Paths6.path_entry_858 ++ Paths6.path_entry_860)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32, Control.erase]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_858_ok Paths6.path_entry_860_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_858, Paths6.path_entry_860, hpc, hsub, hacc0, hw0,
            hbatch0, hlane0, hp17, hsk, skipFirst, scmp, scmpi, laneW, b32, w32, r32, i32,
            truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simpa [PTX.V5.Tactics.reduceToRegsOver] using hbatch0
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq]
            simp_all [skipFirst, scmp, scmpi, PTX.compare, laneW, r32, i32, truncBits,
              BitVec.toNat_ofNat, Nat.reducePow,
              decide_eq_true_eq]
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            simp [tlOf, hsk, sel, i32, truncBits]
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            simp [tlOf, hsk, sel, i32, truncBits]
      · have hsk' : skipFirst p L g = false := by cases h : skipFirst p L g <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_858 ++ Paths6.path_entry_859.take 3)
            ⟨t.pc + 1, toRegsOver [(5869, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 7773 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [7277], t1.regs r = t.regs r) ∧
            t1.regs 685 = some (.pred false) ∧
            t1.regs 1617 = some (w32 r) ∧ t1.regs 5872 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_858, Paths6.path_entry_859, hpc, hsub, hacc0, hw0,
              hbatch0, hlane0, hsk', skipFirst, scmp, scmpi, laneW, b32, w32, r32, i32,
              truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver, Option.some.injEq, Value.pred.injEq]
              simp_all [skipFirst, scmp, scmpi, PTX.compare, laneW, r32, i32, truncBits,
                BitVec.toNat_ofNat, Nat.reducePow, decide_eq_true_eq]
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, h685, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_858 ++ Paths6.path_entry_859 ++
            Paths6.path_entry_860)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_858_ok
            Paths6.path_entry_859_ok) Paths6.path_entry_860_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_858 ++ Paths6.path_entry_859 ++ Paths6.path_entry_860 =
            Paths6.path_entry_858 ++ Paths6.path_entry_859.take 3 ++
            (Paths6.path_entry_859.drop 3 ++ Paths6.path_entry_860) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) := (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_859, Paths6.path_entry_860, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hp17, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7277 (by decide)).trans hbatch0
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            rw [h685, hsk']
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .first v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w7_down_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .loop, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_345 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hb, h685, hh, hcta, hcta1, hreq, hac, hmin, h697,
    hw⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hb
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at hh
  rw [dstRegAt_mem (r := 1618) (by decide)] at hcta
  rw [dstRegAt_mem (r := 1619) (by decide)] at hcta1
  rw [dstRegAt_mem (r := 1621) (by decide)] at hreq
  rw [dstRegAt_mem (r := 7268) (by decide)] at hac
  rw [dstRegAt_mem (r := 7273) (by decide)] at hmin
  rw [dstRegAt_mem (r := 697) (by decide)] at h697
  rw [dstRegAt_mem (r := 7269) (by decide)] at hw
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7269) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_345 Shard6.code_shfl_345
    w7_readBits_mask32 (by decide) hb32 hva rfl (readBits_imm (n := 1) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 7823 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipLoop p L g false v.sc.grp = true
      · refine PostL.lands (path := Paths6.path_entry_872 ++ Paths6.path_entry_874)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_872_ok Paths6.path_entry_874_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_872, Paths6.path_entry_874, hpc, hsub, hacc0, hw,
            hb, hlane0, h697, hreq, hsk, skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32, w32,
            r32, i32, addi, add32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hb
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact h685
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta
          · rw [dstRegAt_mem (r := 1619) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta1
          · rw [dstRegAt_mem (r := 7268) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hac
          · rw [dstRegAt_mem (r := 7273) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hmin
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 703) (by decide), dstRegAt_mem (r := 704) (by decide),
              dstRegAt_mem (r := 705) (by decide), dstRegAt_mem (r := 706) (by decide),
              dstRegAt_mem (r := 707) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
      · have hsk' : skipLoop p L g false v.sc.grp = false := by
          cases h : skipLoop p L g false v.sc.grp <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_872 ++ Paths6.path_entry_873.take 3)
            ⟨t.pc + 1, toRegsOver [(5890, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 7832 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [7277, 685, 7142, 1618, 1619, 7268, 7273],
              t1.regs r = t.regs r) ∧
            t1.regs 1622 = some (w32 r) ∧ t1.regs 5893 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_872, Paths6.path_entry_873, hpc, hsub, hacc0, hw,
              hb, hlane0, h697, hreq, hsk', skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32,
              w32, r32, i32, addi, add32, truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_872 ++ Paths6.path_entry_873 ++
            Paths6.path_entry_874)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_872_ok
            Paths6.path_entry_873_ok) Paths6.path_entry_874_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_872 ++ Paths6.path_entry_873 ++ Paths6.path_entry_874 =
            Paths6.path_entry_872 ++ Paths6.path_entry_873.take 3 ++
            (Paths6.path_entry_873.drop 3 ++ Paths6.path_entry_874) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) :=
          (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_873, Paths6.path_entry_874, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hlane1, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 7277) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7277 (by decide)).trans hb
          · rw [dstRegAt_mem (r := 685) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 685 (by decide)).trans h685
          · rw [dstRegAt_mem (r := 7142) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7142 (by decide)).trans hh
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 1618 (by decide)).trans hcta
          · rw [dstRegAt_mem (r := 1619) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1619 (by decide)).trans hcta1
          · rw [dstRegAt_mem (r := 7268) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7268 (by decide)).trans hac
          · rw [dstRegAt_mem (r := 7273) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact (hfr1 7273 (by decide)).trans hmin
          · rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 703) (by decide), dstRegAt_mem (r := 704) (by decide),
              dstRegAt_mem (r := 705) (by decide), dstRegAt_mem (r := 706) (by decide),
              dstRegAt_mem (r := 707) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7270) (by decide)]
            show _ = some (w32 (tlOf p L g .loop v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w7_down_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .second, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hp17 := param17_eq hp
  refine stepAtL_of_post Shard6.code_shfl_354 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h685, hcta, hsb, hbp, hw⟩ := hat
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 1618) (by decide)] at hcta
  rw [dstRegAt_mem (r := 7131) (by decide)] at hsb
  rw [dstRegAt_mem (r := 7153) (by decide)] at hbp
  rw [dstRegAt_mem (r := 7279) (by decide)] at hw
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7279) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_354
    Shard6.code_shfl_354 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 9090 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipFirst p L g = true
      · refine PostL.lands (path := Paths6.path_entry_1062 ++ Paths6.path_entry_1064)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_1062_ok Paths6.path_entry_1064_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1062, Paths6.path_entry_1064, hpc, hsub, hacc0, hw,
            hlane0, h685, hsk, hp17, skipFirst, scmp, scmpi, laneW, b32, w32,
            r32, i32, addi, add32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 748) (by decide), dstRegAt_mem (r := 749) (by decide),
              dstRegAt_mem (r := 750) (by decide), dstRegAt_mem (r := 751) (by decide),
              dstRegAt_mem (r := 752) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
      · have hsk' : skipFirst p L g = false := by
          cases h : skipFirst p L g <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_1062 ++ Paths6.path_entry_1063.take 3)
            ⟨t.pc + 1, toRegsOver [(7082, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 9097 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [685, 1618, 7131, 7153],
              t1.regs r = t.regs r) ∧
            t1.regs 1657 = some (w32 r) ∧ t1.regs 7085 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_1062, Paths6.path_entry_1063, hpc, hsub, hacc0, hw,
              hlane0, h685, hsk', skipFirst, scmp, scmpi, laneW, b32,
              w32, r32, i32, addi, add32, truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_1062 ++ Paths6.path_entry_1063 ++
            Paths6.path_entry_1064)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_1062_ok
            Paths6.path_entry_1063_ok) Paths6.path_entry_1064_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_1062 ++ Paths6.path_entry_1063 ++ Paths6.path_entry_1064 =
            Paths6.path_entry_1062 ++ Paths6.path_entry_1063.take 3 ++
            (Paths6.path_entry_1063.drop 3 ++ Paths6.path_entry_1064) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) :=
          (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1063, Paths6.path_entry_1064, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hlane1, hp17, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1618 (by decide)).trans hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7131 (by decide)).trans hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7153 (by decide)).trans hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp [headsW, paramW, truncBits]
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 748) (by decide), dstRegAt_mem (r := 749) (by decide),
              dstRegAt_mem (r := 750) (by decide), dstRegAt_mem (r := 751) (by decide),
              dstRegAt_mem (r := 752) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .second v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem w7_down_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down .loop2, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  refine stepAtL_of_post Shard6.code_shfl_361 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hcta, hsb, hbp, hh, hcta1, hreq, hac, hmin,
    h756, hw⟩ := hat
  rw [dstRegAt_mem (r := 1618) (by decide)] at hcta
  rw [dstRegAt_mem (r := 7131) (by decide)] at hsb
  rw [dstRegAt_mem (r := 7153) (by decide)] at hbp
  rw [dstRegAt_mem (r := 7143) (by decide)] at hh
  rw [dstRegAt_mem (r := 1658) (by decide)] at hcta1
  rw [dstRegAt_mem (r := 1660) (by decide)] at hreq
  rw [dstRegAt_mem (r := 7280) (by decide)] at hac
  rw [dstRegAt_mem (r := 7285) (by decide)] at hmin
  rw [dstRegAt_mem (r := 756) (by decide)] at h756
  rw [dstRegAt_mem (r := 7281) (by decide)] at hw
  have hlane0 : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hva : readValue L g t 32 (.reg 7281) = .ok (w32 v.sc.w) := by
    simp [readValue, readReg, hw, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl (p := none) Shard6.code_shfl_361
    Shard6.code_shfl_361 w7_readBits_mask32 (by decide) hb32 hva rfl
    (readBits_imm (n := 1) (by decide)) (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hpc : t.pc = 9146 := by simpa [Site.pc] using hpc0
      have hsub : t.sub = 0 := by simpa using hsub0
      by_cases hsk : skipLoop p L g true v.sc.grp = true
      · refine PostL.lands (path := Paths6.path_entry_1076 ++ Paths6.path_entry_1078)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append Paths6.path_entry_1076_ok Paths6.path_entry_1078_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1076, Paths6.path_entry_1078, hpc, hsub, hacc0, hw,
            hlane0, hbp, hreq, h756, hsk, skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32, w32,
            r32, i32, addi, add32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
            roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hh
          · rw [dstRegAt_mem (r := 1658) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcta1
          · rw [dstRegAt_mem (r := 7280) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hac
          · rw [dstRegAt_mem (r := 7285) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hmin
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 762) (by decide), dstRegAt_mem (r := 763) (by decide),
              dstRegAt_mem (r := 764) (by decide), dstRegAt_mem (r := 765) (by decide),
              dstRegAt_mem (r := 766) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk, sel]
            rfl
      · have hsk' : skipLoop p L g true v.sc.grp = false := by
          cases h : skipLoop p L g true v.sc.grp <;> simp_all
        let r := sub32 x v.sc.w
        let s0 := add32 r (shru (shrs r 31) 24)
        have h1 : ∃ t1, execPath Assumptions.all L g
            (Paths6.path_entry_1076 ++ Paths6.path_entry_1077.take 3)
            ⟨t.pc + 1, toRegsOver [(7103, w32 x)] t.regs, t.cf, t.sub, t.acc, none⟩ = some t1 ∧
            t1.pc = 9155 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
            (∀ r ∈ kStart ++ kRoleLane ++ [1618, 7131, 7153, 7143, 1658, 7280, 7285],
              t1.regs r = t.regs r) ∧
            t1.regs 1661 = some (w32 r) ∧ t1.regs 7106 = some (w32 s0) := by
          apply Exists.intro; constructor
          · pcc_corr [Paths6.path_entry_1076, Paths6.path_entry_1077, hpc, hsub, hacc0, hw,
              hlane0, hbp, hreq, h756, hsk', skipLoop, reqOf, batchOf, scmp, scmpi, laneW, b32,
              w32, r32, i32, addi, add32, truncBits]
          · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        obtain ⟨t1, hx1, hpc1, hflt1, hsub1, hacc1, hfr1, hr1, hs1⟩ := h1
        refine PostL.lands (path := Paths6.path_entry_1076 ++ Paths6.path_entry_1077 ++
            Paths6.path_entry_1078)
          (by simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler,
            Control.V.scheduler, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths6.path_entry_1076_ok
            Paths6.path_entry_1077_ok) Paths6.path_entry_1078_ok) ?_
        dsimp only [Lands]
        rw [w7_execPath_next_setReg hflt0]
        have hsp : Paths6.path_entry_1076 ++ Paths6.path_entry_1077 ++ Paths6.path_entry_1078 =
            Paths6.path_entry_1076 ++ Paths6.path_entry_1077.take 3 ++
            (Paths6.path_entry_1077.drop 3 ++ Paths6.path_entry_1078) := by rfl
        rw [hsp, execPath_append, hx1, Option.bind_some]
        have hlane1 : t1.regs 1616 = some (w32 (laneW L g)) :=
          (hfr1 1616 (by decide)).trans hlane0
        apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
        · pcc_corr [Paths6.path_entry_1077, Paths6.path_entry_1078, hpc1, hflt1, hsub1, hacc1,
            hr1, hs1, hlane1, w32, r32, i32, truncBits]
        · refine ⟨rfl, rfl, rfl, rfl,
            startRegs_frame hst (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))),
            roleLane_frame hrl (fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp
              (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)).trans
              (hfr1 r (by fin_cases hr <;> decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [dstRegAt_mem (r := 1618) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1618 (by decide)).trans hcta
          · rw [dstRegAt_mem (r := 7131) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7131 (by decide)).trans hsb
          · rw [dstRegAt_mem (r := 7153) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7153 (by decide)).trans hbp
          · rw [dstRegAt_mem (r := 7143) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7143 (by decide)).trans hh
          · rw [dstRegAt_mem (r := 1658) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 1658 (by decide)).trans hcta1
          · rw [dstRegAt_mem (r := 7280) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7280 (by decide)).trans hac
          · rw [dstRegAt_mem (r := 7285) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact (hfr1 7285 (by decide)).trans hmin
          · rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
          · simp only [LanePredRegs, Nat.reduceAdd]
            rw [dstRegAt_mem (r := 762) (by decide), dstRegAt_mem (r := 763) (by decide),
              dstRegAt_mem (r := 764) (by decide), dstRegAt_mem (r := 765) (by decide),
              dstRegAt_mem (r := 766) (by decide)]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
              (simp [scmpi, PTX.compare, laneW, i32, r32, truncBits]; try omega)
          · simp only [PartialRegs, partialAt]
            rw [dstRegAt_mem (r := 7282) (by decide)]
            show _ = some (w32 (tlOf p L g .loop2 v.sc x))
            simp only [PTX.V5.Tactics.reduceToRegsOver, tlOf, hsk', sel]
            rfl
    · exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
        Control.D.scheduler, Control.V.scheduler, word32, hbw])
  | _ => exact PostL.stop (by simp [Control.code, Control.succ, Correction.succ,
      Control.D.scheduler, Control.V.scheduler, word32])

private theorem stepAt_down {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (sc : Epilogue.Scan) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.down sc, v, k⟩ := by
  cases sc with
  | first => exact w7_down_first hp v k
  | loop => exact w7_down_loop hp v k
  | second => exact w7_down_second hp v k
  | loop2 => exact w7_down_loop2 hp v k

private theorem lanePred_frame {L : Launch} {g pc0 r0 r1 r2 r3 r4 : Nat} {t t' : TState}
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

private theorem stepAt_up_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .first j, v, k⟩ := by
  fin_cases j
  · exact w7_up_first0 hp v k
  · exact w7_up_first1 hp v k
  · exact w7_up_first2 hp v k
  · exact w7_up_first3 hp v k
  · exact w7_up_first4 hp v k

private theorem w8_execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Assumptions.all L g path (PTX.next (setReg t r v)) =
      execPath Assumptions.all L g path
        ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private theorem w8_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

private theorem w8_readValue {L : Launch} {g r : Nat} {t : TState} {x : BitVec 64}
    (h : t.regs r = some (w32 x)) : readValue L g t 32 (.reg r) = .ok (w32 x) := by
  simp [readValue, readReg, h, pure, Except.pure]

local macro "w8_fresh" : term =>
  `(toRegsOver_of_fresh (by simp only [List.map_cons, List.map_nil]; decide))

set_option hygiene false in
/-- One `up` shuffle site: fire the shuffle, run the `selp`/`add` path, land at the successor. -/
local macro "w8_up " code:term ", " path:term ", " pok:term ", " pcv:num ", " dl:num ", "
    hs:term ", " hq:term " => " atd:tacticSeq : tactic => `(tactic| (
  refine stepAtL_of_post $code rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  have hsr := hat.2.2.2.2.2
  have hsrc := $hs
  have hpr := $hq
  obtain ⟨recv, ok, he, hu⟩ := site_shfl (p := none) $code $code w8_mask (by decide) hb32
    (w8_readValue hsrc) rfl (readBits_imm (n := $dl) (by decide))
    (readBits_imm (n := 0) (by decide)) hf
  obtain rfl := Option.some.inj hu
  subst he
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine PostL.lands (path := $path)
        (by simp [Control.code, Control.succ, Correction.succ, word32, Control.D.scheduler,
          Control.V.scheduler, Control.erase]; rfl) $pok ?_
      dsimp only [Step.Lands]
      rw [w8_execPath_next_setReg hat.2.2.2.1]
      have hpc : t.pc = $pcv := hat.1
      apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
      · pcc_corr [$path:term, hpc, hsrc, hpr, w32]
      · $atd
    · exact PostL.stop (by
        simp [Control.code, Control.succ, Correction.succ, word32, hbw, Control.D.scheduler])
  | _ => exact PostL.stop (by
      simp [Control.code, Control.succ, Correction.succ, word32, Control.D.scheduler])))

private theorem stepAt_up_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .loop j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases j
  · w8_up Shard6.code_shfl_346, Paths6.path_entry_875,
      Paths6.path_entry_875_ok, 7844, 1,
      (reg_of_dst (r := 7270) hsr.2.2.2.2.2.2.2.2.1),
      (reg_of_dst (r := 707) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.2) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7846) (r := 5899) (by decide)]
      simp [partialAt, ps1, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_347, Paths6.path_entry_876,
      Paths6.path_entry_876_ok, 7847, 2,
      (reg_of_dst (r := 5899) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 706) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7849) (r := 5902) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_348, Paths6.path_entry_877,
      Paths6.path_entry_877_ok, 7850, 4,
      (reg_of_dst (r := 5902) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 705) hsr.2.2.2.2.2.2.2.2.2.1.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7852) (r := 5905) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_349, Paths6.path_entry_878,
      Paths6.path_entry_878_ok, 7853, 8,
      (reg_of_dst (r := 5905) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 704) hsr.2.2.2.2.2.2.2.2.2.1.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 703) (r1 := 704) (r2 := 705) (r3 := 706) (r4 := 707)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 7855) (r := 5908) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_350, Paths6.path_entry_879,
      Paths6.path_entry_879_ok, 7856, 16,
      (reg_of_dst (r := 5908) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 703) hsr.2.2.2.2.2.2.2.2.2.1.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 7277) hsr.2.1 w8_fresh,
        reg_frame (r := 685) hsr.2.2.1 w8_fresh, reg_frame (r := 7142) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 1618) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1619) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7268) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7273) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7270) hsr.2.2.2.2.2.2.2.2.1 w8_fresh, ?_⟩
      rw [dstRegAt_mem (pc := 7800) (r := 7271) (by decide)]
      simp [prefixD, prefixOf, partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]

private theorem stepAt_up_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .second j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases j
  · w8_up Shard6.code_shfl_355, Paths6.path_entry_1065,
      Paths6.path_entry_1065_ok, 9110, 1,
      (reg_of_dst (r := 7282) hsr.2.2.2.2.2.1),
      (reg_of_dst (r := 752) hsr.2.2.2.2.2.2.1.2.2.2.2) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9112) (r := 7091) (by decide)]
      simp [partialAt, ps1, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_356, Paths6.path_entry_1066,
      Paths6.path_entry_1066_ok, 9113, 2,
      (reg_of_dst (r := 7091) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 751) hsr.2.2.2.2.2.2.1.2.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9115) (r := 7094) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_357, Paths6.path_entry_1067,
      Paths6.path_entry_1067_ok, 9116, 4,
      (reg_of_dst (r := 7094) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 750) hsr.2.2.2.2.2.2.1.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9118) (r := 7097) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_358, Paths6.path_entry_1068,
      Paths6.path_entry_1068_ok, 9119, 8,
      (reg_of_dst (r := 7097) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 749) hsr.2.2.2.2.2.2.1.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 748) (r1 := 749) (r2 := 750) (r3 := 751) (r4 := 752)
          hsr.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9121) (r := 7100) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_359, Paths6.path_entry_1069,
      Paths6.path_entry_1069_ok, 9122, 16,
      (reg_of_dst (r := 7100) hsr.2.2.2.2.2.2.2),
      (reg_of_dst (r := 748) hsr.2.2.2.2.2.2.1.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.1 w8_fresh, ?_⟩
      rw [dstRegAt_mem (pc := 9124) (r := 7283) (by decide)]
      simp [prefixD, prefixOf, partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]

private theorem stepAt_up_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up .loop2 j, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  fin_cases j
  · w8_up Shard6.code_shfl_362, Paths6.path_entry_1079,
      Paths6.path_entry_1079_ok, 9167, 1,
      (reg_of_dst (r := 7282) hsr.2.2.2.2.2.2.2.2.1),
      (reg_of_dst (r := 766) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.2) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9169) (r := 7112) (by decide)]
      simp [partialAt, ps1, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_363, Paths6.path_entry_1080,
      Paths6.path_entry_1080_ok, 9170, 2,
      (reg_of_dst (r := 7112) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 765) hsr.2.2.2.2.2.2.2.2.2.1.2.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9172) (r := 7115) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_364, Paths6.path_entry_1081,
      Paths6.path_entry_1081_ok, 9173, 4,
      (reg_of_dst (r := 7115) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 764) hsr.2.2.2.2.2.2.2.2.2.1.2.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9175) (r := 7118) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_365, Paths6.path_entry_1082,
      Paths6.path_entry_1082_ok, 9176, 8,
      (reg_of_dst (r := 7118) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 763) hsr.2.2.2.2.2.2.2.2.2.1.2.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh,
        lanePred_frame (r0 := 762) (r1 := 763) (r2 := 764) (r3 := 765) (r4 := 766)
          hsr.2.2.2.2.2.2.2.2.2.1 (heq := fun r hr => by fin_cases hr <;> exact w8_fresh),
        ?_⟩
      simp only [PartialRegs, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      rw [dstRegAt_mem (pc := 9178) (r := 7121) (by decide)]
      simp [partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]
  · w8_up Shard6.code_shfl_366, Paths6.path_entry_1083,
      Paths6.path_entry_1083_ok, 9179, 16,
      (reg_of_dst (r := 7121) hsr.2.2.2.2.2.2.2.2.2.2),
      (reg_of_dst (r := 762) hsr.2.2.2.2.2.2.2.2.2.1.1) =>
      refine ⟨rfl, hat.2.1, hat.2.2.1, rfl, startRegs_frame hat.2.2.2.2.1 (by over_fresh),
        roleLane_frame hsr.1 (by over_fresh), reg_frame (r := 1618) hsr.2.1 w8_fresh,
        reg_frame (r := 7131) hsr.2.2.1 w8_fresh, reg_frame (r := 7153) hsr.2.2.2.1 w8_fresh,
        reg_frame (r := 7143) hsr.2.2.2.2.1 w8_fresh,
        reg_frame (r := 1658) hsr.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7280) hsr.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7285) hsr.2.2.2.2.2.2.2.1 w8_fresh,
        reg_frame (r := 7282) hsr.2.2.2.2.2.2.2.2.1 w8_fresh, ?_⟩
      rw [dstRegAt_mem (pc := 9124) (r := 7283) (by decide)]
      simp [prefixD, prefixOf, partialAt, ps1, psk, add32, sel, scmpi, PTX.compare, r32, i32, laneW,
        corr_trunc32_idem]

private theorem stepAt_up {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (sc : Epilogue.Scan) (j : Fin 5) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.up sc j, v, k⟩ := by
  cases sc with
  | first => exact stepAt_up_first hp j v k
  | loop => exact stepAt_up_loop hp j v k
  | second => exact stepAt_up_second hp j v k
  | loop2 => exact stepAt_up_loop2 hp j v k

private theorem w9_lt_cast (n : Nat) :
    ((1 : Int) < (n : Int) % 4294967296 ↔ 1 < n % 4294967296) ∧
    ((3 : Int) < (n : Int) % 4294967296 ↔ 3 < n % 4294967296) ∧
    ((7 : Int) < (n : Int) % 4294967296 ↔ 7 < n % 4294967296) ∧
    ((15 : Int) < (n : Int) % 4294967296 ↔ 15 < n % 4294967296) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem w9_eq_cast (n : Nat) :
    ((n : Int) % 4294967296 = 31 ↔ n % 4294967296 = 31) := by omega

private theorem w9_sef_ge {p : Params} {L : Launch} {g : Nat} {v : V}
    {gx : BitVec 64} {t : TState}
    (hpc : t.pc = 7864) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h7273 : t.regs 7273 = some (w32 gx))
    (hge : scmp .ge .s gx (batchOf p false) = true) :
    ∃ t', execPath Assumptions.all L g (Paths6.path_entry_882 ++ Paths6.path_entry_889) t =
      some t' ∧ Control.AtD p L g ⟨.wend false, v, 0⟩ t' := by
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := rStart_eq.2.2.2.1 ▸ hst.2.2.2.1
  have htid : t.regs 1612 = some (w32 (tidW L g)) := reg_of_dst hrl.1.1
  have hrow : t.regs 1613 = some (w32 (rowW L g)) := reg_of_dst hrl.1.2.1
  have hwarp : t.regs 1062 = some (b32 (g % L.block / 32)) := rStart_eq.1 ▸ hst.1
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_882, Paths6.path_entry_889, hpc, hflt, hba, h7273, hsb,
      htid, hrow, hwarp, hge, batchOf, scmp, b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, hsub, hacc, rfl, startRegs_frame hst (by over_fresh), ?_, ?_⟩
    · rw [dstRegAt_mem (r := 7131) (by decide)]
      simp [sbi, sbW, addi, r32, i32, corr_trunc32_add_ofNat]
    · rw [dstRegAt_mem (r := 7287) (by decide)]
      simp [w32, i32, corr_trunc32_ofNat]

private theorem w9_sef_lt {p : Params} {L : Launch} {g : Nat} {v : V}
    {gx cur : BitVec 64} {t : TState}
    (hpc : t.pc = 7864) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 gx))
    (h7274 : t.regs 7274 = some (w32 cur))
    (hge' : scmp .ge .s gx (batchOf p false) = false) :
    ∃ t', execPath Assumptions.all L g (Paths6.path_entry_882 ++ Paths6.path_entry_883) t =
      some t' ∧ Control.AtD p L g
        ⟨.vote false, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ t' := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_882, Paths6.path_entry_883, hpc, hflt, hba, h7142, h1618,
      h7271, h7272, h7273, h7274, hge', batchOf, scmp, b32, w32, r32, i32, truncBits]
  · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
      roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dstRegAt_mem (r := 685) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h685
    · rw [dstRegAt_mem (r := 7142) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7142
    · rw [dstRegAt_mem (r := 1618) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
    · rw [dstRegAt_mem (r := 710) (by decide)]
      simp [mad32, sub32, mul32, scmp, scmpi, r32, truncBits, PTX.compare,
        corr_mod32_mod64_lit, (w9_lt_cast _).1,
        (w9_lt_cast _).2.1, (w9_lt_cast _).2.2.1, (w9_lt_cast _).2.2.2]
    · rw [dstRegAt_mem (r := 1623) (by decide)]
      simp [sub32, mul32, w32, r32, truncBits]
    · rw [dstRegAt_mem (r := 7273) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7273
    · rw [dstRegAt_mem (r := 7270) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7270
    · rw [dstRegAt_mem (r := 7271) (by decide)]
      simpa [PTX.V5.Tactics.reduceToRegsOver] using h7271

private theorem exec_scanExit_false {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {gx cur : BitVec 64} {t : TState}
    (hpc : t.pc = 7864) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 gx))
    (h7274 : t.regs 7274 = some (w32 cur)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur)) t' ∧
      (Control.code p L g).inv
        (Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur)) := by
  by_cases hge : scmp .ge .s gx (batchOf p false) = true
  · obtain ⟨t', hx, hat'⟩ := w9_sef_ge (v := v) hpc hsub hacc hflt hst hrl hba
      h7273 hge
    have hd : Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur) =
        ⟨.wend false, v, 0⟩ := by
      simp [scanExit, D.ite, hge, D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau
      (Step.checkCodeTable_append Paths6.path_entry_882_ok Paths6.path_entry_889_ok) hx,
      hat', .inl rfl⟩
  · have hge' : scmp .ge .s gx (batchOf p false) = false := by
      cases h : scmp .ge .s gx (batchOf p false) <;> simp_all
    obtain ⟨t', hx, hat'⟩ := w9_sef_lt (v := v) hpc hflt hst hrl hba h685 h7142
      h1618 h7270 h7271 h7272 h7273 h7274 hge'
    have hd : Control.erase (scanExit p false (D.mk' s0 v.scheduler) gx cur) =
        ⟨.vote false, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ := by
      simp [scanExit, D.ite, hge', D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau
      (Step.checkCodeTable_append Paths6.path_entry_882_ok Paths6.path_entry_883_ok) hx,
      hat', .inl rfl⟩

private theorem w9_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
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

private theorem w9_lhf_ge {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p false) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p false (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p false)) (addi (ctaW L g) 1))) t' ∧
      (Control.code p L g).inv (Control.erase (scanExit p false (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p false)) (addi (ctaW L g) 1))) := by
  obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7273_1, h7274_1⟩ :
      ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_881) t =
        some t1 ∧ t1.pc = 7864 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 7277, 685, 7142, 1618, 7270, 7271, 7272] : List Nat),
          t1.regs r = t.regs r) ∧
        t1.regs 7273 = some (w32 (min32 (addi grp 31) (batchOf p false))) ∧
        t1.regs 7274 = some (w32 (addi (ctaW L g) 1)) := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_881, hpc, hflt, hba, h1618, h1619,
        h7273, hge, hcl, batchOf, scmp, b32, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
      · simp [min32, addi, batchOf, w32, r32,
          i32, truncBits, PTX.compare]
      · simp [addi, w32, r32, i32, truncBits]
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
      1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7270, 7271, 7272] : List Nat) →
      t1.regs r = t.regs r := hfr1
  obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_false (s0 := s0) (v := v) hpc1 hsub1 hacc1 hf1
    (startRegs_frame hst (fun r hr' => hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
    (roleLane_frame hrl (fun r hr' => hr r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
    ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
    ((hr 7142 (by simp)).trans h7142) ((hr 1618 (by simp)).trans h1618)
    ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
    ((hr 7272 (by simp)).trans h7272) h7273_1 h7274_1
  exact ⟨t2, (execPath_tau
    (Step.checkCodeTable_append Paths6.path_entry_868_ok Paths6.path_entry_881_ok) hx1).trans
    hrt2, hat2, hinv2⟩

private theorem w9_lhf_down {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.down .loop,
        { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  obtain ⟨t', hx, hat'⟩ :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_869 ++
          Paths6.path_entry_871) t = some t' ∧
        Control.AtD p L g ⟨.down .loop,
          { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_869, Paths6.path_entry_871,
        hpc, hflt, hba, h1618, h1619, h7268, h7273, hlane, hge', hgt,
        reqOf, batchOf, scmp, b32, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
        roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 7277) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using hba
      · rw [dstRegAt_mem (r := 685) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h685
      · rw [dstRegAt_mem (r := 7142) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7142
      · rw [dstRegAt_mem (r := 1618) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
      · rw [dstRegAt_mem (r := 1619) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1619
      · rw [dstRegAt_mem (r := 1621) (by decide)]
        simp [reqOf, add32, w32, r32, truncBits]
      · rw [dstRegAt_mem (r := 7268) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7268
      · rw [dstRegAt_mem (r := 7273) (by decide)]
        simp [min32, addi, batchOf, w32, r32, i32, truncBits, PTX.compare]
      · rw [dstRegAt_mem (r := 697) (by decide)]
        simp [scmpi, laneW, r32, i32, truncBits, corr_mod32_mod64_lit, PTX.compare, w9_eq_cast]
      · rw [dstRegAt_mem (r := 7269) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_868_ok Paths6.path_entry_869_ok) Paths6.path_entry_871_ok) hx, hat'⟩

private theorem w9_lhf_word {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7273 : t.regs 7273 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false)
    (hgt' : scmp .gt .s (reqOf L g grp) (batchOf p false) = false) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.word .loop,
        { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) :=
    rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hst.2.2.2.2.2.2.2.2.2.2
  have hex :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_868 ++ Paths6.path_entry_869 ++
          Paths6.path_entry_870) t = some t' ∧ t'.pc = 7821 ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268] : List Nat),
          t'.regs r = t.regs r) ∧
        t'.regs 1621 = some (w32 (reqOf L g grp)) ∧
        t'.regs 7273 = some (w32 (min32 (addi grp 31) (batchOf p false))) ∧
        t'.regs 8990 = some (addrS p.cuQBase (reqOf L g grp)) ∧ t'.sub = 0 ∧ t'.acc = [] ∧
        t'.fault = none := by
    clear hst hrl h685 h7142
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_868, Paths6.path_entry_869, Paths6.path_entry_870,
        hpc, hflt, hba, h1618, h1619, h7268, h7273, hlane, hcuq, hge', hgt',
        reqOf, batchOf, scmp, b32, b64, w32, r32, i32, truncBits]
    · refine ⟨rfl, by over_fresh, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [reqOf, add32, w32, r32, truncBits]
      · simp [min32, addi, batchOf, w32, r32, i32, truncBits,
          PTX.compare]
      · simp [addrS, reqOf, add32, r32, truncBits]
  obtain ⟨t', hx, hpc', hfr, h1621, h7273', h8990, hsub', hacc', hf'⟩ := hex
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
      1612, 1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268] : List Nat) →
      t'.regs r = t.regs r := hfr
  have hat' : Control.AtD p L g ⟨.word .loop,
      { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
    have hmem : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
        1612, 1613, 1614, 1615, 1616] : List Nat) → t'.regs r = t.regs r := fun r hr' =>
      hr r (List.mem_append_left _ hr' : r ∈ _ ++ [7277, 685, 7142, 1618, 1619, 7268])
    refine ⟨hpc', hsub', hacc', hf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact startRegs_frame hst (fun r hr' => hmem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega))
    · exact roleLane_frame hrl (fun r hr' => hmem r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega))
    · rw [dstRegAt_mem (r := 7277) (by decide)]; exact (hr 7277 (by simp)).trans hba
    · rw [dstRegAt_mem (r := 685) (by decide)]; exact (hr 685 (by simp)).trans h685
    · rw [dstRegAt_mem (r := 7142) (by decide)]; exact (hr 7142 (by simp)).trans h7142
    · rw [dstRegAt_mem (r := 1618) (by decide)]; exact (hr 1618 (by simp)).trans h1618
    · rw [dstRegAt_mem (r := 1619) (by decide)]; exact (hr 1619 (by simp)).trans h1619
    · rw [dstRegAt_mem (r := 1621) (by decide)]; exact h1621
    · rw [dstRegAt_mem (r := 7268) (by decide)]; exact (hr 7268 (by simp)).trans h7268
    · rw [dstRegAt_mem (r := 7273) (by decide)]; exact h7273'
    · rw [dstRegAt_mem (r := 8990) (by decide)]; exact h8990
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_868_ok Paths6.path_entry_869_ok) Paths6.path_entry_870_ok) hx, hat'⟩

private theorem exec_loopHead_false {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7810) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 acc))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 v.sc.tot))
    (h7273 : t.regs 7273 = some (w32 grp)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc)) t' ∧
      (Control.code p L g).inv
        (Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc)) := by
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p false) = true
  · have hd : loopHead p L g false (D.mk' s0 v.scheduler) grp acc =
        scanExit p false (D.mk' s0 v.scheduler) (min32 (addi grp 31) (batchOf p false))
          (addi (ctaW L g) 1) := by
      simp only [loopHead, D.ite, hge, ↓reduceIte]
    rw [hd]
    exact w9_lhf_ge hcl hpc hflt hst hrl hba h685 h7142 h1618 h1619 h7270 h7271 h7272 h7273 hge
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false := by
      cases h : scmp .ge .s (addi grp 31) (batchOf p false) <;> simp_all
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true
    · have hd : Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc) =
          ⟨.down .loop, { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ := by
        simp only [loopHead, D.ite, hge', hgt, Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w9_lhf_down (v := v) (acc := acc) hpc hflt hst hrl hba h685 h7142
        h1618 h1619 h7268 h7273 hge' hgt
      exact ⟨t', h1, h2, .inl rfl⟩
    · have hgt' : scmp .gt .s (reqOf L g grp) (batchOf p false) = false := by
        cases h : scmp .gt .s (reqOf L g grp) (batchOf p false) <;> simp_all
      have hd : Control.erase (loopHead p L g false (D.mk' s0 v.scheduler) grp acc) =
          ⟨.word .loop, { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ := by
        simp only [loopHead, D.ite, hge', hgt', Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w9_lhf_word (v := v) (acc := acc) hpc hflt hst hrl hba h685 h7142
        h1618 h1619 h7268 h7273 hge' hgt'
      exact ⟨t', h1, h2, .inl rfl⟩

private theorem exec_scanExit_true {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {gx cur : BitVec 64} {t : TState}
    (hpc : t.pc = 9187) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 v.sc.tot))
    (h7285 : t.regs 7285 = some (w32 gx))
    (h7286 : t.regs 7286 = some (w32 cur)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur)) t' ∧
      (Control.code p L g).inv
        (Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur)) := by
  by_cases hge : scmp .ge .s gx (batchOf p true) = true
  · obtain ⟨t', hx, hat'⟩ :
        ∃ t', execPath Assumptions.all L g Paths6.path_entry_1086 t = some t' ∧
          Control.AtD p L g ⟨.wend true, v, 0⟩ t' := by
      apply Exists.intro; constructor
      · pcc_corr [Paths6.path_entry_1086, hpc, hflt, h7153, h7285, hge, batchOf, paramW, scmp,
          w32, r32, i32, truncBits]
      · refine ⟨rfl, hsub, hacc, rfl, startRegs_frame hst (by over_fresh), ?_, ?_⟩
        · rw [dstRegAt_mem (r := 7131) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7131
        · rw [dstRegAt_mem (r := 7287) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
    have hd : Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur) =
        ⟨.wend true, v, 0⟩ := by
      simp [scanExit, D.ite, hge, D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau Paths6.path_entry_1086_ok hx, hat', .inl rfl⟩
  · have hge' : scmp .ge .s gx (batchOf p true) = false := by
      cases h : scmp .ge .s gx (batchOf p true) <;> simp_all
    obtain ⟨t', hx, hat'⟩ :
        ∃ t', execPath Assumptions.all L g (Paths6.path_entry_1086 ++ Paths6.path_entry_1087) t =
          some t' ∧ Control.AtD p L g
            ⟨.vote true, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ t' := by
      apply Exists.intro; constructor
      · pcc_corr [Paths6.path_entry_1086, Paths6.path_entry_1087, hpc, hflt, h1618, h7153,
          h7143, h7283, h7284, h7285, h7286, hge', batchOf, paramW, scmp, w32, r32, i32,
          truncBits]
      · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
          roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [dstRegAt_mem (r := 1618) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
        · rw [dstRegAt_mem (r := 7131) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7131
        · rw [dstRegAt_mem (r := 769) (by decide)]
          simp [mad32, sub32, mul32, scmp, scmpi, r32, truncBits, PTX.compare,
            corr_mod32_mod64_lit, (w9_lt_cast _).1,
            (w9_lt_cast _).2.1, (w9_lt_cast _).2.2.1, (w9_lt_cast _).2.2.2]
        · rw [dstRegAt_mem (r := 7282) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7282
        · rw [dstRegAt_mem (r := 7283) (by decide)]
          simpa [PTX.V5.Tactics.reduceToRegsOver] using h7283
        · rw [dstRegAt_mem (r := 7287) (by decide)]
          simp [w32, i32, corr_trunc32_ofNat]
    have hd : Control.erase (scanExit p true (D.mk' s0 v.scheduler) gx cur) =
        ⟨.vote true, { v with sc := { v.sc with gx := gx, cur := cur } }, 0⟩ := by
      simp [scanExit, D.ite, hge', D.mk', Control.erase, Control.V.scheduler]
    rw [hd]
    exact ⟨t', execPath_tau
      (Step.checkCodeTable_append Paths6.path_entry_1086_ok Paths6.path_entry_1087_ok) hx,
      hat', .inl rfl⟩

private theorem w11_lht_ge {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 v.sc.tot))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge : scmp .ge .s (addi grp 31) (batchOf p true) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (scanExit p true (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p true)) (addi (ctaW L g) 1))) t' ∧
      (Control.code p L g).inv (Control.erase (scanExit p true (D.mk' s0 v.scheduler)
        (min32 (addi grp 31) (batchOf p true)) (addi (ctaW L g) 1))) := by
  obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7285_1, h7286_1⟩ :
      ∃ t1, execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1085) t =
        some t1 ∧ t1.pc = 9187 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
          t1.regs r = t.regs r) ∧
        t1.regs 7285 = some (w32 (min32 (addi grp 31) (batchOf p true))) ∧
        t1.regs 7286 = some (w32 (addi (ctaW L g) 1)) := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1085, hpc, hflt, h1618, h7153, h1658,
        h7285, hge, hcl, batchOf, paramW, scmp, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, by over_fresh, ?_, ?_⟩
      · simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
      · simp [addi, w32, r32, i32, truncBits]
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
      1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat) →
      t1.regs r = t.regs r := hfr1
  obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_true (s0 := s0) (v := v) hpc1 hsub1 hacc1 hf1
    (startRegs_frame hst (fun r hr' => hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
    (roleLane_frame hrl (fun r hr' => hr r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
    ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
    ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
    ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
    ((hr 7284 (by simp)).trans h7284) h7285_1 h7286_1
  exact ⟨t2, (execPath_tau
    (Step.checkCodeTable_append Paths6.path_entry_1072_ok Paths6.path_entry_1085_ok) hx1).trans
    hrt2, hat2, hinv2⟩

private theorem w11_lht_down {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false)
    (hgt : scmp .gt .s (reqOf L g grp) (batchOf p true) = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.down .loop2,
        { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  obtain ⟨t', hx, hat'⟩ :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1073 ++
          Paths6.path_entry_1075) t = some t' ∧
        Control.AtD p L g ⟨.down .loop2,
          { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } }, 0⟩ t' := by
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1073, Paths6.path_entry_1075,
        hpc, hflt, h1618, h7153, h1658, h7280, h7285, hlane, hge', hgt,
        reqOf, batchOf, paramW, scmp, w32, r32, i32, truncBits]
    · refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by over_fresh),
        roleLane_frame hrl (by over_fresh), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [dstRegAt_mem (r := 1618) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1618
      · rw [dstRegAt_mem (r := 7131) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7131
      · rw [dstRegAt_mem (r := 7153) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7153
      · rw [dstRegAt_mem (r := 7143) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7143
      · rw [dstRegAt_mem (r := 1658) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h1658
      · rw [dstRegAt_mem (r := 1660) (by decide)]
        simp [reqOf, add32, w32, r32, truncBits]
      · rw [dstRegAt_mem (r := 7280) (by decide)]
        simpa [PTX.V5.Tactics.reduceToRegsOver] using h7280
      · rw [dstRegAt_mem (r := 7285) (by decide)]
        simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
      · rw [dstRegAt_mem (r := 756) (by decide)]
        simp [scmpi, laneW, r32, i32, truncBits, corr_mod32_mod64_lit, PTX.compare, w9_eq_cast]
      · rw [dstRegAt_mem (r := 7281) (by decide)]
        simp [w32, i32, corr_trunc32_ofNat]
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_1072_ok Paths6.path_entry_1073_ok) Paths6.path_entry_1075_ok) hx, hat'⟩

private theorem w11_lht_word {p : Params} {L : Launch} {g : Nat} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7285 : t.regs 7285 = some (w32 grp))
    (hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false)
    (hgt' : scmp .gt .s (reqOf L g grp) (batchOf p true) = false) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g ⟨.word .loop2,
        { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
  have hlane : t.regs 1616 = some (w32 (laneW L g)) := reg_of_dst hrl.2.2
  have hcuq : t.regs 7506 = some (b64 p.cuQBase) :=
    rStart_eq.2.2.2.2.2.2.2.2.2.2 ▸ hst.2.2.2.2.2.2.2.2.2.2
  have hex :
      ∃ t', execPath Assumptions.all L g (Paths6.path_entry_1072 ++ Paths6.path_entry_1073 ++
          Paths6.path_entry_1074) t = some t' ∧ t'.pc = 9144 ∧
        (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612, 1613,
          1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280] : List Nat),
          t'.regs r = t.regs r) ∧
        t'.regs 1660 = some (w32 (reqOf L g grp)) ∧
        t'.regs 7285 = some (w32 (min32 (addi grp 31) (batchOf p true))) ∧
        t'.regs 9533 = some (addrS p.cuQBase (reqOf L g grp)) ∧ t'.sub = 0 ∧ t'.acc = [] ∧
        t'.fault = none := by
    clear hst hrl h7131 h7143
    apply Exists.intro; constructor
    · pcc_corr [Paths6.path_entry_1072, Paths6.path_entry_1073, Paths6.path_entry_1074,
        hpc, hflt, h1618, h7153, h1658, h7280, h7285, hlane, hcuq, hge', hgt',
        reqOf, batchOf, paramW, scmp, b64, w32, r32, i32, truncBits]
    · refine ⟨rfl, by over_fresh, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [reqOf, add32, w32, r32, truncBits]
      · simp [min32, addi, batchOf, paramW, w32, r32, i32, truncBits, PTX.compare]
      · simp [addrS, reqOf, add32, r32, truncBits]
  obtain ⟨t', hx, hpc', hfr, h1660, h7285', h9533, hsub', hacc', hf'⟩ := hex
  have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
      1612, 1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280] : List Nat) →
      t'.regs r = t.regs r := hfr
  have hat' : Control.AtD p L g ⟨.word .loop2,
      { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ t' := by
    have hmem : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506,
        1612, 1613, 1614, 1615, 1616] : List Nat) → t'.regs r = t.regs r := fun r hr' =>
      hr r (List.mem_append_left _ hr' : r ∈ _ ++ [1618, 7131, 7153, 7143, 1658, 7280])
    refine ⟨hpc', hsub', hacc', hf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact startRegs_frame hst (fun r hr' => hmem r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega))
    · exact roleLane_frame hrl (fun r hr' => hmem r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega))
    · rw [dstRegAt_mem (r := 1618) (by decide)]; exact (hr 1618 (by simp)).trans h1618
    · rw [dstRegAt_mem (r := 7131) (by decide)]; exact (hr 7131 (by simp)).trans h7131
    · rw [dstRegAt_mem (r := 7153) (by decide)]; exact (hr 7153 (by simp)).trans h7153
    · rw [dstRegAt_mem (r := 7143) (by decide)]; exact (hr 7143 (by simp)).trans h7143
    · rw [dstRegAt_mem (r := 1658) (by decide)]; exact (hr 1658 (by simp)).trans h1658
    · rw [dstRegAt_mem (r := 1660) (by decide)]; exact h1660
    · rw [dstRegAt_mem (r := 7280) (by decide)]; exact (hr 7280 (by simp)).trans h7280
    · rw [dstRegAt_mem (r := 7285) (by decide)]; exact h7285'
    · rw [dstRegAt_mem (r := 9533) (by decide)]; exact h9533
  exact ⟨t', execPath_tau (Step.checkCodeTable_append (Step.checkCodeTable_append
    Paths6.path_entry_1072_ok Paths6.path_entry_1073_ok) Paths6.path_entry_1074_ok) hx, hat'⟩

private theorem exec_loopHead_true {p : Params} {L : Launch} {g : Nat} {s0 : Site} {v : V}
    {grp acc : BitVec 64} {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9133) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 acc))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 v.sc.tot))
    (h7285 : t.regs 7285 = some (w32 grp)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g (Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc)) t' ∧
      (Control.code p L g).inv
        (Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc)) := by
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p true) = true
  · have hd : loopHead p L g true (D.mk' s0 v.scheduler) grp acc =
        scanExit p true (D.mk' s0 v.scheduler) (min32 (addi grp 31) (batchOf p true))
          (addi (ctaW L g) 1) := by
      simp only [loopHead, D.ite, hge, ↓reduceIte]
    rw [hd]
    exact w11_lht_ge hcl hpc hflt hst hrl h1618 h7131 h7153 h7143 h1658 h7282 h7283 h7284 h7285
      hge
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p true) = false := by
      cases h : scmp .ge .s (addi grp 31) (batchOf p true) <;> simp_all
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p true) = true
    · have hd : Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc) =
          ⟨.down .loop2, { v with sc := { v.sc with grp := grp, acc := acc, w := i32 0 } },
            0⟩ := by
        simp only [loopHead, D.ite, hge', hgt, Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w11_lht_down (v := v) (acc := acc) hpc hflt hst hrl h1618 h7131
        h7153 h7143 h1658 h7280 h7285 hge' hgt
      exact ⟨t', h1, h2, .inl rfl⟩
    · have hgt' : scmp .gt .s (reqOf L g grp) (batchOf p true) = false := by
        cases h : scmp .gt .s (reqOf L g grp) (batchOf p true) <;> simp_all
      have hd : Control.erase (loopHead p L g true (D.mk' s0 v.scheduler) grp acc) =
          ⟨.word .loop2, { v with sc := { v.sc with grp := grp, acc := acc } }, 0⟩ := by
        simp only [loopHead, D.ite, hge', hgt', Bool.false_eq_true, ↓reduceIte, loopOf]; rfl
      rw [hd]
      obtain ⟨t', h1, h2⟩ := w11_lht_word (v := v) (acc := acc) hpc hflt hst hrl h1618 h7131
        h7153 h7143 h1658 h7280 h7285 hge' hgt'
      exact ⟨t', h1, h2, .inl rfl⟩

private theorem w11_stepAt_rtg {C : SiteMachine .deferred kernel Assumptions.all L g} {d : C.D}
    {ins : Instr} (hcode : kernel.code[C.pc d]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : C.guardOk d ins.guard)
    (hpost : ∀ {t e u}, C.AtD d t → C.inv d →
      Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      C.next d e = some none ∨ ∃ d' t', C.next d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ C.AtD d' t' ∧ C.inv d') :
    StepAtL C d where
  site := fun _ => ⟨ins, hcode, hloc, hguard⟩
  step := by
    intro t e u ins' ha hi hc hf
    obtain rfl : ins' = ins := Option.some.inj (hc.symm.trans hcode)
    rcases hpost ha hi hf with hn | ⟨d', t', hn, hr, had, hid⟩
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨d', t', hn, hr, .inl ⟨had, hid⟩⟩)

private theorem w11_mask {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := rfl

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

private theorem w11_tot_first {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7802) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  obtain ⟨t0, hx0, hpc0, hf0, hsub0, hacc0, hfr0, h1618, h7274⟩ := w11_tf_a hpc hflt h7142 h7272
  have hr0 : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
      1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat) →
      t0.regs r = t.regs r := hfr0
  have hrt0 := execPath_tau (checkCodeTable_take Paths6.path_entry_866_ok 2) hx0
  by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hf1, hsub1, hacc1, hfr1, h7273⟩ := w11_tf_b hpc0 hf0 h1618 h7274 hgt
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat) →
        t1.regs r = t.regs r := fun r hr' =>
      (hfr1 r (List.mem_append_left [1618, 7274] hr')).trans (hr0 r hr')
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_false (s0 := .total .first) (v := v1)
      (gx := i32 0) (cur := mul32 x (headsW p))
      hpc1 (hsub1.trans (hsub0.trans hsub)) (hacc1.trans (hacc0.trans hacc)) hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hfr1 1618 (by simp)).trans h1618)
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) h7273 ((hfr1 7274 (by simp)).trans h7274)
    have hd : afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x =
        scanExit p false (D.mk' (.total .first) v1.scheduler) (i32 0) (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, hrt0.trans ((execPath_tau (checkCodeTable_drop Paths6.path_entry_866_ok 2)
      hx1).trans hrt2), hat2, hinv2⟩
  · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by
      cases h : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hf1, hfr1, h1619, h7268, h7273⟩ :=
      w11_tf_c hpc0 hf0 h1618 h7274 hgt'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271, 7272] : List Nat) →
        t1.regs r = t.regs r := fun r hr' =>
      (hfr1 r (List.mem_append_left [1618] hr')).trans (hr0 r hr')
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_false (s0 := .total .first) (v := v1)
      (acc := mul32 x (headsW p)) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hfr1 1618 (by simp)).trans h1618) h1619 h7268
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) h7273
    have hd : afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x =
        loopHead p L g false (D.mk' (.total .first) v1.scheduler) (i32 0)
          (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt', Bool.false_eq_true, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, hrt0.trans ((execPath_tau (Step.checkCodeTable_append
      (checkCodeTable_drop Paths6.path_entry_866_ok 2) Paths6.path_entry_867_ok) hx1).trans
      hrt2), hat2, hinv2⟩

private theorem w11_total_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .first, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_344 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, hba, h685, h7142, h7270, h7271⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hba
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 7270) (by decide)] at h7270
  rw [dstRegAt_mem (r := 7271) (by decide)] at h7271
  have hva : readValue L g t 32 (.reg 7271) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7271, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_344
    Shard6.code_shfl_344 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 7277, 685, 7142, 7270, 7271] : List Nat),
          (PTX.next (setReg t 7272 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_first (v := v) (x := x)
        (t := PTX.next (setReg t 7272 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hsub0)
        (by simpa [PTX.next, setReg] using hacc0) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 7277 (by simp)).trans hba) ((hne 685 (by simp)).trans h685)
        ((hne 7142 (by simp)).trans h7142) ((hne 7270 (by simp)).trans h7270)
        ((hne 7271 (by simp)).trans h7271) (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .first (D.mk' (.total .first) v.scheduler) x),
        t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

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

private theorem w11_tot_loop {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 7860) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (hba : t.regs 7277 = some (b32 p.batch))
    (h685 : t.regs 685 = some (.pred (skipFirst p L g)))
    (h7142 : t.regs 7142 = some (w32 (headsW p)))
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h1619 : t.regs 1619 = some (w32 (addi (ctaW L g) 1)))
    (h7268 : t.regs 7268 = some (w32 v.sc.acc))
    (h7273 : t.regs 7273 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p false))))
    (h7270 : t.regs 7270 = some (w32 v.sc.tl))
    (h7271 : t.regs 7271 = some (w32 (prefixD L g v.sc)))
    (h7272 : t.regs 7272 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  have hok := Step.checkCodeTable_append Paths6.path_entry_880_ok Paths6.path_entry_881_ok
  by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hf1, hfr1, h7268'⟩ := w11_tl_a hpc hflt h1618 h7142 h7268 h7272 hle
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7273, 7270, 7271,
        7272] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_false (s0 := .total .loop) (v := v1)
      (grp := min32 (addi v.sc.grp 31) (batchOf p false))
      (acc := mad32 x (headsW p) v.sc.acc) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hr 1618 (by simp)).trans h1618)
      ((hr 1619 (by simp)).trans h1619) h7268'
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) ((hr 7273 (by simp)).trans h7273)
    have hd : afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x =
        loopHead p L g false (D.mk' (.total .loop) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p false)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩
  · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
      cases h : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7274⟩ :=
      w11_tl_b hpc hflt h1618 h7142 h7268 h7272 hle'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 7273, 7270, 7271,
        7272] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_false (s0 := .total .loop) (v := v1)
      (gx := min32 (addi v.sc.grp 31) (batchOf p false))
      (cur := mad32 x (headsW p) v.sc.acc) hpc1 hsub1 hacc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 7277 (by simp)).trans hba) ((hr 685 (by simp)).trans h685)
      ((hr 7142 (by simp)).trans h7142) ((hr 1618 (by simp)).trans h1618)
      ((hr 7270 (by simp)).trans h7270) ((hr 7271 (by simp)).trans h7271)
      ((hr 7272 (by simp)).trans h7272) ((hr 7273 (by simp)).trans h7273) h7274
    have hd : afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x =
        scanExit p false (D.mk' (.total .loop) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p false)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle', Bool.false_eq_true,
        ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩

private theorem w11_total_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .loop, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_351 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, -, -, hflt0, hst, hrl, hba, h685, h7142, h1618, h1619, h7268, h7273, h7270,
    h7271⟩ := hat
  rw [dstRegAt_mem (r := 7277) (by decide)] at hba
  rw [dstRegAt_mem (r := 685) (by decide)] at h685
  rw [dstRegAt_mem (r := 7142) (by decide)] at h7142
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 1619) (by decide)] at h1619
  rw [dstRegAt_mem (r := 7268) (by decide)] at h7268
  rw [dstRegAt_mem (r := 7273) (by decide)] at h7273
  rw [dstRegAt_mem (r := 7270) (by decide)] at h7270
  rw [dstRegAt_mem (r := 7271) (by decide)] at h7271
  have hva : readValue L g t 32 (.reg 7271) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7271, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_351
    Shard6.code_shfl_351 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 7277, 685, 7142, 1618, 1619, 7268, 7273, 7270,
          7271] : List Nat),
          (PTX.next (setReg t 7272 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_loop (v := v) (x := x)
        (t := PTX.next (setReg t 7272 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 7277 (by simp)).trans hba) ((hne 685 (by simp)).trans h685)
        ((hne 7142 (by simp)).trans h7142) ((hne 1618 (by simp)).trans h1618)
        ((hne 1619 (by simp)).trans h1619) ((hne 7268 (by simp)).trans h7268)
        ((hne 7273 (by simp)).trans h7273) ((hne 7270 (by simp)).trans h7270)
        ((hne 7271 (by simp)).trans h7271) (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .loop (D.mk' (.total .loop) v.scheduler) x),
        t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

private theorem w11_ts_b {p : Params} {L : Launch} {g : Nat} {x : BitVec 64} {t : TState}
    (hpc : t.pc = 9126) (hflt : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7284 : t.regs 7284 = some (w32 x))
    (hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true) :
    ∃ t1, execPath Assumptions.all L g Paths6.path_entry_1070 t = some t1 ∧
      t1.pc = 9187 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      (∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
            1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat),
            t1.regs r = t.regs r) ∧
      t1.regs 7285 = some (w32 (i32 0)) ∧
      t1.regs 7286 = some (w32 (mul32 x (headsW p))) := by
  apply Exists.intro; constructor
  · pcc_corr [Paths6.path_entry_1070, hpc, hflt, h1618, h7143, h7284, hgt, scmp, mul32, w32,
      r32, i32, truncBits]
  · refine ⟨rfl, hsub, hacc, rfl, by over_fresh, ?_, ?_⟩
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

private theorem w11_tot_second {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9126) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7285, h7286⟩ :=
      w11_ts_b hpc hflt hsub hacc h1618 h7143 h7284 hgt
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat) →
        t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_true (s0 := .total .second) (v := v1)
      (gx := i32 0) (cur := mul32 x (headsW p)) hpc1 hsub1 hacc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) h7285 h7286
    have hd : afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x =
        scanExit p true (D.mk' (.total .second) v1.scheduler) (i32 0) (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau Paths6.path_entry_1070_ok hx1).trans hrt2, hat2, hinv2⟩
  · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by
      cases h : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hf1, hfr1, h1658, h7280, h7285⟩ :=
      w11_ts_c hpc hflt h1618 h7143 h7284 hgt'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283, 7284] : List Nat) →
        t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_true (s0 := .total .second) (v := v1)
      (grp := i32 0) (acc := mul32 x (headsW p)) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143) h1658 h7280
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) h7285
    have hd : afterTotal p L g .second (D.mk' (.total .second) v.scheduler) x =
        loopHead p L g true (D.mk' (.total .second) v1.scheduler) (i32 0)
          (mul32 x (headsW p)) := by
      simp only [afterTotal, D.ite, hgt', Bool.false_eq_true, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau (Step.checkCodeTable_append Paths6.path_entry_1070_ok
      Paths6.path_entry_1071_ok) hx1).trans hrt2, hat2, hinv2⟩

private theorem w11_total_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .second, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_360 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, hsub0, hacc0, hflt0, hst, hrl, h1618, h7131, h7153, h7143, h7282, h7283⟩ := hat
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 7131) (by decide)] at h7131
  rw [dstRegAt_mem (r := 7153) (by decide)] at h7153
  rw [dstRegAt_mem (r := 7143) (by decide)] at h7143
  rw [dstRegAt_mem (r := 7282) (by decide)] at h7282
  rw [dstRegAt_mem (r := 7283) (by decide)] at h7283
  have hva : readValue L g t 32 (.reg 7283) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7283, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_360
    Shard6.code_shfl_360 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7282, 7283] : List Nat),
          (PTX.next (setReg t 7284 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_second (v := v) (x := x)
        (t := PTX.next (setReg t 7284 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hsub0)
        (by simpa [PTX.next, setReg] using hacc0) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 1618 (by simp)).trans h1618) ((hne 7131 (by simp)).trans h7131)
        ((hne 7153 (by simp)).trans h7153) ((hne 7143 (by simp)).trans h7143)
        ((hne 7282 (by simp)).trans h7282) ((hne 7283 (by simp)).trans h7283)
        (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .second (D.mk' (.total .second) v.scheduler)
        x), t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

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

private theorem w11_tot_loop2 {p : Params} {L : Launch} {g : Nat} {v : V} {x : BitVec 64}
    {t : TState}
    (hcl : scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false)
    (hpc : t.pc = 9183) (hflt : t.fault = none)
    (hst : StartRegs p L g t) (hrl : RoleLaneRegs L g t)
    (h1618 : t.regs 1618 = some (w32 (ctaW L g)))
    (h7131 : t.regs 7131 = some (sbi L 232))
    (h7153 : t.regs 7153 = some (w32 (paramW p.batch)))
    (h7143 : t.regs 7143 = some (w32 (headsW p)))
    (h1658 : t.regs 1658 = some (w32 (addi (ctaW L g) 1)))
    (h7280 : t.regs 7280 = some (w32 v.sc.acc))
    (h7285 : t.regs 7285 = some (w32 (min32 (addi v.sc.grp 31) (batchOf p true))))
    (h7282 : t.regs 7282 = some (w32 v.sc.tl))
    (h7283 : t.regs 7283 = some (w32 (prefixD L g v.sc)))
    (h7284 : t.regs 7284 = some (w32 x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      Control.AtD p L g
        (Control.erase (afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x)) t' ∧
      (Control.code p L g).inv
        (Control.erase (afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x)) := by
  let v1 : V := { v with sc := { v.sc with tot := x } }
  have hok := Step.checkCodeTable_append Paths6.path_entry_1084_ok Paths6.path_entry_1085_ok
  by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
  · obtain ⟨t1, hx1, hpc1, hf1, hfr1, h7280'⟩ := w11_tl2_a hpc hflt h1618 h7143 h7280 h7284 hle
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7285, 7282, 7283,
        7284] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_loopHead_true (s0 := .total .loop2) (v := v1)
      (grp := min32 (addi v.sc.grp 31) (batchOf p true))
      (acc := mad32 x (headsW p) v.sc.acc) hcl hpc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
      ((hr 1658 (by simp)).trans h1658) h7280'
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) ((hr 7285 (by simp)).trans h7285)
    have hd : afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x =
        loopHead p L g true (D.mk' (.total .loop2) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p true)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle, ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩
  · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
      cases h : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) <;> simp_all
    obtain ⟨t1, hx1, hpc1, hsub1, hacc1, hf1, hfr1, h7286⟩ :=
      w11_tl2_b hpc hflt h1618 h7143 h7280 h7284 hle'
    have hr : ∀ r, r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
        1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 7285, 7282, 7283,
        7284] : List Nat) → t1.regs r = t.regs r := hfr1
    obtain ⟨t2, hrt2, hat2, hinv2⟩ := exec_scanExit_true (s0 := .total .loop2) (v := v1)
      (gx := min32 (addi v.sc.grp 31) (batchOf p true))
      (cur := mad32 x (headsW p) v.sc.acc) hpc1 hsub1 hacc1 hf1
      (startRegs_frame hst (fun r hr' => hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
      (roleLane_frame hrl (fun r hr' => hr r (by
        simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr' ⊢; omega)))
      ((hr 1618 (by simp)).trans h1618) ((hr 7131 (by simp)).trans h7131)
      ((hr 7153 (by simp)).trans h7153) ((hr 7143 (by simp)).trans h7143)
      ((hr 7282 (by simp)).trans h7282) ((hr 7283 (by simp)).trans h7283)
      ((hr 7284 (by simp)).trans h7284) ((hr 7285 (by simp)).trans h7285) h7286
    have hd : afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler) x =
        scanExit p true (D.mk' (.total .loop2) v1.scheduler)
          (min32 (addi v.sc.grp 31) (batchOf p true)) (mad32 x (headsW p) v.sc.acc) := by
      simp only [afterTotal, D.ite, scAt, Control.V.scheduler, hle', Bool.false_eq_true,
        ↓reduceIte, scanLate]; rfl
    rw [hd]
    exact ⟨t2, (execPath_tau hok hx1).trans hrt2, hat2, hinv2⟩

private theorem w11_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total .loop2, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  have hcl := w9_cta_succ_le hp hg
  refine w11_stepAt_rtg Shard6.code_shfl_367 rfl rfl ?_
  intro t e u hat hi hf
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨hpc0, -, -, hflt0, hst, hrl, h1618, h7131, h7153, h7143, h1658, h7280, h7285, h7282,
    h7283⟩ := hat
  rw [dstRegAt_mem (r := 1618) (by decide)] at h1618
  rw [dstRegAt_mem (r := 7131) (by decide)] at h7131
  rw [dstRegAt_mem (r := 7153) (by decide)] at h7153
  rw [dstRegAt_mem (r := 7143) (by decide)] at h7143
  rw [dstRegAt_mem (r := 1658) (by decide)] at h1658
  rw [dstRegAt_mem (r := 7280) (by decide)] at h7280
  rw [dstRegAt_mem (r := 7285) (by decide)] at h7285
  rw [dstRegAt_mem (r := 7282) (by decide)] at h7282
  rw [dstRegAt_mem (r := 7283) (by decide)] at h7283
  have hva : readValue L g t 32 (.reg 7283) = .ok (w32 (prefixD L g v.sc)) := by
    simp [readValue, readReg, h7283, pure, Except.pure]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) Shard6.code_shfl_367
    Shard6.code_shfl_367 w11_mask (by decide) hb32 hva rfl (readBits_imm (n := 31) (by decide))
    (readBits_imm (n := 31) (by decide)) hf
  obtain rfl := Option.some.inj hu
  cases recv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hne : ∀ r ∈ ([1062, 1069, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 1612,
          1613, 1614, 1615, 1616, 1618, 7131, 7153, 7143, 1658, 7280, 7285, 7282,
          7283] : List Nat),
          (PTX.next (setReg t 7284 (w32 x))).regs r = t.regs r := fun r hr =>
        setReg_regs_ne (by rintro rfl; revert hr; decide)
      obtain ⟨t', h1, h2, h3⟩ := w11_tot_loop2 (v := v) (x := x)
        (t := PTX.next (setReg t 7284 (w32 x))) hcl
        (by simp [PTX.next, setReg, hpc0, Site.pc]) (by simpa [PTX.next, setReg] using hflt0)
        (startRegs_frame hst (fun r hr' => hne r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; omega)))
        (roleLane_frame hrl (fun r hr' => hne r (by
          simp only [kRoleLane, kRowBase, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr' ⊢; omega)))
        ((hne 1618 (by simp)).trans h1618) ((hne 7131 (by simp)).trans h7131)
        ((hne 7153 (by simp)).trans h7153) ((hne 7143 (by simp)).trans h7143)
        ((hne 1658 (by simp)).trans h1658) ((hne 7280 (by simp)).trans h7280)
        ((hne 7285 (by simp)).trans h7285) ((hne 7282 (by simp)).trans h7282)
        ((hne 7283 (by simp)).trans h7283) (by simp [PTX.next, setReg])
      exact .inr ⟨Control.erase (afterTotal p L g .loop2 (D.mk' (.total .loop2) v.scheduler)
        x), t', rfl, h1, h2, h3⟩
    · exact .inl (by
        simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32, hbw])
  | _ => exact .inl (by
      simp [Control.code, Control.succ, Correction.succ, Control.D.scheduler, word32])

private theorem stepAt_total {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (sc : Epilogue.Scan) (v : V) (k : Fin 4) :
    StepAtL (Control.code p L g) ⟨.total sc, v, k⟩ := by
  cases sc with
  | first => exact w11_total_first hp hg v k
  | loop => exact w11_total_loop hp hg v k
  | second => exact w11_total_second hp hg v k
  | loop2 => exact w11_total_loop2 hp hg v k

/-! ## 6. Top-level `Control.stepAt` -/

public theorem stepAtL {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : Control.D) :
    StepAtL (Control.code p L g) d := by
  rcases d with ⟨site, v, k⟩
  cases site with
  | setmax => exact stepAt_setmax hp v k
  | bar1 => exact stepAt_bar1 hp v k
  | arr j => exact stepAt_arr hp j v k
  | word sc => exact stepAt_word hp sc v k
  | down sc => exact stepAt_down hp sc v k
  | up sc j => exact stepAt_up hp sc j v k
  | total sc => exact stepAt_total hp hg sc v k
  | vote late => exact stepAt_vote hp late v k
  | pre late => exact stepAt_pre hp late v k
  | tiles late => exact stepAt_tiles hp late v k
  | q0 => exact stepAt_q0 hp v k
  | q1 => exact stepAt_q1 hp v k
  | uk => exact stepAt_uk hp v k
  | nb i => exact stepAt_nb hp i v k
  | free => exact stepAt_free hp v k
  | rbar st => exact stepAt_rbar hp st v k
  | rscale st => exact stepAt_rscale hp st v k
  | rvote st => exact stepAt_rvote hp st v k
  | rld st c => exact stepAt_rld hp st c v k
  | rldw st c => exact stepAt_rldw hp st c v k
  | rst st c => exact stepAt_rst hp st c v k
  | rwait st => exact stepAt_rwait hp st v k
  | rarr st w => exact stepAt_rarr hp st w v k
  | farr0 => exact stepAt_farr0 hp v k
  | fbar st => exact stepAt_fbar hp st v k
  | fsum st => exact stepAt_fsum hp st v k
  | fmax st => exact stepAt_fmax hp st v k
  | farr st => exact stepAt_farr hp st v k
  | fw st w => exact stepAt_fw hp st w v k
  | fld st j => exact stepAt_fld hp st j v k
  | fwl st j => exact stepAt_fwl hp st j v k
  | fst st j h => exact stepAt_fst hp st j h v k
  | fence st => exact stepAt_fence hp st v k
  | fdone st w => exact stepAt_fdone hp st w v k
  | lse i => exact stepAt_lse hp i v k
  | wend late => exact stepAt_wend hp late v k
  | barEnd late => exact stepAt_barEnd hp late v k
  | exit late => exact stepAt_exit late v k

/-- Every correction control site obeys its step obligation. -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : Control.D) :
    (Control.code p L g).StepAt d :=
  (stepAtL hp hg d).stepAt

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control

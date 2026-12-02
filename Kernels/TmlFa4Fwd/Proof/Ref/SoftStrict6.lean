-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftMath
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
import Kernels.TmlFa4Fwd.Proof.Cert.Paths4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrictBase

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict.Tiles
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section


private theorem execLocalA_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hpc hop]
  simp [execLocalA, execLocalRule]

private theorem execInstr_core_eq {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  unfold execInstr
  cases t.fault with
  | some _ => rfl
  | none =>
    cases guardHolds t ins.guard with
    | error _ => rfl
    | ok b =>
      cases b
      · rfl
      · by_cases hloc : ins.op.isLocal = true
        · simp only [hloc, ↓reduceIte]
          rw [execLocalA_core hpc hop]
          simp [execLocalA, execLocalRule]
        · simp only [hloc, Bool.false_eq_true, ↓reduceIte]

private theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hcore : path.all (fun p =>
      !(Assumptions.swExp2Sites.contains p.1) && Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hcore
    obtain ⟨⟨hns, hop⟩, htl⟩ := hcore
    simp only [execPath]
    split
    · rename_i hpc
      have hnot : t.pc ∉ Assumptions.swExp2Sites := by
        rw [hpc]; intro hm; rw [List.contains_iff_mem.mpr hm] at hns; cases hns
      rw [execInstr_core_eq hnot hop]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih htl
    · rfl

private def kStart : List Nat :=
  [1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]

private theorem q3_execInstr_selp {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {t : TState} {c : Bool} {va vb : BitVec 64} (hf : t.fault = none)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg t p = .ok (.pred c))
    (ha : readValue L g t w a = .ok (.bits w va))
    (hb : readValue L g t w b = .ok (.bits w vb)) (hw : (Value.bits w va).bytes = w / 8)
    (hwb : (Value.bits w vb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩ t =
      some (PTX.next (setReg t d (.bits w (if c = true then va else vb)))) := by
  apply execInstr_unguarded hf hloc
  rw [execLocalA_nil, execLocal_selp rfl]
  simp only [execMove, hp, bind, Except.bind]
  cases c <;> simp [DType.width, ha, hb, hw, hwb, pure, Except.pure]

private theorem q3_execPath_cons_selp {L : Launch} {g pc pc0 sub d p w : Nat} {ik : IType}
    {a b : Opnd} {rest : List (Nat × Instr)} {m : List (Nat × Value)}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {t' : TState} {c : Bool}
    {va vb : BitVec 64} (hpc : pc = pc0)
    (hloc : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hp : readReg ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ p = .ok (.pred c))
    (ha : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w a = .ok (.bits w va))
    (hb : readValue L g ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ w b = .ok (.bits w vb))
    (hw : (Value.bits w va).bytes = w / 8) (hwb : (Value.bits w vb).bytes = w / 8)
    (hrest : execPath [] L g rest
      ⟨pc + 1, toRegsOver (insReg d (.bits w (if c = true then va else vb)) m) regs,
        cf, sub, acc, none⟩ = some t') :
    execPath [] L g
      ((pc0, ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩) :: rest)
      ⟨pc, toRegsOver m regs, cf, sub, acc, none⟩ = some t' := by
  have hx := q3_execInstr_selp rfl hloc hp ha hb hw hwb
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem q3_execInstr_div {L : Launch} {g d : Nat} {a b : Opnd} {t : TState}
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

private theorem q3_execPath_cons_div {L : Launch} {g pc pc0 sub d : Nat} {a b : Opnd}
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
  have hx := q3_execInstr_div rfl hloc ha hb hd
  simp only [PTX.next, setReg_mk_toRegsOver] at hx
  exact (execPath_cons_some hpc hx).trans hrest

private theorem q3_mod32_mod64 (n : Nat) :
    n % 4294967296 % 18446744073709551616 = n % 4294967296 := Nat.mod_eq_of_lt (by omega)

private theorem q3_mod64_mod32 (n : Nat) :
    n % 18446744073709551616 % 4294967296 = n % 4294967296 := Nat.mod_mod_of_dvd _ (by decide)

private theorem q3_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, q3_mod32_mod64, Nat.mod_mod, Nat.reducePow]

private theorem q3_trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

private theorem q3_toSigned32_trunc (x : BitVec 64) :
    toSigned 32 (truncBits 32 x) = toSigned 32 x := by
  simp only [toSigned, truncBits, BitVec.toNat_ofNat, q3_mod32_mod64, Nat.mod_mod,
    Nat.reducePow]

private theorem q3_trunc32_ite (c : Prop) [Decidable c] (a b : BitVec 64) :
    truncBits 32 (if c then a else b) = if c then truncBits 32 a else truncBits 32 b := by
  split_ifs <;> rfl

private theorem q3_execPath_ite_true {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : c) (h : execPath A L g path t1 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

private theorem q3_execPath_ite_false {A : List Assumption} {L : Launch} {g : Nat}
    {path : List (Nat × Instr)} {c : Prop} [Decidable c] {t1 t2 : TState} {r : Option TState}
    (hc : ¬ c) (h : execPath A L g path t2 = r) :
    execPath A L g path (if c then t1 else t2) = r := by
  simpa [hc] using h

local macro "q3_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | (pcc_unroll_step [Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           Int.ofNat_eq_natCast, $ts,*]
         try simp only [Bool.bne_false, Bool.bne_true, Bool.false_eq_true, Bool.not_false,
           Bool.not_true, ↓reduceIte, Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow,
           Nat.reduceMod, Int.ofNat_eq_natCast, $ts,*]
         try (first
           | (apply q3_execPath_ite_true; on_goal 1 =>
               (simp_all [PTX.compare, q3_mod32_mod64, q3_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  q3_trunc32_idem, q3_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done))
           | (apply q3_execPath_ite_false; on_goal 1 =>
               (simp_all [PTX.compare, q3_mod32_mod64, q3_mod64_mod32,
                  Nat.mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
                  q3_trunc32_idem, q3_toSigned32_trunc,
                  ge_iff_le, Int.ofNat_inj, Bool.not_eq_true', Bool.not_eq_false',
                  Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff,
                  Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
                  decide_eq_false_iff_not, Int.not_lt, $ts,*]
                (try grind)
                done)))
         try simp only [PTX.skip])
      | (apply q3_execPath_cons_selp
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
         (on_goal 1 => rfl)
         (on_goal 1 => rfl)
         (try simp only [PTX.V5.Tactics.reduceInsReg]))
      | (apply q3_execPath_cons_div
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
         (on_goal 1 => first | assumption | (simp only [$ts,*]; done))
         (try simp only [PTX.V5.Tactics.reduceInsReg]))))

local macro "q3_pcc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    try dsimp only [HAppend.hAppend, Append.append, List.append, List.take, List.drop, $ts,*]
    try pcc_over_init
    (repeat q3_step [$ts,*])
    try rfl))

private theorem q3_sub {l1 l2 : List Nat} (h : l1.all (fun r => l2.contains r) = true) :
    ∀ r ∈ l1, r ∈ l2 := fun r hr => by
  have := List.all_eq_true.mp h r hr
  simpa using this


private theorem q3_divOk_true {x y : BitVec 64} (h : divOk x y = true) :
    ∃ q, intDiv .s 32 (r32 x) (r32 y) = .ok q ∧ intBits 32 q = sdiv x y := by
  unfold divOk divOkAux sdiv divQAux at *
  cases hd : intDiv .s 32 (r32 x) (r32 y) with
  | ok q => exact ⟨q, rfl, rfl⟩
  | error f => simp [hd] at h

private def q3_r55 (x k h : BitVec 64) : BitVec 64 :=
  min32 (sel (scmp .gt .s (shrs (shl x 8) 3) k) (sel (scmp .gt .s (shrs (shl x 8) 4) k)
    (sel (scmp .gt .s (shrs (shl x 8) 5) k) (sel (scmp .gt .s (shrs (shl x 8) 6) k)
      (i32 1) (i32 2)) (i32 4)) (i32 8)) (i32 16)) h

private theorem q3_minmax : (IntOp.min false == IntOp.max false) = false := rfl

private theorem q3_n2 {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    (coords p L g c).n2 = sub32 (coords p L g c).n1
      (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1) (coords p L g c).d1) := rfl

private theorem q3_d2 {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    (coords p L g c).d2 =
      sel (scmp .gt .s (add32 (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1)
          (q3_r55 c.nt (paramW 800) (headsW p))) (q3_r55 c.nt (paramW 800) (headsW p)))
          (headsW p))
        (sub32 (headsW p) (mul32 (fdiv (coords p L g c).n1 (coords p L g c).d1)
          (q3_r55 c.nt (paramW 800) (headsW p))))
        (q3_r55 c.nt (paramW 800) (headsW p)) := by
  simp only [coords, q3_r55]

private theorem q3_row {p : Params} {L : Launch} {g : Nat} {c : ScanD} :
    rowOff p L g c = add32 (sub32 c.nt (sdiv (coords p L g c).n2 (coords p L g c).d2))
      (sel (scmp .eq .b (coords p L g c).n2
          (mul32 (coords p L g c).d2 (sdiv (coords p L g c).n2 (coords p L g c).d2)) ||
        scmpi .gt .s (xor32 (coords p L g c).d2 (coords p L g c).n2) (-1))
        (i32 (-1)) (i32 0)) := rfl

/-- Normalize a register value read off a run overlay against its abbreviation form. -/
local macro "q3_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [PTX.V5.Tactics.reduceToRegsOver, toRegsOver_nil, w32, min32, sel,
    scmp, scmpi, shl, shrs, shru, r32, i32, PTX.compare, q3_trunc32_idem, q3_trunc32_ite,
    paramW, headsW, gt_iff_lt, ge_iff_le, q3_minmax, Bool.false_eq_true, ↓reduceIte, add32,
    sub32, mul32, xor32, andi, addi, or32, fdiv, $ts,*]; try rfl))

private def q3_k1 : List Nat := kStart ++ [1215, 441, 7140, 7247, 7150, 2730]

private theorem q3_seg1 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    (hpc : t.pc = 3232) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2730 : t.regs 2730 = some (w32 c.nt))
    (h1221 : t.regs 1221 = some (w32 (sub32 c.cur (mul32 c.tot (headsW p)))))
    (h7245 : t.regs 7245 = some (w32 c.pv)) (h1072 : t.regs 1072 = some (w32 (ctaW L g)))
    (h7157 : t.regs 7157 = some (w32 (paramW 800)))
    (h7140 : t.regs 7140 = some (w32 (headsW p))) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_706.take 17) t = some t1 ∧
      t1.pc = 3249 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2732 = some (w32 (coords p L g c).n1) ∧
      t1.regs 2742 = some (w32 (q3_r55 c.nt (paramW 800) (headsW p))) ∧
      t1.regs 2743 = some (w32 (coords p L g c).d1) ∧
      ∀ r ∈ q3_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · q3_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2730, h1221, h7245, h1072, h7157, h7140,
      w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · q3_val [coords]
    · q3_val [q3_r55]
    · q3_val [coords, q3_r55]

private theorem q3_seg2 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {q : Int} (hpc : t.pc = 3249) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2732 : t.regs 2732 = some (w32 (coords p L g c).n1))
    (h2742 : t.regs 2742 = some (w32 (q3_r55 c.nt (paramW 800) (headsW p))))
    (h2743 : t.regs 2743 = some (w32 (coords p L g c).d1))
    (h7140 : t.regs 7140 = some (w32 (headsW p)))
    (hq : intDiv .s 32 (r32 (coords p L g c).n1) (r32 (coords p L g c).d1) = .ok q)
    (hqb : intBits 32 q = sdiv (coords p L g c).n1 (coords p L g c).d1) :
    ∃ t1, execPath Assumptions.all L g ((Paths4.path_entry_706.drop 17).take 15) t = some t1 ∧
      t1.pc = 3264 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 2750 = some (w32 (coords p L g c).n2) ∧
      t1.regs 2754 = some (w32 (coords p L g c).d2) ∧
      ∀ r ∈ q3_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · q3_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2732, h2742, h2743, h7140, hq, hqb, w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · rw [q3_n2]; q3_val []
    · rw [q3_d2]; q3_val []

private theorem q3_seg3 {p : Params} {L : Launch} {g : Nat} {t : TState} {c : ScanD}
    {q : Int} (hpc : t.pc = 3264) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (h2730 : t.regs 2730 = some (w32 c.nt))
    (h2750 : t.regs 2750 = some (w32 (coords p L g c).n2))
    (h2754 : t.regs 2754 = some (w32 (coords p L g c).d2))
    (h7247 : t.regs 7247 = some (w32 (chosen c)))
    (h7150 : t.regs 7150 = some (w32 (paramW p.batch)))
    (hq : intDiv .s 32 (r32 (coords p L g c).n2) (r32 (coords p L g c).d2) = .ok q)
    (hqb : intBits 32 q = sdiv (coords p L g c).n2 (coords p L g c).d2) :
    ∃ t1, execPath Assumptions.all L g (Paths4.path_entry_706.drop 32) t = some t1 ∧
      t1.pc = 3274 ∧ t1.fault = none ∧ t1.sub = 0 ∧ t1.acc = [] ∧
      t1.regs 7246 = some (w32 (rowOff p L g c)) ∧
      t1.regs 783 = some (.pred (scmp .lt .s (chosen c) (paramW p.batch))) ∧
      ∀ r ∈ q3_k1, t1.regs r = t.regs r := by
  apply Exists.intro; constructor
  · q3_pcc [Paths4.path_entry_706, hpc, hf, hs, ha, h2730, h2750, h2754, h7247, h7150, hq,
      hqb, w32]
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun r hr => toRegsOver_of_fresh
      (List.all_eq_true.mp (by simp only [List.map_cons, List.map_nil]; decide +kernel) r hr)⟩
    · rw [q3_row]; q3_val []
    · q3_val []

private theorem q3_app {L : Launch} {g : Nat} {p1 p2 : List (Nat × Instr)} {t t1 t2 : TState}
    (h1 : execPath Assumptions.all L g p1 t = some t1)
    (h2 : execPath Assumptions.all L g p2 t1 = some t2) :
    execPath Assumptions.all L g (p1 ++ p2) t = some t2 := by
  rw [PTX.V5.Cert.execPath_append, h1]; exact h2

private theorem q3_split3 (l : List (Nat × Instr)) (a b : Nat) :
    l = l.take a ++ ((l.drop a).take b ++ l.drop (a + b)) := by
  rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]


private def dstOfInstr (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some d :: _ => d | _ => 0
  | .int i => match i.dsts with | some d :: _ => d | _ => 0
  | .warp w => match w.dsts with | some d :: _ => d | _ => 0
  | .mem m => match m.dsts with | some d :: _ => d | _ => 0
  | .float f => match f.dsts with | some d :: _ => d | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait d .. => d
  | _ => 0

private theorem dstAt_shard {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstr ins == r
        | none => false) = true) :
    dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [dstAt, dstOfInstr, hc] at h ⊢ <;> exact h

private theorem dstAt_shard_all {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {ps : List (Nat × Nat)}
    (h : ps.all (fun p => decide (basePc ≤ p.1) &&
      match shard[p.1 - basePc]? with | some ins => dstOfInstr ins == p.2 | none => false) = true) :
    ∀ pc r, (pc, r) ∈ ps → dstAt pc = r := by
  intro pc r hp
  have hr := List.all_eq_true.mp h (pc, r) hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact dstAt_shard hslice hr.1 hr.2

set_option maxRecDepth 8192 in
private theorem rq_eq :
    dstAt 3104 = 1215 ∧ dstAt 3117 = 441 ∧ dstAt 3129 = 7140 ∧ dstAt 3217 = 1221 ∧
    dstAt 3224 = 7245 ∧ dstAt 3230 = 7150 ∧ dstAt 3229 = 7157 := by
  have hall := dstAt_shard_all Shard4.shardCode_ok
    (ps := [(3104, 1215), (3117, 441), (3129, 7140), (3217, 1221), (3224, 7245), (3230, 7150),
      (3229, 7157)]) (by decide +kernel)
  repeat' first
    | (constructor; · exact hall _ _ (by decide))
    | exact hall _ _ (by decide)

private theorem rq0_eq : dstAt 3101 = 7247 :=
  dstAt_shard Shard3.shardCode_ok (by decide) (by kernel_rfl)

private theorem rqs_eq : dstAt 35 = 1062 ∧ dstAt 174 = 1072 ∧ dstAt 25 = 2535 ∧
    dstAt 12 = 7502 := by
  have hall := dstAt_shard_all Shard0.shardCode_ok
    (ps := [(35, 1062), (174, 1072), (25, 2535), (12, 7502)]) (by decide +kernel)
  exact ⟨hall _ _ (by decide), hall _ _ (by decide), hall _ _ (by decide),
    hall _ _ (by decide)⟩

private theorem next_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne h]

/-- The typed state at pc 3274, after both divisions. -/
@[expose] def e3S : SX :=
  ([(7246, .bits 32), prdS 783, (1062, .bits 32), (2535, .bits 32), (7502, .bits 64),
    (7247, .bits 32), (1215, .bits 32), prdS 441], [])

/-- An anchored state of the crossing after site 3231. -/
@[expose] def aS3231_0 : SX :=
  ([
    prdS 480, (7246, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64),
    (7247, .bits 32), (1215, .bits 32), prdS 441],
  [])

theorem caS3231_0 : chkA 3274 3285 (e3S) aS3231_0 = true := by
  decide +kernel

/-- An anchored state of the crossing after site 3231. -/
@[expose] def aS3231_1 : SX :=
  ([],
  [])

theorem caS3231_1 : chkA 7733 7738 (aS3231_0) aS3231_1 = true := by
  decide +kernel

/-- An anchored state of the crossing after site 3231. -/
@[expose] def aS3231_2 : SX :=
  ([
    (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), (1215, .bits 32), prdS 441],
  [])

theorem caS3231_2 : chkA 3286 3369 (aS3231_0) aS3231_2 = true := by
  decide +kernel


/-- The crossing from pc 3274 to the next site. -/
theorem land3274 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3274) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped e3S.1 u) (hX : XTyped p e3S.2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3274) (hi := 3285) (st := e3S) aS3231_0 caS3231_0
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 3285) (pr := 480) (tgt := 7733) (neg := false) (uni := false)
    (env := (aS3231_0).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 7733) (hi := 7738) (st := aS3231_0) aS3231_1 caS3231_1
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7738) (by decide +kernel) (env := (aS3231_1).1)
      (xs := (aS3231_1).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 3286) (hi := 3369) (st := aS3231_0) aS3231_2 caS3231_2
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3369) (by decide +kernel) (env := (aS3231_2).1)
      (xs := (aS3231_2).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

private theorem envTyped_of_all {env : List (Nat × VTag)} {t : TState}
    (h : ∀ x ∈ env, ∃ v, t.regs x.1 = some v ∧ x.2.sat v) : EnvTyped env t := by
  intro r tg hl
  exact h (r, tg) (StrictEvent.mem_of_lookup hl)

/-- **The tile-count shuffle `tiles false` lands** once both of its divisions are defined. -/
theorem land3231 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {cd : Control.D} {t : TState} (hcs : cd.site = .tiles false)
    (hpc : t.pc = 3231) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (hst : Control.StartRegs p L g t) (hsr : Control.SiteRegs p L g cd t) {x : BitVec 64}
    (hd1 : divOk (coords p L g { cd.v.sc with nt := x }).n1
      (coords p L g { cd.v.sc with nt := x }).d1 = true)
    (hd2 : divOk (coords p L g { cd.v.sc with nt := x }).n2
      (coords p L g { cd.v.sc with nt := x }).d2 = true) :
    LandS p L g (PTX.next (setReg t 2730 (.bits 32 x))) := by
  obtain ⟨s, v, k, acc⟩ := cd
  simp only at hcs
  subst hcs
  obtain ⟨h1215, h441, h7140, -, -, -, h1221, -, h7247, h7245, h7150, h7157⟩ := hsr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := rq_eq
  obtain ⟨s1, s2, s3, s4⟩ := rqs_eq
  simp only [e1, e2, e3, e4, e5, e6, e7, rq0_eq] at h1215 h441 h7140 h1221 h7247 h7245 h7150 h7157
  have h1062 : t.regs 1062 = some (b32 (g % L.block / 32)) := by rw [← s1]; exact hst.1
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by rw [← s2]; exact hst.2.2.1
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by rw [← s3]; exact hst.2.2.2.2.1
  have h7502 : t.regs 7502 = some (b64 p.cuQBase) := by
    rw [← s4]; exact hst.2.2.2.2.2.2.2.2.2.1
  have hfr0 : ∀ r ∈ kStart ++ [1215, 441, 7140, 7247, 7150, 1221, 7245, 7157],
      (PTX.next (setReg t 2730 (.bits 32 x))).regs r = t.regs r :=
    fun r hr => next_setReg_ne (by rintro rfl; exact absurd hr (by decide))
  have hpc0 : (PTX.next (setReg t 2730 (.bits 32 x))).pc = 3232 := by
    simp [PTX.next, setReg, hpc]
  have hf0 : (PTX.next (setReg t 2730 (.bits 32 x))).fault = none := hf
  have hs0 : (PTX.next (setReg t 2730 (.bits 32 x))).sub = 0 := hs
  have ha0 : (PTX.next (setReg t 2730 (.bits 32 x))).acc = [] := ha
  have h2730 : (PTX.next (setReg t 2730 (.bits 32 x))).regs 2730 = some (w32 x) := by
    simp [PTX.next, setReg]
  generalize PTX.next (setReg t 2730 (.bits 32 x)) = t0 at *
  obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hn1, h55, hd1r, hfr1⟩ :=
    q3_seg1 (c := { v.sc with nt := x }) (p := p) hpc0 hf0 hs0 ha0 h2730
      ((hfr0 1221 (by decide)).trans h1221) ((hfr0 7245 (by decide)).trans h7245)
      ((hfr0 1072 (by decide)).trans h1072) ((hfr0 7157 (by decide)).trans h7157)
      ((hfr0 7140 (by decide)).trans h7140)
  obtain ⟨q1, hq1, hqb1⟩ := q3_divOk_true hd1
  obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hn2, hd2r, hfr2⟩ :=
    q3_seg2 hpc1 hf1 hs1 ha1 hn1 h55 hd1r
      ((hfr1 7140 (by decide)).trans ((hfr0 7140 (by decide)).trans h7140)) hq1 hqb1
  obtain ⟨q2, hq2, hqb2⟩ := q3_divOk_true hd2
  obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, h7246, h783, hfr3⟩ :=
    q3_seg3 (c := { v.sc with nt := x }) hpc2 hf2 hs2 ha2
      ((hfr2 2730 (by decide)).trans ((hfr1 2730 (by decide)).trans h2730)) hn2 hd2r
      ((hfr2 7247 (by decide)).trans ((hfr1 7247 (by decide)).trans
        ((hfr0 7247 (by decide)).trans h7247)))
      ((hfr2 7150 (by decide)).trans ((hfr1 7150 (by decide)).trans
        ((hfr0 7150 (by decide)).trans h7150))) hq2 hqb2
  have k3 : ∀ r ∈ kStart ++ [1215, 441, 7247], t3.regs r = t.regs r := fun r hr =>
    have hk : r ∈ q3_k1 := q3_sub (by decide +kernel) r hr
    (hfr3 r hk).trans ((hfr2 r hk).trans ((hfr1 r hk).trans
      (hfr0 r (q3_sub (by decide +kernel) r hr))))
  have hx706 : execPath Assumptions.all L g Paths4.path_entry_706 t0 = some t3 := by
    rw [q3_split3 Paths4.path_entry_706 17 15]
    exact q3_app hx1 (q3_app hx2 hx3)
  refine LandX.of_rtg (run_rtg (runPath_generic Paths4.path_entry_706_ok hx706)) ?_
  refine land3274 hp hpc3 hf3 hs3 ha3 ?_ (fun _ _ h => by simp [e3S] at h)
  apply envTyped_of_all
  intro y hy
  simp only [e3S, prdS, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, h7246, _, rfl⟩
  · exact ⟨_, h783, _, rfl⟩
  · exact ⟨_, (k3 1062 (by decide)).trans h1062, _, rfl⟩
  · exact ⟨_, (k3 2535 (by decide)).trans h2535, _, rfl⟩
  · exact ⟨_, (k3 7502 (by decide)).trans h7502, _, rfl⟩
  · exact ⟨_, (k3 7247 (by decide)).trans h7247, _, rfl⟩
  · exact ⟨_, (k3 1215 (by decide)).trans h1215, _, rfl⟩
  · exact ⟨_, (k3 441 (by decide)).trans h441, _, rfl⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict.Tiles

-- ===== L4 =====

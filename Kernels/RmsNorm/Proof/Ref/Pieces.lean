-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RmsNorm.Proof.Contracts
public import Lemmas.Flow.Code
public import Lemmas.Flow.Facts
public import Lemmas.Flow.UbStop
import Lemmas.Flow.Widen
import Lemmas.Flow.FloatOutcome
import Lemmas.Flow.FloatRun
import Lemmas.Flow.Scalars
import Lemmas.V5.Cert.SymExec

public section

/-! # Pure-PCC v5.3 fallible local-step combinators (`Ref/Pieces.lean`)

Provides assumption lemmas, `RunD` (reaching `t'` under condition `Q`, or `Machine.Dead` under
`¬ Q`), single-instruction and composite floating/packed combinators, and bit-arithmetic helpers.
Zero `Cert` or `Flow.Code`-specific dependencies. -/

namespace PTX.Kernels.RmsNorm.Proof.Ref
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert
open PTX.Kernels.RmsNorm.Proof

noncomputable section

local notation "Prod" => [Assumptions.idealArith, Assumptions.exactApprox]

variable {P : Params} {L : Launch} {g : Nat}

/-! ### Assumption helpers -/

theorem ideal_add : Assumption.IdealFor Prod (.add .f32) := by
  unfold Assumptions.idealArith; exact Assumption.idealFor_head (by decide)

theorem ideal_fma : Assumption.IdealFor Prod (.fma .f32) := by
  unfold Assumptions.idealArith; exact Assumption.idealFor_head (by decide)

theorem ideal_mul2 : Assumption.IdealFor Prod .mulF32x2 := by
  unfold Assumptions.idealArith; exact Assumption.idealFor_head (by decide)

theorem ideal_widen : Assumption.IdealFor Prod .cvtF32F16 := by
  unfold Assumptions.idealArith; exact Assumption.idealFor_head (by decide)

theorem ideal_cvt : Assumption.IdealFor Prod .cvtRnF16x2F32 := by
  unfold Assumptions.idealArith; exact Assumption.idealFor_head (by decide)

theorem localRule_none {op : Op} (hf : Assumption.FloatForm.ofOp op = none)
    (ha : Assumption.ApproxForm.ofOp op = none) (L : Launch) (g : Nat) (t : TState) :
    ∀ a ∈ Prod, a.localRule L g t op = none := by
  intro a ha'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl
  · exact Assumption.idealReal_localRule_none fun f hf' => by rw [hf] at hf'; cases hf'
  · exact Assumption.approxExact_localRule_none fun f ha' => by rw [ha] at ha'; cases ha'

theorem localRule_bra (L : Launch) (g : Nat) (t : TState) (target : Nat) (uni : Bool) :
    ∀ a ∈ Prod, a.localRule L g t (.bra target uni) = none :=
  localRule_none (by simp [Assumption.FloatForm.ofOp]) (by simp [Assumption.ApproxForm.ofOp])
    L g t

theorem coreMoves : CoreMoves Prod := fun m L g t =>
  localRule_none (op := .move m) (by simp [Assumption.FloatForm.ofOp])
    (by simp [Assumption.ApproxForm.ofOp]) L g t

theorem decline {f : Assumption.FloatForm} : Assumption.DeclineCore Prod f := by
  unfold Assumptions.idealArith
  refine Assumption.declineCore_head (fun a ha L g t op hf => ?_)
  simp only [List.mem_singleton] at ha
  subst ha
  exact Assumption.approxExact_localRule_none fun f' hf' => by
    rw [approxForm_none_of_float hf] at hf'; cases hf'

theorem approx {f : Assumption.ApproxForm} (hf : f ∈ [.div .f32, .rsqrt .f32]) :
    ApproxFor Prod f ∧ ApproxDecline Prod f :=
  approx_of_rules (by hooks_off) fun L g t op hop => by
    simp only [List.findSome?_cons, List.findSome?_nil, Assumptions.idealArith,
      Assumptions.exactApprox]
    rw [Assumption.idealReal_localRule_none fun f' hf' => by
      rw [floatForm_none_of_approx hop] at hf'; cases hf']
    simp only [Assumption.approxExact_localRule_of hop hf]
    cases Assumption.execApproxExact t op <;> rfl

/-! ### Bit-arithmetic and operand helpers -/

theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

theorem trunc64_idem (v : BitVec 64) : truncBits 64 v = v := by
  apply BitVec.eq_of_toNat_eq; simp [truncBits, Nat.mod_eq_of_lt v.isLt]

theorem lor_4096 {a b : Nat} (hb : b < 4096) : (a * 4096 ||| b) = a * 4096 + b := by
  have hb12 : b < 2 ^ 12 := hb
  change (a * 2 ^ 12 ||| b) = a * 2 ^ 12 + b
  have hdiv : ∀ k, (a * 2 ^ 12 + b) / 2 ^ k = a * 2 ^ 12 / 2 ^ k + b / 2 ^ k := by
    intro k
    by_cases hk : k ≤ 12
    · have h2 : a * 2 ^ 12 = 2 ^ k * (a * 2 ^ (12 - k)) := by
        rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_cancel' hk]
      rw [h2, Nat.mul_add_div (Nat.two_pow_pos k), Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
    · have h2 : 2 ^ k = 2 ^ 12 * 2 ^ (k - 12) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hblt : b < 2 ^ k :=
        lt_of_lt_of_le hb12 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ k))
      rw [Nat.div_eq_of_lt hblt, Nat.add_zero, h2, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, show a * 2 ^ 12 = 2 ^ 12 * a from Nat.mul_comm _ _,
        Nat.mul_add_div (by decide : 0 < 2 ^ 12),
        Nat.div_eq_of_lt hb12, Nat.add_zero, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 12)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  by_cases hi : i < 12
  · have h2 : a * 2 ^ 12 = 2 ^ i * (a * 2 ^ (12 - i)) := by
      rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_cancel' hi.le]
    have hev : (a * 4096 / 2 ^ i) % 2 = 0 := by
      show (a * 2 ^ 12 / 2 ^ i) % 2 = 0
      rw [h2, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 12 - i ≠ 0)
      rw [hm, Nat.pow_succ, ← Nat.mul_assoc]; omega
    simp [Nat.add_mod, hev]
  · have hblt : b < 2 ^ i :=
      lt_of_lt_of_le hb12 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ i))
    simp [Nat.div_eq_of_lt hblt]

theorem readBits_b32 {t : TState} {r n : Nat} (hr : t.regs r = some (b32 n)) (hn : n < 2 ^ 32) :
    readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 n) := by
  simp only [readBits, readReg, hr, b32, bind, Except.bind, pure, Except.pure, trunc32_ofNat_lt hn]

theorem readBits_imm_neg1 {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  simp only [readBits, pure, Except.pure]
  congr 1

theorem readBits_imm_nat {t : TState} {n : Nat} (hn : n < 2 ^ 32) :
    readBits L g t 32 (.imm (n : Int)) = .ok (BitVec.ofNat 64 n) := by
  have h64 : n < 2 ^ 64 := by omega
  simp only [readBits, pure, Except.pure]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  rw [Int.emod_eq_of_lt (by omega) (by omega : (n : Int) < (2 ^ 64 : Nat)), Int.toNat_natCast,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

theorem readValue_reg_b32 {t : TState} {r n : Nat} (hr : t.regs r = some (b32 n)) :
    readValue L g t 32 (.reg r) = .ok (b32 n) := by
  simp [readValue, readReg, hr, pure, Except.pure]

theorem holds_shfl_bfly {A : List Assumption} {L : Launch} {g : Nat} {t : TState}
    {d a b c m : Nat} {va : Value} {vb : Nat}
    (hb32 : L.block % 32 = 0)
    (ha : t.regs a = some va) (hbytes : va.bytes = 4)
    (hb : t.regs b = some (b32 vb)) (hblt : vb < 2 ^ 32)
    (hc : t.regs c = some (b32 31)) (hm : t.regs m = some (b32 4294967295)) :
    eventTmpl A L g t (.warp (WarpInstr.mk (.shfl .bfly) (some (.int .b 32)) [some d]
      [.reg a, .reg b, .reg c] (some (.reg m)))) =
      .shfl .bfly va vb 31 (fun recv _ => PTX.next (setReg t d recv)) := by
  have hrb := readBits_b32 (L := L) (g := g) hb hblt
  have hrc := readBits_b32 (L := L) (g := g) hc (by decide)
  have hrm := readBits_b32 (L := L) (g := g) hm (by decide)
  have hra : readValue L g t 32 (.reg a) = .ok va := by
    simp [readValue, readReg, ha, pure, Except.pure]
  have hvb : (BitVec.ofNat 64 vb).toNat = vb := by
    simp [BitVec.toNat_ofNat]; omega
  simp only [eventTmpl, warpTmpl, shflTmpl, WarpInstr.rule, hra, hrb, hrc, hrm, hb32, hbytes,
    hvb, BitVec.toNat_ofNat, show 31 % 2 ^ 64 = 31 by decide,
    show 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 by decide, ↓reduceIte, and_self]
  rfl

theorem setRegs_fault {t : TState} {ds : List Nat} {vs : List Value} :
    (setRegs t ds vs).fault = t.fault := by
  induction ds generalizing t vs with
  | nil => cases vs <;> rfl
  | cons d ds ih => cases vs with
    | nil => rfl
    | cons v vs => exact (ih (t := setReg t d v) (vs := vs)).trans rfl

/-! ### `RunD`: fallible local runs -/

/-- Either `t →* t'` when `Q` holds, or `t` is dead (`→* .ub f`) when `¬ Q`. -/
@[expose] def RunD (L : Launch) (g : Nat) (t t' : TState) (Q : Prop) : Prop :=
  (Q → Relation.ReflTransGen (Tau kernel Prod L g) t t') ∧
  (¬ Q → Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) t)

theorem RunD.refl {t : TState} : RunD L g t t True :=
  ⟨fun _ => .refl, fun h => absurd trivial h⟩

theorem RunD.of_rtg {t t' : TState} (h : Relation.ReflTransGen (Tau kernel Prod L g) t t') :
    RunD L g t t' True :=
  ⟨fun _ => h, fun hn => absurd trivial hn⟩

theorem RunD.trans {t t1 t2 : TState} {Q1 Q2 : Prop}
    (h1 : RunD L g t t1 Q1) (h2 : Q1 → RunD L g t1 t2 Q2) :
    RunD L g t t2 (Q1 ∧ Q2) :=
  ⟨fun ⟨hq1, hq2⟩ => (h1.1 hq1).trans ((h2 hq1).1 hq2), fun hnot => by
    by_cases hq1 : Q1
    · have hnq2 : ¬ Q2 := fun hq2 => hnot ⟨hq1, hq2⟩
      obtain ⟨f, u, htu, hou⟩ := (h2 hq1).2 hnq2
      exact ⟨f, u, (h1.1 hq1).trans htu, hou⟩
    · exact h1.2 hq1⟩

theorem RunD.trans_rtg {t t1 t2 : TState} {Q : Prop}
    (h1 : RunD L g t t1 Q) (h2 : Relation.ReflTransGen (Tau kernel Prod L g) t1 t2) :
    RunD L g t t2 Q :=
  ⟨fun hq => (h1.1 hq).trans h2, h1.2⟩

theorem RunD.rtg_trans {t t1 t2 : TState} {Q : Prop}
    (h1 : Relation.ReflTransGen (Tau kernel Prod L g) t t1) (h2 : RunD L g t1 t2 Q) :
    RunD L g t t2 Q :=
  ⟨fun hq => h1.trans (h2.1 hq), fun hnq => by
    obtain ⟨f, u, htu, hou⟩ := h2.2 hnq
    exact ⟨f, u, h1.trans htu, hou⟩⟩

theorem RunD.iff {t t' : TState} {Q1 Q2 : Prop} (h : RunD L g t t' Q1) (heq : Q1 ↔ Q2) :
    RunD L g t t' Q2 :=
  ⟨fun h2 => h.1 (heq.mpr h2), fun hn2 => h.2 (fun h1 => hn2 (heq.mp h1))⟩

/-! ### Single-instruction `Tau` and `RunD` primitives -/

theorem tau_of_execLocalA {t t' : TState} {op : Op}
    (hc : kernel.code[t.pc]? = some (Instr.mk none op))
    (hf : t.fault = none) (hl : op.isLocal = true)
    (he : execLocalA Prod L g t op = .ok t') :
    Tau kernel Prod L g t t' := by
  show out kernel Prod L g t = .tau t'
  simp only [out, hf, hc, hl, guardHolds, pure, Except.pure, ↓reduceIte, he]

theorem dead_of_execLocalA {t : TState} {op : Op} {f : Fault}
    (hc : kernel.code[t.pc]? = some (Instr.mk none op))
    (hf : t.fault = none) (hl : op.isLocal = true)
    (he : execLocalA Prod L g t op = .error f) :
    Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) t :=
  ⟨t, f, .refl, by simp only [out, hf, hc, hl, guardHolds, pure, Except.pure, ↓reduceIte, he]⟩

theorem runD_of_except {α : Type} {t : TState} {op : Op} {ex : Except Fault α} {mk : α → TState}
    {t' : TState}
    (hc : kernel.code[t.pc]? = some (Instr.mk none op))
    (hf : t.fault = none) (hl : op.isLocal = true)
    (he : execLocalA Prod L g t op = ex.map mk)
    (ht' : ∀ v, ex = .ok v → mk v = t') :
    RunD L g t t' (ex.toBool = true) := by
  cases hex : ex with
  | error f =>
    rw [hex] at he
    exact ⟨fun h => by simp [Except.toBool] at h, fun _ => dead_of_execLocalA hc hf hl he⟩
  | ok v =>
    rw [hex] at he
    have hmk := ht' v hex
    rw [← hmk]
    exact ⟨fun _ => .single (tau_of_execLocalA hc hf hl he), fun hn => absurd rfl hn⟩

theorem stepD_unpack32 {t : TState} {lo hi w : Nat} {vw : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg w]⟩)))
    (hf : t.fault = none) (hw : t.regs w = some vw) :
    RunD L g t (PTX.next (setReg (setReg t lo (splitValue 32 vw).1) hi (splitValue 32 vw).2))
      ((unpackE 32 vw).toBool = true) :=
  runD_of_except hc hf rfl
    (exec_unpackE (lo := lo) (hi := hi) coreMoves (by hooks_off) (.inl rfl) hw) fun _ hp => by
    rw [← unpackE_eq hp]

theorem step_unpack64 {t : TState} {lo hi w : Nat} {vw : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg w]⟩)))
    (hf : t.fault = none) (hw : t.regs w = some vw) (hok : (unpackE 64 vw).toBool = true) :
    Tau kernel Prod L g t
      (PTX.next (setReg (setReg t lo (splitValue 64 vw).1) hi (splitValue 64 vw).2)) := by
  have h1 := exec_unpackE (A := Prod) (L := L) (g := g) (lo := lo) (hi := hi)
    coreMoves (by hooks_off) (.inr rfl) hw
  cases hx : unpackE 64 vw with
  | error f => rw [hx] at hok; cases hok
  | ok p =>
    rw [hx] at h1
    rw [← unpackE_eq hx]
    exact tau_of_execLocalA hc hf rfl h1

theorem stepD_widen {t : TState} {dd h : Nat} {vh : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none (.cvt (widenC dd (.reg h)))))
    (hf : t.fault = none) (hh : t.regs h = some vh) :
    RunD L g t (PTX.next (setReg t dd (okVal (b32 0) (widenE vh))))
      ((widenE vh).toBool = true) :=
  runD_of_except hc hf rfl (exec_widenE ideal_widen decline hh) fun _ hv => by
    rw [okVal_of_ok hv]

theorem stepD_fma_imm {t : TState} {dd a : Nat} {va : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { fmaI .rn true with dsts := [some dd], srcs := [.reg a, .reg a, .f32imm 0] })))
    (hf : t.fault = none) (ha : t.regs a = some va) :
    RunD L g t (PTX.next (setReg t dd (fmaV va z0)))
      ((floatE (fmaI .rn true) [va, va, z0]).toBool = true) :=
  runD_of_except hc hf rfl (exec_floatE_fma ideal_fma decline (.reg ha) (.reg ha) .imm)
    fun _ hv => by rw [fmaV, okVal_of_ok hv]

theorem stepD_fma {t : TState} {dd a c : Nat} {va vc : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { fmaI .rn true with dsts := [some dd], srcs := [.reg a, .reg a, .reg c] })))
    (hf : t.fault = none) (ha : t.regs a = some va) (hc' : t.regs c = some vc) :
    RunD L g t (PTX.next (setReg t dd (fmaV va vc)))
      ((floatE (fmaI .rn true) [va, va, vc]).toBool = true) :=
  runD_of_except hc hf rfl (exec_floatE_fma ideal_fma decline (.reg ha) (.reg ha) (.reg hc'))
    fun _ hv => by rw [fmaV, okVal_of_ok hv]

theorem step_mov32 {t : TState} {dd s : Nat} {vs : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some dd], [.reg s]⟩)))
    (hf : t.fault = none) (hs : t.regs s = some vs) (hb : vs.bytes = 4) :
    Tau kernel Prod L g t (PTX.next (setReg t dd vs)) := by
  have h1 := exec_movE (A := Prod) (L := L) (g := g) (d := dd) coreMoves (by hooks_off) hs
  have hok := movE_ok hb
  cases hx : movE vs with
  | error f => rw [hx] at hok; cases hok
  | ok v =>
    rw [hx] at h1
    rw [movE_eq hx] at h1
    exact tau_of_execLocalA hc hf rfl h1

theorem step_mov32_imm {t : TState} {dd : Nat} {imm : Int}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some dd], [.imm imm]⟩)))
    (hf : t.fault = none) :
    Tau kernel Prod L g t
      (PTX.next (setReg t dd (.bits 32 (truncBits 32 (BitVec.ofInt 64 imm))))) :=
  tau_of_execLocalA hc hf rfl (by
    rw [execLocalA_of_noSeg_noRule (by hooks_off) (fun a ha => coreMoves _ L g t a ha)]
    simp [execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, Value.bytes, pure,
      Except.pure, bind, Except.bind, readBits, readValue])

theorem stepD_add {t : TState} {dd a b : Nat} {va vb : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { addI true with dsts := [some dd], srcs := [.reg a, .reg b] })))
    (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    RunD L g t (PTX.next (setReg t dd (addV va vb)))
      ((floatE (addI true) [va, vb]).toBool = true) :=
  runD_of_except hc hf rfl (exec_floatE_add ideal_add decline (.reg ha) (.reg hb))
    fun _ hv => by rw [addV, okVal_of_ok hv]

theorem stepD_add_imm {t : TState} {dd a n : Nat} {va : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { addI true with dsts := [some dd], srcs := [.reg a, .f32imm n] })))
    (hf : t.fault = none) (ha : t.regs a = some va) :
    RunD L g t (PTX.next (setReg t dd (addV va (b32 n))))
      ((floatE (addI true) [va, b32 n]).toBool = true) :=
  runD_of_except hc hf rfl (exec_floatE_add ideal_add decline (.reg ha) .imm)
    fun _ hv => by rw [addV, okVal_of_ok hv]

theorem stepD_pack {t : TState} {dd a b : Nat} {va vb : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some dd], [.reg a, .reg b]⟩)))
    (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    RunD L g t (PTX.next (setReg t dd (joinValue va vb)))
      ((packE va vb).toBool = true) :=
  runD_of_except hc hf rfl (exec_packE (d := dd) coreMoves (by hooks_off) ha hb) fun _ hv => by
    rw [packE_eq hv]

theorem step_pack_ok {t : TState} {dd a b : Nat} {va vb : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some dd], [.reg a, .reg b]⟩)))
    (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hva : va.bytes = 4) (hvb : vb.bytes = 4) :
    Tau kernel Prod L g t (PTX.next (setReg t dd (joinValue va vb))) := by
  have he := exec_packE (A := Prod) (L := L) (g := g) (d := dd) coreMoves (by hooks_off) ha hb
  have hok := packE_ok hva hvb
  cases hx : packE va vb with
  | error f => rw [hx] at hok; cases hok
  | ok v =>
    rw [hx] at he
    rw [packE_eq hx] at he
    exact tau_of_execLocalA hc hf rfl he

theorem stepD_mul2 {t : TState} {dd a b : Nat} {va vb : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { mul2I .rz true with dsts := [some dd], srcs := [.reg a, .reg b] })))
    (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    RunD L g t (PTX.next (setReg t dd (mulV va vb)))
      ((floatE (mul2I .rz true) [va, vb]).toBool = true) :=
  runD_of_except hc hf rfl (exec_floatE_mul2 ideal_mul2 decline ha hb) fun _ hv => by
    rw [mulV, okVal_of_ok hv]

theorem stepD_cvtPair {t : TState} {dd a b : Nat} {va vb : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none (.cvt (cvtPairInstr dd a b))))
    (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    RunD L g t (PTX.next (setReg t dd (cvtPairV va vb)))
      ((cvtPairE va vb).toBool = true) :=
  runD_of_except hc hf rfl (exec_cvtPair ideal_cvt decline ha hb) fun _ hv => by
    rw [cvtPairV_of_ok hv]

theorem stepD_div {t : TState} {dd a b : Nat} {va vb : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { divI true with dsts := [some dd], srcs := [.reg a, .reg b] })))
    (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    RunD L g t (PTX.next (setReg t dd (okVal (b32 0) (approxE (divI true) [va, vb]))))
      ((approxE (divI true) [va, vb]).toBool = true) :=
  runD_of_except hc hf rfl
    (exec_approxE_div (approx (by decide)).1 (approx (by decide)).2 (.reg ha) (.reg hb))
    fun _ hv => by rw [okVal_of_ok hv]

theorem stepD_rsqrt {t : TState} {dd a : Nat} {va : Value}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.float { rsqrtI true with dsts := [some dd], srcs := [.reg a] })))
    (hf : t.fault = none) (ha : t.regs a = some va) :
    RunD L g t (PTX.next (setReg t dd (okVal (b32 0) (approxE (rsqrtI true) [va]))))
      ((approxE (rsqrtI true) [va]).toBool = true) :=
  runD_of_except hc hf rfl
    (exec_approxE_rsqrt (approx (by decide)).1 (approx (by decide)).2 (.reg ha))
    fun _ hv => by rw [okVal_of_ok hv]

/-! ### Composite block combinators -/

/-- 3 instructions: `mov.b32 {lo, hi}, w; cvt.f32.f16 d0, lo; cvt.f32.f16 d1, hi`. -/
theorem run_unpack_widen2 {t : TState} {pc lo hi w d0 d1 : Nat} {vw : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (hw : t.regs w = some vw)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg w]⟩)))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none (.cvt (widenC d0 (.reg lo)))))
    (hc2 : kernel.code[pc + 2]? = some (Instr.mk none (.cvt (widenC d1 (.reg hi)))))
    (hne0 : lo ≠ hi) (hne1 : d0 ≠ hi) :
    let t1 := PTX.next (setReg (setReg t lo (splitValue 32 vw).1) hi (splitValue 32 vw).2)
    let t2 := PTX.next (setReg t1 d0 (okVal (b32 0) (widenE (splitValue 32 vw).1)))
    let t3 := PTX.next (setReg t2 d1 (okVal (b32 0) (widenE (splitValue 32 vw).2)))
    RunD L g t t3
      (((unpackE 32 vw).toBool = true ∧ (widenE (splitValue 32 vw).1).toBool = true) ∧
        (widenE (splitValue 32 vw).2).toBool = true) := by
  have s0 := stepD_unpack32 (L := L) (g := g) (hpc ▸ hc0) hf hw
  have s1 := stepD_widen (L := L) (g := g) (t := PTX.next (setReg (setReg t lo (splitValue 32 vw).1)
      hi (splitValue 32 vw).2)) (vh := (splitValue 32 vw).1)
    (by simpa [PTX.next, setReg, hpc] using hc1)
    (by simpa [PTX.next, setReg] using hf)
    (by simp [PTX.next, setReg, hne0])
  have s2 := stepD_widen (L := L) (g := g) (t := PTX.next (setReg
      (PTX.next (setReg (setReg t lo (splitValue 32 vw).1) hi (splitValue 32 vw).2))
      d0 (okVal (b32 0) (widenE (splitValue 32 vw).1)))) (vh := (splitValue 32 vw).2)
    (by simpa [PTX.next, setReg, hpc, Nat.add_assoc] using hc2)
    (by simpa [PTX.next, setReg] using hf)
    (by simp [PTX.next, setReg, hne1.symm])
  exact (s0.trans fun _ => s1).trans fun _ => s2

/-- 2 instructions: `fma.rn.ftz.f32 dd, a, a, 0f0; mov.b32 mv, a`. -/
theorem run_fma_imm_mov {t : TState} {pc dd a mv : Nat} {va : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (ha : t.regs a = some va) (hba : va.bytes = 4)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.float { fmaI .rn true with dsts := [some dd], srcs := [.reg a, .reg a, .f32imm 0] })))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some mv], [.reg a]⟩)))
    (hne : dd ≠ a) :
    let t1 := PTX.next (setReg t dd (fmaV va z0))
    let t2 := PTX.next (setReg t1 mv va)
    RunD L g t t2 ((floatE (fmaI .rn true) [va, va, z0]).toBool = true) := by
  have s0 := stepD_fma_imm (L := L) (g := g) (hpc ▸ hc0) hf ha
  have s1 := step_mov32 (L := L) (g := g) (t := PTX.next (setReg t dd (fmaV va z0)))
    (by simpa [PTX.next, setReg, hpc] using hc1) (by simpa [PTX.next, setReg] using hf)
    (by simp [PTX.next, setReg, hne.symm, ha]) hba
  exact s0.trans_rtg (.single s1)

/-- 2 instructions: `fma.rn.ftz.f32 dd, a, a, c; mov.b32 mv, a`. -/
theorem run_fma_mov {t : TState} {pc dd a c mv : Nat} {va vc : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (ha : t.regs a = some va) (hba : va.bytes = 4)
    (hrc : t.regs c = some vc)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.float { fmaI .rn true with dsts := [some dd], srcs := [.reg a, .reg a, .reg c] })))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some mv], [.reg a]⟩)))
    (hne : dd ≠ a) :
    let t1 := PTX.next (setReg t dd (fmaV va vc))
    let t2 := PTX.next (setReg t1 mv va)
    RunD L g t t2 ((floatE (fmaI .rn true) [va, va, vc]).toBool = true) := by
  have s0 := stepD_fma (L := L) (g := g) (hpc ▸ hc0) hf ha hrc
  have s1 := step_mov32 (L := L) (g := g) (t := PTX.next (setReg t dd (fmaV va vc)))
    (by simpa [PTX.next, setReg, hpc] using hc1) (by simpa [PTX.next, setReg] using hf)
    (by simp [PTX.next, setReg, hne.symm, ha]) hba
  exact s0.trans_rtg (.single s1)

/-- 5 instructions: `pack p, a, b; mul2 q, p, c; unpack64 u0, u1, q; mov m0, u0; mov m1, u1`. -/
theorem run_pack_mul_unpack {t : TState} {pc p a b q c u0 u1 m0 m1 : Nat} {va vb vc : Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hrc : t.regs c = some vc)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some p], [.reg a, .reg b]⟩)))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.float { mul2I .rz true with dsts := [some q], srcs := [.reg p, .reg c] })))
    (hc2 : kernel.code[pc + 2]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 64, [some u0, some u1], [.reg q]⟩)))
    (hc3 : kernel.code[pc + 3]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m0], [.reg u0]⟩)))
    (hc4 : kernel.code[pc + 4]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m1], [.reg u1]⟩)))
    (hnp : p ≠ c) (hnu : u0 ≠ u1) (hnm : m0 ≠ u1) :
    let vmul := mulV (joinValue va vb) vc
    let t1 := PTX.next (setReg t p (joinValue va vb))
    let t2 := PTX.next (setReg t1 q vmul)
    let t3 := PTX.next (setReg (setReg t2 u0 (splitValue 64 vmul).1) u1 (splitValue 64 vmul).2)
    let t4 := PTX.next (setReg t3 m0 (splitValue 64 vmul).1)
    let t5 := PTX.next (setReg t4 m1 (splitValue 64 vmul).2)
    RunD L g t t5
      ((packE va vb).toBool = true ∧
        (floatE (mul2I .rz true) [joinValue va vb, vc]).toBool = true) := by
  have s0 := stepD_pack (L := L) (g := g) (hpc ▸ hc0) hf ha hb
  have s1 := stepD_mul2 (L := L) (g := g) (t := PTX.next (setReg t p (joinValue va vb)))
    (va := joinValue va vb) (vb := vc)
    (by simpa [PTX.next, setReg, hpc] using hc1) (by simpa [PTX.next, setReg] using hf)
    (by simp [PTX.next, setReg]) (by simp [PTX.next, setReg, hnp.symm, hrc])
  let vmul := mulV (joinValue va vb) vc
  let t2 := PTX.next (setReg (PTX.next (setReg t p (joinValue va vb))) q vmul)
  have s2 := step_unpack64 (L := L) (g := g) (t := t2) (vw := vmul)
    (by simpa [t2, PTX.next, setReg, hpc, Nat.add_assoc] using hc2)
    (by simpa [t2, PTX.next, setReg] using hf) (by simp [t2, PTX.next, setReg])
    (unpackE_mulV _ _)
  let t3 := PTX.next (setReg (setReg t2 u0 (splitValue 64 vmul).1) u1 (splitValue 64 vmul).2)
  have s3 := step_mov32 (L := L) (g := g) (t := t3) (vs := (splitValue 64 vmul).1)
    (by simpa [t3, t2, PTX.next, setReg, hpc, Nat.add_assoc] using hc3)
    (by simpa [t3, t2, PTX.next, setReg] using hf)
    (by simp [t3, PTX.next, setReg, hnu]) (mulV_lanes _ _).1
  let t4 := PTX.next (setReg t3 m0 (splitValue 64 vmul).1)
  have s4 := step_mov32 (L := L) (g := g) (t := t4) (vs := (splitValue 64 vmul).2)
    (by simpa [t4, t3, t2, PTX.next, setReg, hpc, Nat.add_assoc] using hc4)
    (by simpa [t4, t3, t2, PTX.next, setReg] using hf)
    (by simp [t4, t3, PTX.next, setReg, hnm.symm]) (mulV_lanes _ _).2
  exact (s0.trans fun _ => s1).trans_rtg ((Relation.ReflTransGen.single s2).trans
    ((Relation.ReflTransGen.single s3).trans (.single s4)))

/-- 6 instructions:
`pack p1, a, b; pack p2, c, d; mul2 q, p1, p2; unpack64 u0, u1, q; mov m0, u0; mov m1, u1`. -/
theorem run_pack2_mul_unpack {t : TState} {pc p1 a b p2 c d q u0 u1 m0 m1 : Nat}
    {va vb vc vd : Value}
    (hpc : t.pc = pc) (hf : t.fault = none)
    (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hrc : t.regs c = some vc) (hrd : t.regs d = some vd)
    (hba : va.bytes = 4) (hbb : vb.bytes = 4) (hbc : vc.bytes = 4) (hbd : vd.bytes = 4)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some p1], [.reg a, .reg b]⟩)))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.pack, .int .b 64, [some p2], [.reg c, .reg d]⟩)))
    (hc2 : kernel.code[pc + 2]? = some (Instr.mk none
      (.float { mul2I .rz true with dsts := [some q], srcs := [.reg p1, .reg p2] })))
    (hc3 : kernel.code[pc + 3]? = some (Instr.mk none
      (.move ⟨.unpack, .int .b 64, [some u0, some u1], [.reg q]⟩)))
    (hc4 : kernel.code[pc + 4]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m0], [.reg u0]⟩)))
    (hc5 : kernel.code[pc + 5]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some m1], [.reg u1]⟩)))
    (hn1c : p1 ≠ c) (hn1d : p1 ≠ d) (hn12 : p1 ≠ p2) (hnu : u0 ≠ u1) (hnm : m0 ≠ u1) :
    let vmul := mulV (joinValue va vb) (joinValue vc vd)
    let t1 := PTX.next (setReg t p1 (joinValue va vb))
    let t2 := PTX.next (setReg t1 p2 (joinValue vc vd))
    let t3 := PTX.next (setReg t2 q vmul)
    let t4 := PTX.next (setReg (setReg t3 u0 (splitValue 64 vmul).1) u1 (splitValue 64 vmul).2)
    let t5 := PTX.next (setReg t4 m0 (splitValue 64 vmul).1)
    let t6 := PTX.next (setReg t5 m1 (splitValue 64 vmul).2)
    RunD L g t t6
      ((floatE (mul2I .rz true) [joinValue va vb, joinValue vc vd]).toBool = true) := by
  let t1 := PTX.next (setReg t p1 (joinValue va vb))
  have s0 := step_pack_ok (L := L) (g := g) (hpc ▸ hc0) hf ha hb hba hbb
  let t2 := PTX.next (setReg t1 p2 (joinValue vc vd))
  have s1 := step_pack_ok (L := L) (g := g) (t := t1)
    (by simpa [t1, PTX.next, setReg, hpc] using hc1)
    (by simpa [t1, PTX.next, setReg] using hf)
    (by simp [t1, PTX.next, setReg, hn1c.symm, hrc])
    (by simp [t1, PTX.next, setReg, hn1d.symm, hrd]) hbc hbd
  let vmul := mulV (joinValue va vb) (joinValue vc vd)
  have s2 := stepD_mul2 (L := L) (g := g) (t := t2)
    (va := joinValue va vb) (vb := joinValue vc vd)
    (by simpa [t2, t1, PTX.next, setReg, hpc, Nat.add_assoc] using hc2)
    (by simpa [t2, t1, PTX.next, setReg] using hf)
    (by simp [t2, t1, PTX.next, setReg, hn12])
    (by simp [t2, PTX.next, setReg])
  let t3 := PTX.next (setReg t2 q vmul)
  have s3 := step_unpack64 (L := L) (g := g) (t := t3) (vw := vmul)
    (by simpa [t3, t2, t1, PTX.next, setReg, hpc, Nat.add_assoc] using hc3)
    (by simpa [t3, t2, t1, PTX.next, setReg] using hf)
    (by simp [t3, PTX.next, setReg]) (unpackE_mulV _ _)
  let t4 := PTX.next (setReg (setReg t3 u0 (splitValue 64 vmul).1) u1 (splitValue 64 vmul).2)
  have s4 := step_mov32 (L := L) (g := g) (t := t4) (vs := (splitValue 64 vmul).1)
    (by simpa [t4, t3, t2, t1, PTX.next, setReg, hpc, Nat.add_assoc] using hc4)
    (by simpa [t4, t3, t2, t1, PTX.next, setReg] using hf)
    (by simp [t4, PTX.next, setReg, hnu]) (mulV_lanes _ _).1
  let t5 := PTX.next (setReg t4 m0 (splitValue 64 vmul).1)
  have s5 := step_mov32 (L := L) (g := g) (t := t5) (vs := (splitValue 64 vmul).2)
    (by simpa [t5, t4, t3, t2, t1, PTX.next, setReg, hpc, Nat.add_assoc] using hc5)
    (by simpa [t5, t4, t3, t2, t1, PTX.next, setReg] using hf)
    (by simp [t5, t4, PTX.next, setReg, hnm.symm]) (mulV_lanes _ _).2
  exact RunD.rtg_trans ((Relation.ReflTransGen.single s0).trans (.single s1))
    (s2.trans_rtg ((Relation.ReflTransGen.single s3).trans
      ((Relation.ReflTransGen.single s4).trans (.single s5))))

end
end PTX.Kernels.RmsNorm.Proof.Ref

-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Ref.Mma

/-! ## Ref.MmaV5Exec -/

section

public section

/-! # The MMA role's local and event steps (`Ref/MmaV5Exec.lean`)

Infrastructure of the V5 machine of the MMA role (`Ref/MmaV5.lean`):
* the anchors' register numbers (`regSmem_eq`, ...) and `keepRegs_eq`;
* `local_core`: at a pc of the role, `Assumptions.all` runs the role's integer, move, conversion
  and branch instructions by Core's rule;
* exact Core results (`ex_*`): `execLocal` of one integer, move or conversion form of the role on
  registers holding `b32` / `b64` numbers (or the loaded word, through `wordBits`) as
  `next (setReg t d v)` with `v` a `b32` / `b64` of an explicit natural number or a predicate of
  an explicit proposition; `ex_add_any`: an `add.s32` of unknown operands fails or writes;
* the continuations of the role's event templates (`fires_mma`, `fires_commit`,
  `fires_warpBar`, `fires_elect`, `fires_shfl`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Mma
open PTX PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat} {t : TState}

/-! ## Anchor numerals -/

theorem regSmem_eq : regSmem = 534 := anchors.1
theorem regTmem_eq : regTmem = 463 := anchors.2.1
theorem regWarpWord_eq : regWarpWord = 464 := anchors.2.2.1
theorem regNum_eq : regNum = 471 := anchors.2.2.2.1
theorem regNumP1_eq : regNumP1 = 472 := anchors.2.2.2.2.1
theorem regIter_eq : regIter = 1911 := anchors.2.2.2.2.2.1
theorem regKvCur_eq : regKvCur = 1910 := anchors.2.2.2.2.2.2.1
theorem regPvCur_eq : regPvCur = 1908 := anchors.2.2.2.2.2.2.2.1
theorem regVCur_eq : regVCur = 1906 := anchors.2.2.2.2.2.2.2.2.1
theorem regPrev_eq : regPrev = 1907 := anchors.2.2.2.2.2.2.2.2.2.1
theorem regKCur_eq : regKCur = 1909 := anchors.2.2.2.2.2.2.2.2.2.2.1
theorem regRing_eq : regRing = 473 := anchors.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKvBar_eq : regKvBar = 474 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKvPar_eq : regKvPar = 545 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regQkSkip_eq : regQkSkip = 8 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKBase_eq : regKBase = 475 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regSReady_eq : regSReady = 549 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regQkElect_eq : regQkElect = 10 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKDesc_eq : regKDesc = 2043 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvPar_eq : regPvPar = 477 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regSmemPv_eq : regSmemPv = 561 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPBar_eq : regPBar = 557 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPPar_eq : regPPar = 558 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvSkip_eq : regPvSkip = 13 := anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regKvEmpty_eq : regKvEmpty = 567 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regVBase_eq : regVBase = 476 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvAcc_eq : regPvAcc = 14 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regPvElect_eq : regPvElect = 15 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regVDesc_eq : regVDesc = 2052 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regODone_eq : regODone = 568 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regFinElect_eq : regFinElect = 18 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regOFinal_eq : regOFinal = 572 :=
  anchors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem keepRegs_eq :
    keepRegs = [3, 462, 463, 464, 465, 466, 528, 529, 530, 531, 532, 534, 1949, 2020] := by
  simp only [keepRegs, regTmem_eq, regWarpWord_eq, regSmem_eq]

/-! ## `Assumptions.all` on the role's local code -/

/-- The instruction indices of the role (and its neighbours). -/
abbrev InRole (pc : Nat) : Prop := 2400 ≤ pc ∧ pc < 2560

/-- No assumption takes a segment in the role: the software `exp2` instances end at pc 2088. -/
theorem segFree {L : Launch} {g : Nat} {t : TState} (hpc : InRole t.pc) :
    PTX.V5.Core.SegFreeAt Assumptions.all L g t := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp only [Assumptions.swExp2]
       rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
       rintro ⟨h, -⟩
       simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map,
         List.mem_range] at h
       obtain ⟨i, hi, he⟩ := h
       omega)

/-- **Core reading of the role's local instructions**: at a pc of the role, an instruction that
is neither an ideal floating form, nor an approximate form, nor a `bf16` conversion runs by
Core's rule under `Assumptions.all`. -/
theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op} (hpc : InRole t.pc)
    (hf : Assumption.FloatForm.ofOp op = none) (ha : Assumption.ApproxForm.ofOp op = none)
    (hb : Assumptions.bf16Exact.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  refine PTX.V5.Cert.execLocalA_of_noSeg_noRule (segFree hpc) ?_
  intro a hm
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PTX.V5.Cert.idealReal_localRule_of_none hf
  · exact PTX.V5.Cert.approxExact_localRule_of_none ha
  · rfl
  · simp only [Assumptions.lg2Exact]
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    intro h
    simp [Assumptions.lg2Sites] at h
    omega
  · simp only [Assumptions.divFullExact]
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    intro h
    simp [Assumptions.divFullSites] at h
    omega
  · simp only [Assumptions.negExact]
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    intro h
    simp [Assumptions.negSites] at h
    omega
  · exact hb
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## Bit fields -/

theorem bitsFrom_add_aux (f : Nat → Bool) (l : List Nat) (a : Nat) :
    l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) a =
      a + l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    split <;> omega

theorem bitsFrom_succ (w : Nat) (f : Nat → Bool) :
    bitsFrom (w + 1) f = bitsFrom w f + (if f w then 2 ^ w else 0) := by
  unfold bitsFrom
  rw [List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [bitsFrom_add_aux]
  split <;> omega

theorem bitsFrom_lt (w : Nat) (f : Nat → Bool) : bitsFrom w f < 2 ^ w := by
  induction w with
  | zero => simp [bitsFrom]
  | succ w ih =>
    rw [bitsFrom_succ, Nat.pow_succ]
    split <;> omega

theorem bitsFrom_testBit (w : Nat) (f : Nat → Bool) (j : Nat) :
    (bitsFrom w f).testBit j = (decide (j < w) && f j) := by
  induction w with
  | zero => simp [bitsFrom]
  | succ w ih =>
    rw [bitsFrom_succ]
    have hlt := bitsFrom_lt w f
    by_cases hf : f w
    · simp only [hf, ↓reduceIte]
      rw [Nat.add_comm]
      rcases Nat.lt_trichotomy j w with hj | hj | hj
      · rw [Nat.testBit_two_pow_add_gt hj, ih]
        simp [hj, show j < w + 1 by omega]
      · subst hj
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hf]
      · have h2 : 2 ^ w + bitsFrom w f < 2 ^ j := by
          have : 2 ^ (w + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this
          omega
        rw [Nat.testBit_lt_two_pow h2]
        simp [show ¬ j < w + 1 by omega]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih]
      rcases Nat.lt_trichotomy j w with hj | hj | hj
      · simp [hj, show j < w + 1 by omega]
      · subst hj; simp [hf]
      · simp [show ¬ j < w by omega, show ¬ j < w + 1 by omega]

/-- `bfe.u32 d, a, pos, len`: the `len` bits of the operand from bit `pos`, when they are
within the 32 bits. -/
theorem bfe_u32 (x pos len : Nat) (h : pos + len ≤ 32) :
    bfeBits .u 32 x pos len = x % 2 ^ 32 / 2 ^ pos % 2 ^ len := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold bfeBits
  simp only [bitsFrom_testBit]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  rw [Nat.add_comm j pos]
  by_cases h1 : j < len
  · have h4 : j < 32 := by omega
    have h5 : pos + j ≤ 31 := by omega
    have h6 : pos + j < 32 := by omega
    simp [h1, h4, h5, h6]
  · simp [h1]

theorem trunc_imm_pos (n : Nat) :
    truncBits 32 (BitVec.ofInt 64 (Int.ofNat n)) = BitVec.ofNat 64 (n % 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
  omega

theorem trunc_imm_m1 : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

theorem trunc_imm_m24 : truncBits 32 (BitVec.ofInt 64 (-24)) = BitVec.ofNat 64 4294967272 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

theorem trunc_imm_third :
    truncBits 32 (BitVec.ofInt 64 (-1431655765)) = BitVec.ofNat 64 2863311531 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncBits]

theorem trunc32_ofNat' (n : Nat) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n % 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

local macro "ex_open" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
      | rw [execLocal_int (by rfl)]
      | rw [execLocal_move (by rfl)]
      | rw [execLocal_cvt (by rfl)]
    simp only [execInt, execMove, execCvt, readValue, readBits, readReg, readPred, b32, b64,
      bind, Except.bind, pure, Except.pure, DType.width, DType.kind?, Option.getD, Value.bytes,
      beq_iff_eq, Option.some.injEq, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff,
      Bool.false_eq_true, ite_true, ite_false, ge_iff_le, Nat.reduceLeDiff,
      trunc_imm_m1, trunc_imm_m24, trunc_imm_third, BitVec.ofInt_ofNat, trunc32_ofNat',
      BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, trunc_imm_pos, $ts,*]))

local macro "bv_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first | done | (
    refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_or, Int.ofNat_eq_natCast, BitVec.ofInt_natCast, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod,
      Nat.reduceMul, $ts,*]
    simp (disch := omega) only [Nat.mod_eq_of_lt, Nat.mod_mod_of_dvd]
    try omega))

local macro "pred_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first | done | (
    refine congrArg (fun b => (Except.ok (PTX.next (setReg _ _ (Value.pred b))) : Exec TState)) ?_
    simp only [compare, BitVec.toNat_ofNat, Nat.reducePow, BitVec.ofInt_natCast, trunc32_ofNat',
      Int.ofNat_eq_natCast, Bool.not_eq_eq_eq_not, Bool.not_not, decide_not, ne_eq,
      decide_eq_decide, $ts,*]
    constructor <;> intro <;> omega))

/-! ## `b32` arithmetic -/

theorem ex_add_ri {d r a k : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b32 ((a + k) % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_add_rm1 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .imm (-1)]⟩) =
      .ok (PTX.next (setReg t d (b32 ((a + 4294967295) % 4294967296)))) := by
  ex_open [h]
  refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem ex_add_rr {d r s a b : Nat} (h : t.regs r = some (b32 a)) (h' : t.regs s = some (b32 b)) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t d (b32 ((a + b) % 4294967296)))) := by
  ex_open [h, h']
  bv_close []

theorem ex_sub_rr {d r s a b : Nat} (h : t.regs r = some (b32 a)) (h' : t.regs s = some (b32 b)) :
    execLocal L g t (.int ⟨.sub, .int .s 32, false, [some d], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t d
        (b32 ((a % 4294967296 + 4294967296 - b % 4294967296) % 4294967296)))) := by
  ex_open [h, h']
  bv_close []

theorem ex_mul_lo_98304 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg r, .imm 98304]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 98304 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_mul_lo_24 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.mul .lo, .int .s 32, false, [some d], [.reg r, .imm 24]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 24 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_mul_hi_third {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t
      (.int ⟨.mul .hi, .int .u 32, false, [some d], [.reg r, .imm (-1431655765)]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 2863311531 / 4294967296)))) := by
  ex_open [h]
  rw [show ∀ x : Nat, ((x : Int) * ((2863311531 : Nat) : Int) / 2 ^ 32) =
      ((x * 2863311531 / 2 ^ 32 : Nat) : Int) from fun x => by push_cast; rfl,
    BitVec.ofInt_natCast]
  bv_close []

theorem ex_shr_r1 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.shr, .int .u 32, false, [some d], [.reg r, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 / 2)))) := by
  ex_open [h]
  bv_close []

theorem ex_mad_m24 {d r s a c : Nat} (h : t.regs r = some (b32 a)) (h' : t.regs s = some (b32 c)) :
    execLocal L g t
      (.int ⟨.mad .lo, .int .s 32, false, [some d], [.reg r, .imm (-24), .reg s]⟩) =
      .ok (PTX.next (setReg t d
        (b32 ((a % 4294967296 * 4294967272 + c % 4294967296) % 4294967296)))) := by
  ex_open [h, h']
  refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
  apply BitVec.eq_of_toNat_eq
  rw [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt]

theorem ex_and_r1 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.and, .int .b 32, false, [some d], [.reg r, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 2)))) := by
  ex_open [h]
  bv_close []

theorem ex_shl_r3 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg r, .imm 3]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 8 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_shl_r7 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.int ⟨.shl, .int .b 32, false, [some d], [.reg r, .imm 7]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 * 128 % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_setp_ne_rr {p r s a b : Nat} (h : t.regs r = some (b32 a))
    (h' : t.regs s = some (b32 b)) :
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (a % 4294967296 ≠ b % 4294967296))))) := by
  ex_open [h, h']
  pred_close []

theorem ex_setp_eq_ri {p r a k : Nat} (h : t.regs r = some (b32 a)) (hk : k < 4294967296) :
    execLocal L g t
      (.int ⟨.setp .eq none, .int .b 32, false, [some p], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (a % 4294967296 = k))))) := by
  ex_open [h]
  pred_close []

theorem ex_setp_ne_ri {p r a k : Nat} (h : t.regs r = some (b32 a)) (hk : k < 4294967296) :
    execLocal L g t
      (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (a % 4294967296 ≠ k))))) := by
  ex_open [h]
  pred_close []

theorem ex_mov_imm {d k : Nat} (hk : k < 4294967296) :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b32 k))) := by
  ex_open []
  bv_close []

theorem ex_mov_m1 {d : Nat} :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.imm (-1)]⟩) =
      .ok (PTX.next (setReg t d (b32 4294967295))) := by
  ex_open []

theorem ex_mov_reg {d r : Nat} {a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.reg r]⟩) =
      .ok (PTX.next (setReg t d (b32 a))) := by
  ex_open [h]

theorem ex_mov_pred {d : Nat} {k : Int} :
    execLocal L g t (.move ⟨.scalar, .pred, [some d], [.imm k]⟩) =
      .ok (PTX.next (setReg t d (.pred (k ≠ 0)))) := by
  ex_open []

theorem ex_mov_smem {d off : Nat} :
    execLocal L g t (.move ⟨.scalar, .int .b 32, [some d], [.sharedSym off]⟩) =
      .ok (PTX.next (setReg t d (b32 ((L.sharedBase + off) % 4294967296)))) := by
  ex_open []

theorem ex_cvt_u64 {d r a : Nat} (h : t.regs r = some (b32 a)) :
    execLocal L g t (.cvt { dst := .int .u 64, src := .int .u 32, d := d, srcs := [.reg r] }) =
      .ok (PTX.next (setReg t d (b64 (a % 4294967296)))) := by
  ex_open [h]
  bv_close []

theorem ex_or64 {d r a k : Nat} (h : t.regs r = some (b64 a)) :
    execLocal L g t (.int ⟨.or, .int .b 64, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d
        (b64 (a % 18446744073709551616 ||| k % 18446744073709551616)))) := by
  ex_open [h]
  refine congrArg (fun x => (Except.ok (PTX.next (setReg _ _ (Value.bits _ x))) : Exec TState)) ?_
  apply BitVec.eq_of_toNat_eq
  have hlt := Nat.or_lt_two_pow (n := 64) (Nat.mod_lt a (by decide)) (Nat.mod_lt k (by decide))
  simp only [Nat.reducePow] at hlt
  simp [truncBits, BitVec.toNat_or, BitVec.ofInt_natCast]

/-- An `or.b64` of a word below `2^26` with an immediate whose low 26 bits are zero: the sum. -/
theorem ex_or64_lo {d r a k : Nat} (h : t.regs r = some (b64 a)) (ha : a < 67108864)
    (hk : k % 67108864 = 0) (hk' : k < 18446744073709551616) :
    execLocal L g t (.int ⟨.or, .int .b 64, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b64 (a + k)))) := by
  rw [ex_or64 h, Nat.mod_eq_of_lt (show a < 18446744073709551616 by omega), Nat.mod_eq_of_lt hk']
  obtain ⟨q, rfl⟩ : ∃ q, k = 2 ^ 26 * q := ⟨k / 2 ^ 26, by omega⟩
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (show a < 2 ^ 26 by omega), Nat.add_comm]

theorem ex_add64 {d r a k : Nat} (h : t.regs r = some (b64 a)) :
    execLocal L g t (.int ⟨.add, .int .s 64, false, [some d], [.reg r, .imm (Int.ofNat k)]⟩) =
      .ok (PTX.next (setReg t d (b64 (a + k)))) := by
  ex_open [h]
  bv_close []

theorem ex_bfe {d r a pos len : Nat} (h : t.regs r = some (b32 a)) (hpl : pos + len ≤ 32) :
    execLocal L g t (.int ⟨.bfe, .int .u 32, false, [some d],
      [.reg r, .imm (Int.ofNat pos), .imm (Int.ofNat len)]⟩) =
      .ok (PTX.next (setReg t d (b32 (a % 4294967296 / 2 ^ pos % 2 ^ len)))) := by
  ex_open [h, intResult, DType.intLanes?]
  have h1 : a % 4294967296 % 18446744073709551616 = a % 4294967296 := Nat.mod_eq_of_lt (by omega)
  have h2 : pos % 4294967296 % 18446744073709551616 % 256 = pos := by omega
  have h3 : len % 4294967296 % 18446744073709551616 % 256 = len := by omega
  rw [h1, h2, h3, bfe_u32 _ _ _ hpl, Nat.mod_mod_of_dvd _ (by decide)]
  rfl

/-! ## The loaded word -/

theorem readBits_word {w r : Nat} {v : Value} {x : BitVec 64} (hr : t.regs r = some v)
    (hv : wordBits v = some x) : readBits L g t w (.reg r) = .ok (truncBits w x) := by
  cases v with
  | bits w' y =>
    simp only [wordBits, Option.some.injEq] at hv
    subst hv
    simp [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
  | ptr => simp [wordBits] at hv
  | policy => simp [wordBits, Value.bitPattern] at hv
  | _ =>
    simp only [wordBits] at hv
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hv
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hn]

theorem readBits_word_none {w r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : wordBits v = none) : ∃ f, readBits L g t w (.reg r) = .error f := by
  cases v with
  | bits => simp [wordBits] at hv
  | ptr => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | policy => exact ⟨_, by simp [readBits, readReg, hr, bind, Except.bind]; rfl⟩
  | _ =>
    simp only [wordBits, Option.map_eq_none_iff] at hv
    refine ⟨.typeMismatch, ?_⟩
    simp only [readBits, readReg, hr, bind, Except.bind, pure, Except.pure]
    rw [hv]
    rfl

theorem low_lt (v : Value) : low v < 4294967296 := by
  simp only [low, truncBits, BitVec.toNat_ofNat]
  omega

theorem trunc_low {v : Value} {x : BitVec 64} (hv : wordBits v = some x) :
    truncBits 32 x = BitVec.ofNat 64 (low v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, hv, Option.getD_some, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem readBits_low {r : Nat} {v : Value} (hr : t.regs r = some v) (hv : (wordBits v).isSome) :
    readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (low v)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
  rw [readBits_word hr hx, trunc_low hx]

theorem ex_setp_gt_word {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : (wordBits v).isSome) :
    execLocal L g t
      (.int ⟨.setp .gt none, .int .u 32, false, [some p], [.reg r, .imm 2147483646]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (2147483646 < low v))))) := by
  have hl := low_lt v
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width]
  rw [readBits_low hr hv]
  simp only [readBits, bind, Except.bind, pure, Except.pure, DType.kind?, Option.getD,
    BitVec.ofInt_ofNat, trunc32_ofNat', Nat.reduceMod]
  pred_close []

theorem ex_setp_gt_word_err {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : wordBits v = none) : ∃ f,
    execLocal L g t
      (.int ⟨.setp .gt none, .int .u 32, false, [some p], [.reg r, .imm 2147483646]⟩) =
      .error f := by
  obtain ⟨f, hf⟩ := readBits_word_none (L := L) (g := g) (w := 32) hr hv
  refine ⟨f, ?_⟩
  rw [execLocal_int (by rfl)]
  simp only [execInt, hf, bind, Except.bind, DType.width]

theorem ex_add_word1 {d r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : (wordBits v).isSome) :
    execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [.reg r, .imm 1]⟩) =
      .ok (PTX.next (setReg t d (b32 ((low v + 1) % 4294967296)))) := by
  have hl := low_lt v
  have hb := readBits_low (L := L) (g := g) hr hv
  rw [execLocal_int (by rfl)]
  cases v
  case ptr => simp [wordBits] at hv
  all_goals
    simp only [execInt, readValue, readReg, hr, bind, Except.bind, pure, Except.pure,
      DType.width]
    rw [hb]
    simp only [readBits, pure, Except.pure, BitVec.ofInt_ofNat, trunc32_ofNat', Nat.reduceMod]
    bv_close []

theorem ex_setp_ge_word {p r s a : Nat} {v : Value} (hr : t.regs r = some (b32 a))
    (hs : t.regs s = some v) (hv : (wordBits v).isSome) (ha : a < 2147483648)
    (hl : low v < 2147483648) :
    execLocal L g t (.int ⟨.setp .ge none, .int .s 32, false, [some p], [.reg r, .reg s]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (low v ≤ a))))) := by
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width]
  rw [readBits_low hs hv]
  simp only [readBits, readReg, hr, b32, bind, Except.bind, pure,
    Except.pure, DType.kind?, Option.getD, trunc32_ofNat']
  refine congrArg (fun b => (Except.ok (PTX.next (setReg _ _ (Value.pred b))) : Exec TState)) ?_
  simp only [compare, toSigned, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceSub]
  simp only [decide_eq_decide]
  split_ifs <;> omega

theorem ex_setp_ne7_word {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : (wordBits v).isSome) :
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .imm 7]⟩) =
      .ok (PTX.next (setReg t p (.pred (decide (low v ≠ 7))))) := by
  have hl := low_lt v
  rw [execLocal_int (by rfl)]
  simp only [execInt, DType.width]
  rw [readBits_low hr hv]
  simp only [readBits, bind, Except.bind, pure, Except.pure, DType.kind?, Option.getD,
    BitVec.ofInt_ofNat, trunc32_ofNat', Nat.reduceMod]
  pred_close []

theorem ex_setp_ne7_word_err {p r : Nat} {v : Value} (hr : t.regs r = some v)
    (hv : wordBits v = none) : ∃ f,
    execLocal L g t (.int ⟨.setp .ne none, .int .b 32, false, [some p], [.reg r, .imm 7]⟩) =
      .error f := by
  obtain ⟨f, hf⟩ := readBits_word_none (L := L) (g := g) (w := 32) hr hv
  refine ⟨f, ?_⟩
  rw [execLocal_int (by rfl)]
  simp only [execInt, hf, bind, Except.bind, DType.width]



/-- An `add.s32` of any operands either fails or writes its destination. -/
theorem ex_add_any {d : Nat} {a b : Opnd} :
    (∃ f, execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [a, b]⟩) = .error f) ∨
    ∃ v, execLocal L g t (.int ⟨.add, .int .s 32, false, [some d], [a, b]⟩) =
      .ok (PTX.next (setReg t d v)) := by
  rw [execLocal_int (by rfl)]
  have hall : PTX.EventFrame.AllOk (fun s => ∃ v, s = PTX.next (setReg t d v))
      (execInt L g t ⟨.add, .int .s 32, false, [some d], [a, b]⟩) := by
    simp only [execInt]
    apply PTX.EventFrame.allOk_bind; intro va
    apply PTX.EventFrame.allOk_bind; intro vb
    split
    all_goals
      repeat' first
        | exact ⟨_, rfl⟩
        | (apply PTX.EventFrame.allOk_bind; intro _)
  cases hx : execInt L g t ⟨.add, .int .s 32, false, [some d], [a, b]⟩ with
  | error f => exact .inl ⟨f, rfl⟩
  | ok s =>
    rw [hx] at hall
    obtain ⟨v, rfl⟩ := hall
    exact .inr ⟨v, rfl⟩

/-! ## Continuations of the role's event templates -/

section Events
open PTX.EventFrame
variable {A : List Assumption} {pc : Nat} {e : Event} {u : TState}

/-- A firing `tcgen05.mma` continues at the next instruction. -/
theorem fires_mma {m : TcMmaInstr} (hf : Fires pc (eventTmpl A L g t (.tcMma m)) e (some u)) :
    u = PTX.next t := by
  have hm : CallbackFrame (· = PTX.next t) (eventTmpl A L g t (.tcMma m)) := by
    simp only [eventTmpl, tcTmpl, mmaTmpl]
    split
    · simp only [mmaSmemTmpl]
      apply ofExec_frame
      repeat' first
        | rfl
        | exact True.intro
        | (apply allOk_bind; intro _)
        | split
    · simp only [mmaTmemTmpl]
      apply ofExec_frame
      repeat' first
        | rfl
        | exact True.intro
        | (apply allOk_bind; intro _)
        | split
    · exact True.intro
  exact callbackFrame_fires (P := (· = PTX.next t)) hm hf

/-- A firing `tcgen05.commit` continues at the next instruction. -/
theorem fires_commit {grp : CtaGroup} {base : Nat} {off : Int} {mk : Option Opnd}
    (hf : Fires pc (eventTmpl A L g t (.tcCommit grp base off mk)) e (some u)) :
    u = PTX.next t := by
  have hm : CallbackFrame (· = PTX.next t) (eventTmpl A L g t (.tcCommit grp base off mk)) := by
    simp only [eventTmpl, tcCommitTmpl]
    apply ofExec_frame
    repeat' first
      | rfl
      | exact True.intro
      | (apply allOk_bind; intro _)
      | split
  exact callbackFrame_fires (P := (· = PTX.next t)) hm hf

/-- A firing warp barrier continues at the next instruction. -/
theorem fires_warpBar {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.barWarp, none, [], [], some mask⟩)) e (some u)) :
    u = PTX.next t := by
  change Fires pc (warpBarTmpl L g t mask) e (some u) at hf
  unfold warpBarTmpl at hf
  split at hf
  · exact absurd hf.2 nofun
  · split_ifs at hf
    · obtain ⟨_, -, hu⟩ := hf
      exact Option.some.inj hu
    · exact absurd hf.2 nofun

/-- A firing `elect.sync` writes the leader and the election predicate. -/
theorem fires_elect {d p : Nat} {mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.elect, none, [some d, some p], [], some mask⟩))
      e (some u)) :
    ∃ m inst leader, e = ⟨pc, .elect m inst leader⟩ ∧
      u = PTX.next (setReg (setReg t d (.bits 32 (BitVec.ofNat 64 leader))) p
        (.pred (laneOf L g == leader))) := by
  change Fires pc (electTmpl L g t (some d) p mask) e (some u) at hf
  unfold electTmpl at hf
  split at hf
  · exact absurd hf.2 nofun
  · split_ifs at hf
    · obtain ⟨inst, leader, rfl, hu⟩ := hf
      exact ⟨_, inst, leader, rfl, Option.some.inj hu⟩
    · exact absurd hf.2 nofun

/-- A firing `shfl.sync.idx.b32` writes the received value. -/
theorem fires_shfl {d : Nat} {a b c mask : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl .idx, some (.int .b 32), [some d],
      [a, b, c], some mask⟩)) e (some u)) :
    ∃ av bv cv recv ok, e = ⟨pc, .shfl .idx av bv cv recv ok⟩ ∧
      u = PTX.next (setReg t d recv) := by
  change Fires pc (shflTmpl L g t .idx d none a b c mask) e (some u) at hf
  unfold shflTmpl at hf
  split at hf
  · split_ifs at hf
    · obtain ⟨recv, ok, rfl, hu⟩ := hf
      exact ⟨_, _, _, recv, ok, rfl, Option.some.inj hu⟩
    all_goals exact absurd hf.2 nofun
  all_goals exact absurd hf.2 nofun

end Events

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Mma

end
end

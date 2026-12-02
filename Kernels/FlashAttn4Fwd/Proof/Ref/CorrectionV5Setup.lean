-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5CtlSites
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths8
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths9
import Mathlib.Tactic.IntervalCases
import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.ThreadKit

public section

/-! # Correction setup and item loop steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction

section
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem setup_items_pos (hpre : Pre P L mem0) : 0 < items L g ↔ clusterOf L g < totOf L := by
  have hG : 0 < nClusters L := by
    simp only [nClusters, hpre.grid, hpre.cluster]; have := hpre.clustersPos; omega
  simp only [items, StaticSchedule.count, Nat.div_pos_iff]
  omega

theorem setup_tot (hpre : Pre P L mem0) : totOf L = P.items := by
  have h1 := hpre.scheduleRange
  have h2 := hpre.clustersPos
  simp only [totOf, hpre.paramItems, Option.getD_some, BitVec.toNat_ofNat]
  omega

/-- A word below `2 ^ 31` read signed. -/
theorem setup_signed {n : Nat} (h : n < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 n)) = n := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]

/-! ### Bit arithmetic of the setup -/

/-- `and` with a run of `b` ones above bit `a`: the field `b` bits wide at bit `a`. -/
theorem setup_land_shift (x a b : Nat) :
    x &&& (2 ^ a * (2 ^ b - 1)) = x / 2 ^ a % 2 ^ b * 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 2 ^ a * (2 ^ b - 1) = (2 ^ b - 1) <<< a by
      rw [Nat.shiftLeft_eq, Nat.mul_comm],
    show x / 2 ^ a % 2 ^ b * 2 ^ a = (x / 2 ^ a % 2 ^ b) <<< a by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h : a ≤ i
  · have e : a + (i - a) = i := by omega
    simp [h, e, Bool.and_comm]
  · simp [h]

theorem setup_and3968 (x : Nat) : x &&& 3968 = x / 128 % 32 * 128 :=
  setup_land_shift x 7 5

theorem setup_and112 (x : Nat) : x &&& 112 = x / 16 % 8 * 16 :=
  setup_land_shift x 4 3

theorem setup_and4 (x : Nat) : x &&& 4 = x / 4 % 2 * 4 := setup_land_shift x 2 1
theorem setup_and2 (x : Nat) : x &&& 2 = x / 2 % 2 * 2 := setup_land_shift x 1 1
theorem setup_and1 (x : Nat) : x &&& 1 = x % 2 := Nat.and_one_is_mod x

theorem setup_andNeg128 (x : Nat) : x &&& 4294967168 = x / 128 % 33554432 * 128 :=
  setup_land_shift x 7 25

/-- `or` of a multiple of `2^k` and a value below `2^k` is their sum. -/
theorem setup_lor_eq_add {x y : Nat} (k : Nat) (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) :
    x ||| y = x + y := by
  have e : x = 2 ^ k * (x / 2 ^ k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
  rw [e, ← Nat.two_pow_add_eq_or_of_lt hy]

/-- `xor` of a multiple of `2^k` and a value below `2^k` is their sum. -/
theorem setup_xor_eq_add {x y : Nat} (k : Nat) (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) :
    x ^^^ y = x + y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, ← setup_lor_eq_add k hx hy, Nat.testBit_or]
  by_cases hi : i < k
  · have h := Nat.testBit_mod_two_pow x k i
    rw [hx, Nat.zero_testBit] at h
    simp only [hi, decide_true, Bool.true_and] at h
    rw [← h]; simp
  · have h := Nat.testBit_lt_two_pow (show y < 2 ^ i from
      Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h]; simp

theorem setup_lor12 {x y : Nat} (hx : x % 4096 = 0) (hy : y < 4096) : x ||| y = x + y :=
  setup_lor_eq_add 12 hx hy

theorem setup_lor21 {x y : Nat} (hx : x % 2097152 = 0) (hy : y < 2097152) : x ||| y = x + y :=
  setup_lor_eq_add 21 hx hy

theorem setup_xor128 {x y : Nat} (hx : x % 128 = 0) (hy : y < 128) : y ^^^ x = x + y := by
  rw [Nat.xor_comm]; exact setup_xor_eq_add 7 hx hy

/-- The swizzle's chunk bits of a staging row address. -/
theorem setup_xor1 (x : Nat) : x % 2 ^^^ 1 = (x + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

theorem setup_div128 (sb h l c : Nat) (hal : sb % 1024 = 0) (hc : c % 128 = 0) :
    (sb + (h * 4096 + l * 128) + c) / 8 / 16 % 8 = (l + c / 128) % 8 := by
  rw [Nat.div_div_eq_div_mul]; omega

/-- The numbers of a word fact: unfold the bit operations into arithmetic. -/
macro "setup_nat" : tactic => `(tactic| (
  repeat (first
    | (simp (disch := omega) only [Nat.mod_eq_of_lt, setup_and3968, setup_and112,
        setup_andNeg128, setup_and4, setup_and2, setup_and1, setup_lor12, setup_lor21,
        setup_xor128, setup_xor1]; done)
    | simp (disch := omega) only [Nat.mod_eq_of_lt, setup_and3968, setup_and112,
        setup_andNeg128, setup_and4, setup_and2, setup_and1, setup_lor12, setup_lor21,
        setup_xor128, setup_xor1])))

/-- Normalize a word fact of the setup to an equation of numbers. -/
macro "setup_norm" hpre:term : tactic => `(tactic| (
  (try dsimp only [PTX.DType.kind?, Option.getD, PTX.DType.width])
  simp only [Option.some.injEq, Value.bits.injEq, b32, true_and]
  all_goals (
    apply BitVec.eq_of_toNat_eq
    have hblk := ($hpre).block
    have hsb' := ($hpre).sharedRange
    have hal' := ($hpre).sharedAlignment
    unfold sharedBytes at hsb'
    simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_or,
      BitVec.toNat_xor, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Int.reducePow, Int.reduceMod, Int.reduceToNat, Nat.reducePow,
      Nat.reduceMod, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, hblk, kOf, tidOf, rowOf, lnOf,
      warpOf, sb, neg32, tmem, Nat.cast_ofNat, BitVec.toNat_zero, Nat.zero_div,
      decide_eq_true_eq, Int.ofNat_eq_natCast, BitVec.toNat_neg]
    all_goals setup_nat
    all_goals (try split_ifs)
    all_goals (try simp only [Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Nat.reduceMod,
      Nat.cast_ofNat, Int.natCast_inj] at *)
    all_goals (try setup_nat)
    all_goals (try (unfold stage; simp only [sb, kOf, tidOf, lnOf, hblk, Nat.xor_zero]))
    all_goals (try rw [Nat.mod_eq_of_lt (b := 18446744073709551616) (by omega)])
    all_goals (try rw [setup_div128 _ _ _ _ hal' (by decide)])
    all_goals (try omega))))

/-! ### The setup's temporaries

The registers the setup computes and reads only within it, named by their operands: the row's
warp index (`shr.u32 %r624, %r619, 5`), the no-item test (`setp.ge.s32 %p291`), the quotient
`sk / 128` (`%r2721`), the rounding test (`and.pred %p294`) and its word (`selp %r2723`), the lane
field `k << 21` (`%r2725`) and the swizzle's steps (`selp %r2727`, `%r2729`, `%r2731`). -/

abbrev setup_rKw : Nat := 624
abbrev setup_rNone : Nat := 291
abbrev setup_rQ : Nat := 2721
abbrev setup_rRound : Nat := 294
abbrev setup_rRnd : Nat := 2723
abbrev setup_rKs : Nat := 2725
abbrev setup_rSel2 : Nat := 2727
abbrev setup_rSel1 : Nat := 2729
abbrev setup_rSel0 : Nat := 2731

/-- Each name is the operand of its instruction. -/
theorem setup_regs_ok : regAt 3768 0 = setup_rKw ∧ regAt 3783 0 = setup_rNone ∧
    regAt 3788 0 = setup_rQ ∧ regAt 3792 0 = setup_rRound ∧ regAt 3793 0 = setup_rRnd ∧
    regAt 3797 0 = setup_rKs ∧ regAt 3801 0 = setup_rSel2 ∧ regAt 3804 0 = setup_rSel1 ∧
    regAt 3807 0 = setup_rSel0 := by
  decide +kernel

/-- The same concrete state, as the overlay of its facts at `pc`. -/
theorem setup_at_over {t : TState} {pc : Nat} {F : List (Nat × Value)} (h : At t pc F) :
    t = ⟨pc, toRegsOver F t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds hr]
  obtain ⟨pc', regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-- The registers after stage 1's first O-free arrival (`S` is `sk`, `W` the item register,
`T` the item count). -/
@[expose] def setup_F0 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  [(rSb, b32 (sb L)), (rB240, b32 (sb L + 240)), (rSk, b32 S), (rB256, b32 (sb L + 256)),
   (rB192, b32 (sb L + 192)), (rB272, b32 (sb L + 272)), (rTot, b32 T), (rWork, b32 W),
   (rK, b32 (kOf L g)), (rTid, b32 (tidOf L g)), (rRow, b32 (rowOf L g)),
   (rLead144, leadPtr L g 144), (rPh1, b32 1), (rLead152, leadPtr L g 152)]

/-- The registers the setup carries from the item-count branch on. -/
@[expose] def setup_Fc (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  [(rSb, b32 (sb L)), (rB240, b32 (sb L + 240)), (rSk, b32 S), (rB256, b32 (sb L + 256)),
   (rB192, b32 (sb L + 192)), (rB272, b32 (sb L + 272)), (rTot, b32 T), (rWork, b32 W),
   (rTid, b32 (tidOf L g)), (rRow, b32 (rowOf L g)),
   (rLead144, leadPtr L g 144), (rPh1, b32 1), (rLead152, leadPtr L g 152),
   (rBar0, b32 (kOf L g + 3)), (rBar1, b32 (kOf L g + 7)), (setup_rKw, b32 (kOf L g)),
   (rStg 0 0, b32 (stage L g 0 0)), (rStg 1 0, b32 (stage L g 1 0)),
   (rB280, b32 (sb L + 280))]

/-- The registers at the item-count branch. -/
@[expose] def setup_F1 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  setup_Fc L g S W T ++ [(setup_rNone, .pred (decide (T ≤ W)))]

/-- The registers after the trip count's division. -/
@[expose] def setup_F2 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  setup_Fc L g S W T ++ [(setup_rQ, b32 (S / 128)), (setup_rRound, .pred false)]

private theorem setup_segA (hpre : Pre P L mem0) {S W T : Nat} (hW : W < 2 ^ 31)
    (hT : T < 2 ^ 31) {t : TState} (h : At t 3766 (setup_F0 L g S W T)) :
    ∃ t', execPath asms L g (Cert.Paths7.path_entry_323.take 18) t = some t' ∧
      At t' 3784 (setup_F1 L g S W T) := by
  rw [setup_at_over h]
  have hT' := setup_signed hT
  have hW' := setup_signed hW
  apply Exists.intro
  constructor
  · simp only [setup_F0]
    dsimp only [Cert.Paths7.path_entry_323, List.take]
    fa_run [hT', hW']
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_F1, setup_Fc, List.cons_append, List.nil_append]
    and_intros
    all_goals first | trivial | pcc_read_eval [sb, Function.update_apply, hT', hW']
    all_goals setup_norm hpre

/-- The sign correction of the trip count's signed division of a non-negative `sk`. -/
theorem setup_ceil_inner {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 S) +
      truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 25)).toNat then 0
        else truncBits 32 (BitVec.ofInt 64 (↑S / 2 ^ min (truncBits 32 (BitVec.ofInt 64 31)).toNat
          32)) >>> (truncBits 32 (BitVec.ofInt 64 25)).toNat)) = BitVec.ofNat 64 S := by
  have h25 : (truncBits 32 (BitVec.ofInt 64 25)).toNat = 25 := by decide
  have h31 : (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 := by decide
  have h0 : (S : Int) / 2 ^ min 31 32 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by simp; omega)
  rw [h25, h31, h0]
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, BitVec.toNat_ushiftRight, Nat.reduceLeDiff, ↓reduceIte]
  simp
  omega

/-- The trip count's signed division of a non-negative `sk` by `128`. -/
theorem setup_sdiv {S : Nat} (hS : S < 2 ^ 31) :
    truncBits 32 (BitVec.ofInt 64 (toSigned 32 (BitVec.ofNat 64 S) /
      2 ^ min (truncBits 32 (BitVec.ofInt 64 7)).toNat 32)) = BitVec.ofNat 64 (S / 128) := by
  have h7 : (truncBits 32 (BitVec.ofInt 64 7)).toNat = 7 := by decide
  rw [h7, PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) (by omega)]
  have e : ((S : Int) / 2 ^ min 7 32) = ((S / 128 : Nat) : Int) := by
    rw [show min 7 32 = 7 from rfl]; omega
  rw [e, PTX.V5.Arith.truncBits_ofInt (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- The rounding predicate of the trip count: `sk` is a multiple of `128`. -/
theorem setup_round_pred {S : Nat} (hS : S < 2 ^ 31) (h128 : S % 128 = 0) :
    (decide (toSigned 32 (truncBits 32 (BitVec.ofInt 64 (-1))) < ↑S) &&
      decide (((truncBits 32 (BitVec.ofNat 64 S)).toNat : Int) ≠
        ((truncBits 32 (BitVec.ofNat 64 S &&& truncBits 32 (BitVec.ofInt 64 (-128)))).toNat :
          Int))) = false := by
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.reducePow, Int.reduceNeg]
  simp only [Nat.cast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod]
  simp (disch := omega) only [Nat.mod_eq_of_lt, setup_andNeg128]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
  right
  omega

private theorem setup_segB {S W T : Nat} (hlt : W < T)
    (hS : S < 2 ^ 31) (hS128 : S % 128 = 0) {t : TState} (h : At t 3784 (setup_F1 L g S W T)) :
    ∃ t', execPath asms L g
      ((3784, ⟨some (291, false), .bra 4892 false⟩) :: Cert.Paths7.path_entry_324.take 8) t =
        some t' ∧ At t' 3793 (setup_F2 L g S W T) := by
  rw [setup_at_over h]
  have hS' := setup_signed hS
  have hci := setup_ceil_inner hS
  have hsd := setup_sdiv hS
  have hrp := setup_round_pred hS hS128
  apply Exists.intro
  constructor
  · simp only [setup_F1, setup_Fc, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take]
    apply execPath_step rfl
    · apply execInstr_guarded_skip_mk
      pcc_read_eval []
      simp only [Option.some.injEq, Value.pred.injEq, decide_eq_false_iff_not]
      omega
    fa_run [hS']
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_F2, setup_Fc, List.cons_append, List.nil_append]
    and_intros
    all_goals first | trivial | pcc_read_eval [sb, Function.update_apply, hS', hci,
      hsd, hrp]

/-- `selp.b32 d, a, b, p` of two immediates. -/
theorem setup_selp {t : TState} {d p : Nat} {a b : Int} {c : Bool} (hpc : t.pc ∉ segPcs)
    (hp : t.regs p = some (.pred c)) :
    execLocalA asms L g t
        (.int ⟨.selp, .int .b 32, false, [some d], [.imm a, .imm b, .reg p]⟩) =
      .ok (PTX.next (setReg t d
        (.bits 32 (truncBits 32 (BitVec.ofInt 64 (if c then a else b)))))) := by
  rw [local_core hpc rfl rfl, execLocal_selp_of hp rfl rfl rfl rfl]
  cases c <;> rfl

/-- `pcc_read_eval` without its closing `decide`. -/
macro "setup_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
    PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
    PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
    PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
    PTX.V5.Cert.toRegs_insReg_apply,
    PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
    Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    beq_self_eq_true, ↓reduceIte, $ts,*]
  (try with_reducible rfl)))

/-- A selection of immediates in a run, then the local steps after it. -/
macro "setup_sel" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  (try dsimp only [PTX.DType.kind?, Option.getD])
  apply execPath_step rfl
  · apply execInstr_unguarded rfl rfl
    rewrite [setup_selp (notSeg (by first | omega | (dsimp only; omega)))
      (by pcc_read_eval [$ts,*])]
    simp only [PTX.setReg, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Cert.next_mk,
      PTX.V5.Cert.update_toRegsOver, Bool.false_eq_true, ↓reduceIte,
      PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg, Nat.reduceAdd]
    try rfl
  fa_run [$ts,*]))


/-- The registers after the selections of the swizzle. -/
@[expose] def setup_F3 (L : Launch) (g S W T : Nat) : List (Nat × Value) :=
  setup_Fc L g S W T ++ [(setup_rQ, b32 (S / 128)), (setup_rRnd, b32 0),
    (rStat, b32 (sb L + 4 * rowOf L g)), (rB248, b32 (sb L + 248)),
    (setup_rKs, b32 (2097152 * kOf L g)), (rTm 1 0, b32 (tmem L g 384)),
    (setup_rSel2, b32 (if tidOf L g / 4 % 2 = 0 then 64 else 4294967232)),
    (setup_rSel1, b32 (if tidOf L g / 2 % 2 = 0 then 32 else 4294967264)),
    (setup_rSel0, b32 (if tidOf L g % 2 = 1 then 4294967280 else 16))]

private theorem setup_segC (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3793 (setup_F2 L g S W T)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 8).take 15) t = some t' ∧
      At t' 3808 (setup_F3 L g S W T) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_F2, setup_Fc, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    setup_sel []
    setup_sel []
    setup_sel []
    setup_sel []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    dsimp only [PTX.DType.kind?, Option.getD]
    simp only [setup_F3, setup_Fc, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]
    all_goals setup_norm hpre

/-- The selections of the swizzle. -/
@[expose] def setup_Fsel (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(setup_rSel2, b32 (if tidOf L g / 4 % 2 = 0 then 64 else 4294967232)),
   (setup_rSel1, b32 (if tidOf L g / 2 % 2 = 0 then 32 else 4294967264)),
   (setup_rSel0, b32 (if tidOf L g % 2 = 1 then 4294967280 else 16))]

/-- The Tensor Memory addresses of the chunks but stage 1's first. -/
@[expose] def setup_Ftm (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rTm 0 0, b32 (tmem L g 256)), (rTm 0 1, b32 (tmem L g 272)), (rTm 0 2, b32 (tmem L g 288)),
   (rTm 0 3, b32 (tmem L g 304)), (rTm 0 4, b32 (tmem L g 320)), (rTm 0 5, b32 (tmem L g 336)),
   (rTm 0 6, b32 (tmem L g 352)), (rTm 0 7, b32 (tmem L g 368)),
   (rTm 1 1, b32 (tmem L g 400)), (rTm 1 2, b32 (tmem L g 416)), (rTm 1 3, b32 (tmem L g 432)),
   (rTm 1 4, b32 (tmem L g 448)), (rTm 1 5, b32 (tmem L g 464)), (rTm 1 6, b32 (tmem L g 480)),
   (rTm 1 7, b32 (tmem L g 496))]

/-- The staging addresses of stage `st` but its first. -/
@[expose] def setup_Fst (L : Launch) (g : Nat) (st : Fin 2) : List (Nat × Value) :=
  [(rStg st 1, b32 (stage L g st 1)), (rStg st 2, b32 (stage L g st 2)),
   (rStg st 3, b32 (stage L g st 3)), (rStg st 4, b32 (stage L g st 4)),
   (rStg st 5, b32 (stage L g st 5)), (rStg st 6, b32 (stage L g st 6)),
   (rStg st 7, b32 (stage L g st 7))]

/-- The registers the setup keeps from the selections on. -/
@[expose] def setup_Fb (L : Launch) (g S : Nat) : List (Nat × Value) :=
  [(setup_rQ, b32 (S / 128)), (setup_rRnd, b32 0), (rStat, b32 (sb L + 4 * rowOf L g)),
   (rB248, b32 (sb L + 248)), (rTm 1 0, b32 (tmem L g 384))]

private theorem setup_segD1 (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3808 (setup_F3 L g S W T)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 23).take 15) t = some t' ∧
      At t' 3823 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_F3, setup_Fc, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    fa_run []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]
    all_goals setup_norm hpre

theorem setup_xor_flip {x c k : Nat} (hx : x < 8) (hc : c < 8) (hk : k < 3)
    (hb : c / 2 ^ k % 2 = 0) :
    (x / 2 ^ k % 2 = 0 → (x ^^^ c) + 2 ^ k = x ^^^ (c + 2 ^ k)) ∧
      (x / 2 ^ k % 2 = 1 → (x ^^^ c) = (x ^^^ (c + 2 ^ k)) + 2 ^ k) := by
  revert hb
  interval_cases x <;> interval_cases c <;> interval_cases k <;> decide

/-- Chunk `c0 + 2^k` of the swizzled row from chunk `c0` (bit `k` clear). -/
theorem setup_stage_flip (st c0 k : Nat) (hk : k < 3) (hc0 : c0 < 8)
    (hb : c0 / 2 ^ k % 2 = 0) :
    (tidOf L g / 2 ^ k % 2 = 0 → stage L g st c0 + 16 * 2 ^ k = stage L g st (c0 + 2 ^ k)) ∧
      (tidOf L g / 2 ^ k % 2 = 1 → stage L g st c0 = stage L g st (c0 + 2 ^ k) + 16 * 2 ^ k) := by
  have hf := setup_xor_flip (x := lnOf L g % 8) (Nat.mod_lt _ (by decide)) hc0 hk hb
  have e : lnOf L g % 8 / 2 ^ k % 2 = tidOf L g / 2 ^ k % 2 := by
    simp only [lnOf]; interval_cases k <;> omega
  rw [e] at hf
  unfold stage
  constructor
  · intro h; have := hf.1 h; omega
  · intro h; have := hf.2 h; omega

theorem setup_stage_lt (hpre : Pre P L mem0) (st c : Nat) (hst : st < 2) (hc : c < 8) :
    stage L g st c < 2 ^ 31 := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hx : lnOf L g % 8 ^^^ c < 2 ^ 3 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have hl : lnOf L g < 32 := Nat.mod_lt _ (by decide)
  unfold stage
  simp only [sb]
  omega

/-- A staging address as a word. -/
theorem setup_trunc_stage (hpre : Pre P L mem0) (st c : Nat) (hst : st < 2) (hc : c < 8) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c)) = BitVec.ofNat 64 (stage L g st c) :=
  PTX.V5.Arith.truncBits_ofNat_of_lt (by decide)
    (Nat.lt_trans (setup_stage_lt hpre st c hst hc) (by decide))

/-- The step `±16` of the swizzle's bit 0. -/
theorem setup_flip0 (hpre : Pre P L mem0) (st c0 : Nat) (hst : st < 2) (hc0 : c0 < 8)
    (hb : c0 % 2 = 0) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c0) +
      truncBits 32 (BitVec.ofNat 64 (if tidOf L g % 2 = 1 then 4294967280 else 16))) =
      BitVec.ofNat 64 (stage L g st (c0 + 1)) := by
  have h := setup_stage_flip (L := L) (g := g) st c0 0 (by decide) hc0 (by simpa using hb)
  have h1 := setup_stage_lt (g := g) hpre st c0 hst hc0
  have h2 := setup_stage_lt (g := g) hpre st (c0 + 1) hst (by omega)
  simp only [pow_zero, Nat.div_one, Nat.mul_one] at h
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  split_ifs with hc <;> omega

/-- The step `±32` of the swizzle's bit 1. -/
theorem setup_flip1 (hpre : Pre P L mem0) (st c0 : Nat) (hst : st < 2) (hc0 : c0 < 8)
    (hb : c0 / 2 % 2 = 0) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c0) +
      truncBits 32 (BitVec.ofNat 64 (if tidOf L g / 2 % 2 = 0 then 32 else 4294967264))) =
      BitVec.ofNat 64 (stage L g st (c0 + 2)) := by
  have h := setup_stage_flip (L := L) (g := g) st c0 1 (by decide) hc0 (by simpa using hb)
  have h1 := setup_stage_lt (g := g) hpre st c0 hst hc0
  have h2 := setup_stage_lt (g := g) hpre st (c0 + 2) hst (by omega)
  simp only [pow_one] at h
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  split_ifs with hc <;> omega

/-- The step `±64` of the swizzle's bit 2. -/
theorem setup_flip2 (hpre : Pre P L mem0) (st c0 : Nat) (hst : st < 2) (hc0 : c0 < 8)
    (hb : c0 / 4 % 2 = 0) :
    truncBits 32 (BitVec.ofNat 64 (stage L g st c0) +
      truncBits 32 (BitVec.ofNat 64 (if tidOf L g / 4 % 2 = 0 then 64 else 4294967232))) =
      BitVec.ofNat 64 (stage L g st (c0 + 4)) := by
  have h := setup_stage_flip (L := L) (g := g) st c0 2 (by decide) hc0 (by simpa using hb)
  have h1 := setup_stage_lt (g := g) hpre st c0 hst hc0
  have h2 := setup_stage_lt (g := g) hpre st (c0 + 4) hst (by omega)
  simp only [show (2 : Nat) ^ 2 = 4 from rfl] at h
  apply BitVec.eq_of_toNat_eq
  simp only [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  split_ifs with hc <;> omega

private theorem setup_segD2 (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3823 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 38).take 7) t = some t' ∧
      At t' 3830 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g ++
        setup_Fst L g 0) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, List.cons_append, List.nil_append]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    fa_run []
  · have f1 := setup_flip0 (g := g) hpre 0 0 (by decide) (by decide) (by decide)
    have f2 := setup_flip1 (g := g) hpre 0 0 (by decide) (by decide) (by decide)
    have f3 := setup_flip0 (g := g) hpre 0 2 (by decide) (by decide) (by decide)
    have f4 := setup_flip2 (g := g) hpre 0 0 (by decide) (by decide) (by decide)
    have f5 := setup_flip0 (g := g) hpre 0 4 (by decide) (by decide) (by decide)
    have f6 := setup_flip1 (g := g) hpre 0 4 (by decide) (by decide) (by decide)
    have f7 := setup_flip0 (g := g) hpre 0 6 (by decide) (by decide) (by decide)
    have f0 := setup_trunc_stage (g := g) hpre 0 0 (by decide) (by decide)
    simp only [Nat.reduceAdd] at f1 f2 f3 f4 f5 f6 f7
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, setup_Fst, List.cons_append,
      List.nil_append, Fin.isValue, Fin.val_zero]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32,
      truncBits_idem, f0, f1, f2, f3, f4, f5, f6, f7]

private theorem setup_segD3 (hpre : Pre P L mem0) {S W T : Nat} {t : TState}
    (h : At t 3830 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fsel L g ++
      setup_Fst L g 0)) :
    ∃ t', execPath asms L g ((Cert.Paths7.path_entry_324.drop 45).take 7) t = some t' ∧
      At t' 3837 (setup_Fc L g S W T ++ setup_Fb L g S ++ setup_Ftm L g ++ setup_Fst L g 0 ++
        setup_Fst L g 1) := by
  rw [setup_at_over h]
  apply Exists.intro
  constructor
  · simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fsel, setup_Fst, List.cons_append,
      List.nil_append, Fin.isValue, Fin.val_zero]
    dsimp only [Cert.Paths7.path_entry_324, List.take, List.drop]
    fa_run []
  · have f1 := setup_flip0 (g := g) hpre 1 0 (by decide) (by decide) (by decide)
    have f2 := setup_flip1 (g := g) hpre 1 0 (by decide) (by decide) (by decide)
    have f3 := setup_flip0 (g := g) hpre 1 2 (by decide) (by decide) (by decide)
    have f4 := setup_flip2 (g := g) hpre 1 0 (by decide) (by decide) (by decide)
    have f5 := setup_flip0 (g := g) hpre 1 4 (by decide) (by decide) (by decide)
    have f6 := setup_flip1 (g := g) hpre 1 4 (by decide) (by decide) (by decide)
    have f7 := setup_flip0 (g := g) hpre 1 6 (by decide) (by decide) (by decide)
    have f0 := setup_trunc_stage (g := g) hpre 1 0 (by decide) (by decide)
    simp only [Nat.reduceAdd] at f1 f2 f3 f4 f5 f6 f7
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fst, List.cons_append,
      List.nil_append, Fin.isValue, Fin.val_zero, Fin.val_one]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32,
      truncBits_idem, f0, f1, f2, f3, f4, f5, f6, f7]

theorem setup_setp_lt1 {t : TState} {x : Nat} (hpc : t.pc ∉ segPcs)
    (hx : t.regs 662 = some (b32 x)) (hx31 : x < 2 ^ 31) :
    execLocalA asms L g t (.int ⟨.setp .lt none, .int .s 32, false, [some 298],
      [.reg 662, .imm 1]⟩) = .ok (PTX.next (setReg t 298 (.pred (decide (x < 1))))) := by
  rw [local_core hpc rfl rfl]
  have h1 : toSigned 32 (truncBits 32 (BitVec.ofInt 64 1)) = 1 := by decide
  have h2 := setup_signed hx31
  pcc_local_eval_sym [hx, h1, h2]
  have e : decide ((x : Int) < 1) = decide (x < 1) := by
    simp only [decide_eq_decide]; omega
  rw [e]

theorem setup_trips (hpre : Pre P L mem0) : trips L = P.sk / 128 := by
  have := hpre.skDiv128
  rw [trips, skOf_eq hpre]
  omega

/-- The loop bound `n - 1` of the trip counter. -/
theorem setup_nm1 {M : Nat} (h : M < 2 ^ 30) :
    truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (M + 1)) + truncBits 32 0#64) +
      truncBits 32 (BitVec.ofInt 64 (-1))) = BitVec.ofNat 64 M := by
  have hm : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 := by decide
  have h0 : truncBits 32 0#64 = 0#64 := by decide
  rw [hm, h0, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [PTX.V5.Arith.truncBits_toNat, BitVec.toNat_add, PTX.V5.Arith.truncBits_toNat,
    PTX.V5.Arith.truncBits_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have a1 : (M + 1) % 2 ^ 64 = M + 1 := Nat.mod_eq_of_lt (by omega)
  have a2 : (M + 1) % 2 ^ 32 = M + 1 := Nat.mod_eq_of_lt (by omega)
  have a3 : 4294967295 % 2 ^ 64 = 4294967295 := Nat.mod_eq_of_lt (by omega)
  have a4 : (M + 1 + 4294967295) % 2 ^ 64 = M + 1 + 4294967295 := Nat.mod_eq_of_lt (by omega)
  have a5 : (M + 1 + 4294967295) % 2 ^ 32 = M := by
    rw [show M + 1 + 4294967295 = M + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show M < 2 ^ 32 by omega)]
  have a6 : M % 2 ^ 64 = M := Nat.mod_eq_of_lt (by omega)
  rw [a1, a2, a2, a3, a4, a5, a6]

private theorem setup_segE1 (hpre : Pre P L mem0) {W T : Nat} {t : TState}
    (hW : work L g 0 = W) (hT : totOf L = T)
    (h : At t 3837 (setup_Fc L g P.sk W T ++ setup_Fb L g P.sk ++ setup_Ftm L g ++
      setup_Fst L g 0 ++ setup_Fst L g 1)) :
    ∃ t', execPath asms L g (Cert.Paths7.path_entry_324.drop 52) t = some t' ∧
      At t' 3845 (setupRegs L g ++ itemRegs L g 0) := by
  rw [setup_at_over h]
  have hskr := hpre.skRange
  have hskd := hpre.skDiv128
  have hskp := hpre.skPos
  have htr := setup_trips hpre
  have hgr := hpre.grid
  have hcl := clusters_le hpre
  simp only [setup_Fc, setup_Fb, setup_Ftm, setup_Fst, List.cons_append, List.nil_append,
    Fin.isValue, Fin.val_zero, Fin.val_one]
  have hNT1 : 1 ≤ P.sk / 128 := by omega
  have hNT2 : P.sk / 128 < 2 ^ 24 := by omega
  generalize hNT : P.sk / 128 = NT at hNT1 hNT2 htr ⊢
  obtain ⟨M, rfl⟩ : ∃ M, NT = M + 1 := ⟨NT - 1, by omega⟩
  have hnm := setup_nm1 (M := M) (by omega)
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths7.path_entry_324, List.drop]
    fa_run []
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32, hW, hT, htr,
      Nat.add_sub_cancel, hnm]
    all_goals (try launch_norm hpre)
    all_goals (try simp only [nClusters, hpre.cluster, hgr,
      Nat.mul_div_cancel_left _ (show 0 < 2 by decide)])
    all_goals setup_norm hpre

private theorem setup_segE2 (hpre : Pre P L mem0) {t : TState} (i : Nat) (aw : Value) (a : ℝ)
    (o : List Value) (h : At t 3845 (setupRegs L g ++ itemRegs L g i)) :
    ∃ t', execPath asms L g Cert.Paths7.path_entry_325 t = some t' ∧
      AtD L g ⟨.sync 0 .first, i, 0, aw, a, o⟩ t' := by
  have htp := trips_pos hpre
  have htl := trips_lt hpre
  rw [setup_at_over h]
  simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths7.path_entry_325]
    apply execPath_step rfl
    · apply execInstr_unguarded rfl rfl
      exact setup_setp_lt1 (x := trips L - 1) (notSeg (by first | omega | (dsimp only; omega)))
        (by setup_read [b32]) (by omega)
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf, setupRegs, itemRegs, innerRegs, List.cons_append, List.nil_append]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]
    simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide]
    omega

/-- No item: the branch past the loop reaches the tail's poll. -/
private theorem setup_tail {S W T : Nat} (hle : T ≤ W) {t : TState}
    (aw : Value) (a : ℝ) (o : List Value) (h : At t 3784 (setup_F1 L g S W T)) :
    ∃ t', execPath asms L g [(3784, ⟨some (291, false), .bra 4892 false⟩)] t = some t' ∧
      AtD L g ⟨.tailWait, 0, 0, aw, a, o⟩ t' := by
  rw [setup_at_over h]
  simp only [setup_F1, setup_Fc, List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · apply execPath_step rfl
    · apply execInstr_guarded_take rfl
      · setup_read []
        simp only [Option.some.injEq, Value.pred.injEq, decide_eq_true_eq]
        omega
      · rfl
      · rw [local_core (notSeg (by first | omega | (dsimp only; omega))) (by rfl) (by rfl)]
        pcc_local_eval_sym []
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32]

private theorem setup_path323 : Cert.Paths7.path_entry_323 =
    Cert.Paths7.path_entry_323.take 18 ++ [(3784, ⟨some (291, false), .bra 4892 false⟩)] := rfl

private theorem setup_path : Cert.Paths7.path_entry_323 ++
    (Cert.Paths7.path_entry_324 ++ Cert.Paths7.path_entry_325) =
    Cert.Paths7.path_entry_323.take 18 ++
      (((3784, ⟨some (291, false), .bra 4892 false⟩) :: Cert.Paths7.path_entry_324.take 8) ++
      ((Cert.Paths7.path_entry_324.drop 8).take 15 ++
      ((Cert.Paths7.path_entry_324.drop 23).take 15 ++
      ((Cert.Paths7.path_entry_324.drop 38).take 7 ++
      ((Cert.Paths7.path_entry_324.drop 45).take 7 ++
      (Cert.Paths7.path_entry_324.drop 52 ++ Cert.Paths7.path_entry_325)))))) := rfl

theorem setup_seq {A : List Assumption} {p1 p2 : List (Nat × Instr)} {t t1 t2 : TState}
    (h1 : execPath A L g p1 t = some t1) (h2 : execPath A L g p2 t1 = some t2) :
    execPath A L g (p1 ++ p2) t = some t2 := by
  rw [execPath_append, h1, Option.bind_some, h2]

/-- The state after stage 1's first O-free arrival, as the setup reads it. -/
theorem setup_start (hpre : Pre P L mem0) {t : TState} {tt : Nat} {aw : Value} {a : ℝ}
    {o : List Value} (hat : AtD L g ⟨.free 1, 0, tt, aw, a, o⟩ t) :
    At (PTX.next (mbarStateDest t none)) 3766
      (setup_F0 L g P.sk (work L g 0) (totOf L)) := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := hat
  refine ⟨by simp only [PTX.next, mbarStateDest_none, hpc]; rfl, ?_, ?_, ?_, ?_⟩
  · simp only [PTX.next, mbarStateDest_none]; exact hs
  · simp only [PTX.next, mbarStateDest_none]; exact ha
  · simp only [PTX.next, mbarStateDest_none]; exact hf
  · simp only [PTX.next, mbarStateDest_none]
    simp only [regsOf, entryRegs, headRegs, List.cons_append, List.nil_append, Holds,
      skOf_eq hpre] at hr
    simp only [setup_F0, Holds]
    tauto

theorem step_free1 (hpre : Pre P L mem0) (hg : g < L.threads) (d : D) (hs : d.site = .free 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarArrive_15) Cert.Shard7.code_mbarArrive_15
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarArrive_15] at hf
  obtain rfl := fires_arrive_cont hf
  obtain rfl : i = 0 := hi.start (.inr (.inr ⟨1, rfl⟩))
  have h0 := setup_start hpre hat
  have htot := setup_tot (L := L) hpre
  have hcl := clusterOf_lt hpre hg
  have hsr := hpre.scheduleRange
  have hcp := hpre.clustersPos
  have hip := setup_items_pos (g := g) hpre
  have hW0 : work L g 0 = clusterOf L g := by simp [work]
  have hskr := hpre.skRange
  have hskd := hpre.skDiv128
  obtain ⟨t1, hx1, hA⟩ := setup_segA hpre (by omega) (by omega) h0
  by_cases hn : 0 < items L g
  · obtain ⟨t2, hx2, hB⟩ := setup_segB (by omega) hskr hskd hA
    obtain ⟨t3, hx3, hC⟩ := setup_segC hpre hB
    obtain ⟨t4, hx4, hD1⟩ := setup_segD1 hpre hC
    obtain ⟨t5, hx5, hD2⟩ := setup_segD2 hpre hD1
    obtain ⟨t6, hx6, hD3⟩ := setup_segD3 hpre hD2
    obtain ⟨t7, hx7, hE1⟩ := setup_segE1 hpre rfl rfl hD3
    obtain ⟨t8, hx8, hE2⟩ := setup_segE2 hpre 0 aw a o hE1
    refine lands_run (d' := (⟨.sync 0 .first, 0, 0, aw, a, o⟩ : D)) (by simp [next, hn])
      (Step.checkCodeTable_append Cert.Paths7.path_entry_323_ok
        (Step.checkCodeTable_append Cert.Paths7.path_entry_324_ok
          Cert.Paths7.path_entry_325_ok)) ?_ hE2
      ⟨fun _ => hn, fun h' => by simp [Site.inItem] at h', fun h' => by simp at h',
        fun h' => by simp [Site.inTrip] at h', fun h' => by simp [Site.rescale] at h'⟩
    rw [setup_path]
    exact setup_seq hx1 (setup_seq hx2 (setup_seq hx3 (setup_seq hx4 (setup_seq hx5
      (setup_seq hx6 (setup_seq hx7 hx8))))))
  · obtain ⟨t2, hx2, hT⟩ := setup_tail (by omega) aw a o hA
    refine lands_run (d' := (⟨.tailWait, 0, 0, aw, a, o⟩ : D)) (by simp [next, hn])
      Cert.Paths7.path_entry_323_ok ?_ hT
      ⟨fun h' => by simp [Site.inItem] at h', fun _ _ _ _ => by simp only; omega,
        fun h' => by simp at h', fun h' => by simp [Site.inTrip] at h',
        fun h' => by simp [Site.rescale] at h'⟩
    rw [setup_path323, execPath_append, hx1, Option.bind_some, hx2]

theorem setup_lt_items (hpre : Pre P L mem0) {i : Nat} :
    i < items L g ↔ work L g i < totOf L := by
  have hG : 0 < nClusters L := by
    simp only [nClusters, hpre.grid, hpre.cluster]; have := hpre.clustersPos; omega
  simp only [items, StaticSchedule.count, work]
  constructor
  · intro h
    have h1 : (i + 1) * nClusters L ≤ totOf L - clusterOf L g + nClusters L - 1 :=
      (Nat.le_div_iff_mul_le hG).mp h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro h
    apply (Nat.le_div_iff_mul_le hG).mpr
    rw [Nat.succ_mul]
    omega

/-- The item register after `add.s32` of the cluster count. -/
theorem setup_add {W N : Nat} (h : W + N < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 W) + truncBits 32 (BitVec.ofNat 64 N)) =
      BitVec.ofNat 64 (W + N) := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega), ← BitVec.ofNat_add,
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) h]

/-- The end of an item: the parities flip, the item register advances, and the loop's branch. -/
private theorem setup_segN (hpre : Pre P L mem0) {t : TState} {i : Nat}
    (hit : i < items L g) (hl : i + 1 < items L g)
    (h : At t 4887 (setupRegs L g ++ itemRegs L g i)) :
    ∃ t', execPath asms L g Cert.Paths9.path_entry_381 t = some t' ∧
      At t' 3845 (setupRegs L g ++ itemRegs L g (i + 1)) := by
  have hsr := hpre.scheduleRange
  have hcp := hpre.clustersPos
  have htot := setup_tot (L := L) hpre
  have hG : nClusters L = P.clusters := by simp only [nClusters, hpre.grid, hpre.cluster]; omega
  have h1 := (setup_lt_items (g := g) hpre).mp hit
  have h2 := (setup_lt_items (g := g) hpre).mp hl
  have hws : work L g (i + 1) = work L g i + nClusters L := by simp only [work]; ring
  rw [setup_at_over h]
  simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
  generalize hTo : totOf L = T at *
  generalize hN : nClusters L = N at *
  generalize hWi : work L g i = W at *
  have hT' := setup_signed (n := T) (by omega)
  have hWN := setup_add (W := W) (N := N) (by omega)
  have hsWN := setup_signed (n := W + N) (by omega)
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths9.path_entry_381]
    fa_run [hWN]
    apply execPath_step rfl
    · apply execInstr_guarded_take rfl
      · setup_read [hWN, hsWN, hT']
        simp only [Option.some.injEq, Value.pred.injEq, decide_eq_true_eq]
        omega
      · rfl
      · rw [local_core (notSeg (by first | omega | (dsimp only; omega))) (by rfl) (by rfl)]
        pcc_local_eval_sym []
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32, hTo, hN,
      hws, hWi, hWN]
    all_goals setup_norm hpre

private theorem setup_segNT (hpre : Pre P L mem0) {t : TState} {i : Nat}
    (aw : Value) (a : ℝ) (o : List Value) (hit : i < items L g) (hl : ¬ i + 1 < items L g)
    (h : At t 4887 (setupRegs L g ++ itemRegs L g i)) :
    ∃ t', execPath asms L g Cert.Paths9.path_entry_381 t = some t' ∧
      AtD L g ⟨.tailWait, i + 1, 0, aw, a, o⟩ t' := by
  have hsr := hpre.scheduleRange
  have hcp := hpre.clustersPos
  have htot := setup_tot (L := L) hpre
  have hG : nClusters L = P.clusters := by simp only [nClusters, hpre.grid, hpre.cluster]; omega
  have h1 := (setup_lt_items (g := g) hpre).mp hit
  have h2 : ¬ work L g (i + 1) < totOf L := fun h' => hl ((setup_lt_items hpre).mpr h')
  have hws : work L g (i + 1) = work L g i + nClusters L := by simp only [work]; ring
  rw [setup_at_over h]
  simp only [setupRegs, itemRegs, List.cons_append, List.nil_append]
  generalize hTo : totOf L = T at *
  generalize hN : nClusters L = N at *
  generalize hWi : work L g i = W at *
  have hT' := setup_signed (n := T) (by omega)
  have hWN := setup_add (W := W) (N := N) (by omega)
  have hsWN := setup_signed (n := W + N) (by omega)
  apply Exists.intro
  constructor
  · dsimp only [Cert.Paths9.path_entry_381]
    fa_run [hWN]
    apply execPath_step rfl
    · apply execInstr_guarded_skip_mk
      setup_read [hWN, hsWN, hT']
      simp only [Option.some.injEq, Value.pred.injEq, decide_eq_false_iff_not]
      omega
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [regsOf]
    and_intros
    all_goals first | exact True.intro | setup_read [sb, Function.update_apply, b32, hTo, hN,
      hws, hWi, hWN]
    all_goals setup_norm hpre

/-- The state after stage 1's staged arrival. -/
theorem setup_end_start {t : TState} {i tt : Nat} {aw : Value} {a : ℝ} {o : List Value}
    (hat : AtD L g ⟨.staged 1, i, tt, aw, a, o⟩ t) :
    At (PTX.next (mbarStateDest t (some 5328))) 4887 (setupRegs L g ++ itemRegs L g i) := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := hat
  refine ⟨by simp only [PTX.next, mbarStateDest_pc, hpc]; rfl, ?_, ?_, ?_, ?_⟩
  · simp only [PTX.next, mbarStateDest_some]; exact hs
  · simp only [PTX.next, mbarStateDest_some]; exact ha
  · simp only [PTX.next, mbarStateDest_some]; exact hf
  · simp only [PTX.next, mbarStateDest_some]
    simp only [regsOf, innerRegs, setupRegs, itemRegs, List.cons_append, List.nil_append,
      Holds] at hr
    simp only [setupRegs, itemRegs, List.cons_append, List.nil_append, Holds,
      Function.update_apply]
    simp only [Nat.reduceEqDiff, ↓reduceIte, rB240, rB256, rB192, rB272, rTot, rLead144,
      rLead152, rBar0, rBar1, rStat, rB248, rB264, rB200, rB280, rNegN, rNclus, rNm1, rWork,
      rPh0, rPh1]
    tauto

theorem step_staged1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .staged 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard9.instr_mbarArrive_27) Cert.Shard9.code_mbarArrive_27
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard9.instr_mbarArrive_27] at hf
  obtain rfl := fires_arrive_cont hf
  have hit : i < items L g := hi.item rfl
  have h0 := setup_end_start hat
  by_cases hl : i + 1 < items L g
  · obtain ⟨t1, hx1, hN⟩ := setup_segN hpre hit hl h0
    obtain ⟨t2, hx2, hE⟩ := setup_segE2 hpre (i + 1) aw a o hN
    refine lands_run (d' := (⟨.sync 0 .first, i + 1, 0, aw, a, o⟩ : D))
      (by simp [next, nextItem, hl])
      (Step.checkCodeTable_append Cert.Paths9.path_entry_381_ok Cert.Paths7.path_entry_325_ok)
      (setup_seq hx1 hx2) hE
      ⟨fun _ => hl, fun h' => by simp [Site.inItem] at h', fun h' => by simp at h',
        fun h' => by simp [Site.inTrip] at h', fun h' => by simp [Site.rescale] at h'⟩
  · obtain ⟨t1, hx1, hT⟩ := setup_segNT hpre aw a o hit hl h0
    refine lands_run (d' := (⟨.tailWait, i + 1, 0, aw, a, o⟩ : D))
      (by simp [next, nextItem, hl]) Cert.Paths9.path_entry_381_ok hx1 hT
      ⟨fun h' => by simp [Site.inItem] at h', fun _ _ _ _ => by simp only; omega,
        fun h' => by simp at h', fun h' => by simp [Site.inTrip] at h',
        fun h' => by simp [Site.rescale] at h'⟩

end

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction

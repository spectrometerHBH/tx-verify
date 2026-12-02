-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Values
public import Lemmas.V5.Arith
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Cert.SymExec
import Lemmas.Hw.Isa.Rule
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Machine
public import Lemmas.Protocol.Poller
public import Lemmas.Protocol.ReachJoint
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.EventRegFrame
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Ref.MmaV5Exec
public import Kernels.InklingRelDecode.Spec

/-! ## Lib.Word32 -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Word32
open PTX

/-- The bits a 32-bit operand reads from a register holding `.bits _ x`. -/
abbrev r32 (x : BitVec 64) : BitVec 64 := truncBits 32 x
/-- The bits of a 32-bit immediate. -/
abbrev i32 (n : Int) : BitVec 64 := truncBits 32 (BitVec.ofInt 64 n)
abbrev add32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x + r32 y)
abbrev addi (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 32 (r32 x + i32 n)
abbrev mul32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y)
abbrev mad32 (x y z : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y + r32 z)
abbrev shrs (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 (toSigned 32 (r32 x) / 2 ^ min (i32 n).toNat 32))
abbrev shru (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else r32 x >>> (i32 n).toNat
abbrev shl (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (i32 n).toNat)
abbrev andi (x : BitVec 64) (n : Int) : BitVec 64 := r32 x &&& i32 n
abbrev not32 (x : BitVec 64) : BitVec 64 := truncBits 32 (~~~ r32 x)

abbrev W (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

theorem r32_W {n : Nat} (h : n < 2 ^ 32) : r32 (W n) = W n :=
  V5.Core.truncBits_ofNat h (by decide)

theorem toSigned_W {a : Nat} (ha : a < 2 ^ 31) : toSigned 32 (BitVec.ofNat 64 a) = a := by
  exact V5.Arith.toSigned_ofNat_of_lt (w := 32) (by decide) ha

theorem mul32_W {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b < 2 ^ 32) :
    mul32 (W a) (W b) = W (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [mul32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a * b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show a * b < 2 ^ 64 by omega)]

theorem mad32_W {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b + c < 2 ^ 32) :
    mad32 (W a) (W b) (W c) = W (a * b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [mad32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a * b < 2 ^ 64 by omega)]
  omega

theorem toNat_shrs_W {a : Nat} (ha : a < 2 ^ 31) {k : Nat} (hk : k < 32) :
    shrs (W a) (k : Int) = W (a / 2 ^ k) := by
  have h1 : toSigned 32 (r32 (W a)) = a := by rw [r32_W (by omega)]; exact toSigned_W ha
  have h2 : (i32 (k : Int)).toNat = k := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [shrs]
  rw [h1, h2]
  rw [Nat.min_eq_left (show k ≤ 32 by omega)]
  have h3 : ((a : Int) / 2 ^ k) = ((a / 2 ^ k : Nat) : Int) := by norm_cast
  rw [h3, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have hd : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  simp only [truncBits, W, BitVec.toNat_ofNat]
  generalize a / 2 ^ k = q at hd ⊢
  omega

theorem addi_W {a n : Nat} (hn : n < 2 ^ 31) (h : a + n < 2 ^ 32) :
    addi (W a) (n : Int) = W (a + n) := by
  have ha : a < 2 ^ 32 := by omega
  have hn' : n < 2 ^ 32 := by omega
  unfold addi i32
  rw [r32_W ha, BitVec.ofInt_natCast, V5.Core.truncBits_ofNat hn' (by decide)]
  change r32 (BitVec.ofNat 64 a + BitVec.ofNat 64 n) = W (a + n)
  rw [← BitVec.ofNat_add]
  exact r32_W h

abbrev sub32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x - r32 y)

abbrev min32 (x y : BitVec 64) : BitVec 64 :=
  if compare .lt .s 32 (r32 x) (r32 y) then r32 x else r32 y

abbrev xor32 (x y : BitVec 64) : BitVec 64 := r32 x ^^^ r32 y

abbrev popc (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 32).filter (r32 x).toNat.testBit).length

abbrev scmp (c : Cmp) (k : IType) (x y : BitVec 64) : Bool := compare c k 32 (r32 x) (r32 y)

abbrev scmpi (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) : Bool :=
  compare c k 32 (r32 x) (i32 n)

theorem scmpi_eq_setp (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) :
    scmpi c k x n
      = compare c k 32 (truncBits 32 x) (truncBits 32 (BitVec.ofInt 64 n)) := rfl

abbrev sel (c : Bool) (x y : BitVec 64) : BitVec 64 := if c = true then x else y

theorem toNat_W {n : Nat} (h : n < 2 ^ 64) : (W n).toNat = n := by
  simp only [W, BitVec.toNat_ofNat]; omega

theorem i32_W {n : Nat} (h : n < 2 ^ 31) : i32 (n : Int) = W n := by
  apply BitVec.eq_of_toNat_eq
  simp only [i32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem add32_W {a b : Nat} (h : a + b < 2 ^ 32) : add32 (W a) (W b) = W (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add]; omega

theorem scmp_W (c : Cmp) {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp c .s (W a) (W b) = PTX.compare c .s 32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) := by
  rw [scmp, r32_W (by omega), r32_W (by omega)]

theorem scmp_lt_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .lt .s (W a) (W b) = decide (a < b) := by
  rw [scmp_W _ ha hb]
  simp [PTX.compare, toSigned_W ha, toSigned_W hb]

theorem scmp_gt_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .gt .s (W a) (W b) = decide (b < a) := by
  rw [scmp_W _ ha hb]
  simp [PTX.compare, toSigned_W ha, toSigned_W hb]

theorem min32_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    min32 (W a) (W b) = W (min a b) := by
  have hl : compare .lt .s 32 (W a) (W b) = decide (a < b) := by
    have := scmp_lt_W ha hb
    simpa [scmp, r32_W (show a < 2 ^ 32 by omega), r32_W (show b < 2 ^ 32 by omega)] using this
  simp only [min32, r32_W (show a < 2 ^ 32 by omega), r32_W (show b < 2 ^ 32 by omega), hl]
  by_cases h : a < b
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_right (Nat.le_of_not_lt h)]

theorem sub32_W {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 32) : sub32 (W a) (W b) = W (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [sub32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub]; omega

theorem not32_add_W {n q : Nat} (hq : q < n) (hn : n < 2 ^ 31) :
    add32 (W n) (not32 (W q)) = W (n - 1 - q) := by
  apply BitVec.eq_of_toNat_eq
  have hq' : q < 2 ^ 32 := by omega
  simp only [add32, not32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_not]
  rw [Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Loader.Word32

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

theorem nf_toNat (w a : Nat) : (BitVec.ofNat w a).toNat = a % 2 ^ w := by
  rw [BitVec.toNat_ofNat]
theorem nf_ofInt (i : Int) :
    BitVec.ofInt 64 i = BitVec.ofNat 64 (i % 18446744073709551616).toNat :=
    by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
theorem nf_trunc (w a : Nat) :
    truncBits w (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a % 18446744073709551616 % 2 ^ w) := by
  rw [truncBits, BitVec.toNat_ofNat]
theorem nf_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega
theorem nf_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, ← Nat.mul_mod]
theorem nf_sub (a b : Nat) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b =
    BitVec.ofNat 64 (18446744073709551616 - b % 18446744073709551616 + a) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega
theorem nf_neg (a : Nat) : -BitVec.ofNat 64 a =
    BitVec.ofNat 64 (18446744073709551616 - a % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
theorem nf_shr (a s : Nat) : BitVec.ofNat 64 a >>> s =
    BitVec.ofNat 64 (a % 18446744073709551616 / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _)
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_and (a b : Nat) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 &&& b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_or (a b : Nat) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 ||| b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 64))
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_zero : (0 : BitVec 64) = BitVec.ofNat 64 0 := rfl
/-- Collapse chains of truncations to one. -/
theorem nf_mod64_32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd a (by decide)
theorem nf_mod32_64 (a : Nat) : a % 4294967296 % 18446744073709551616 = a % 4294967296 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide))
theorem nf_eq (a b : Nat) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔
    a % 18446744073709551616 = b % 18446744073709551616 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat]

theorem land31 (a : Nat) : a &&& 31 = a % 32 := Nat.and_two_pow_sub_one_eq_mod a 5

theorem kind_s_beq_s : (some IType.s == some IType.s) = true := rfl

/-- The signedness test of an unsigned type. -/
theorem kind_u_beq_s : (some IType.u == some IType.s) = false := rfl

/-- The signedness test of an untyped (bit-size) type. -/
theorem kind_b_beq_s : (some IType.b == some IType.s) = false := rfl

syntax "word_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| word_simp $[[$extra,*]]? $[$loc]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| simp only [V5.Core.b32, V5.Core.b64, Value.bits.injEq, Value.pred.injEq, true_and,
      nf_toNat, nf_ofInt,
      nf_trunc, nf_add, nf_mul, nf_sub, nf_neg, V5.Arith.ofNat_shiftLeft,
      nf_shr, nf_and, nf_or, nf_zero, nf_eq,
      nf_mod64_32, nf_mod32_64, Nat.mod_mod,
      sregValue, land31,
      -- instruction types
      PTX.DType.width, PTX.DType.kind?, Option.getD_some, Option.getD_none, kind_s_beq_s,
      kind_u_beq_s, kind_b_beq_s,
      -- constants: `simp only` evaluates ground arithmetic only with these
      Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
      Int.reduceMod, Int.reduceToNat, Int.reduceNeg, ge_iff_le, ↓reduceIte, Bool.false_eq_true,
      $extra,*] $[$loc]?)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Lib.FloatRules -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Assumption
variable {L : Launch} {g : Nat}

/-- An operation that is an approximate form is no floating form of the ideal-real reading. -/
theorem floatForm_none_of_approx {op : Op} {f : ApproxForm}
    (h : ApproxForm.ofOp op = some f) :
    FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [FloatForm.ofOp, hop]
  | _ => simp [ApproxForm.ofOp] at h

/-- An operation that is a floating form of the ideal-real reading is no approximate form. -/
private theorem approxForm_none_of_float {op : Op} {f : FloatForm}
    (h : FloatForm.ofOp op = some f) :
    ApproxForm.ofOp op = none := by
  cases hA : ApproxForm.ofOp op with
  | none => rfl
  | some f' => rw [floatForm_none_of_approx hA] at h; cases h

/-- The floating forms the kernel's local runs use that the ideal assumption reads as exact. -/
abbrev idealForms : List Assumption.FloatForm :=
  [.fma .f32, .min .f32, .setp .f32, .max .f32, .mul .f32, .subRn .f32, .setpInf .f32,
    .add .f32, .addRnF32x2]

/-- At a pc outside the software `exp2` instances `fma.f32`, `min.f32`, `setp.f32` and the other
`idealForms` are read as exact. -/
theorem ideal_at {f : Assumption.FloatForm} (hf : f ∈ idealForms)
    {t : TState} (h : Assumptions.emuSites.contains t.pc = false) :
    Assumption.IdealAt Assumptions.all f L g t := by
  show Assumption.IdealAt (Assumption.idealReal _ _ _ :: _) f L g t
  exact Assumption.idealAt_head (by
    simp only [idealForms,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (segFree h).tail

/-- The assumptions after the first two have no local rule for an operation that is no conversion
at a pc that is none of the single-instruction readings' sites. -/
theorem other_rules_none {t : TState} {op : Op} (h1 : t.pc ≠ 2562) (h2 : t.pc ≠ 600)
    (h3 : t.pc ≠ 807) (hc : ∀ c, op ≠ .cvt c) :
    ∀ a ∈ Assumptions.all.drop 2, a.localRule L g t op = none := by
  have hl : Assumptions.lg2Sites.contains t.pc = false := by
    simp [Assumptions.lg2Sites]; omega
  have hd : Assumptions.divFullSites.contains t.pc = false := by
    simp [Assumptions.divFullSites]; omega
  have hn : Assumptions.negSites.contains t.pc = false := by
    simp [Assumptions.negSites]; omega
  intro a ha
  simp only [Assumptions.all, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · rfl
  · simp only [Assumptions.lg2Exact, hl]; simp
  · simp only [Assumptions.divFullExact, hd]; simp
  · simp only [Assumptions.negExact, hn]; simp
  · simp only [Assumptions.bf16Exact]
  · rfl
  · rfl
  · rfl

/-- An `fma.f32`, `min.f32` or `setp.f32` that the ideal rule declines takes the Core rule, at a
pc that is no software `exp2` instance and no single-instruction reading's site. -/
theorem decline_at {f : Assumption.FloatForm} (hfs : f ∈ idealForms) {t : TState}
    (h : Assumptions.emuSites.contains t.pc = false) (h1 : t.pc ≠ 2562) (h2 : t.pc ≠ 600)
    (h3 : t.pc ≠ 807) :
    V5.Step.DeclineAt Assumptions.all f L g t := by
  intro op hf hn
  rw [(segFree h).exec rfl, execLocalRule_of_none]
  intro a ha
  by_cases hd : a ∈ Assumptions.all.drop 2
  · refine other_rules_none h1 h2 h3 (fun c hc => ?_) a hd
    subst hc
    simp only [idealForms,List.mem_cons,List.not_mem_nil,or_false] at hfs
    rcases hfs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Assumption.FloatForm.ofOp] at hf
      split_ifs at hf <;> simp at hf
  · simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false,
      List.drop_succ_cons, List.drop_zero] at ha hd
    rcases ha with rfl | rfl | ha'
    · simp only [Assumptions.idealArith, Assumption.idealReal, hf]
      split_ifs
      · exact hn
      · rfl
    · exact Assumption.approxExact_localRule_none fun f' h' => by
        rw [approxForm_none_of_float hf] at h'; cases h'
    · exact absurd ha' hd

end PTX.Kernels.InklingRelDecode.Proof.Lib

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX PTX.Assumption Lib

variable {L : Launch} {g : Nat}

/-- No assumption reads an integer, a move or an integer conversion at a pc that is none of the
single-instruction readings' sites (pcs 600, 807 and 2562). -/
theorem noRuleAt {op : Op} (pc : Nat) (hp : pc ≠ 600 ∧ pc ≠ 807 ∧ pc ≠ 2562)
    (hk : (match op with
      | .int _ | .move _ => true
      | .cvt c => match c.dst with | .int .. => true | _ => false
      | _ => false) = true := by exact rfl) :
    ∀ t : TState, t.pc = pc → ∀ a ∈ Assumptions.all, a.localRule L g t op = none := by
  intro t ht a ha
  have hf : ∀ f, FloatForm.ofOp op = some f → False := by
    intro f hf
    cases op <;> simp at hk
    all_goals first
      | (simp [FloatForm.ofOp] at hf; done)
      | (rename_i c
         cases hd : c.dst <;> simp [hd] at hk
         simp [FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, hd] at hf)
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | ha
  · exact idealReal_localRule_none fun f h => (hf f h).elim
  · exact approxExact_localRule_none fun f h => by
      cases op <;> simp at hk <;> simp [ApproxForm.ofOp] at h
  by_cases hc : ∃ c, op = .cvt c
  · obtain ⟨c, rfl⟩ := hc
    have hd : ∃ k w, c.dst = .int k w := by
      cases hd : c.dst <;> simp [hd] at hk
      exact ⟨_, _, rfl⟩
    obtain ⟨k, w, hd⟩ := hd
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | simp [Assumptions.lg2Exact, Assumptions.divFullExact, Assumptions.negExact,
        Assumptions.bf16Exact, hd]
  · exact other_rules_none (by omega) (by omega) (by omega) (fun c h => hc ⟨c, h⟩) a
      (by simp only [Assumptions.all, List.drop_succ_cons, List.drop_zero, List.mem_cons,
        List.not_mem_nil, or_false]; exact ha)

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end
end

/-! ## Lib.RawArith -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise mem_factsFrom)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX PTX.Proof

variable {L : Launch} {g pc : Nat} {t : TState} {ii : IntInstr}

theorem intRules (a : Assumption) (ha : a ∈ Assumptions.all) :
    a.localRule L g t (.int ii) = none := by
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · rfl
  · exact Assumption.idealReal_localRule_none fun f h => by
      simp [Assumption.FloatForm.ofOp] at h
  · exact Assumption.approxExact_localRule_none fun f h => by
      simp [Assumption.ApproxForm.ofOp] at h
  all_goals first | rfl | simp [Assumptions.lg2Exact, Assumptions.divFullExact,
    Assumptions.negExact]

/-- At a worker instruction the integer evaluator determines both the written word
and any fault caused by a register payload with no integer interpretation. -/
theorem workerInt (hr : ii.rule = some .threadInt) (hp : t.pc = pc)
    (hs : Assumptions.emuSites.contains pc = false) :
    execLocalA Assumptions.all L g t (.int ii) = execInt L g t ii := by
  rw [(segFree hs).exec hp,
    execLocalRule_of_none (fun a ha => intRules a ha), execLocal_int hr]

/-- A one-register integer step. The value theorem need only describe successful
evaluation. A failed evaluation gives the terminal alternative in SegU. -/
theorem scalarStepU {F G : List (Nat × Value)} {r : Nat} {v : Value}
    (hc : kernel.code[pc]? = some ⟨none, .int ii⟩)
    (hl : (Op.int ii).isLocal = true) (hr : ii.rule = some .threadInt)
    (hs : Assumptions.emuSites.contains pc = false)
    (hex : ∀ t u, Holds t.regs F → execInt L g t ii = .ok u → u = PTX.next (setReg t r v))
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some v)) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  intro t ht
  obtain ⟨hp, hsub, hacc, hf, hF⟩ := ht
  have heval := workerInt (L := L) (g := g) hr hp hs
  cases he : execInt L g t ii with
  | error fault => exact .inr (dead_of_error (hp ▸ hc) hl hf (heval.trans he))
  | ok u =>
    have htau := tau_of_ok (K := kernel) (hp ▸ hc) hl hf (heval.trans he)
    obtain rfl := hex t u hF he
    exact .inl ⟨_, .single htau, congrArg (· + 1) hp, hsub, hacc, hf, hw _ hF⟩

/-- If an integer register read succeeds, its bits are determined by the stored value. -/
theorem readBits_eq_pattern {r : Nat} {v : Value} {y : BitVec 64}
    (hv : t.regs r = some v) (hy : readBits L g t 32 (.reg r) = .ok y) :
    y = truncBits 32 ((Ref.Mma.wordBits v).getD 0) := by
  cases hx : (Ref.Mma.wordBits v) with
  | none =>
    obtain ⟨f, hf⟩ := Ref.Mma.readBits_word_none (w := 32) (L := L) (g := g) hv hx
    rw [hy] at hf
    cases hf
  | some x =>
    rw [Ref.Mma.readBits_word hv hx] at hy
    exact (Except.ok.inj hy).symm

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise mem_factsFrom)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX PTX.Proof

/-- Project a successful write onto the next live set. -/
theorem writeLive {val : Nat → Value} {rs rs' : List Nat} {dst : Nat}
    (hl : ∀ r ∈ rs', r = dst ∨ r ∈ rs) {R : Nat → Option Value}
    (hR : Holds R (factsFrom rs val)) :
    Holds (Function.update R dst (some (val dst))) (factsFrom rs' val) := by
  apply holds_of_pointwise
  intro r hr
  by_cases h : r = dst
  · subst r
    exact Function.update_self ..
  · rw [Function.update_of_ne h]
    exact holds_mem hR (mem_factsFrom ((hl r hr).resolve_left h))

/-- A left shift of an arbitrary loaded register. A bad payload ends the thread.
The caller need only give the destination's value and its live set. -/
theorem shiftLive {L : Launch} {g pc dst src : Nat} {s : Int} {rs rs' : List Nat}
    (val : Nat → Value)
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.shl, .int .b 32, false, [some dst],
      [.reg src, .imm s]⟩⟩)
    (hs : Assumptions.emuSites.contains pc = false) (hr : src ∈ rs)
    (hv : val dst = .bits 32 (Loader.Word32.shl ((Ref.Mma.wordBits (val src)).getD 0) s))
    (hl : ∀ r ∈ rs', r = dst ∨ r ∈ rs) :
    SegU kernel Assumptions.all L g pc (factsFrom rs val) (pc + 1) (factsFrom rs' val) := by
  apply scalarStepU hc rfl rfl hs (r := dst) (v := val dst)
  · intro t u hR he
    have himm : readBits L g t 32 (.imm s) = .ok (Loader.Word32.i32 s) := rfl
    simp only [execInt, DType.width, himm, bind, Except.bind, pure, Except.pure] at he
    cases hx : readBits L g t 32 (.reg src) <;> rw [hx] at he <;> try contradiction
    rw [readBits_eq_pattern (holds_mem hR (mem_factsFrom hr)) hx] at he
    rw [hv]
    exact (Except.ok.inj he).symm
  · exact fun _ hR => writeLive hl hR

/-- The 32 low bits, when an integer operand can be read. -/
noncomputable abbrev word (v : Value) := truncBits 32 ((Ref.Mma.wordBits v).getD 0)

theorem madStep {L : Launch} {g pc : Nat} {dst a b c : Nat} {F G : List (Nat × Value)}
    {va vb vc : Value}
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.mad .lo, .int .s 32, false, [some dst],
      [.reg a, .reg b, .reg c]⟩⟩)
    (hs : Assumptions.emuSites.contains pc = false)
    (ha : (a, va) ∈ F) (hb : (b, vb) ∈ F) (hcv : (c, vc) ∈ F)
    (hwrite : ∀ R, Holds R F → Holds (Function.update R dst (some (.bits 32
      (truncBits 32 (word va * word vb + word vc))))) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  apply scalarStepU hc rfl rfl hs
  · intro t u hF he
    simp only [execInt, DType.width, bind, Except.bind, pure, Except.pure] at he
    cases h1 : readBits L g t 32 (.reg a) <;> rw [h1] at he <;> try contradiction
    cases h2 : readBits L g t 32 (.reg b) <;> rw [h2] at he <;> try contradiction
    cases h3 : readBits L g t 32 (.reg c) <;> rw [h3] at he <;> try contradiction
    rw [readBits_eq_pattern (holds_mem hF ha) h1,
      readBits_eq_pattern (holds_mem hF hb) h2,
      readBits_eq_pattern (holds_mem hF hcv) h3] at he
    exact (Except.ok.inj he).symm
  · exact hwrite

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.AddBase -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

variable {L : Launch} {g r dst δ : Nat} {t u : TState} {w : Value} {op : Opnd}

@[expose] noncomputable def addBase (v : Value) (δ : Nat) : Value :=
  match v with
  | .ptr _ gen target off => .ptr 32 gen target (BitVec.ofInt 64 ((off.toNat : Int) + δ))
  | _ => b32 (((word v).toNat + δ) % 2^32)

theorem addBase_bits (n δ : Nat) :
    addBase (b32 (n % 2^32)) δ = b32 ((n+δ)%2^32) := by
  apply congrArg b32
  change ((truncBits 32 (BitVec.ofNat 64 (n % 2^32))).toNat+δ)%2^32 = _
  simp only [truncBits,BitVec.toNat_ofNat]
  omega

private theorem bits_sum (v : Value) (n : Nat) :
    .bits 32 (truncBits 32 (truncBits 32 ((Ref.Mma.wordBits v).getD 0) + BitVec.ofNat 64 n)) =
      b32 (((word v).toNat + n) % 2 ^ 32) := by
  unfold b32 word
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

set_option linter.unusedSimpArgs false in
/-- Scalar addition may preserve a symbolic pointer. Its displacement is nonnegative
and less than 2^31 at all three uses. Any failing evaluation ends the crossing. -/
theorem raw_add (flip : Bool) (hr : t.regs r = some w) (hδ : δ < 2 ^ 31)
    (hv : readValue L g t 32 op = .ok (b32 δ))
    (hb : readBits L g t 32 op = .ok (BitVec.ofNat 64 δ))
    (he : execInt L g t ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩ = .ok u) :
    u = PTX.next (setReg t dst (addBase w δ)) := by
  have hv' : readValue L g t 32 (.reg r) = .ok w := by simp [readValue,readReg,hr]; rfl
  have sign := V5.Arith.toSigned_ofNat_of_lt (w := 32) (by decide) hδ
  have hb' := bits_sum w δ
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, execInt, DType.width, hv', hv,
    b32, bind, Except.bind, hb, sign] at he
  all_goals
    cases hx : readBits L g t 32 (.reg r) with
    | ok x =>
      have ha := Lib.readBits_eq_pattern hr hx
      cases w with
      | ptr =>
        obtain ⟨_,hf⟩ := Ref.Mma.readBits_word_none (w := 32) (L := L) (g := g) hr rfl
        rw [hx] at hf
        cases hf
      | _ =>
        simp only [hx, hb, pure, Except.pure, ha] at he
        rw [← Except.ok.inj he]
        first | exact congrArg (fun v => PTX.next (setReg t dst v)) hb' |
          (rw [BitVec.add_comm]; exact congrArg (fun v => PTX.next (setReg t dst v)) hb')
    | error f =>
      cases w with
      | ptr pw gen space off =>
        cases space <;>
          simp only [hx, hb, sign, offsetPointer, bind, Except.bind, pure, Except.pure] at he
        all_goals repeat' split at he
        all_goals first | contradiction |
          (rename_i hp; split_ifs at hp; cases hp; exact (Except.ok.inj he).symm)
      | _ => simp only [hx, hb] at he; contradiction

theorem sum_span {L : Launch} {g : Nat} {V : Nat → Value} {rs rs' : List Nat}
    {pc dst r δ : Nat} {op : Opnd} (flip : Bool) (hδ : δ < 2 ^ 31)
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩⟩) (hs : Assumptions.emuSites.contains pc = false)
    (hr : r ∈ rs) (hval : V dst = addBase (V r) δ)
    (hOp : ∀ t, Holds t.regs (factsFrom rs V) → readValue L g t 32 op = .ok (b32 δ) ∧
      readBits L g t 32 op = .ok (BitVec.ofNat 64 δ))
    (live : ∀ x ∈ rs', x = dst ∨ x ∈ rs)
    (hl : (Op.int ⟨.add, .int .s 32, false, [some dst],
      if flip then [op,.reg r] else [.reg r,op]⟩).isLocal = true := by rfl) :
    SegU kernel Assumptions.all L g pc (factsFrom rs V) (pc + 1) (factsFrom rs' V) := by
  apply Lib.scalarStepU hc hl (by cases flip <;> rfl) hs (v := V dst)
  · intro t u hR he
    rw [hval]
    obtain ⟨hv,hb⟩ := hOp t hR
    exact raw_add flip (holds_mem hR (mem_factsFrom hr)) hδ hv hb he
  · exact fun _ => Lib.writeLive live

theorem delta_reg {L : Launch} {g r δ : Nat} {rs : List Nat} {V : Nat → Value}
    {t : TState} (h : Holds t.regs (factsFrom rs V))
    (hr : r ∈ rs) (hv : V r = b32 δ) (hδ : δ < 2 ^ 32) :
    readValue L g t 32 (.reg r) = .ok (b32 δ) ∧
      readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 δ) := by
  have hh := hv ▸ holds_mem h (mem_factsFrom hr)
  exact ⟨by simp [readValue, readReg, hh]; rfl,
    (Ref.Mma.readBits_word (L := L) (g := g) (w := 32) hh
    (show _ = some (BitVec.ofNat 64 δ) from rfl)).trans
      (congrArg Except.ok (V5.Arith.trunc32_ofNat_lt hδ))⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

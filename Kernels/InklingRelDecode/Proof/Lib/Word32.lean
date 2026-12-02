-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Values
public import Lemmas.V5.Arith
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Cert.SymExec
public import Kernels.InklingRelDecode.Proof.Ref.Mma
import Lemmas.Isa.Rule
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Machine
public import Lemmas.Protocol.Poller
public import Lemmas.Protocol.ReachJoint
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Lemmas.Execution.EventFrameSource
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Lemmas.Register.EventRegFrame
import Kernels.InklingRelDecode.Proof.Cert.Shard5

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

/-! ## Lib.BcastWord -/

section

public section

/-! # The static form of the `tcgen05` collectives

Lane `g` made, as its `n`-th shuffle, the broadcast at `pc` that received `w` (`ShflAt`). Of the
collective `tcgen05` events, what the lanes of a warp must agree on (`tcStatic`) is a function of
the position, the round `i` of the Softmax loop and the word `w` the warp's broadcast delivered
(`opStatic`): the Tensor Memory address of a load or store is the object's base plus the round's
buffer offset plus the word's low two bits scaled by `2^21`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX

noncomputable section

/-- Lane `g` made, as its `n`-th shuffle, the index shuffle of lane zero at `pc` that received
`w`. -/
@[expose] def ShflAt (X : Execution) (g pc n : Nat) (w : Value) : Prop :=
  ∃ j a ok, X.get (g,j) = some ⟨pc,.shfl .idx a 0 31 w ok⟩ ∧
    ((X.tr g).take j).countP Execution.isShfl = n

/-- The positions whose address depends on a broadcast. -/
@[expose] def addrPcs : List Nat := [1265,2260,2328,1009,2607]

/-- The broadcast that decides the address of the collective at `pc`. -/
@[expose] def bcastPc (pc : Nat) : Nat := if pc = 2607 then 2603 else 1261

/-- The offset the broadcast word adds to a Tensor Memory address. -/
@[expose] def bcastOffset (w : Value) : Nat := (word w).toNat % 4 * 2^21

/-- The collective `tcgen05` event of a CTA's thread at `pc`, in round `i`, with the broadcast
word `w`, as the lanes of a warp must agree on it. -/
@[expose] def opStatic (L : Launch) (cta pc i : Nat) (w : Value) : TcKind :=
  if pc = 1265 then .ld (i%2*128 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 2260 then .ld (256 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 2328 then .st (256 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 1009 then .st (i%2*128 + bcastOffset w) [] (.s16x32bx2 32)
  else if pc = 2607 then .ld (256 + bcastOffset w) [] (.s16x32bx2 64)
  else if pc = 1298 ∨ pc = 2261 ∨ pc = 2608 then .waitLd
  else if pc = 2329 ∨ pc = 1010 then .waitSt
  else if pc = 11 then .resource .one (some ⟨.shared, cta, L.sharedBase⟩) (.alloc 512)
  else if pc = 15 then .resource .one none .relinquish
  else .resource .one none (.dealloc 0 512)

end
end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX PTX.Proof

/-- A `mul.lo.s32` of two registers; an operand without an integer reading ends the thread. -/
theorem mulStep {L : Launch} {g pc : Nat} {dst a b : Nat} {F G : List (Nat × Value)}
    {va vb : Value}
    (hc : kernel.code[pc]? = some ⟨none, .int ⟨.mul .lo, .int .s 32, false, [some dst],
      [.reg a, .reg b]⟩⟩)
    (hs : Assumptions.emuSites.contains pc = false)
    (ha : (a, va) ∈ F) (hb : (b, vb) ∈ F)
    (hwrite : ∀ R, Holds R F → Holds (Function.update R dst (some (.bits 32
      (truncBits 32 (word va * word vb))))) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  apply scalarStepU hc rfl rfl hs
  · intro t u hF he
    simp only [execInt, DType.width, bind, Except.bind, pure, Except.pure] at he
    cases h1 : readBits L g t 32 (.reg a) <;> rw [h1] at he <;> try contradiction
    cases h2 : readBits L g t 32 (.reg b) <;> rw [h2] at he <;> try contradiction
    rw [readBits_eq_pattern (holds_mem hF ha) h1,
      readBits_eq_pattern (holds_mem hF hb) h2] at he
    exact (Except.ok.inj he).symm
  · exact hwrite

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX PTX.Proof PTX.Assumption

/-- No assumption has a local rule for a move away from the float sites. -/
theorem moveNone {L : Launch} {g : Nat} {t : TState} (h1 : t.pc ≠ 2562) (h2 : t.pc ≠ 600)
    (h3 : t.pc ≠ 807) (m : MoveInstr) : ∀ a ∈ Assumptions.all, a.localRule L g t (.move m) = none :=
  fun a ha => by
  by_cases hd : a ∈ Assumptions.all.drop 2
  · exact other_rules_none h1 h2 h3 (t := t) (op := .move m) (fun c hc => nomatch hc) a hd
  · simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false, List.drop_succ_cons,
      List.drop_zero] at ha hd
    rcases ha with rfl | rfl | ha'
    · exact idealReal_localRule_none fun f hf => by simp [FloatForm.ofOp] at hf
    · exact approxExact_localRule_none fun f hf => by simp [ApproxForm.ofOp] at hf
    · exact absurd ha' hd

/-- A one-register move. A failed evaluation gives the terminal alternative in `SegU`. -/
theorem moveStepU {L : Launch} {g pc : Nat} {m : MoveInstr} {F G : List (Nat × Value)} {r : Nat}
    {v : Value} (hc : kernel.code[pc]? = some ⟨none, .move m⟩) (hl : (Op.move m).isLocal = true)
    (hr : m.rule = some .threadMove)
    (hs : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807)
    (hex : ∀ t u, Holds t.regs F → execMove L g t (.move m) = .ok u →
      u = PTX.next (setReg t r v))
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some v)) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  intro t ht
  obtain ⟨hp, hsub, hacc, hf, hF⟩ := ht
  have heval : execLocalA Assumptions.all L g t (.move m) = execMove L g t (.move m) := by
    rw [(segFree hs).exec hp, execLocalRule_of_none (moveNone (hp ▸ h1) (hp ▸ h2) (hp ▸ h3) m),
      execLocal_move hr]
  cases he : execMove L g t (.move m) with
  | error fault => exact .inr (dead_of_error (hp ▸ hc) hl hf (heval.trans he))
  | ok u =>
    have htau := tau_of_ok (K := kernel) (hp ▸ hc) hl hf (heval.trans he)
    obtain rfl := hex t u hF he
    exact .inl ⟨_, .single htau, congrArg (· + 1) hp, hsub, hacc, hf, hw _ hF⟩

/-- A scalar `mov` of an operand whose value the facts determine. -/
theorem movScalarStep {L : Launch} {g pc : Nat} {r : Nat} {ty : DType} {a : Opnd}
    {F G : List (Nat × Value)} {v : Value}
    (hc : kernel.code[pc]? = some ⟨none, .move ⟨.scalar, ty, [some r], [a]⟩⟩)
    (hty : ty ≠ .pred) (hl : (Op.move ⟨.scalar, ty, [some r], [a]⟩).isLocal = true)
    (hr : (MoveInstr.mk .scalar ty [some r] [a]).rule = some .threadMove)
    (hs : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807) (hread : ∀ t : TState, Holds t.regs F → readValue L g t ty.width a = .ok v)
    (hb : v.bytes = ty.width / 8)
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some v)) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  refine moveStepU hc hl hr hs h1 h2 h3 (fun t u hF he => ?_) hw
  simp only [execMove, hty, ite_false, hread t hF, bind, Except.bind, hb, ite_true, pure,
    Except.pure] at he
  exact (Except.ok.inj he).symm

/-- A pack of two registers. -/
theorem movPackStep {L : Launch} {g pc : Nat} {r a b : Nat} {ty : DType}
    {F G : List (Nat × Value)} {x y : Value}
    (hc : kernel.code[pc]? = some ⟨none, .move ⟨.pack, ty, [some r], [.reg a, .reg b]⟩⟩)
    (hl : (Op.move ⟨.pack, ty, [some r], [.reg a, .reg b]⟩).isLocal = true)
    (hr : (MoveInstr.mk .pack ty [some r] [.reg a, .reg b]).rule = some .threadMove)
    (hs : Assumptions.emuSites.contains pc = false) (h1 : pc ≠ 2562) (h2 : pc ≠ 600)
    (h3 : pc ≠ 807) (ha : (a, x) ∈ F) (hb : (b, y) ∈ F)
    (hw : ∀ R, Holds R F → Holds (Function.update R r (some (joinValue x y))) G) :
    SegU kernel Assumptions.all L g pc F (pc + 1) G := by
  refine moveStepU hc hl hr hs h1 h2 h3 (fun t u hF he => ?_) hw
  have hxa : t.regs a = some x := holds_mem hF ha
  have hyb : t.regs b = some y := holds_mem hF hb
  simp only [execMove, readValue, readReg, hxa, hyb, bind, Except.bind, pure, Except.pure] at he
  split_ifs at he
  exact (Except.ok.inj he).symm

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)

/-- Shuffles of the Softmax rounds before round `i`: three in round zero, nine in each later
round. -/
@[expose] def shflBase (i : Nat) : Nat := if i=0 then 0 else 9*i-6

theorem shflBase_lt {a b : Nat} (h : a < b) : shflBase a < shflBase b := by
  unfold shflBase
  split <;> split <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib.PollEvent
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)
open PTX

theorem at_iff {e : Event} {pc : Nat} : V5.okPollAt pc e = true ↔
    ∃ l q acq sc, e = ⟨pc,.wait l q true acq sc⟩ := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [V5.okPollAt]
  case wait _ _ ok _ _ => cases ok <;> simp

theorem obj_iff {e : Event} {l : Loc} : V5.okPoll l e = true ↔
    ∃ pc q acq sc, e = ⟨pc,.wait l q true acq sc⟩ := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [V5.okPoll,sourceWaitSuccess]
  case wait _ _ ok _ _ => cases ok <;> simp

/-- Count the successful polls of one object along a cyclic sequence of objects. -/
theorem count_index {es : List Event} {l : Loc} {pc : Nat} (index : Nat → Bool)
    (visits : Nat → Nat) (seed : visits 0=0)
    (incr : ∀ n, visits (n+1)=visits n + if index n then 1 else 0)
    (classify : ∀ k e, es[k]?=some e →
      (V5.okPoll l e=true ↔ V5.okPollAt pc e=true ∧
        index (V5.pollRound pc (es.take k))=true)) (k : Nat) :
    V5.okPolls l (es.take k)=visits (V5.pollRound pc (es.take k)) := by
  induction k with
  | zero => simp [V5.okPolls, V5.pollRound, seed]
  | succ k ih =>
    by_cases hk : k < es.length
    · have h := classify k es[k] (List.getElem?_eq_getElem hk)
      rw [List.take_succ_eq_append_getElem hk, V5.okPolls_snoc, ih]
      simp only [V5.pollRound, List.countP_append, List.countP_singleton]
      cases hpc : V5.okPollAt pc es[k] <;> simp only [hpc, Bool.false_eq_true, ite_true,
        ite_false, Nat.add_zero] at h ⊢
      · have hn : ¬ V5.okPoll l es[k] = true := fun he => (h.mp he).1
        simp [hn]
      · rw [incr]
        simp only [true_and, V5.pollRound] at h
        by_cases ho : V5.okPoll l es[k] = true
        · simp [ho,h.mp ho]
        · simp [ho]; exact Bool.eq_false_iff.mpr (fun ha => ho (h.mpr ha))
    · rw [List.take_of_length_le (by omega : es.length ≤ k + 1)]
      simpa only [List.take_of_length_le (by omega : es.length ≤ k)] using ih

end PTX.Kernels.InklingRelDecode.Proof.Lib.PollEvent
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Cert (Holds)
open RegisterFacts (holds_mem)
open LocalFacts (SegU dead_of_error tau_of_ok)

/-- A node of the dependency order: an issue or a return of a thread event or of its
asynchronous part. -/
abbrev DepNode := AsyncCopy.Ref × Bool

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.LaneField -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

/-- Softmax and epilogue shift the received warp word by 21 before masking its lane field. -/
theorem shift_lane_word (v : Value) :
    .bits 32 (shl ((Ref.Mma.wordBits v).getD 0) 21) = b32 ((word v).toNat * 2097152 % 2^32) := by
  apply congrArg (Value.bits 32)
  apply BitVec.eq_of_toNat_eq
  change (truncBits 32 (word v <<< 21)).toNat = _
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The mask keeps bits 21 and 22 of the shifted word. -/
theorem and_lane (m : Nat) :
    (m * 2097152 % 4294967296 &&& 6291456) % 4294967296 = m % 4 * 2097152 := by
  have h1 : m * 2097152 % 4294967296 = (m % 2048) <<< 21 := by
    rw [Nat.shiftLeft_eq]
    omega
  have h2 : (6291456 : Nat) = 3 <<< 21 := by rw [Nat.shiftLeft_eq]
  have h3 : (m % 2048) &&& 3 = m % 4 := by
    have := Nat.and_two_pow_sub_one_eq_mod (m % 2048) 2
    norm_num at this
    rw [this]
  rw [h1,h2,← Nat.shiftLeft_and_distrib,h3,Nat.shiftLeft_eq]
  have := Nat.mod_lt m (by decide : 0 < 4)
  norm_num
  omega

/-- The mask instruction shared by the broadcasts at PCs 1261 and 2603.
Only these lane bits of the received value survive into the TMEM operand. -/
theorem lane_mask_step {L : Launch} {g pc dst src : Nat} {rs rs' : List Nat}
    (val : Nat → Value) (m : Nat)
    (hc : kernel.code[pc]? = some ⟨none,.int ⟨.and,.int .b 32,false,[some dst],
      [.reg src,.imm 6291456]⟩⟩) (hs : Assumptions.emuSites.contains pc = false)
    (hr : src ∈ rs) (srcVal : val src = b32 (m * 2097152 % 2^32))
    (dstVal : val dst = b32 (m % 4 * 2097152))
    (live : ∀ r ∈ rs', r = dst ∨ r ∈ rs) :
    SegU kernel Assumptions.all L g pc (factsFrom rs val) (pc+1) (factsFrom rs' val) := by
  apply scalarStepU hc rfl rfl hs (v := val dst) _ (fun _ => writeLive live)
  intro t u regs he
  have h := srcVal ▸ holds_mem regs (mem_factsFrom hr)
  have hb := Ref.Mma.readBits_word (L := L) (g := g) (w := 32) h
    (show _ = some (BitVec.ofNat 64 _) from rfl)
  have imm : readBits L g t 32 (.imm 6291456) = .ok (BitVec.ofNat 64 6291456) := rfl
  simp only [execInt,DType.width,show ¬ (32 : Nat) = 1 by decide,↓reduceIte,hb,imm,
    pure,Except.pure,bind,Except.bind] at he
  rw [← Except.ok.inj he,dstVal]
  apply congrArg (fun v => PTX.next (setReg t dst v))
  apply congrArg (Value.bits 32)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits,BitVec.toNat_and,BitVec.toNat_ofNat]
  have hm := and_lane m
  have hbound : (m * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  norm_num only [Nat.reducePow, Nat.reduceMod] at *
  have small : m * 2097152 % 4294967296 < 18446744073709551616 := by omega
  simp only [Nat.mod_eq_of_lt small,Nat.mod_mod]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The word arithmetic of the exact pieces of the lane-field address

The evaluator's forms of the mask and of the sum of two small words, as the words the control table
holds. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

theorem mask_bits (n : Nat) :
    Value.bits 32 (truncBits 32 (BitVec.ofNat 64 (n * 2 ^ 21 % 2 ^ 32)) &&&
      truncBits 32 (BitVec.ofInt 64 6291456)) = b32 (n % 4 * 2 ^ 21) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h := and_lane n
  have h1 : (BitVec.ofInt 64 6291456).toNat = 6291456 := by decide
  simp only [truncBits, BitVec.toNat_and, BitVec.toNat_ofNat, h1]
  have e1 : n * 2 ^ 21 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = n * 2097152 % 4294967296 := by
    omega
  have e2 : 6291456 % 2 ^ 32 % 2 ^ 64 = 6291456 := by norm_num
  have hb : (n * 2097152 % 4294967296 &&& 6291456) ≤ 6291456 := Nat.and_le_right
  rw [e1, e2]
  omega

theorem sum_bits (a b : Nat) :
    Value.bits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
      truncBits 32 (BitVec.ofNat 64 b)))
      = b32 ((a + b) % 2 ^ 32) := by
  change _ = Value.bits 32 _
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The state before the last event of a run is a state of the lane -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX

variable {L : Launch} {g : Nat}

/-- The state before an event is a state of the lane. -/
theorem lane_pre {X : Execution} {k : Nat} {e : Event} {t : TState}
    (hk : (X.tr g)[k]? = some e)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t)) :
    ∃ s, Iface.LaneState L X g s ∧ EStep kernel Assumptions.all L g s e (some t) := by
  rw [List.take_add_one, hk, Option.toList_some] at hr
  obtain ⟨u, s, hu, hus, hes⟩ := Frame5.run_unsnoc _ e hr
  exact ⟨s, ⟨k, u, hu, hus⟩, hes⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # An event of a consistent execution fires from a state of the lane -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open RegisterFacts (factsFrom holds_mem mem_factsFrom)
open LocalFacts (SegU)
open PTX.V5.Core (b32)
open PTX

variable {L : Launch} {g : Nat} {m : Mem0} {X : Execution}

/-- **An event that does not end the thread fires from a state of the lane.** -/
theorem lane_of_event (hX : Consistent L kernel Assumptions.all m X) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hne : ¬ V5.EventEnds e) :
    ∃ s u, Iface.LaneState L X g s ∧ EStep kernel Assumptions.all L g s e (some u) := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : (X.tr g)[k]? = some e := he
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hsplit : (X.tr g).take (k + 1) ++ (X.tr g).drop (k + 1) = X.tr g := List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨o1, h1⟩ := V5.Core.run_prefix hr
  cases o1 with
  | none =>
    obtain ⟨e', hl, hend⟩ := V5.run_ended_last h1
    have : e' = e := by
      rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega)] at hl
      simp only [List.getElem?_take, Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceIte] at hl
      exact Option.some.inj (hl.symm.trans hk)
    subst this
    exact absurd hend hne
  | some u =>
    rw [List.take_add_one, hk, Option.toList_some] at h1
    obtain ⟨u0, s, hu, hus, hes⟩ := Frame5.run_unsnoc _ e h1
    exact ⟨s, u, ⟨k, u0, by simpa using hu, hus⟩, hes⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

/-! ## Lib.WindowEntry -/

section

public section

/-! # A local path inside a window starts at the event before it

A state of a lane between two events that reaches a pc of the straight window `[lo, hi)` is
reached by local steps from the state after the event at `lo - 1` (`win_entry`): no jump lands in
the window, the only events of the code near it are at `lo - 1` and `hi`, and the state after
an event is at its pc or the next one (`post_pc`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- A jump of the instruction does not land in `[a, b]`. -/
@[expose] def jumpsAvoid (a b : Nat) (ins : Instr) : Bool :=
  match ins.op with
  | .bra tgt _ => decide (tgt < a ∨ b < tgt)
  | .brx _ ts _ => ts.all fun q => decide (q < a ∨ b < q)
  | _ => true

/-- The window `[lo, hi)` is entered only after the event at `lo - 1`. -/
@[expose] def entryOk (lo hi : Nat) : Bool :=
  fwdWin lo hi && kernel.code.all (jumpsAvoid lo hi) && Assumptions.emuSites.all (lo ≤ ·) &&
    match kernel.code[lo - 1]? with
    | some ins => ins.guard.isNone && !ins.op.isLocal
    | none => false

theorem entryOk_fwd {lo hi : Nat} (hw : entryOk lo hi = true) : fwdWin lo hi = true := by
  simp only [entryOk, Bool.and_eq_true] at hw
  exact hw.1.1.1

/-- **The state after an event is at its pc or the next one.** -/
theorem post_pc {s u : TState} {e : Event}
    (he : EStep kernel Assumptions.all L g s e (some u)) :
    s.pc ≤ u.pc ∧ u.pc ≤ s.pc + 1 := by
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source he
  have hemu : Assumptions.emuSites.contains s.pc = false := by
    cases h : Assumptions.emuSites.contains s.pc
    · rfl
    · exfalso
      have := List.all_eq_true.mp (emu_local) s.pc (by simpa using h)
      simp [hc] at this
      simp [this] at hnl
  have hS := segFree hemu
  have := EventFrame.callbackFrame_fires (Ref.PrologueVals.eventTmpl_return_frame_at
    (fun op u' h => execLocalA_frame rulesFrame h hS)) hf
  omega

/-- **A local step into the window comes from the window.** -/
theorem tau_pred {lo hi : Nat} (hw : entryOk lo hi = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h1 : lo ≤ u1.pc) (h2 : u1.pc ≤ hi) :
    lo ≤ u.pc ∧ u.pc ≤ hi := by
  simp only [entryOk, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨⟨⟨-, hj⟩, hemus⟩, hprev⟩ := hw
  unfold Tau out at ht
  cases hf : u.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[u.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      have hne : u.pc ≠ lo - 1 := by
        intro e
        rw [e] at hc
        rw [hc] at hprev
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hprev
        obtain ⟨hg, hl⟩ := hprev
        simp [hg, hl, guardHolds, pure, Except.pure] at ht
      have hja := hj ins (List.mem_of_getElem? hc)
      cases hg : guardHolds u ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          simp only [skip] at h1 h2
          omega
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g u ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              rcases localA_pc_emu he with (h | h) | ⟨h, hs⟩
              · cases hop : ins.op <;> simp only [hop, nextPc, jumpsAvoid] at h hja <;>
                  first | omega | (simp only [decide_eq_true_eq] at hja; omega)
              · cases hop : ins.op <;> simp only [hop, BrxTarget, jumpsAvoid] at h hja
                case brx a ts b =>
                  have := List.all_eq_true.mp hja _ h
                  simp only [decide_eq_true_eq] at this
                  omega
              · have := hemus u.pc (by simpa using hs)
                simp only [decide_eq_true_eq] at this
                omega
          · simp [hl] at ht

/-- Local steps into the window come from states of the window. -/
theorem rtg_pred {lo hi : Nat} (hw : entryOk lo hi = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (h1 : lo ≤ v.pc)
    (h2 : v.pc ≤ hi) : lo ≤ u.pc ∧ u.pc ≤ hi := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨h1, h2⟩
  | head ht _ ih => exact tau_pred hw ht ih.1 ih.2

/-- **Entering the window**: a local path from the state after an event that reaches a pc of the
window below its end starts at the event before the window, at the window's first pc. -/
theorem win_entry {lo hi : Nat} (hw : entryOk lo hi = true) {s t0 v : TState} {e : Event}
    (he : EStep kernel Assumptions.all L g s e (some t0))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 v) (h1 : lo ≤ v.pc)
    (h2 : v.pc < hi) : s.pc + 1 = lo ∧ t0.pc = lo := by
  have hfw := entryOk_fwd hw
  obtain ⟨a1, a2⟩ := rtg_pred hw hr h1 h2.le
  obtain ⟨b1, -⟩ := rtg_fwd hfw hr a1 a2
  have hp := post_pc he
  obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source he
  by_cases hs : lo ≤ s.pc ∧ s.pc < hi
  · obtain ⟨-, hl⟩ := fwdWin_at hfw hs.1 hs.2 hc
    simp [hl] at hnl
  · omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinSet -/

section

public section

/-! # Windows given as lists of intervals

A set `S` of positions (a list of intervals) that local steps enter only from inside (a position
outside `S` has no local step and no skipped guard that lands in it) and never leave, and whose
instructions write no register of `R`: `winOk S R` is a Boolean scan of the code. A state of a lane
at a position of `S` is then reached from a state after an event at a position of `S` or just
before it, and the registers `R` are those of that state (`win_back`, `win_keep`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- The position is in one of the intervals. -/
@[expose]
def inS (S : List (Nat × Nat)) (pc : Nat) : Bool := S.any fun p => decide (p.1 ≤ pc ∧ pc ≤ p.2)

/-- A check of every instruction of the code, in one pass. -/
@[expose] def scanCode (f : Nat → Instr → Bool) : List Instr → Nat → Bool
  | [], _ => true
  | i :: is, n => f n i && scanCode f is (n + 1)

theorem scanCode_get {f : Nat → Instr → Bool} : ∀ {l : List Instr} {n k : Nat} {ins : Instr},
    scanCode f l n = true → l[k]? = some ins → f (n + k) ins = true
  | [], _, _, _, _, h => by simp at h
  | i :: is, n, 0, ins, h, hk => by
    simp only [scanCode, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact h.1
  | i :: is, n, k + 1, ins, h, hk => by
    simp only [scanCode, Bool.and_eq_true] at h
    have := scanCode_get h.2 (by simpa using hk)
    rwa [show n + 1 + k = n + (k + 1) by omega] at this

/-- The positions a local step of the instruction may land at. -/
@[expose] def succs (pc : Nat) (op : Op) : List Nat :=
  (match op with
    | .bra tgt _ => [tgt]
    | .brx _ ts _ => (pc + 1) :: ts
    | _ => [pc + 1]) ++ (if Assumptions.emuSites.contains pc then [pc + 11] else [])

/-- **The forward scan**: inside `S` local steps stay in `S`, write no register of `R` (and no
software `exp2` block is inside) and a skipped guard lands in `S`. -/
@[expose] def fwdOk (S : List (Nat × Nat)) (R : List Nat) : Bool :=
  scanCode (fun pc ins =>
      !inS S pc || ((ins.guard.isNone || inS S (pc + 1)) && (!ins.op.isLocal ||
        ((succs pc ins.op).all (inS S) && R.all (fun r => !(writesRegs ins.op).contains r) &&
          !Assumptions.emuSites.contains pc)))) kernel.code 0

/-- **The entry scan**: outside `S` a local step or a skipped guard lands in `S` only at `lo`. -/
@[expose] def enterOk (S : List (Nat × Nat)) (lo : Nat) : Bool :=
  scanCode (fun pc ins =>
      inS S pc || ((ins.guard.isNone || !inS S (pc + 1) || pc + 1 == lo) &&
        (!ins.op.isLocal || (succs pc ins.op).all (fun q => !inS S q || q == lo)))) kernel.code 0

/-- **The window scan**: `S` is left by no local step and entered by none (`lo = 0` is no
position of the code that a step reaches: there is none). -/
@[expose] def winOk (S : List (Nat × Nat)) (R : List Nat) : Bool := fwdOk S R && enterOk S 0

/-- The positions of events whose continuation is in `S` or whose own position is. -/
@[expose] def eventsOf (S : List (Nat × Nat)) : List Instr → Nat → List Nat
  | [], _ => []
  | i :: is, n => (if !i.op.isLocal && (inS S n || inS S (n + 1)) then [n] else []) ++
      eventsOf S is (n + 1)

/-- The positions of events whose continuation is in `S` or whose own position is. -/
@[expose] def entryEvents (S : List (Nat × Nat)) : List Nat := eventsOf S kernel.code 0

theorem mem_eventsOf {S} : ∀ {l : List Instr} {n k : Nat} {ins : Instr}, l[k]? = some ins →
    ins.op.isLocal = false → (inS S (n + k) = true ∨ inS S (n + k + 1) = true) →
    n + k ∈ eventsOf S l n
  | [], _, _, _, h, _, _ => by simp at h
  | i :: is, n, 0, ins, h, hl, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [eventsOf, hl, Bool.not_false, Bool.true_and, Bool.or_eq_true,
      List.mem_append]
    exact .inl (by simpa using hs)
  | i :: is, n, k + 1, ins, h, hl, hs => by
    simp only [eventsOf, List.mem_append]
    exact .inr (by
      have := mem_eventsOf (S := S) (n := n + 1) (k := k) (by simpa using h) hl (by
        rwa [show n + 1 + k = n + (k + 1) by omega])
      rwa [show n + 1 + k = n + (k + 1) by omega] at this)

/-- **A local step, by cases**: a skipped guard, or a local instruction landing at one of its
positions and writing only its registers. -/
theorem win_cases {u u1 : TState} (ht : Tau kernel Assumptions.all L g u u1) :
    ∃ ins, kernel.code[u.pc]? = some ins ∧
      u.fault = none ∧
      ((ins.guard.isSome = true ∧ u1.pc = u.pc + 1 ∧ ∀ r, u1.regs r = u.regs r) ∨
       (ins.op.isLocal = true ∧ u1.pc ∈ succs u.pc ins.op ∧
        ∀ r, r ∉ writesRegs ins.op → (Assumptions.emuSites.contains u.pc = true → r ∉ emuW u.pc) →
          u1.regs r = u.regs r)) := by
  unfold Tau out at ht
  cases hf : u.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf] at ht
    cases hc : kernel.code[u.pc]? with
    | none => simp [hc] at ht
    | some ins =>
      simp only [hc] at ht
      refine ⟨ins, rfl, rfl, ?_⟩
      cases hg : guardHolds u ins.guard with
      | error e => simp [hg] at ht
      | ok b =>
        simp only [hg] at ht
        cases b with
        | false =>
          simp only [Out.tau.injEq] at ht
          subst ht
          refine .inl ⟨?_, rfl, fun _ => rfl⟩
          cases hq : ins.guard with
          | none => simp [hq, guardHolds, pure, Except.pure] at hg
          | some _ => rfl
        | true =>
          by_cases hl : ins.op.isLocal = true
          · simp only [hl, ↓reduceIte] at ht
            cases he : execLocalA Assumptions.all L g u ins.op with
            | error e => simp [he] at ht
            | ok t' =>
              simp only [he, Out.tau.injEq] at ht
              subst ht
              refine .inr ⟨hl, ?_, localA_regs he⟩
              rcases localA_pc_emu he with (h | h) | ⟨h, hs⟩
              · cases hop : ins.op <;> simp_all [succs, nextPc]
              · cases hop : ins.op <;> simp_all [succs, BrxTarget]
              · rw [h]
                exact List.mem_append_right _ (by simp; exact List.contains_iff_mem.mp hs)
          · simp [hl] at ht

/-- **A local step from inside the window stays inside and keeps the registers `R`.** -/
theorem win_fwd {S R} (hw : fwdOk S R = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h : inS S u.pc = true) :
    inS S u1.pc = true ∧ ∀ r ∈ R, u1.regs r = u.regs r := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get hw hc
  rw [Nat.zero_add] at this
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, Option.isNone_iff_eq_none] at this
  obtain ⟨hg, hl⟩ := this
  rcases hk with ⟨hs, hp, hr⟩ | ⟨hl', hp, hr⟩
  · have hs' : ins.guard ≠ none := by simpa [Option.isSome_iff_ne_none] using hs
    exact ⟨by rw [hp]; exact hg.resolve_left hs', fun r _ => hr r⟩
  · rcases hl with hl | ⟨⟨hs, hR⟩, hemu⟩
    · simp [hl'] at hl
    · refine ⟨by simpa using hs _ hp, fun r hrR => hr r ?_ fun hq => absurd
        (List.contains_iff_mem.mp hq) (by simpa using hemu)⟩
      have := hR r hrR
      simpa using this

/-- **Local steps from inside the window stay inside and keep the registers `R`.** -/
theorem win_keep {S R} (hw : fwdOk S R = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hu : inS S u.pc = true) :
    inS S v.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r := by
  induction h with
  | refl => exact ⟨hu, fun _ _ => rfl⟩
  | tail _ ht ih =>
    obtain ⟨a, b⟩ := win_fwd hw ht ih.1
    exact ⟨a, fun r hr => (b r hr).trans (ih.2 r hr)⟩

/-- **A local step into the window comes from the window** (or lands at `lo`, from outside). -/
theorem win_back {S lo} (hw : enterOk S lo = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h : inS S u1.pc = true) (hn : inS S u.pc = false) :
    u1.pc = lo := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get hw hc
  rw [Nat.zero_add] at this
  simp only [hn, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at this
  obtain ⟨hg, hl⟩ := this
  rcases hk with ⟨hs, hp, hr⟩ | ⟨hl', hp, hr⟩
  · rw [hp] at h ⊢
    rcases hg with (hg | hg) | hg
    · simp [hg] at hs
    · rw [hg] at h; cases h
    · exact hg
  · rcases hl with hl | hl
    · simp [hl'] at hl
    · rcases hl _ hp with hq | hq
      · rw [h] at hq; cases hq
      · exact hq

/-- **The first entry into the window** lands at `lo`. -/
theorem first_entry {S lo} (hw : enterOk S lo = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hu : inS S u.pc = false)
    (hv : inS S v.pc = true) : ∃ w, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u w ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) w v ∧ w.pc = lo ∧
      inS S w.pc = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [hu] at hv; cases hv
  | head ht hr ih =>
    rename_i a b
    by_cases hb : inS S b.pc = true
    · exact ⟨b, .single ht, hr, win_back hw ht hb hu, hb⟩
    · obtain ⟨w, h1, h2, h3, h4⟩ := ih (by simpa using hb)
      exact ⟨w, .head ht h1, h2, h3, h4⟩

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinLane -/

section

public section

/-! # A state of a lane inside a window comes from an event at its edge

A state between two events at a position of a window `S` (`winOk S R`, a scan of the code) is
reached by local steps from the state after the last event of the lane, which is an event of
`entryEvents S`; the registers `R` are those of that state. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

theorem win_start {S R} (hf : fwdOk S R = true) (hb : enterOk S 0 = true) (h0 : inS S 0 = false)
    {u v : TState} (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v)
    (hv : inS S v.pc = true) : inS S u.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r := by
  have hu : inS S u.pc = true := by
    by_contra hn
    obtain ⟨w, -, -, e, hw⟩ := first_entry hb h (by simpa using hn) hv
    rw [e, h0] at hw
    cases hw
  exact ⟨hu, (win_keep hf h hu).2⟩

/-- **An event keeps the registers its instruction does not write.** -/
theorem estep_keeps {s t0 : TState} {e : Event}
    (hes : EStep kernel Assumptions.all L g s e (some t0)) :
    ∀ ins, kernel.code[s.pc]? = some ins → ∀ r, r ∉ EventFrame.eventWrites ins.op →
      t0.regs r = s.regs r := by
  intro ins hc r hr
  obtain ⟨ins', hc', hnl, hf⟩ := EventFrame.estep_event_source hes
  have e : ins' = ins := Option.some.inj (hc'.symm.trans hc)
  subst e
  have he : Assumptions.emuSites.contains s.pc = false := by
    cases h : Assumptions.emuSites.contains s.pc
    · rfl
    · have := List.all_eq_true.mp emu_local s.pc (by simpa using h)
      simp [hc] at this
      simp [this] at hnl
  have hloc : ∀ op u, execLocalA Assumptions.all L g s op = .ok u → LocalFrame op s u :=
    fun op u hx => execLocalA_frame rulesFrame hx (segFree he)
  have hframe := Ref.PrologueVals.eventTmpl_kept_at (op := ins'.op) hloc
  exact EventFrame.callbackFrame_fires hframe hf r hr

/-- **The last event before a state in the window**: its position is at the window's edge, the
state after it is in the window, and the window keeps the registers `R`. -/
theorem lane_set_gen {S : List (Nat × Nat)} {R : List Nat}
    (hst : ∀ {u v : TState}, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v →
      inS S v.pc = true → inS S u.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r)
    (h0 : inS S 0 = false) {X : Execution}
    {t : TState} (hl : Iface.LaneState L X g t) (ht : inS S t.pc = true) :
    ∃ k e t0, (X.tr g)[k]? = some e ∧ Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1))
      (some t0) ∧ (∃ s, EStep kernel Assumptions.all L g s e (some t0)) ∧
      e.pc ∈ entryEvents S ∧ inS S t0.pc = true ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t ∧
      ∀ r ∈ R, t.regs r = t0.regs r := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ : ∃ k0 ≤ (X.tr g).length,
      Run kernel Assumptions.all L g {} ((X.tr g).take k0) (some t0) := by
    by_cases h : k ≤ (X.tr g).length
    · exact ⟨k, h, hr⟩
    · refine ⟨_, le_rfl, ?_⟩
      rw [List.take_length]
      rwa [List.take_of_length_le (by omega)] at hr
  obtain ⟨hin, hkeep⟩ := hst hrt ht
  cases k0 with
  | zero =>
    rw [List.take_zero] at hr0
    cases hr0
    exact absurd hin (by simp [h0])
  | succ k' =>
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k']? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hr1 := hr0
    rw [List.take_add_one, he, Option.toList_some] at hr0
    obtain ⟨u, s, -, -, hes⟩ := Frame5.run_unsnoc _ e hr0
    obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
    have hp := post_pc hes
    have hpe := EventFrame.estep_source_pc hes
    refine ⟨k', e, t0, he, hr1, ⟨s, hes⟩, ?_, hin, hrt, hkeep⟩
    rw [hpe]
    have hdis : inS S s.pc = true ∨ inS S (s.pc + 1) = true := by
      have : t0.pc = s.pc ∨ t0.pc = s.pc + 1 := by omega
      rcases this with h | h <;> rw [h] at hin
      · exact .inl hin
      · exact .inr hin
    simpa [entryEvents] using mem_eventsOf (S := S) (n := 0) (k := s.pc) hc (by simpa using hnl)
      (by simpa using hdis)

/-- **The last event before a state in the window** (the scan `winOk`). -/
theorem lane_set {S R} (hf : fwdOk S R = true) (hb : enterOk S 0 = true)
    (h0 : inS S 0 = false) {X : Execution}
    {t : TState} (hl : Iface.LaneState L X g t) (ht : inS S t.pc = true) :
    ∃ k e t0, (X.tr g)[k]? = some e ∧ Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1))
      (some t0) ∧ (∃ s, EStep kernel Assumptions.all L g s e (some t0)) ∧
      e.pc ∈ entryEvents S ∧ inS S t0.pc = true ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t ∧
      ∀ r ∈ R, t.regs r = t0.regs r :=
  lane_set_gen (fun h hv => win_start hf hb h0 h hv) h0 hl ht

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinInduct -/

section

public section

/-! # A fact about the registers `R` of a window, carried along the lane

The window `S` is left by no local step (`fwdOk S R`: it keeps `R`) and entered by local steps
only at `lo`. A predicate `P` of the registers `R` that holds at the states entering it (at `lo`
by local steps, after an event from outside) holds at every state of the lane in the window: the
events inside the window write none of `R` (`evKeep`). The induction is on the length of the
trace prefix the state follows. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- The local steps from `u` to `v`: the path of a lane between two events. -/
abbrev TauPath (L : Launch) (g : Nat) (u v : TState) : Prop :=
  Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v

/-- **The events scan**: an event at a position of `S` writes none of `R`. -/
@[expose] def evKeep (S : List (Nat × Nat)) (R : List Nat) : Bool :=
  scanCode (fun pc ins => !inS S pc || ins.op.isLocal ||
    R.all (fun r => !(EventFrame.eventWrites ins.op).contains r)) kernel.code 0

/-- The state before the last event of a run, with the prefix it follows. -/
theorem pre_idx {X : Execution} {k : Nat} {e : Event} {t : TState}
    (hk : (X.tr g)[k]? = some e)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some t)) :
    ∃ u s, Run kernel Assumptions.all L g {} ((X.tr g).take k) (some u) ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s ∧
      EStep kernel Assumptions.all L g s e (some t) := by
  rw [List.take_add_one, hk, Option.toList_some] at hr
  obtain ⟨u, s, hu, hus, hes⟩ := Frame5.run_unsnoc _ e hr
  exact ⟨u, s, hu, hus, hes⟩

/-- **The predecessor scan**: every instruction that a local step of can land at `lo` (by its
branch, its fall-through or a skipped guard) is at a position of `preds`. -/
@[expose] def predOk (lo : Nat) (preds : List Nat) : Bool :=
  scanCode (fun pc ins => !((ins.guard.isSome && pc + 1 == lo) ||
    (ins.op.isLocal && (succs pc ins.op).contains lo)) || preds.contains pc) kernel.code 0

theorem pred_of_tau {lo preds} (h : predOk lo preds = true) {c w : TState}
    (ht : Tau kernel Assumptions.all L g c w) (hw : w.pc = lo) : c.pc ∈ preds := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get h hc
  rw [Nat.zero_add] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with hn | hm
  · exfalso
    rcases hk with ⟨hs, hp, -⟩ | ⟨hl, hp, -⟩
    · have key : (ins.guard.isSome && c.pc + 1 == lo || ins.op.isLocal &&
          (succs c.pc ins.op).contains lo) = true := by simp [hs]; omega
      rw [key] at hn
      cases hn
    · have key : (ins.guard.isSome && c.pc + 1 == lo || ins.op.isLocal &&
          (succs c.pc ins.op).contains lo) = true := by
        simp [hl]
        exact .inr (hw ▸ hp)
      rw [key] at hn
      cases hn
  · exact List.contains_iff_mem.mp hm

theorem pred_tail {S} {u w : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u w) (hu : inS S u.pc = false)
    (hw : inS S w.pc = true) : ∃ c, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u c ∧
      Tau kernel Assumptions.all L g c w := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, hc, ht⟩
  · rw [hu] at hw
    cases hw
  · exact ⟨c, hc, ht⟩

theorem win_induct {S R lo} {P : TState → Prop} {X : Execution}
    {preds : List Nat} (hf : fwdOk S R = true) (hev : evKeep S R = true)
    (hb : enterOk S lo = true) (hpr : predOk lo preds = true)
    (h0 : inS S 0 = false) (hP : ∀ t t', (∀ r ∈ R, t'.regs r = t.regs r) → P t → P t')
    (hlo : ∀ c w, Iface.LaneState L X g c → Tau kernel Assumptions.all L g c w → c.pc ∈ preds →
      w.pc = lo → P w)
    (hin : ∀ s e t0, Iface.LaneState L X g s → EStep kernel Assumptions.all L g s e (some t0) →
      inS S s.pc = false → inS S t0.pc = true → P t0) :
    ∀ t, Iface.LaneState L X g t → inS S t.pc = true → P t := by
  have key : ∀ k t0 t, Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0) →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t → inS S t.pc = true → P t := by
    intro k
    induction k with
    | zero =>
      intro t0 t hr hrt ht
      rw [List.take_zero] at hr
      cases hr
      by_cases h : inS S 0 = true
      · simp [h0] at h
      · obtain ⟨w, h1, h2, hw, hwS⟩ := first_entry hb hrt (by simpa using h) ht
        refine hP w t (fun r hr => (win_keep hf h2 hwS |>.2 r hr)) ?_
        obtain ⟨c, hc1, hc2⟩ := pred_tail h1 (by simpa using h) hwS
        exact hlo c w ⟨0, _, by simp [Run.nil], hc1⟩ hc2 (pred_of_tau hpr hc2 hw) hw
    | succ k ih =>
      intro t0 t hr hrt ht
      by_cases hk : k < (X.tr g).length
      swap
      · refine ih t0 t ?_ hrt ht
        rw [List.take_of_length_le (by omega)] at hr ⊢
        exact hr
      by_cases h : inS S t0.pc = true
      · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem hk⟩
        obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he hr
        have hs : Iface.LaneState L X g s := ⟨k, u, hu, hus⟩
        obtain ⟨-, hkeep⟩ := win_keep hf hrt h
        refine hP t0 t (fun r hr' => hkeep r hr') ?_
        by_cases hsS : inS S s.pc = true
        · have hPs := ih u s hu hus hsS
          obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
          refine hP s t0 (fun r hr' => estep_keeps hes ins hc r ?_) hPs
          have := scanCode_get hev hc
          rw [Nat.zero_add] at this
          simp only [hsS, Bool.not_true, hnl, Bool.false_or, Bool.or_false,
            List.all_eq_true, Bool.not_eq_true'] at this
          simpa using this r hr'
        · exact hin s e t0 hs hes (by simpa using hsS) h
      · obtain ⟨w, h1, h2, hw, hwS⟩ := first_entry hb hrt (by simpa using h) ht
        refine hP w t (fun r hr => (win_keep hf h2 hwS |>.2 r hr)) ?_
        obtain ⟨c, hc1, hc2⟩ := pred_tail h1 (by simpa using h) hwS
        exact hlo c w ⟨k + 1, t0, hr, hc1⟩ hc2 (pred_of_tau hpr hc2 hw) hw
  intro t ⟨k, t0, hr, hrt⟩ ht
  exact key k t0 t hr hrt ht

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinBack -/

section

public section

/-! # A state in a window without events comes from the window's entry

In a window `S` that holds no event, a state of the lane at a position of `S` follows by local steps
a state at the entry `lo`, a state of the lane too. Local steps from the epilogue's positions from
2567 on only go forward, so two states of the same position that follow each other are one. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- **The window holds no event.** -/
@[expose] def noEv (S : List (Nat × Nat)) : Bool :=
  scanCode (fun pc ins => !inS S pc || ins.op.isLocal) kernel.code 0

/-- **The event entry scan**: an event just before `S` continues at `lo`. -/
@[expose] def evEnterOk (S : List (Nat × Nat)) (lo : Nat) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || inS S pc || !inS S (pc + 1) || pc + 1 == lo)
    kernel.code 0

/-- A run of a prefix, as one of at most the whole trace. -/
theorem run_norm {X : Execution} {k : Nat} {t0 : TState}
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take k) (some t0)) :
    ∃ k0 ≤ (X.tr g).length, Run kernel Assumptions.all L g {} ((X.tr g).take k0) (some t0) := by
  by_cases h : k ≤ (X.tr g).length
  · exact ⟨k, h, hr⟩
  · refine ⟨_, le_rfl, ?_⟩
    rw [List.take_length]
    rwa [List.take_of_length_le (by omega)] at hr

theorem back_entry {S lo} (hn : noEv S = true) (hb : enterOk S lo = true)
    (he : evEnterOk S lo = true) (h0 : inS S 0 = false) {X : Execution} {c : TState}
    (hl : Iface.LaneState L X g c) (hc : inS S c.pc = true) :
    ∃ w, Iface.LaneState L X g w ∧ w.pc = lo ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) w c := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  by_cases h : inS S t0.pc = true
  · refine ⟨t0, ⟨k0, t0, hr0, .refl⟩, ?_, hrt⟩
    cases k0 with
    | zero =>
      rw [List.take_zero] at hr0
      cases hr0
      simp [h0] at h
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsp := EventFrame.estep_source_pc hes
      have hscan := scanCode_get he hci
      have hnn := scanCode_get hn hci
      rw [Nat.zero_add] at hscan hnn
      have hs : inS S s.pc = false := by
        by_contra hs
        have h3 : inS S s.pc = true := by simpa using hs
        simp [h3, hnl] at hnn
      simp only [hnl, hs, Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hscan
      rcases hscan with h1 | h1
      · exfalso
        rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with h2 | h2 <;> rw [h2] at h <;>
          simp_all
      · rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with h2 | h2
        · rw [h2] at h
          simp_all
        · omega
  · obtain ⟨w, h1, h2, hw, -⟩ := first_entry hb hrt (by simpa using h) hc
    exact ⟨w, ⟨k0, t0, hr0, h1⟩, hw, h2⟩

/-- **The forward scan**: from `lo` on every local step lands at a larger position. -/
@[expose] def fwdAll (lo : Nat) : Bool :=
  scanCode (fun pc ins => decide (pc < lo) || !ins.op.isLocal ||
    (succs pc ins.op).all (fun q => decide (pc < q))) kernel.code 0

theorem tau_forward {lo} (h : fwdAll lo = true) {u v : TState} (hu : lo ≤ u.pc)
    (p : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) : u = v ∨ u.pc < v.pc := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl rfl
  | @head a b ht _ ih =>
    obtain ⟨ins, hc, -, hk⟩ := win_cases ht
    have hsc := scanCode_get h hc
    rw [Nat.zero_add] at hsc
    have hab : a.pc < b.pc := by
      rcases hk with ⟨-, hp, -⟩ | ⟨hl, hp, -⟩
      · omega
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hsc
        rcases hsc with (hlt | hn) | hall
        · omega
        · simp [hl] at hn
        · simpa using hall _ hp
    rcases ih (by omega) with rfl | h2
    · exact .inr hab
    · exact .inr (by omega)

theorem tau_same {lo} (h : fwdAll lo = true) {u v : TState} (hu : lo ≤ u.pc)
    (p : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hpc : v.pc = u.pc) :
    u = v := by
  rcases tau_forward h hu p with h1 | h1
  · exact h1
  · omega

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinFacts -/

section

public section

/-! # A register fact in a window that no event enters

`win_induct` for a window that events enter nowhere (no event outside the window continues inside
it): the fact is given at the states entering by a local step at `lo`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- **The window is entered by no event.** -/
@[expose] def evOut (S : List (Nat × Nat)) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || inS S pc || !inS S (pc + 1)) kernel.code 0

theorem no_event_in {S} (h : evOut S = true) {s t0 : TState} {e : Event}
    (hes : EStep kernel Assumptions.all L g s e (some t0)) (hs : inS S s.pc = false)
    (ht : inS S t0.pc = true) : False := by
  obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
  have hp := post_pc hes
  have hsc := scanCode_get h hc
  rw [Nat.zero_add] at hsc
  simp only [hnl, hs, Bool.false_or, Bool.or_false, Bool.not_eq_true'] at hsc
  rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with e1 | e1 <;> rw [e1] at ht <;>
    simp_all

/-- **A fact of the registers `R` of a window that no event enters**, from its entry. -/
theorem win_ind {S R lo} {P : TState → Prop} {X : Execution} {preds : List Nat}
    (hf : fwdOk S R = true) (hev : evKeep S R = true) (hb : enterOk S lo = true)
    (hpr : predOk lo preds = true) (h0 : inS S 0 = false) (ho : evOut S = true)
    (hP : ∀ t t', (∀ r ∈ R, t'.regs r = t.regs r) → P t → P t')
    (hlo : ∀ c w, Iface.LaneState L X g c → Tau kernel Assumptions.all L g c w →
      c.pc ∈ preds → w.pc = lo → P w) :
    ∀ t, Iface.LaneState L X g t → inS S t.pc = true → P t :=
  win_induct hf hev hb hpr h0 hP hlo fun _ _ _ _ hes hs ht => (no_event_in ho hes hs ht).elim

/-- A local step extends a state of the lane. -/
theorem lane_tail {X : Execution} {c w : TState} (hc : Iface.LaneState L X g c)
    (ht : Tau kernel Assumptions.all L g c w) : Iface.LaneState L X g w := by
  obtain ⟨k, t0, hr, hrt⟩ := hc
  exact ⟨k, t0, hr, hrt.tail ht⟩

/-- No event continues at `P`. -/
@[expose] def evLand (P : Nat) : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || (pc != P && pc + 1 != P)) kernel.code 0

/-- **A state of the lane at `P`, entered by no event, follows a local step** from a state at one
of `preds`. -/
theorem tau_before {P preds} (hpr : predOk P preds = true) (hev : evLand P = true) (hP : P ≠ 0)
    {X : Execution} {w : TState} (hl : Iface.LaneState L X g w) (hw : w.pc = P) :
    ∃ c, Iface.LaneState L X g c ∧ c.pc ∈ preds ∧ Tau kernel Assumptions.all L g c w := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨c, hc, ht⟩
  · exfalso
    cases k0 with
    | zero =>
      rw [List.take_zero] at hr0
      cases hr0
      simp at hw
      omega
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsc := scanCode_get hev hci
      rw [Nat.zero_add] at hsc
      simp only [hnl, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hsc
      omega
  · exact ⟨c, ⟨k, t0, hr, hc⟩, pred_of_tau hpr ht hw, ht⟩

/-- **A guarded local step**: the guard predicate false skips the instruction, true runs it. -/
theorem tau_guard {c w : TState} (ht : Tau kernel Assumptions.all L g c w) {p : Nat} {neg : Bool}
    {op : Op} (hc : kernel.code[c.pc]? = some ⟨some (p, neg), op⟩) {b : Bool}
    (hp : c.regs p = some (.pred b)) :
    ((b != neg) = false ∧ w.pc = c.pc + 1 ∧ ∀ r, w.regs r = c.regs r) ∨
    ((b != neg) = true ∧ op.isLocal = true ∧ execLocalA Assumptions.all L g c op = .ok w) := by
  unfold Tau out at ht
  cases hf : c.fault with
  | some f => simp [hf] at ht
  | none =>
    simp only [hf, hc, guardHolds, readReg, hp, bind, Except.bind, pure, Except.pure] at ht
    cases hg : (b != neg) with
    | false =>
      simp only [hg, Out.tau.injEq] at ht
      subst ht
      exact .inl ⟨rfl, rfl, fun _ => rfl⟩
    | true =>
      simp only [hg] at ht
      by_cases hl : op.isLocal = true
      · simp only [hl, ↓reduceIte] at ht
        cases he : execLocalA Assumptions.all L g c op with
        | error e => simp [he] at ht
        | ok u =>
          simp only [he, Out.tau.injEq] at ht
          subst ht
          exact .inr ⟨rfl, hl, rfl⟩
      · simp [hl] at ht

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.EpiLse -/

section

public section

/-! # The steps of the epilogue's log normalizer

`lg2.approx.ftz.f32` at pc 2562 (read as the exact `log2` of a positive operand by `lg2Exact`),
`fma.rn.f32` at pc 2563 (exact), and the `selp.b32` at pc 2680 that picks the `-inf` pattern or the
normalizer. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX.V5.Step (erealValue_coe readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption

private abbrev lg2Op : Op := Op.float
  { op := FOp.lg2, ty := { fmt := FloatFmt.f32 }, mode := FMode.approx, ftz := true,
    dsts := [some 1759], srcs := [Opnd.reg 1915] }

private abbrev fmaOp : Op := Op.float
  { op := FOp.fma, ty := { fmt := FloatFmt.f32 }, rnd := some FloatRound.rn, dsts := [some 524],
    srcs := [Opnd.reg 498, Opnd.reg 1914, Opnd.reg 1759] }

private theorem rule_cons_none {A : List Assumption} {a : Assumption}
    {L : Launch} {g : Nat} {t : TState} {op : Op} {result : Exec TState}
    (ha : a.localRule L g t op = none) (h : execLocalRule A L g t op = result) :
    execLocalRule (a :: A) L g t op = result := by
  simpa [execLocalRule, List.findSome?_cons, ha] using h

private theorem rule_cons_some {A : List Assumption} {a : Assumption}
    {L : Launch} {g : Nat} {t : TState} {op : Op} {result : Exec TState}
    (ha : a.localRule L g t op = some result) :
    execLocalRule (a :: A) L g t op = result := by
  simp [execLocalRule, ha]

private theorem exec_of_tau {L : Launch} {g : Nat} {b t : TState} {op : Op}
    (hc : kernel.code[b.pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (h : Tau kernel Assumptions.all L g b t) :
    execLocalA Assumptions.all L g b op = .ok t := by
  unfold Tau out at h
  cases hf : b.fault with
  | some f => simp [hf] at h
  | none =>
    simp only [hf, hc, guardHolds, hl, pure, Except.pure, ↓reduceIte] at h
    cases hx : execLocalA Assumptions.all L g b op with
    | error f => simp [hx] at h
    | ok u =>
      simp only [hx, Out.tau.injEq] at h
      rw [h]

theorem lg2_tau {L : Launch} {g : Nat} {c w : TState} {l : ℝ} (hpc : c.pc = 2562) (hl : 0 < l)
    (h : c.regs 1915 = some (.float .f32 l)) (ht : Tau kernel Assumptions.all L g c w) :
    w.pc = 2563 ∧ w.regs 1759 = some (.float .f32 (Real.logb 2 l)) ∧
      ∀ r, r ≠ 1759 → w.regs r = c.regs r := by
  have hc := (code_at% 2562)
  rw [← hpc] at hc
  have hx := exec_of_tau (g := g) (L := L) hc rfl ht
  have hem : Assumptions.emuSites.contains c.pc = false := by rw [hpc]; decide
  have hS : V5.Core.SegFreePc Assumptions.all c.pc := segFree hem
  have hr : execLocalRule Assumptions.all L g c lg2Op =
      .ok (PTX.next (setReg c 1759 (.float .f32 (Real.logb 2 l)))) := by
    have h4 : Assumptions.lg2Exact.localRule L g c lg2Op =
        some (.ok (PTX.next (setReg c 1759 (.float .f32 (Real.logb 2 l))))) := by
      have hrd : readERealOpnd c .f32 (.reg 1915) = some (.ok (l : EReal)) := by
        simp only [readERealOpnd, readReg, h]
        exact readEReal_of_valFloat valFloat_float
      simp only [Assumptions.lg2Exact, Assumptions.lg2Sites, hpc, hrd, bindRead]
      simp [hl]
      rfl
    rw [show Assumptions.all = _ from rfl]
    refine rule_cons_none ?_ (rule_cons_none ?_
      (rule_cons_none ?_ (rule_cons_some h4)))
    · exact Assumption.idealReal_localRule_none (fun f hf => by simp [FloatForm.ofOp] at hf)
    · exact Assumption.approxExact_localRule_none (fun f hf => by simp [ApproxForm.ofOp] at hf)
    · rfl
  rw [hS.exec rfl, hr] at hx
  obtain rfl := (Except.ok.inj hx).symm
  refine ⟨by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg], fun r hr => ?_⟩
  simp [PTX.next, setReg, Function.update_of_ne hr]

theorem fma_tau {L : Launch} {g : Nat} {c w : TState} {sc mr z : ℝ} (hpc : c.pc = 2563)
    (h1 : c.regs 498 = some (.float .f32 sc)) (h2 : c.regs 1914 = some (.float .f32 mr))
    (h3 : c.regs 1759 = some (.float .f32 z)) (ht : Tau kernel Assumptions.all L g c w) :
    w.pc = 2564 ∧ w.regs 524 = some (.float .f32 (sc * mr + z)) ∧
      ∀ r, r ≠ 524 → w.regs r = c.regs r := by
  have hc := (code_at% 2563)
  rw [← hpc] at hc
  have hx := exec_of_tau (g := g) (L := L) hc rfl ht
  have hem : Assumptions.emuSites.contains c.pc = false := by rw [hpc]; decide
  have hI : IdealAt Assumptions.all (.fma .f32) L g c := ideal_at (by simp [idealForms]) hem
  have operand {r : Nat} {x : ℝ} (hr : c.regs r = some (.float .f32 x)) :
      readERealOpnd c .f32 (.reg r) = some (.ok (x : EReal)) := by
    simp only [readERealOpnd, readReg, hr]
    exact readEReal_of_valFloat valFloat_float
  have hf : execIdealFloat L g c fmaOp =
      some (.ok (PTX.next (setReg c 524 (.float .f32 (sc * mr + z))))) := by
    simp [execIdealFloat, bindRead, operand h1, operand h2, operand h3,
      mulEReal, addEReal, ← EReal.coe_add, ← EReal.coe_mul, erealValue_coe]
    rfl
  rw [hI _ rfl _ hf] at hx
  obtain rfl := (Except.ok.inj hx).symm
  refine ⟨by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg], fun r hr => ?_⟩
  simp [PTX.next, setReg, Function.update_of_ne hr]

theorem selp_tau {L : Launch} {g : Nat} {c w : TState} {p : Bool} (hpc : c.pc = 2680)
    (hp : c.regs 178 = some (.pred p)) (hv : p = false → ∃ v, c.regs 524 = some v ∧ v.bytes = 4)
    (ht : Tau kernel Assumptions.all L g c w) :
    w.pc = 2681 ∧ (∀ r, r ≠ 1831 → w.regs r = c.regs r) ∧
      (p = true → w.regs 1831 = some (.bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608))))) ∧
      (p = false → ∃ v, c.regs 524 = some v ∧ w.regs 1831 = some v) := by
  have hc := (code_at% 2680)
  rw [← hpc] at hc
  have hx := exec_of_tau (g := g) (L := L) hc rfl ht
  have hem : Assumptions.emuSites.contains c.pc = false := by rw [hpc]; decide
  rw [(segFree hem).exec rfl, execLocalRule_of_none (fun a ha => Lib.intRules a ha),
    execLocal_selp (i := ⟨.selp, .int .b 32, false, [some 1831],
      [.imm (-8388608), .reg 524, .reg 178]⟩) rfl,
    execMove] at hx
  simp only [DType.width, readReg, hp, bind, Except.bind, pure, Except.pure] at hx
  cases p
  · obtain ⟨v, hv, hb⟩ := hv rfl
    simp only [Bool.false_eq_true, ↓reduceIte, readValue, readReg, hv] at hx
    simp only [pure, Except.pure, show v.bytes = 32 / 8 from hb, ↓reduceIte] at hx
    obtain rfl := (Except.ok.inj hx).symm
    refine ⟨by simp [PTX.next, setReg, hpc], fun r hr => ?_, fun h => absurd h (by simp),
      fun _ => ⟨v, hv, by simp [PTX.next, setReg]⟩⟩
    simp [PTX.next, setReg, Function.update_of_ne hr]
  · simp only [↓reduceIte, readValue, readBits] at hx
    simp only [pure, Except.pure, Value.bytes, bind, Except.bind] at hx
    simp at hx
    subst hx
    refine ⟨by simp [PTX.next, setReg, hpc], fun r hr => ?_, fun _ => by simp [PTX.next, setReg],
      fun h => absurd h (by simp)⟩
    simp [PTX.next, setReg, Function.update_of_ne hr]

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.ExitBack -/

section

public section

/-! # From the last round's barrier to pc 2562

The local steps from the barrier of pc 1012 or the arrival of pc 1013 stay in the positions
1012 to 1257 or reach pc 2560 to 2565 by the branch of pc 1050, and write none of the registers
1915 (the sum), 1914 (the maximum) and 498 (the scale). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- The positions the local steps from the last round's barrier reach. -/
@[expose] def exS : List (Nat × Nat) := [(1012, 1257), (2560, 2565)]

/-- The registers the exit keeps: the sum, the maximum, the scale. -/
@[expose] def exR : List Nat := [1915, 1914, 498]

/-- The events of the last round write none of the registers. -/
@[expose] def exEw : Bool :=
  scanCode (fun pc ins => (pc != 1012 && pc != 1013) ||
    exR.all (fun r => !(EventFrame.eventWrites ins.op).contains r)) kernel.code 0

theorem ex_fwd : fwdOk exS exR = true := by decide +kernel
theorem ex_ew : exEw = true := by decide +kernel

/-- **The sum, the maximum and the scale at pc 2562** are those before the event of pc 1012 or
1013 that came last. -/
theorem exit_regs {s t0 t : TState} {e : Event}
    (hes : EStep kernel Assumptions.all L g s e (some t0)) (hpc : s.pc = 1012 ∨ s.pc = 1013)
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t) :
    ∀ r ∈ exR, t.regs r = s.regs r := by
  obtain ⟨ins, hc, -, -⟩ := EventFrame.estep_event_source hes
  have hp := post_pc hes
  have h0 : inS exS t0.pc = true := by
    rcases hpc with h | h <;> simp only [inS, exS, List.any_cons, List.any_nil, h] at hp ⊢ <;>
      simp only [decide_eq_true_eq, Bool.or_eq_true] <;> omega
  intro r hr
  have h2 := scanCode_get ex_ew hc
  rw [Nat.zero_add] at h2
  rw [(win_keep ex_fwd ht h0).2 r hr]
  refine estep_keeps hes ins hc r ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.not_eq_true'] at h2
  rcases h2 with h | h
  · exact absurd hpc (by omega)
  · simpa using h r hr

/-- The positions from which a local run can reach pc 2562. -/
@[expose] def exB : List (Nat × Nat) := [(576, 948), (1013, 1050), (2560, 2562)]

/-- **The backward scan**: a local step into the positions starts in them. -/
@[expose] def bwdOk (B : List (Nat × Nat)) : Bool :=
  scanCode (fun pc ins => inS B pc || !((ins.guard.isSome && inS B (pc + 1)) ||
    (ins.op.isLocal && (succs pc ins.op).any (inS B)))) kernel.code 0

/-- The events whose continuation is in `exB` are inside the softmax's range. -/
@[expose] def exLo : Bool :=
  scanCode (fun pc ins => ins.op.isLocal || !(inS exB pc || inS exB (pc + 1)) ||
    (decide (574 < pc) && decide (pc < 2331))) kernel.code 0

theorem ex_bwd : bwdOk exB = true := by decide +kernel
theorem ex_lo : exLo = true := by decide +kernel
theorem ex_zero : inS exB 0 = false := by decide +kernel

theorem back_in {B} (hb : bwdOk B = true) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v) (hv : inS B v.pc = true) :
    inS B u.pc = true := by
  induction h with
  | refl => exact hv
  | @tail b c _ ht ih =>
    refine ih ?_
    by_contra hn
    obtain ⟨ins, hc, -, hk⟩ := win_cases ht
    have := scanCode_get hb hc
    rw [Nat.zero_add] at this
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | h1
    · exact hn h1
    rcases hk with ⟨hs, hp, -⟩ | ⟨hl, hp, -⟩
    · rw [hp] at hv
      simp [hs, hv] at h1
    · have hq : ∃ q ∈ succs b.pc ins.op, inS B q = true := ⟨c.pc, hp, hv⟩
      simp [hl] at h1
      obtain ⟨q, hq1, hq2⟩ := hq
      simp [h1.2 q hq1] at hq2

/-- **The last event before pc 2562 is a softmax event.** -/
theorem exit_range {s t0 t : TState} {e : Event}
    (hes : EStep kernel Assumptions.all L g s e (some t0))
    (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t) (hpc : t.pc = 2562) :
    574 < s.pc ∧ s.pc < 2331 := by
  obtain ⟨ins, hc, hnl, -⟩ := EventFrame.estep_event_source hes
  have hp := post_pc hes
  have h0 := back_in ex_bwd ht (by rw [hpc]; decide)
  have h1 := scanCode_get ex_lo hc
  rw [Nat.zero_add] at h1
  simp only [hnl, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq] at h1
  rcases h1 with h | h
  · exfalso
    rcases (by omega : t0.pc = s.pc ∨ t0.pc = s.pc + 1) with e1 | e1 <;> rw [e1] at h0 <;>
      simp_all
  · exact h

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end

/-! ## Lib.WinEvent -/

section

public section

/-! # A state entered by an event is the state after it

A state of the lane at a position that no local step reaches and only the event just before it
continues at is the state after that event, which is an event of the trace. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- No event is at `P`. -/
@[expose]
def evPre (P : Nat) : Bool := scanCode (fun pc ins => ins.op.isLocal || pc != P) kernel.code 0

/-- **The state at `P` is the state after the event before it.** -/
theorem ev_before {P} (hpr : predOk P [] = true) (hev : evPre P = true) (hP : P ≠ 0)
    {X : Execution} {c : TState} (hl : Iface.LaneState L X g c) (hpc : c.pc = P) :
    ∃ k e, (X.tr g)[k]? = some e ∧ e.pc + 1 = P ∧
      Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1)) (some c) := by
  obtain ⟨k, t0, hr, hrt⟩ := hl
  obtain ⟨k0, hk0, hr0⟩ := run_norm hr
  rcases Relation.ReflTransGen.cases_tail hrt with rfl | ⟨x, hx, ht⟩
  · cases k0 with
    | zero =>
      exfalso
      rw [List.take_zero] at hr0
      cases hr0
      simp at hpc
      omega
    | succ k =>
      obtain ⟨e, he'⟩ : ∃ e, (X.tr g)[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine ⟨k, e, he', ?_, hr0⟩
      obtain ⟨u, s, hu, hus, hes⟩ := pre_idx he' hr0
      obtain ⟨ins, hci, hnl, -⟩ := EventFrame.estep_event_source hes
      have hp := post_pc hes
      have hsp := EventFrame.estep_source_pc hes
      have hsc := scanCode_get hev hci
      rw [Nat.zero_add] at hsc
      simp only [hnl, Bool.false_or, bne_iff_ne, ne_eq] at hsc
      omega
  · have := pred_of_tau hpr ht hpc
    simp at this

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # A window that only keeps registers

The window `S` need not be closed under the local steps: states that leave it never come back
(`enterOk S 0`), and a step from a position of `S` writes none of `R` (`keepOk`). A state in the
window is then reached from the last event with the registers `R` unchanged. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

/-- **The keeping scan**: a local instruction at a position of `S` writes none of `R`. -/
@[expose] def keepOk (S : List (Nat × Nat)) (R : List Nat) : Bool :=
  scanCode (fun pc ins => !inS S pc || (!ins.op.isLocal ||
    (R.all (fun r => !(writesRegs ins.op).contains r) && !Assumptions.emuSites.contains pc)))
    kernel.code 0

theorem keep_step {S R} (hw : keepOk S R = true) {u u1 : TState}
    (ht : Tau kernel Assumptions.all L g u u1) (h : inS S u.pc = true) :
    ∀ r ∈ R, u1.regs r = u.regs r := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases ht
  have := scanCode_get hw hc
  rw [Nat.zero_add] at this
  simp only [h, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, List.all_eq_true] at this
  rcases hk with ⟨-, -, hr⟩ | ⟨hl', -, hr⟩
  · exact fun r _ => hr r
  · rcases this with hl | ⟨hR, hemu⟩
    · simp [hl'] at hl
    · exact fun r hrR => hr r (by simpa using hR r hrR) fun hq =>
        absurd (List.contains_iff_mem.mp hq) (by simpa using hemu)

/-- **A state in the window comes from a state in the window with the registers `R`.** -/
theorem win_start_keep {S R} (hf : keepOk S R = true) (hb : enterOk S 0 = true)
    (h0 : inS S 0 = false) {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v)
    (hv : inS S v.pc = true) : inS S u.pc = true ∧ ∀ r ∈ R, v.regs r = u.regs r := by
  induction h with
  | refl => exact ⟨hv, fun _ _ => rfl⟩
  | tail hab hbc ih =>
    rename_i b c
    have hb' : inS S b.pc = true := by
      by_contra hn
      have := win_back hb hbc hv (by simpa using hn)
      rw [this, h0] at hv
      cases hv
    obtain ⟨hu, hk⟩ := ih hb'
    exact ⟨hu, fun r hr => (keep_step hf hbc hb' r hr).trans (hk r hr)⟩

/-- **The last event before a state in a keeping window** (`lane_set` for `keepOk`). -/
theorem lane_set_keep {S R} (hf : keepOk S R = true) (hb : enterOk S 0 = true)
    (h0 : inS S 0 = false) {X : Execution}
    {t : TState} (hl : Iface.LaneState L X g t) (ht : inS S t.pc = true) :
    ∃ k e t0, (X.tr g)[k]? = some e ∧ Run kernel Assumptions.all L g {} ((X.tr g).take (k + 1))
      (some t0) ∧ (∃ s, EStep kernel Assumptions.all L g s e (some t0)) ∧
      e.pc ∈ entryEvents S ∧ inS S t0.pc = true ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t ∧
      ∀ r ∈ R, t.regs r = t0.regs r :=
  lane_set_gen (fun h hv => win_start_keep hf hb h0 h hv) h0 hl ht

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section

/-! # The sum register from pc 2562 to the epilogue's wait

The three local instructions from 2562 to the wait of pc 2565 do not write register 1915. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Proof

variable {L : Launch} {g : Nat}

@[expose] def emS : List (Nat × Nat) := [(2562, 2565)]

theorem em_fwd : fwdOk emS [1915] = true := by decide +kernel

/-- **A state at pc 2562 and the wait's state agree on register 1915.** -/
theorem em_keep {t s : TState} (ht : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t s)
    (hpc : t.pc = 2562) : s.regs 1915 = t.regs 1915 :=
  (win_keep em_fwd ht (by rw [hpc]; decide)).2 1915 (by simp)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

end

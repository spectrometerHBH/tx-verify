-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Correctness

public section

/-! # Self-contained 32-bit word arithmetic for `TmlFa4Fwd` (Flow-free) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX

noncomputable section

@[expose] def divOkAux (k : IType) (w : Nat) (x y : BitVec 64) : Bool :=
  match intDiv k w x y with | .ok _ => true | .error _ => false

@[expose] def divQAux (k : IType) (w : Nat) (x y : BitVec 64) : BitVec 64 :=
  match intDiv k w x y with | .ok q => intBits w q | .error _ => 0

/-! ## From Arith32.lean -/

/-- The bits a 32-bit operand reads from a register holding `.bits _ x`. -/
abbrev r32 (x : BitVec 64) : BitVec 64 := truncBits 32 x
/-- The bits of a 32-bit immediate. -/
abbrev i32 (n : Int) : BitVec 64 := truncBits 32 (BitVec.ofInt 64 n)
abbrev add32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x + r32 y)
abbrev addi (x : BitVec 64) (n : Int) : BitVec 64 := truncBits 32 (r32 x + i32 n)
abbrev sub32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x - r32 y)
abbrev mul32 (x y : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y)
abbrev mad32 (x y z : BitVec 64) : BitVec 64 := truncBits 32 (r32 x * r32 y + r32 z)
abbrev min32 (x y : BitVec 64) : BitVec 64 :=
  if compare .lt .s 32 (r32 x) (r32 y) then r32 x else r32 y
abbrev shrs (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 (toSigned 32 (r32 x) / 2 ^ min (i32 n).toNat 32))
abbrev shru (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else r32 x >>> (i32 n).toNat
abbrev shl (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (i32 n).toNat)
abbrev andi (x : BitVec 64) (n : Int) : BitVec 64 := r32 x &&& i32 n
abbrev xor32 (x y : BitVec 64) : BitVec 64 := r32 x ^^^ r32 y
abbrev not32 (x : BitVec 64) : BitVec 64 := truncBits 32 (~~~ r32 x)
/-- The population count of a 32-bit word. -/
abbrev popc (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 32).filter (r32 x).toNat.testBit).length
abbrev scmp (c : Cmp) (k : IType) (x y : BitVec 64) : Bool := compare c k 32 (r32 x) (r32 y)
abbrev scmpi (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) : Bool :=
  compare c k 32 (r32 x) (i32 n)
/-- `scmpi` in the form the code's `setp.<c>.<k> %p, %x, <immediate>` has: the walk of a segment
recomputes the comparison by Core's rule, which writes `truncBits` out, so a `scmpi` in a machine's
abbreviation and the walk's term differ only by the expansion of `r32`/`i32`. `cheapDefEq` can time
out on the `BitVec.ofInt` of a large immediate, so a role rewrites by this equation instead. -/
theorem scmpi_eq_setp (c : Cmp) (k : IType) (x : BitVec 64) (n : Int) :
    scmpi c k x n
      = compare c k 32 (truncBits 32 x) (truncBits 32 (BitVec.ofInt 64 n)) := rfl
/-- A `selp` on a predicate that holds `c`. -/
abbrev sel (c : Bool) (x y : BitVec 64) : BitVec 64 := if c = true then x else y


/-! ## From Arith32Wide.lean -/

abbrev or32 (x y : BitVec 64) : BitVec 64 := r32 x ||| r32 y
abbrev max32 (x y : BitVec 64) : BitVec 64 :=
  if PTX.compare .gt .s 32 (r32 x) (r32 y) then r32 x else r32 y
abbrev neg32 (x : BitVec 64) : BitVec 64 := truncBits 32 (-r32 x)
/-- `shl.b32` by a register. -/
abbrev shlr (x y : BitVec 64) : BitVec 64 :=
  if (r32 y).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (r32 y).toNat)
/-- `cvt.s32.s8`. -/
abbrev cvts8 (x : BitVec 64) : Value :=
  MemExt.same.extendBits 32 (cvtIntBits false .s 32 .s 8 (truncBits 8 x))
/-- The word `cvts8` writes. -/
abbrev cvts8w (x : BitVec 64) : BitVec 64 :=
  truncBits 32 (cvtIntBits false .s 32 .s 8 (truncBits 8 x))

abbrev r64 (x : BitVec 64) : BitVec 64 := truncBits 64 x
abbrev mul64 (x y : BitVec 64) : BitVec 64 := truncBits 64 (r64 x * r64 y)
abbrev add64 (x y : BitVec 64) : BitVec 64 := truncBits 64 (r64 x + r64 y)
abbrev addi64 (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 64 (r64 x + truncBits 64 (BitVec.ofInt 64 n))
abbrev shl64 (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (i32 n).toNat ≥ 64 then 0 else truncBits 64 (r64 x <<< (i32 n).toNat)
/-- `cvt.s64.s32` and `cvt.u64.u32` of a 32-bit word (Core writes the unsigned case as
`truncBits`). -/
abbrev sext (x : BitVec 64) : BitVec 64 := truncBits 64 (cvtIntBits false .s 64 .s 32 (r32 x))
abbrev zext (x : BitVec 64) : BitVec 64 := truncBits 64 (r32 x)
/-- `mul.hi.s32` by an immediate. -/
abbrev mulhi (x : BitVec 64) (n : Int) : BitVec 64 :=
  truncBits 32 (BitVec.ofInt 64 ((if (some IType.s == some IType.s) = true then
    toSigned 32 (r32 x) * toSigned 32 (i32 n) else ↑(r32 x).toNat * ↑(i32 n).toNat) / 2 ^ 32))
/-- `shr.u32` by a register. -/
abbrev shrur (x y : BitVec 64) : BitVec 64 :=
  if (r32 y).toNat ≥ 32 then 0 else r32 x >>> (r32 y).toNat
/-- `mul.wide` of kind `k` by an immediate. -/
abbrev mulWide (k : IType) (x : BitVec 64) (n : Int) : BitVec 64 :=
  if (some k == some IType.s) = true then
    truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 x) * toSigned 32 (i32 n)))
  else BitVec.ofNat 64 ((r32 x).toNat * (i32 n).toNat)
/-- `mul.wide` of kind `k` of two registers. -/
abbrev mulWideR (k : IType) (x y : BitVec 64) : BitVec 64 :=
  if (some k == some IType.s) = true then
    truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 x) * toSigned 32 (r32 y)))
  else BitVec.ofNat 64 ((r32 x).toNat * (r32 y).toNat)
/-- `div.u32` with a rule, its quotient. -/
abbrev divu (x y : BitVec 64) : BitVec 64 := divQAux .u 32 (r32 x) (r32 y)
/-- Whether `div.u32` has a rule. -/
abbrev divuOk (x y : BitVec 64) : Bool := divOkAux .u 32 (r32 x) (r32 y)

/-- 16-bit forms of the parity register: a literal, `xor` with `1`, and `cvt.u32.u16`. -/
abbrev i16 (n : Int) : BitVec 64 := truncBits 16 (BitVec.ofInt 64 n)
abbrev xor16 (x : BitVec 64) : BitVec 64 := truncBits 16 (truncBits 16 x ^^^ i16 1)
abbrev zext16 (x : BitVec 64) : BitVec 64 := truncBits 32 (truncBits 16 x)
/-- `cvt.u32.u16` of a register that already holds a 16-bit word, as Core evaluates it there (no
16-bit truncation). -/
abbrev zext16w (x : BitVec 64) : BitVec 64 := truncBits 32 x

/-- **On a 16-bit word the two forms of `cvt.u32.u16` agree.** -/
theorem zext16_eq_zext16w {x : BitVec 64} (h : x.toNat < 2 ^ 16) : zext16 x = zext16w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext16, zext16w, truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 16) (by omega), Nat.mod_eq_of_lt (a := x.toNat) h]


/-! ## From Arith32Word.lean -/


/-- A signed 32-bit division, and whether the code's `div.s32` has a rule for it (a nonzero
divisor, an exact quotient when the signs differ, no overflow). -/
@[expose] def sdiv (x y : BitVec 64) : BitVec 64 := divQAux .s 32 (r32 x) (r32 y)
@[expose] def divOk (x y : BitVec 64) : Bool := divOkAux .s 32 (r32 x) (r32 y)

/-- The floor quotient the code builds from `div.s32`. -/
abbrev fdiv (x y : BitVec 64) : BitVec 64 :=
  add32 (sdiv x y) (sel (scmp .ne .b x (mul32 y (sdiv x y)) && scmpi .lt .s (xor32 y x) 0)
    (i32 (-1)) (i32 0))

/-- A word below `2 ^ 31`. -/
abbrev W (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

theorem toNat_W {n : Nat} (h : n < 2 ^ 64) : (W n).toNat = n := by
  simp only [W, BitVec.toNat_ofNat]; omega

theorem r32_W {n : Nat} (h : n < 2 ^ 32) : r32 (W n) = W n := by
  apply BitVec.eq_of_toNat_eq
  simp only [r32, truncBits, W, BitVec.toNat_ofNat]; omega

theorem i32_W {n : Nat} (h : n < 2 ^ 31) : i32 (n : Int) = W n := by
  apply BitVec.eq_of_toNat_eq
  simp only [i32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem add32_W {a b : Nat} (h : a + b < 2 ^ 32) : add32 (W a) (W b) = W (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add]; omega

theorem addi_W {a : Nat} {n : Nat} (hn : n < 2 ^ 31) (h : a + n < 2 ^ 32) :
    addi (W a) (n : Int) = W (a + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]; omega

theorem addi31_W {a : Nat} (h : a + 31 < 2 ^ 32) : addi (W a) 31 = W (a + 31) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]; omega

theorem addi1_W {a : Nat} (h : a + 1 < 2 ^ 32) : addi (W a) 1 = W (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]; omega

theorem i32_zero : i32 0 = W 0 := rfl

/-- The signed comparison of two words below `2 ^ 31` is the comparison of their values. -/
theorem scmp_W (c : Cmp) {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp c .s (W a) (W b) = PTX.compare c .s 32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) := by
  rw [scmp, r32_W (by omega), r32_W (by omega)]

theorem toSigned_W {a : Nat} (ha : a < 2 ^ 31) : toSigned 32 (BitVec.ofNat 64 a) = a := by
  have h1 : (BitVec.ofNat 64 a).toNat = a := by simp only [BitVec.toNat_ofNat]; omega
  simp only [toSigned, h1]
  have h2 : a % 4294967296 = a := by omega
  have h3 : a < 2147483648 := by omega
  simp only [Nat.reduceSub, Nat.reducePow, h2, h3, ↓reduceIte]

theorem scmp_lt_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .lt .s (W a) (W b) = decide (a < b) := by
  rw [scmp_W _ ha hb]
  simp [PTX.compare, toSigned_W ha, toSigned_W hb]

theorem scmp_le_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .le .s (W a) (W b) = decide (a ≤ b) := by
  rw [scmp_W _ ha hb]
  simp [PTX.compare, toSigned_W ha, toSigned_W hb]

theorem scmp_gt_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .gt .s (W a) (W b) = decide (b < a) := by
  rw [scmp_W _ ha hb]
  simp [PTX.compare, toSigned_W ha, toSigned_W hb]

theorem scmp_ge_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    scmp .ge .s (W a) (W b) = decide (b ≤ a) := by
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

theorem scmp_ne_b_W {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    scmp .ne .b (W a) (W b) = decide (a ≠ b) := by
  simp only [scmp, r32_W ha, r32_W hb, PTX.compare, W, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  simp

theorem scmpi_gt_neg1_W {a : Nat} (ha : a < 2 ^ 31) : scmpi .gt .s (W a) (-1) = true := by
  have hm : toSigned 32 (i32 (-1)) = -1 := by decide
  simp only [scmpi, PTX.compare, r32_W (show a < 2 ^ 32 by omega), toSigned_W ha, hm]
  simp; omega

theorem shl8_W {a : Nat} (h : a * 256 < 2 ^ 32) : shl (W a) 8 = W (256 * a) := by
  have hi : (i32 (8 : Int)).toNat = 8 := by decide
  simp only [shl]
  rw [hi]
  split_ifs with h8
  · exact absurd h8 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, r32, W, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq]
  have ha : a < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a % 2 ^ 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ha]
  omega

theorem not32_add_W {n q : Nat} (hq : q < n) (hn : n < 2 ^ 31) :
    add32 (W n) (not32 (W q)) = W (n - 1 - q) := by
  apply BitVec.eq_of_toNat_eq
  have hq' : q < 2 ^ 32 := by omega
  simp only [add32, not32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_not]
  rw [Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  omega

theorem sdiv_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hb0 : 0 < b) :
    sdiv (W a) (W b) = W (a / b) ∧ divOk (W a) (W b) = true := by
  have hia : intOf .s 32 (r32 (W a)) = a := by
    simp only [intOf, ↓reduceIte]; rw [r32_W (by omega)]; exact toSigned_W ha
  have hib : intOf .s 32 (r32 (W b)) = b := by
    simp only [intOf, ↓reduceIte]; rw [r32_W (by omega)]; exact toSigned_W hb
  have hdiv : intDiv .s 32 (r32 (W a)) (r32 (W b)) = .ok ((a / b : Nat) : Int) := by
    have hq : (a : Int).tdiv b = ((a / b : Nat) : Int) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; norm_cast
    have hle : a / b ≤ a := Nat.div_le_self _ _
    have hab : ¬ (((a : Int).tmod b ≠ 0) ∧ (((a : Int) < 0) ≠ ((b : Int) < 0))) := by
      rintro ⟨-, h⟩
      apply h
      rw [eq_false (show ¬ ((a : Int) < 0) by omega), eq_false (show ¬ ((b : Int) < 0) by omega)]
    simp only [intDiv, hia, hib, hq, bind, Except.bind, pure, Except.pure]
    split_ifs <;> first | rfl | (exfalso; omega)
  refine ⟨?_, ?_⟩
  · simp only [sdiv, divQAux, hdiv, intBits, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hle : a / b ≤ a := Nat.div_le_self _ _
    simp only [truncBits, W, BitVec.toNat_ofNat]
    generalize a / b = q at hle ⊢
    omega
  · simp only [divOk, divOkAux, hdiv]

theorem fdiv_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hb0 : 0 < b) :
    fdiv (W a) (W b) = W (a / b) := by
  obtain ⟨hs, -⟩ := sdiv_W ha hb hb0
  have hle : a / b ≤ a := Nat.div_le_self _ _
  have hm : b * (a / b) ≤ a := Nat.mul_div_le a b
  have hx : scmpi .lt .s (xor32 (W b) (W a)) 0 = false := by
    have hx' : xor32 (W b) (W a) = W (b ^^^ a) := by
      apply BitVec.eq_of_toNat_eq
      simp only [xor32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_xor]
      rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
      have : b ^^^ a < 2 ^ 31 := Nat.xor_lt_two_pow hb ha
      omega
    have hlt : b ^^^ a < 2 ^ 31 := Nat.xor_lt_two_pow hb ha
    have h0 : toSigned 32 (i32 0) = 0 := by decide
    simp only [scmpi, PTX.compare, hx', r32_W (show b ^^^ a < 2 ^ 32 by omega), toSigned_W hlt, h0]
    simp
  simp only [fdiv, hs, hx, Bool.and_false, sel, Bool.false_eq_true, ↓reduceIte, i32_zero]
  rw [add32_W (by omega)]
  simp

theorem popc_W (x : BitVec 64) : ∃ n ≤ 32, popc x = W n := by
  refine ⟨_, ?_, rfl⟩
  calc ((List.range 32).filter (r32 x).toNat.testBit).length ≤ (List.range 32).length :=
        List.length_filter_le _ _
    _ = 32 := List.length_range


/-! ## From Arith32WordAlign.lean -/

/-- The word `x` is a multiple of `2 ^ k`. -/
@[expose] def Al (k : Nat) (x : BitVec 64) : Prop := x.toNat % 2 ^ k = 0

variable {k : Nat}

theorem al_pow_dvd (hk : k ≤ 32) : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk

theorem al_mod (hk : k ≤ 32) (a : Nat) : a % 2 ^ 32 % 2 ^ k = a % 2 ^ k :=
  Nat.mod_mod_of_dvd _ (al_pow_dvd hk)

theorem al_mod64 (hk : k ≤ 32) (a : Nat) : a % 2 ^ 64 % 2 ^ k = a % 2 ^ k :=
  Nat.mod_mod_of_dvd _ ((al_pow_dvd hk).trans (by decide))

theorem al_r32 (hk : k ≤ 32) {x : BitVec 64} (h : Al k x) : Al k (r32 x) := by
  unfold Al at *
  simp only [r32, truncBits, BitVec.toNat_ofNat, al_mod hk, al_mod64 hk]
  exact h

theorem al_add32 (hk : k ≤ 32) {x y : BitVec 64} (hx : Al k x) (hy : Al k y) :
    Al k (add32 x y) := by
  have h1 := al_r32 hk hx
  have h2 := al_r32 hk hy
  unfold Al at *
  simp only [add32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, al_mod hk,
    al_mod64 hk] at h1 h2 ⊢
  rw [Nat.add_mod]
  simp only [al_mod hk, al_mod64 hk, h1, h2, Nat.zero_add, Nat.zero_mod]

theorem al_addi (hk : k ≤ 32) {x : BitVec 64} {n : Int} (hx : Al k x) (hn : Al k (i32 n)) :
    Al k (addi x n) := by
  have h1 := al_r32 hk hx
  unfold Al at *
  simp only [addi, i32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, al_mod hk,
    al_mod64 hk] at h1 hn ⊢
  rw [Nat.add_mod]
  simp only [al_mod hk, al_mod64 hk, h1, hn, Nat.zero_add, Nat.zero_mod]

theorem al_xor32 (hk : k ≤ 32) {x y : BitVec 64} (hx : Al k x) (hy : Al k y) :
    Al k (xor32 x y) := by
  have h1 := al_r32 hk hx
  have h2 := al_r32 hk hy
  unfold Al at *
  simp only [xor32, BitVec.toNat_xor, Nat.xor_mod_two_pow, h1, h2, Nat.zero_xor]

theorem al_or {x y : BitVec 64} (hx : Al k x) (hy : Al k y) : Al k (x ||| y) := by
  unfold Al at *
  simp only [BitVec.toNat_or, Nat.or_mod_two_pow, hx, hy, Nat.zero_or]

theorem al_and_right {x y : BitVec 64} (hy : Al k y) : Al k (x &&& y) := by
  unfold Al at *
  simp only [BitVec.toNat_and, Nat.and_mod_two_pow, hy, Nat.and_zero]

theorem al_andi {x : BitVec 64} {n : Int} (hn : Al k (i32 n)) : Al k (andi x n) :=
  al_and_right hn

theorem al_sel {c : Bool} {x y : BitVec 64} (hx : Al k x) (hy : Al k y) : Al k (sel c x y) := by
  unfold sel; split <;> assumption

theorem al_shl (hk : k ≤ 32) {x : BitVec 64} {n : Int} (hn : k ≤ (i32 n).toNat) :
    Al k (shl x n) := by
  unfold Al shl
  split
  · simp
  · simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, al_mod hk, al_mod64 hk,
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hn) _)

/-- One rule of `al_tac`. -/
macro "al_step" : tactic => `(tactic| first
  | with_reducible assumption
  | (with_reducible apply al_add32 (by decide))
  | (with_reducible apply al_addi (by decide))
  | (with_reducible apply al_xor32 (by decide))
  | (with_reducible apply al_sel)
  | (with_reducible apply al_or)
  | (with_reducible apply al_andi; unfold Al; decide)
  | (with_reducible apply al_shl (by decide) (by decide))
  | (with_reducible apply al_r32 (by decide))
  | (unfold Al; decide))

/-- Close `Al k x` by the rules above; leaves are left to `decide` and the context. -/
macro "al_tac" : tactic => `(tactic| repeat al_step)


/-! ## From Arith32WordWide.lean -/


theorem max32_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    max32 (W a) (W b) = W (max a b) := by
  have hg : compare .gt .s 32 (W a) (W b) = decide (a > b) := by
    have := scmp_gt_W ha hb
    simpa [scmp, r32_W (show a < 2 ^ 32 by omega), r32_W (show b < 2 ^ 32 by omega)] using this
  simp only [max32, r32_W (show a < 2 ^ 32 by omega), r32_W (show b < 2 ^ 32 by omega), hg]
  by_cases h : a > b
  · simp only [h, decide_true, ↓reduceIte, Nat.max_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.max_eq_right (Nat.le_of_not_lt h)]

/-- **The wrapping negation of a word** is its difference from `2 ^ 32`, modulo `2 ^ 32`. -/
theorem neg32_W {a : Nat} (ha : a < 2 ^ 32) : neg32 (W a) = W ((2 ^ 32 - a) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [neg32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_neg]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]
  omega

/-- **The wrapping subtraction of two words**, modulo `2 ^ 32`. -/
theorem sub32_W_mod {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    sub32 (W a) (W b) = W ((a + 2 ^ 32 - b) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [sub32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  omega

/-- A mask that clears the low `k` bits of a 32-bit number rounds it down to a multiple of
`2 ^ k`. -/
theorem and_negpow {a k : Nat} (ha : a < 2 ^ 32) (hk : k ≤ 32) :
    a &&& (2 ^ 32 - 2 ^ k) = a - a % 2 ^ k := by
  have h1 : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hk]
  have h2 : a - a % 2 ^ k = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq]
    have := Nat.div_add_mod a (2 ^ k)
    rw [Nat.mul_comm] at this
    omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases hik : i ≥ k
  · rw [Nat.sub_add_cancel hik]
    by_cases hi : i < 32
    · simp [hik, show i - k < 32 - k by omega]
    · have : a.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hik, this]
  · simp [hik]

/-- **A word and the mask `-(2 ^ k)`** is the word rounded down to a multiple of `2 ^ k`. -/
theorem andi_W_negpow {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 32) :
    andi (W a) (-(2 ^ k : Nat) : Int) = W (a - a % 2 ^ k) := by
  have hm : (i32 (-(2 ^ k : Nat) : Int)).toNat = 2 ^ 32 - 2 ^ k := by
    have hp : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hk
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have h64 : ((-(2 ^ k : Nat) : Int) % (2 ^ 64 : Nat)).toNat = 2 ^ 64 - 2 ^ k := by
      have hp' : (2 ^ k : Nat) < 2 ^ 64 := by
        exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      generalize 2 ^ k = n at hp' hpos ⊢
      omega
    rw [h64]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    generalize 2 ^ k = n at hp hpos ⊢
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [andi, r32_W ha, BitVec.toNat_and, W, BitVec.toNat_ofNat]
  rw [hm, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), and_negpow ha hk.le]
  have : a - a % 2 ^ k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]

/-- **A ring slot's update**: `(s + 1) - ((s + 1) & -4)` is `(s + 1) % 4`. -/
theorem slot_update_W {a : Nat} (ha : a < 2 ^ 32) :
    sub32 (W a) (andi (W a) (-(2 ^ 2 : Nat) : Int)) = W (a % 4) := by
  rw [andi_W_negpow ha (by norm_num), sub32_W (Nat.sub_le _ _) ha]
  congr 1
  have : a % 2 ^ 2 ≤ a := Nat.mod_le _ _
  norm_num at this ⊢
  omega



/-! ## From Arith32Norm.lean -/


theorem i32_toNat_int {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) : (i32 n).toNat = n.toNat := by
  simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

/-- An immediate below `2 ^ 31` is the word of its number. -/
theorem i32_int {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) : i32 n = W n.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [i32_toNat_int h0 hn, toNat_W (by omega)]

theorem addi_int {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) (h : a + n.toNat < 2 ^ 32) :
    addi (W a) n = W (a + n.toNat) := by
  have := addi_W (a := a) (n := n.toNat) (by omega) h
  rwa [show ((n.toNat : Nat) : Int) = n by omega] at this

theorem shrs_int {a : Nat} {n : Int} (ha : a < 2 ^ 31) (h0 : 0 ≤ n) (hn : n < 32) :
    shrs (W a) n = W (a / 2 ^ n.toNat) := by
  have := toNat_shrs_W ha (k := n.toNat) (by omega)
  rwa [show ((n.toNat : Nat) : Int) = n by omega] at this

theorem shru_int {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 32) :
    shru (W a) n = W (a / 2 ^ n.toNat) := by
  have hi : (i32 n).toNat = n.toNat := i32_toNat_int h0 (by omega)
  simp only [shru, hi, show ¬ n.toNat ≥ 32 by omega, ↓reduceIte, r32_W ha]
  apply BitVec.eq_of_toNat_eq
  have hlt : a / 2 ^ n.toNat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    toNat_W (show a < 2 ^ 64 by omega), toNat_W hlt]

theorem scmpi_eq_b_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .eq .b (W a) n = decide (a = n.toNat) := by
  simp only [scmpi, PTX.compare, r32_W ha, i32_toNat_int h0 hn, toNat_W (show a < 2 ^ 64 by omega)]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

theorem scmpi_ne_b_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .ne .b (W a) n = decide (a ≠ n.toNat) := by
  simp only [scmpi, PTX.compare, r32_W ha, i32_toNat_int h0 hn, toNat_W (show a < 2 ^ 64 by omega)]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

theorem scmpi_lt_u_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .lt .u (W a) n = decide (a < n.toNat) := by
  simp only [scmpi, PTX.compare, r32_W ha, i32_toNat_int h0 hn, toNat_W (show a < 2 ^ 64 by omega)]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

theorem scmpi_le_u_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .le .u (W a) n = decide (a ≤ n.toNat) := by
  simp only [scmpi, PTX.compare, r32_W ha, i32_toNat_int h0 hn, toNat_W (show a < 2 ^ 64 by omega)]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

theorem scmpi_gt_u_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .gt .u (W a) n = decide (n.toNat < a) := by
  simp only [scmpi, PTX.compare, r32_W ha, i32_toNat_int h0 hn, toNat_W (show a < 2 ^ 64 by omega)]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

theorem scmpi_ge_u_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi .ge .u (W a) n = decide (n.toNat ≤ a) := by
  simp only [scmpi, PTX.compare, r32_W ha, i32_toNat_int h0 hn, toNat_W (show a < 2 ^ 64 by omega)]
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

/-- A signed comparison with a nonnegative immediate is the comparison with its word. -/
theorem scmpi_s_W (c : Cmp) {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .s (W a) n = scmp c .s (W a) (W n.toNat) := by
  simp only [scmpi, scmp, i32_int h0 hn, r32_W (show n.toNat < 2 ^ 32 by omega)]

theorem scmp_eq_b_W {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    scmp .eq .b (W a) (W b) = decide (a = b) := by
  simp only [scmp, r32_W ha, r32_W hb, PTX.compare, W, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  simp

/-- `w32_norm [lemmas] at loc`: rewrite the code's 32-bit operations on small words to the words
of their numbers (additions, subtractions, products, `mad`, the minimum, shifts, comparisons with
words and immediates), with the extra `lemmas`, discharging every bound by `omega` from the
context. -/
syntax "w32_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| w32_norm $[$loc]?) => `(tactic| w32_norm [] $[$loc]?)
  | `(tactic| w32_norm [$ls,*] $[$loc]?) => `(tactic|
      simp (disch := omega) only [PTX.Flow.Arith32.add32_W, PTX.Flow.Arith32.addi_W,
        PTX.Flow.Arith32.addi_int, PTX.Flow.Arith32.sub32_W,
        PTX.Flow.Arith32.mul32_W, PTX.Flow.Arith32.mad32_W, PTX.Flow.Arith32.min32_W,
        PTX.Flow.Arith32.shrs_int, PTX.Flow.Arith32.shru_int, PTX.Flow.Arith32.shl8_W,
        PTX.Flow.Arith32.not32_add_W, PTX.Flow.Arith32.scmpi_s_W,
        PTX.Flow.Arith32.scmp_lt_W, PTX.Flow.Arith32.scmp_le_W, PTX.Flow.Arith32.scmp_gt_W,
        PTX.Flow.Arith32.scmp_ge_W, PTX.Flow.Arith32.scmp_ne_b_W, PTX.Flow.Arith32.scmp_eq_b_W,
        PTX.Flow.Arith32.scmpi_eq_b_W, PTX.Flow.Arith32.scmpi_ne_b_W,
        PTX.Flow.Arith32.scmpi_lt_u_W, PTX.Flow.Arith32.scmpi_le_u_W,
        PTX.Flow.Arith32.scmpi_gt_u_W, PTX.Flow.Arith32.scmpi_ge_u_W,
        PTX.Flow.Arith32.scmpi_gt_neg1_W, PTX.Flow.Arith32.i32_int, PTX.Flow.Arith32.r32_W,
        PTX.Flow.Arith32.toNat_W, Int.reduceToNat, Int.toNat_natCast, Nat.reducePow,
        Nat.reduceDiv, Nat.div_eq_of_lt, Nat.zero_div, Nat.add_zero, Nat.zero_add,
        Bool.true_and, Bool.and_true, $ls,*] $[$loc]?)



/-! ## From Arith32WordW.lean -/


/-- `and.b32` with `-2^k` clears the low `k` bits. -/
theorem andi_W_neg {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 32) :
    andi (W a) (-(2 ^ k : Int)) = W (a - a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hi : (i32 (-(2 ^ k : Int))).toNat = 2 ^ 32 - 2 ^ k := by
    have hc : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by push_cast; rfl
    rw [hc]
    generalize 2 ^ k = n at hp h1
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hm : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk.le]
  simp only [andi, BitVec.toNat_and, r32_W ha, hi, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show a - a % 2 ^ k < 2 ^ 64 by omega)]
  rw [hm, ← Nat.shiftLeft_eq, Nat.and_comm]
  have key : ∀ x y : Nat, (x <<< k) &&& y = ((x &&& (y >>> k)) <<< k) := by
    intro x y
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : k ≤ i
    · simp [hi, Nat.add_sub_cancel' hi]
    · simp [hi]
  rw [key, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hk.le]; exact ha))]
  have := Nat.div_add_mod a (2 ^ k)
  rw [Nat.mul_comm] at this
  omega

theorem andi_W_neg64 {a : Nat} (ha : a < 2 ^ 32) : andi (W a) (-64) = W (a - a % 64) :=
  andi_W_neg (k := 6) ha (by norm_num)

theorem andi_W_neg4 {a : Nat} (ha : a < 2 ^ 32) : andi (W a) (-4) = W (a - a % 4) :=
  andi_W_neg (k := 2) ha (by norm_num)

/-- The 32-bit additions and subtractions, wrapping. -/
theorem add32_Wm {a b : Nat} : add32 (W a) (W b) = W ((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add]; omega

theorem sub32_Wm {a b : Nat} :
    sub32 (W a) (W b) = W ((a % 2 ^ 32 + (2 ^ 32 - b % 2 ^ 32)) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [sub32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub]; omega

theorem addi_Wm {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    addi (W a) n = W ((a % 2 ^ 32 + n.toNat) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]; omega

/-- A 64-bit addition of a nonnegative immediate. -/
theorem addi64_eq (x : BitVec 64) {n : Int} (h : 0 ≤ n) : addi64 x n = x + W n.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-! ### 64-bit and wide forms on small numbers -/

theorem add64_W {a b : Nat} : add64 (W a) (W b) = W (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [add64, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add]; omega

theorem shl64_2_W {a : Nat} : shl64 (W a) 2 = W (4 * a) := by
  have hi : (i32 (2 : Int)).toNat = 2 := by decide
  simp only [shl64, hi, show ¬ 2 ≥ 64 by omega, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, r64, W, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem sext_W {a : Nat} (h : a < 2 ^ 31) : sext (W a) = W a := by
  apply BitVec.eq_of_toNat_eq
  have h1 : toSigned 32 (r32 (W a)) = a := by rw [r32_W (by omega)]; exact toSigned_W h
  simp only [sext, cvtIntBits, intBits, intSat, intOf, Bool.not_false, ↓reduceIte]
  rw [h1]
  simp only [truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem mulWide_u_W {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    mulWide .u (W a) n = W (a * n.toNat) := by
  have hi : (i32 n).toNat = n.toNat := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [mulWide, hi, r32_W ha, toNat_W (show a < 2 ^ 64 by omega)]
  rfl

theorem mulWideR_s_W {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    mulWideR .s (W a) (W b) = W (a * b) := by
  have h1 : toSigned 32 (r32 (W a)) = a := by rw [r32_W (by omega)]; exact toSigned_W ha
  have h2 : toSigned 32 (r32 (W b)) = b := by rw [r32_W (by omega)]; exact toSigned_W hb
  have hab : a * b < 2 ^ 62 := by
    calc a * b < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 62 := by norm_num
  simp only [mulWideR, h1, h2, beq_self_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  push_cast; omega

/-- Every 64-bit word is the word of its number. -/
theorem eq_W (x : BitVec 64) : x = W x.toNat := by simp [W]

/-- `and.b32` with `2^k - 1` keeps the low `k` bits. -/
theorem andi_W_low {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 31) :
    andi (W a) ((2 ^ k - 1 : Nat) : Int) = W (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ k < 2 ^ 31 := Nat.pow_lt_pow_right (by norm_num) hk
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hi : (i32 ((2 ^ k - 1 : Nat) : Int)).toNat = 2 ^ k - 1 := by
    generalize 2 ^ k = n at hp h1
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [andi, BitVec.toNat_and, r32_W ha, hi, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show a % 2 ^ k < 2 ^ 64 by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem andi_W_31 {a : Nat} (ha : a < 2 ^ 32) : andi (W a) 31 = W (a % 32) :=
  andi_W_low (k := 5) ha (by norm_num)

/-- `shl.b32` by an immediate below 32, without overflow. -/
theorem shl_W {a k : Nat} (hk : k < 32) (h : a * 2 ^ k < 2 ^ 32) :
    shl (W a) (k : Int) = W (a * 2 ^ k) := by
  have hi : (i32 (k : Int)).toNat = k := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  have ha : a < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a Nat.one_le_two_pow) h
  simp only [shl, hi, show ¬ k ≥ 32 by omega, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, r32, W, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a % 2 ^ 32 < 2 ^ 64 by
    omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show a * 2 ^ k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show a * 2 ^ k < 2 ^ 64 by omega)]

theorem shl1_W {a : Nat} (h : a * 2 < 2 ^ 32) : shl (W a) 1 = W (a * 2) := shl_W (k := 1) (by
  norm_num) h

/-- `or.b32` of a word below 64 with 64. -/
theorem or32_W_64 {a : Nat} (ha : a < 64) : or32 (W a) (W 64) = W (a + 64) := by
  apply BitVec.eq_of_toNat_eq
  have h : ∀ x < 64, x ||| 64 = x + 64 := by decide
  simp only [or32, BitVec.toNat_or, r32_W (show a < 2 ^ 32 by omega), r32_W (show 64 < 2 ^ 32 by
    omega), toNat_W (show a < 2 ^ 64 by omega), toNat_W (show (64 : Nat) < 2 ^ 64 by omega),
    toNat_W (show a + 64 < 2 ^ 64 by omega), h a ha]

/-- `w32k_norm [lemmas] at loc`: `w32_norm` with this file's forms. -/
syntax "w32k_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| w32k_norm $[$loc]?) => `(tactic| w32k_norm [] $[$loc]?)
  | `(tactic| w32k_norm [$ls,*] $[$loc]?) => `(tactic|
      w32_norm [PTX.Flow.Arith32.andi_W_neg64, PTX.Flow.Arith32.andi_W_neg4,
        PTX.Flow.Arith32.max32_W, PTX.Flow.Arith32.neg32_W, $ls,*] $[$loc]?)

/-- Close an equation of words by `w32k_norm`, then by the equation of their numbers. -/
macro "w32k_close" : tactic => `(tactic| first
  | (w32k_norm; done)
  | (w32k_norm; congr 1 <;> omega)
  | (congr 1 <;> omega))



/-! ## From Arith32Interval.lean -/

/-- The word `x` lies in `[lo, hi]`. -/
@[expose] def Iv (lo hi : Nat) (x : BitVec 64) : Prop := lo ≤ x.toNat ∧ x.toNat ≤ hi

/-! ### Bitwise facts on naturals -/

theorem nat_xor_add_and (x y : Nat) : (x ^^^ y) + 2 * (x &&& y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h1 := ih (x / 2) (Nat.div_lt_self hx (by decide)) (y / 2)
      have hx2 := Nat.div_add_mod x 2
      have hy2 := Nat.div_add_mod y 2
      have hxor : x ^^^ y = 2 * (x / 2 ^^^ y / 2) + (x ^^^ y) % 2 := by
        rw [← Nat.xor_div_two]; exact (Nat.div_add_mod _ 2).symm
      have hand : x &&& y = 2 * (x / 2 &&& y / 2) + (x &&& y) % 2 := by
        rw [← Nat.and_div_two]; exact (Nat.div_add_mod _ 2).symm
      have ha : (x &&& y) % 2 = (x % 2) &&& (y % 2) := Nat.and_mod_two_pow (n := 1)
      have hb : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := Nat.xor_mod_two_pow (n := 1)
      have key : (x % 2 ^^^ y % 2) + 2 * (x % 2 &&& y % 2) = x % 2 + y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> rw [h, h'] <;> rfl
      rw [hxor, hand, ha, hb]
      omega

theorem nat_or_add_and (x y : Nat) : (x ||| y) + (x &&& y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h1 := ih (x / 2) (Nat.div_lt_self hx (by decide)) (y / 2)
      have hx2 := Nat.div_add_mod x 2
      have hy2 := Nat.div_add_mod y 2
      have hor : x ||| y = 2 * (x / 2 ||| y / 2) + (x ||| y) % 2 := by
        rw [← Nat.or_div_two]; exact (Nat.div_add_mod _ 2).symm
      have hand : x &&& y = 2 * (x / 2 &&& y / 2) + (x &&& y) % 2 := by
        rw [← Nat.and_div_two]; exact (Nat.div_add_mod _ 2).symm
      have ha : (x &&& y) % 2 = (x % 2) &&& (y % 2) := Nat.and_mod_two_pow (n := 1)
      have hb : (x ||| y) % 2 = (x % 2) ||| (y % 2) := Nat.or_mod_two_pow (n := 1)
      have key : (x % 2 ||| y % 2) + (x % 2 &&& y % 2) = x % 2 + y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> rw [h, h'] <;> rfl
      rw [hor, hand, ha, hb]
      omega

/-! ### The rules -/

variable {a b c d : Nat} {x y : BitVec 64}

theorem iv_mono {a' b' : Nat} (ha : a' ≤ a) (hb : b ≤ b') (h : Iv a b x) : Iv a' b' x :=
  ⟨ha.trans h.1, h.2.trans hb⟩

theorem iv_lit (n : Nat) (h : n < 2 ^ 64) : Iv n n (BitVec.ofNat 64 n) := by
  unfold Iv; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; omega

theorem toNat_r32 (x : BitVec 64) : (r32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [r32, truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem iv_r32 (h : Iv a b x) (hb : b < 2 ^ 32) : Iv a b (r32 x) := by
  unfold Iv at *; rw [toNat_r32, Nat.mod_eq_of_lt (by omega)]; exact h

theorem toNat_i32 (n : Nat) (h : n < 2 ^ 32) : (i32 n).toNat = n := by
  simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 : ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat = n := by omega
  rw [h1]; omega

theorem iv_i32 (n : Nat) (h : n < 2 ^ 32) : Iv n n (i32 n) := by
  unfold Iv; rw [toNat_i32 n h]; omega

theorem toNat_tb_add (u v : BitVec 64) :
    (truncBits 32 (u + v)).toNat = (u.toNat + v.toNat) % 2 ^ 64 % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem iv_add32 (hx : Iv a b x) (hy : Iv c d y) (h : b + d < 2 ^ 32) :
    Iv (a + c) (b + d) (add32 x y) := by
  unfold Iv at *
  show a + c ≤ (truncBits 32 (r32 x + r32 y)).toNat ∧ (truncBits 32 (r32 x + r32 y)).toNat ≤ b + d
  rw [toNat_tb_add, toNat_r32, toNat_r32, Nat.mod_eq_of_lt (a := x.toNat) (by omega),
    Nat.mod_eq_of_lt (a := y.toNat) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem iv_addi (hx : Iv a b x) (n : Nat) (h : b + n < 2 ^ 32) :
    Iv (a + n) (b + n) (addi x n) := by
  have hn := toNat_i32 n (by omega)
  unfold Iv at *
  show a + n ≤ (truncBits 32 (r32 x + i32 n)).toNat ∧ (truncBits 32 (r32 x + i32 n)).toNat ≤ b + n
  rw [toNat_tb_add, toNat_r32, hn, Nat.mod_eq_of_lt (a := x.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem iv_addi_neg (hx : Iv a b x) (n : Nat) (hn : n ≤ a) (h : b < 2 ^ 32) :
    Iv (a - n) (b - n) (addi x (-(n : Int))) := by
  unfold Iv at *
  have hi : (i32 (-(n : Int))).toNat = (2 ^ 32 - n) % 2 ^ 32 := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : (-(n : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - n := by omega
      rw [h1]; omega
  show a - n ≤ (truncBits 32 (r32 x + i32 (-(n : Int)))).toNat ∧
    (truncBits 32 (r32 x + i32 (-(n : Int)))).toNat ≤ b - n
  rw [toNat_tb_add, toNat_r32, hi, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
  omega

theorem iv_sel {cnd : Bool} (h1 : Iv a b x) (h2 : Iv a b y) : Iv a b (sel cnd x y) := by
  unfold sel; split <;> assumption

theorem iv_andi (n : Nat) (h : n < 2 ^ 32) : Iv 0 n (andi x n) := by
  unfold Iv
  simp only [andi, BitVec.toNat_and, toNat_i32 n h]
  exact ⟨Nat.zero_le _, Nat.and_le_right⟩

theorem iv_or (hx : Iv a b x) (hy : Iv c d y) : Iv a (b + d) (x ||| y) := by
  unfold Iv at *
  have := nat_or_add_and x.toNat y.toNat
  simp only [BitVec.toNat_or]
  exact ⟨hx.1.trans Nat.left_le_or, by omega⟩

theorem toNat_tb_shl (u : BitVec 64) (k : Nat) :
    (truncBits 32 (u <<< k)).toNat = u.toNat * 2 ^ k % 2 ^ 64 % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem iv_shl (hx : Iv a b x) (k : Nat) (hk : k < 32) (h : b * 2 ^ k < 2 ^ 32) :
    Iv (a * 2 ^ k) (b * 2 ^ k) (shl x k) := by
  have hb : b < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) h
  have hik := toNat_i32 k (by omega)
  unfold Iv at *
  have he : shl x k = truncBits 32 (r32 x <<< k) := by
    show (if (i32 k).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (i32 k).toNat)) = _
    simp only [hik, show ¬ k ≥ 32 by omega, ↓reduceIte]
  rw [he, toNat_tb_shl, toNat_r32, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
  have h1 : x.toNat * 2 ^ k ≤ b * 2 ^ k := Nat.mul_le_mul_right _ hx.2
  have h2 : a * 2 ^ k ≤ x.toNat * 2 ^ k := Nat.mul_le_mul_right _ hx.1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem iv_shru (hx : Iv a b x) (k : Nat) (hk : k < 32) (hb : b < 2 ^ 32) :
    Iv (a / 2 ^ k) (b / 2 ^ k) (shru x k) := by
  have hik := toNat_i32 k (by omega)
  unfold Iv at *
  have he : shru x k = r32 x >>> k := by
    show (if (i32 k).toNat ≥ 32 then 0 else r32 x >>> (i32 k).toNat) = _
    simp only [hik, show ¬ k ≥ 32 by omega, ↓reduceIte]
  have hs : (r32 x >>> k).toNat = (r32 x).toNat / 2 ^ k := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [he, hs, toNat_r32, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
  exact ⟨Nat.div_le_div_right hx.1, Nat.div_le_div_right hx.2⟩

/-- **An exclusive or with a word at most `m` moves a word by at most `m`.** -/
theorem iv_xor32 {m : Nat} (hy : Iv 0 m y) (hx : Iv a b x) (hm : m < 2 ^ 32)
    (hb : b < 2 ^ 32) : Iv (a - m) (b + m) (xor32 y x) := by
  unfold Iv at *
  have := nat_xor_add_and y.toNat x.toNat
  have hand : y.toNat &&& x.toNat ≤ y.toNat := Nat.and_le_left
  simp only [xor32, BitVec.toNat_xor, toNat_r32]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
  omega

/-- **The swizzle of a shared address moves it by at most 112.** -/
theorem iv_swz (hx : Iv a b x) (hb : b < 2 ^ 32) :
    Iv (a - 112) (b + 112) (xor32 (andi (shru x 3) 112) x) :=
  iv_xor32 (iv_andi 112 (by decide)) hx (by decide) hb

/-- `add32 x (sel c y z)` is the choice of the two sums. -/
theorem add32_sel {cnd : Bool} : add32 x (sel cnd y z) = sel cnd (add32 x y) (add32 x z) := by
  unfold sel; split <;> rfl

/-- The sum of a word and a negative immediate word. -/
theorem iv_add32_neg (hx : Iv a b x) (n : Nat) (hn : n ≤ a) (h : b < 2 ^ 32) :
    Iv (a - n) (b - n) (add32 x (i32 (-(n : Int)))) := by
  have hr : r32 (i32 (-(n : Int))) = i32 (-(n : Int)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_r32]
    simp only [i32, truncBits, BitVec.toNat_ofNat]
    omega
  show Iv _ _ (truncBits 32 (r32 x + r32 (i32 (-(n : Int)))))
  rw [hr]
  exact iv_addi_neg hx n hn h

/-- **A signed step**: the word plus or minus `n` (a choice of the immediates `n` and `-n`) lies in
`[lo, hi]` when the word lies `n` inside it. The backward form, for a closure that states the
interval of the result and asks the operand's. -/
theorem iv_pm {lo hi : Nat} {cnd : Bool} (n : Int) (hn : 0 ≤ n)
    (hx : Iv (lo + n.toNat) (hi - n.toNat) x) (hh : n.toNat ≤ hi) (h : hi < 2 ^ 32) :
    Iv lo hi (add32 x (sel cnd (i32 n) (i32 (-n)))) := by
  have e1 : n = ((n.toNat : Nat) : Int) := (Int.toNat_of_nonneg hn).symm
  rw [add32_sel]
  refine iv_sel ?_ ?_
  · have := iv_add32 hx (iv_i32 n.toNat (by omega)) (by omega)
    rw [← e1] at this
    exact iv_mono (by omega) (by omega) this
  · have := iv_add32_neg hx n.toNat (by omega) (by omega)
    rw [← e1] at this
    exact iv_mono (by omega) (by omega) this

/-- **A shared effective address that does not wrap** is the register's word plus the offset. -/
theorem eff_shared {off : Nat} (h : x.toNat + off < 2 ^ 32) :
    (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 (off : Int))).toNat = x.toNat + off := by
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  have h1 : ((off : Int) % ((2 ^ 64 : Nat) : Int)).toNat = off := by omega
  rw [h1, Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
  omega

/-- `eff_shared` for a nonnegative integer offset, as the instruction states it. -/
theorem eff_sharedI {off : Int} (h0 : 0 ≤ off) (h : x.toNat + off.toNat < 2 ^ 32) :
    (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat = x.toNat + off.toNat := by
  have e1 : off = ((off.toNat : Nat) : Int) := (Int.toNat_of_nonneg h0).symm
  rw [e1, eff_shared h, Int.toNat_natCast]

/-- **The bounds of a shared effective address** plus an element offset, from the interval of
the register's word. -/
theorem eff_le {lo hi A B s : Nat} {off : Int} (hx : Iv lo hi x) (h0 : 0 ≤ off)
    (hh : hi + off.toNat < 2 ^ 32) (hlo : A ≤ lo) (hhi : hi + off.toNat + s ≤ B) :
    A ≤ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat + s ∧
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat + s ≤ B := by
  unfold Iv at hx
  rw [eff_sharedI h0 (by omega)]
  omega


/-! ## From Arith32LineWord.lean -/

/-- The word `x` is the address of column `(i mod 8) xor k` of the line at `a`. -/
@[expose] def Col (a i k : Nat) (x : BitVec 64) : Prop := x.toNat = a + 16 * ((i % 8) ^^^ k)

theorem col_xor_lt : ∀ a < 8, ∀ b < 8, a ^^^ b < 8 := by decide

theorem Col.bounds {a i k : Nat} {x : BitVec 64} (h : Col a i k x) (hk : k < 8) :
    a ≤ x.toNat ∧ x.toNat + 16 ≤ a + 128 := by
  have := col_xor_lt (i % 8) (by omega) k hk
  unfold Col at h
  omega

theorem and_112 (n : Nat) : 16 * n &&& 112 = 16 * (n % 8) := by
  have h := Nat.shiftLeft_and_distrib (a := n) (b := 7) (i := 4)
  rw [show (7 : Nat) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod] at h
  simp only [Nat.shiftLeft_eq] at h
  norm_num at h
  rw [Nat.mul_comm 16 n, ← h, Nat.mul_comm]

theorem xor_line {M n : Nat} (hM : M < 128) : M ^^^ 128 * n = 128 * n + M := by
  have h1 : (M ^^^ 128 * n) / 128 = n := by
    rw [show (128 : Nat) = 2 ^ 7 by norm_num, Nat.xor_div_two_pow, Nat.div_eq_of_lt (by omega),
      Nat.zero_xor]
    omega
  have h2 : (M ^^^ 128 * n) % 128 = M := by
    have h := @Nat.xor_mod_two_pow M (128 * n) 7
    norm_num at h
    rw [h, Nat.mod_eq_of_lt hM]
  omega

theorem toNat_i32_neg {n : Nat} (hn : 0 < n) (h : n < 2 ^ 31) :
    (i32 (-(n : Int))).toNat = 2 ^ 32 - n := by
  simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- **The swizzle of the address of line `n`** (counted from a 1024-aligned base) is the address
of its column `n mod 8`. -/
theorem col_swz {x : BitVec 64} {n i : Nat} (hx : x.toNat = 128 * n) (hn : 128 * n < 2 ^ 32)
    (hi : n % 8 = i % 8) : Col (128 * n) i 0 (xor32 (andi (shru x 3) 112) x) := by
  have h112 := toNat_i32 112 (by omega)
  have hs : (shru x 3).toNat = 16 * n := by
    have h := iv_shru (x := x) (a := 128 * n) (b := 128 * n) ⟨hx.ge, hx.le⟩ 3 (by decide) hn
    unfold Iv at h
    norm_num at h
    omega
  have ha : (andi (shru x 3) 112).toNat = 16 * (n % 8) := by
    simp only [andi, BitVec.toNat_and, Nat.cast_ofNat] at h112 ⊢
    rw [h112, toNat_r32, hs, Nat.mod_eq_of_lt (by omega), and_112]
  unfold Col
  simp only [xor32, BitVec.toNat_xor, toNat_r32, ha, hx]
  rw [Nat.mod_eq_of_lt (a := 16 * (n % 8)) (by omega), Nat.mod_eq_of_lt hn,
    xor_line (by omega), Nat.xor_zero, hi]

theorem col_flip : ∀ a : Fin 8, ∀ k : Fin 8, ∀ s : Fin 3, k.val / 2 ^ s.val % 2 = 0 →
    (a.val / 2 ^ s.val % 2 = 0 → a.val ^^^ (k.val ^^^ 2 ^ s.val) =
      (a.val ^^^ k.val) + 2 ^ s.val ∧
      (a.val ^^^ k.val) + 2 ^ s.val < 8) ∧
    (a.val / 2 ^ s.val % 2 = 1 → (a.val ^^^ (k.val ^^^ 2 ^ s.val)) + 2 ^ s.val =
      a.val ^^^ k.val) := by
  decide

/-- **A signed move by `16 · 2 ^ s`, chosen by bit `s` of `i`, flips bit `s` of the column.** -/
theorem col_move {a i k s : Nat} {x : BitVec 64} {c : Bool} (h : Col a i k x)
    (hk : k < 8) (hs : s < 3) (hb : k / 2 ^ s % 2 = 0) (ha : a + 128 < 2 ^ 32)
    (hc : c = decide (i / 2 ^ s % 2 = 0)) :
    Col a i (k ^^^ 2 ^ s) (add32 x
      (sel c (i32 ((16 * 2 ^ s : Nat) : Int)) (i32 (-((16 * 2 ^ s : Nat) : Int))))) := by
  obtain ⟨e1, e2⟩ := col_flip ⟨i % 8, by omega⟩ ⟨k, hk⟩ ⟨s, hs⟩ hb
  simp only at e1 e2
  have h3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have hbit : i % 8 / 2 ^ s % 2 = i / 2 ^ s % 2 := by
    rcases h3 with rfl | rfl | rfl <;> norm_num <;> omega
  rw [hbit] at e1 e2
  have hlt := col_xor_lt (i % 8) (by omega) k hk
  have h16 : 16 * 2 ^ s ≤ 64 := by rcases h3 with rfl | rfl | rfl <;> norm_num
  have h16' : 0 < 16 * 2 ^ s := Nat.mul_pos (by decide) (Nat.two_pow_pos s)
  unfold Col at h ⊢
  subst hc
  by_cases hi : i / 2 ^ s % 2 = 0
  · obtain ⟨e, e'⟩ := e1 hi
    have hp := iv_add32 (x := x) (a := x.toNat) (b := x.toNat) ⟨le_rfl, le_rfl⟩
      (iv_i32 (16 * 2 ^ s) (by omega)) (by omega)
    unfold Iv at hp
    simp only [hi, decide_true, sel, ↓reduceIte]
    omega
  · have e := e2 (by omega)
    have hge : 16 * 2 ^ s ≤ x.toNat := by omega
    have hp := iv_add32_neg (x := x) (a := x.toNat) (b := x.toNat) ⟨le_rfl, le_rfl⟩ (16 * 2 ^ s)
      hge (by omega)
    unfold Iv at hp
    simp only [hi, decide_false, sel, Bool.false_eq_true, ↓reduceIte]
    omega

theorem tr32 (z : BitVec 64) : (truncBits 32 z).toNat = z.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

theorem xor16_table : ∀ a < 8, ∀ b < 8, (a * 16) ^^^ (b * 16) ≤ 112 ∧
    ((a * 16) ^^^ (b * 16)) % 16 = 0 := by decide

/-- **The swizzle keeps a 16-byte-aligned word in its 128-byte line, 16-byte aligned, at most
112 bytes into the line.** -/
theorem swz_line (x : BitVec 64) (h16 : x.toNat % 16 = 0) (hx : x.toNat < 2 ^ 32) :
    (xor32 (andi (shru x 3) 112) x).toNat / 128 = x.toNat / 128 ∧
      (xor32 (andi (shru x 3) 112) x).toNat % 128 ≤ 112 ∧
      (xor32 (andi (shru x 3) 112) x).toNat % 16 = 0 := by
  have hi : (i32 112).toNat = 112 := by
    simp only [i32, tr32, BitVec.toNat_ofInt]; norm_num
  simp only [xor32, andi, r32, tr32, BitVec.toNat_xor, BitVec.toNat_and, hi]
  rw [Nat.mod_eq_of_lt hx]
  generalize (shru x 3).toNat = A
  have hM : (A % 2 ^ 32 &&& 112) % 2 ^ 32 = A % 2 ^ 32 &&& 112 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (by norm_num))
  rw [hM]
  generalize hMd : A % 2 ^ 32 &&& 112 = M
  have hM1 : M ≤ 112 := hMd ▸ Nat.and_le_right
  have hM2 : M % 16 = 0 := by
    rw [← hMd, show (16 : Nat) = 2 ^ 4 by norm_num, Nat.and_mod_two_pow]
    simp
  generalize hX : x.toNat = X at *
  refine ⟨?_, ?_⟩
  · rw [show (128 : Nat) = 2 ^ 7 by norm_num, Nat.xor_div_two_pow,
      Nat.div_eq_of_lt (show M < 2 ^ 7 by omega), Nat.zero_xor]
  have hmod : (M ^^^ X) % 128 = M ^^^ (X % 128) := by
    rw [show (128 : Nat) = 2 ^ 7 by norm_num, Nat.xor_mod_two_pow,
      Nat.mod_eq_of_lt (show M < 2 ^ 7 by omega)]
  have e1 : M = M / 16 * 16 := by omega
  have e2 : X % 128 = X % 128 / 16 * 16 := by omega
  have ht := xor16_table (M / 16) (by omega) (X % 128 / 16) (by omega)
  rw [← e1, ← e2] at ht
  refine ⟨by rw [hmod]; exact ht.1, ?_⟩
  have : (M ^^^ X) % 16 = (M ^^^ X) % 128 % 16 := by omega
  rw [this, hmod, ht.2]

theorem and_112_div (A : Nat) : A &&& 112 = 16 * (A / 16 % 8) := by
  have h1 : (A &&& 112) % 16 = 0 := by
    rw [show (16 : Nat) = 2 ^ 4 by norm_num, Nat.and_mod_two_pow]
    simp
  have h2 : (A &&& 112) / 16 = A / 16 % 8 := by
    rw [show (16 : Nat) = 2 ^ 4 by norm_num, Nat.and_div_two_pow,
      show (112 : Nat) / 2 ^ 4 = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem xor_col : ∀ a < 8, ∀ c < 8, (16 * a) ^^^ (16 * c) = 16 * (c ^^^ a) := by decide

/-- **The swizzle of the address of column `c` of line `n`** is the address of column
`c xor (n mod 8)` of the line. -/
theorem swz_val {x : BitVec 64} {n c : Nat} (hx : x.toNat = 128 * n + 16 * c) (hc : c < 8)
    (hn : 128 * n + 128 < 2 ^ 32) :
    (xor32 (andi (shru x 3) 112) x).toNat = 128 * n + 16 * (c ^^^ (n % 8)) := by
  obtain ⟨e1, -, -⟩ := swz_line x (by omega) (by omega)
  have h112 := toNat_i32 112 (by omega)
  have hs : (shru x 3).toNat = 16 * n + 2 * c := by
    have h := iv_shru (x := x) (a := x.toNat) (b := x.toNat) ⟨le_rfl, le_rfl⟩ 3 (by decide)
      (by omega)
    unfold Iv at h
    norm_num at h
    omega
  have ha : (andi (shru x 3) 112).toNat = 16 * (n % 8) := by
    simp only [andi, BitVec.toNat_and, Nat.cast_ofNat] at h112 ⊢
    rw [h112, toNat_r32, hs, Nat.mod_eq_of_lt (by omega), and_112_div]
    omega
  have hm : (xor32 (andi (shru x 3) 112) x).toNat % 128 = 16 * (c ^^^ (n % 8)) := by
    simp only [xor32, BitVec.toNat_xor, toNat_r32, ha, hx]
    rw [Nat.mod_eq_of_lt (a := 16 * (n % 8)) (by omega),
      Nat.mod_eq_of_lt (a := 128 * n + 16 * c) (by omega)]
    have h := @Nat.xor_mod_two_pow (16 * (n % 8)) (128 * n + 16 * c) 7
    norm_num at h
    rw [h, Nat.mod_eq_of_lt (a := 16 * (n % 8)) (by omega),
      Nat.mod_eq_of_lt (a := 16 * c) (by omega)]
    exact xor_col _ (by omega) _ hc
  omega


end
end PTX.Kernels.TmlFa4Fwd.Proof.Arith32

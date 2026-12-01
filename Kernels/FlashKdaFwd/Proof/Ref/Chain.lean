-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Phase
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Spec
public import Lemmas.Cluster.Unit
public import Lemmas.V5.Arith
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_Next

/-! # Thread machine and its V5 phase view -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref

open PTX

section

open PTX.Flow.Arith32

/-- A word below `2 ^ 31`. -/
abbrev W (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

theorem toNat_W {n : Nat} (h : n < 2 ^ 64) : (W n).toNat = n :=
  V5.Arith.toNat_ofNat_of_lt h

theorem r32_W {n : Nat} (h : n < 2 ^ 32) : r32 (W n) = W n :=
  V5.Arith.trunc32_ofNat_lt h

theorem i32_W {n : Nat} (h : n < 2 ^ 31) : i32 (n : Int) = W n := by
  apply BitVec.eq_of_toNat_eq
  simp only [i32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem add32_W {a b : Nat} (h : a + b < 2 ^ 32) : add32 (W a) (W b) = W (a + b) := by
  rw [add32, r32_W (by omega), r32_W (by omega)]
  exact V5.Arith.add_b32_lt h

theorem addi_W {a : Nat} {n : Nat} (hn : n < 2 ^ 31) (h : a + n < 2 ^ 32) :
    addi (W a) (n : Int) = W (a + n) := by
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

theorem toSigned_W {a : Nat} (ha : a < 2 ^ 31) : toSigned 32 (BitVec.ofNat 64 a) = a :=
  V5.Arith.toSigned_ofNat_of_lt (w := 32) (by decide) ha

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
  rw [mad32, r32_W ha, r32_W hb, r32_W (by omega)]
  exact V5.Arith.mad_b32_lt h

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

theorem immediate_word {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) : i32 n = W n.toNat := by
  exact (congrArg i32 (Int.toNat_of_nonneg h0).symm).trans (i32_W (by omega))

theorem immediate_toNat {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) : (i32 n).toNat = n.toNat := by
  rw [immediate_word h0 hn, V5.Arith.toNat_ofNat_of_lt (by omega)]

theorem add_word_imm {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31)
    (h : a + n.toNat < 2 ^ 32) : addi (W a) n = W (a + n.toNat) := by
  rw [addi, r32_W (by omega), immediate_word h0 hn]
  exact V5.Arith.add_b32_lt h

theorem shru_word_imm {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 32) :
    shru (W a) n = W (a / 2 ^ n.toNat) := by
  simp only [shru, immediate_toNat h0 (by omega : n < 2 ^ 31), r32_W ha,
    show ¬ n.toNat ≥ 32 by omega, ↓reduceIte]
  exact V5.Arith.ofNat_ushiftRight (by omega) _

theorem shrs_word_imm {a : Nat} {n : Int} (ha : a < 2 ^ 31) (h0 : 0 ≤ n) (hn : n < 32) :
    shrs (W a) n = W (a / 2 ^ n.toNat) := by
  rw [shrs, r32_W (by omega), immediate_toNat h0 (by omega)]
  exact V5.Arith.shr_s32 ha _

theorem compare_b_word_imm (c : Cmp) {a : Nat} {n : Int} (ha : a < 2 ^ 32)
    (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .b (W a) n = decide (V5.Arith.cmpNat c a n.toNat) := by
  rw [scmpi, r32_W ha, V5.Arith.compare_b, immediate_toNat h0 hn,
    V5.Arith.toNat_ofNat_of_lt (by omega)]

theorem compare_u_word_imm (c : Cmp) {a : Nat} {n : Int} (ha : a < 2 ^ 32)
    (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .u (W a) n = decide (V5.Arith.cmpNat c a n.toNat) := by
  rw [scmpi, r32_W ha, V5.Arith.compare_u, immediate_toNat h0 hn,
    V5.Arith.toNat_ofNat_of_lt (by omega)]

theorem compare_s_word_imm (c : Cmp) {a : Nat} {n : Int} (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    scmpi c .s (W a) n = scmp c .s (W a) (W n.toNat) := by
  rw [scmpi, scmp, immediate_word h0 hn, r32_W (show n.toNat < 2 ^ 32 by omega)]

theorem compare_b_word (c : Cmp) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    scmp c .b (W a) (W b) = decide (V5.Arith.cmpNat c a b) := by
  rw [scmp, r32_W ha, r32_W hb, V5.Arith.compare_b,
    V5.Arith.toNat_ofNat_of_lt (by omega : a < 2 ^ 64),
    V5.Arith.toNat_ofNat_of_lt (by omega : b < 2 ^ 64)]

theorem shl_word {a k : Nat} (hk : k < 32) (h : a * 2 ^ k < 2 ^ 32) :
    shl (W a) (k : Int) = W (a * 2 ^ k) := by
  have hi : (i32 (k : Int)).toNat = k := immediate_toNat (by omega) (by omega)
  have ha : a < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a Nat.one_le_two_pow) h
  simp only [shl, hi, Nat.not_le_of_gt hk, ↓reduceIte, r32_W ha]
  exact V5.Arith.shl_b32_lt h

theorem and_word {a b : Nat} {n : Int} (ha : a < 2 ^ 32) (hb : i32 n = W b) :
    andi (W a) n = W (a &&& b) := by
  rw [andi, r32_W ha, hb]
  exact V5.Arith.ofNat_and a b

/-- A 32-bit mask that clears the low bits rounds the word down to a multiple of the mask unit. -/
theorem and_clear {a k : Nat} (ha : a < 2 ^ 32) (hk : k ≤ 32) :
    a &&& (2 ^ 32 - 2 ^ k) = a - a % 2 ^ k := by
  have hm : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  have hdiv : a / 2 ^ k < 2 ^ (32 - k) := Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
    exact ha)
  have hn : (a &&& (2 ^ 32 - 2 ^ k)) / 2 ^ k = a / 2 ^ k := by
    rw [Nat.and_div_two_pow, hm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hdiv
  have hr : (a &&& (2 ^ 32 - 2 ^ k)) % 2 ^ k = 0 := by
    rw [Nat.and_mod_two_pow, hm, Nat.mul_mod_left, Nat.and_zero]
  have hv := Nat.div_add_mod (a &&& (2 ^ 32 - 2 ^ k)) (2 ^ k)
  rw [hn, hr, Nat.add_zero] at hv
  have h := Nat.div_add_mod a (2 ^ k)
  omega

theorem add_word64 (a b : Nat) : add64 (W a) (W b) = W (a + b) := by
  simp only [add64, r64, V5.Arith.truncBits_64]
  exact BitVec.ofNat_add_ofNat a b

theorem mul_wide_imm {a : Nat} {n : Int} (ha : a < 2 ^ 32) (h0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    mulWide .u (W a) n = W (a * n.toNat) := by
  rw [mulWide, immediate_toNat h0 hn, r32_W ha, V5.Arith.toNat_ofNat_of_lt (by omega)]
  rfl

theorem max_word {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    max32 (W a) (W b) = W (max a b) := by
  have ha32 : a < 2 ^ 32 := by omega
  have hb32 : b < 2 ^ 32 := by omega
  have hcmp : compare .gt .s 32 (W a) (W b) = decide (a > b) := by
    simpa only [scmp, r32_W ha32, r32_W hb32] using scmp_gt_W ha hb
  by_cases h : a > b
  · simp [max32, r32_W ha32, r32_W hb32, hcmp, h, Nat.max_eq_left (Nat.le_of_lt h)]
  · simp [max32, r32_W ha32, r32_W hb32, hcmp, h, Nat.max_eq_right (Nat.le_of_not_lt h)]

theorem neg_word {a : Nat} (ha : a < 2 ^ 32) :
    neg32 (W a) = W ((2 ^ 32 - a) % 2 ^ 32) := by
  rw [neg32, r32_W ha]
  change truncBits 32 (BitVec.ofNat 64 0 - BitVec.ofNat 64 a) = _
  rw [V5.Arith.truncBits_sub_ofNat (by decide) (by decide) ha, Nat.zero_add]

/-- Normalize register words with bounds supplied by the local arithmetic hypotheses. -/
syntax "word_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| word_norm $[$loc]?) => `(tactic| word_norm [] $[$loc]?)
  | `(tactic| word_norm [$ls,*] $[$loc]?) => `(tactic|
      simp (disch := omega) only [add32_W, addi_W, add_word_imm, sub32_W, mul32_W,
        mad32_W, min32_W, shrs_word_imm, shru_word_imm, shl8_W, not32_add_W,
        compare_s_word_imm, scmp_lt_W, scmp_le_W, scmp_gt_W, scmp_ge_W, compare_b_word,
        compare_b_word_imm, compare_u_word_imm, V5.Arith.cmpNat, scmpi_gt_neg1_W,
        immediate_word, r32_W, toNat_W, Int.reduceToNat, Int.toNat_natCast, Nat.reducePow,
        Nat.reduceDiv, Nat.div_eq_of_lt, Nat.zero_div, Nat.add_zero, Nat.zero_add,
        Bool.true_and, Bool.and_true, $ls,*] $[$loc]?)

end

variable {K : Kernel} {A : List Assumption} {L : Launch}

/-- The V5 view of a thread machine while its site proofs are being migrated. -/
@[expose, reducible]
def siteMachine {g : Nat} (C : Flow.Code K A L g) : V5.SiteMachine .inline K A L g where
  D := C.D
  init := C.init
  pc := C.pc
  sub := C.sub
  acc := C.acc
  AtD := C.AtD
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := Flow.Code.GuardTrue (C.facts d)
  guardOk_sound h hg := Flow.Code.guardHolds_of h.2.2.2.2 hg
  inv := C.inv
  next := C.next

theorem flowStepAt {g : Nat} {M : Flow.Code K A L g} {d : M.D}
    (h : (siteMachine M).StepAt d) : M.StepAt d where
  site := h.site
  step := h.step

/-- Soundness transfers to the V5 view of the same sites. -/
theorem siteMachine_sound {g : Nat} {C : Flow.Code K A L g} (h : C.Sound) :
    (siteMachine C).Sound where
  start := h.start
  steps d := ⟨(h.steps d).site, (h.steps d).step⟩

end PTX.Kernels.FlashKdaFwd.Proof.Ref

namespace PTX.Kernels.FlashKdaFwd.Frame
open PTX PTX.Flow PTX.Kernels.FlashKdaFwd.Proof

variable {K : Kernel} {A : List Assumption} {L : Launch}

noncomputable abbrev stateAt (C : (g : Nat) → Flow.Code K A L g) (X : Execution) (g k : Nat) :
    Option (Option (C g).D) :=
  V5.Frame.stateAt (fun g => Ref.siteMachine (C g)) X g k

abbrev Tracked (C : (g : Nat) → Flow.Code K A L g) (X : Execution) : Prop :=
  V5.Frame.Tracked (fun g => Ref.siteMachine (C g)) X

export PTX.V5.Frame (Pending lt_of_get run_some)

variable {C : (g : Nat) → Flow.Code K A L g} {X : Execution} {g k : Nat}

theorem stateAt_zero : stateAt C X g 0 = some (some (C g).init) :=
  V5.Frame.stateAt_zero

theorem stateAt_succ {e : Event} (he : (X.tr g)[k]? = some e) :
    stateAt C X g (k + 1) =
      (stateAt C X g k).bind fun σ => (Ref.siteMachine (C g)).toMachine.next σ e :=
  V5.Frame.stateAt_succ he

theorem stateAt_of_le (hk : (X.tr g).length ≤ k) :
    stateAt C X g k = stateAt C X g (X.tr g).length :=
  V5.Frame.stateAt_of_le hk

theorem stateAt_none_mono (h : stateAt C X g k = none) {n : Nat} (hkn : k ≤ n) :
    stateAt C X g n = none :=
  V5.Frame.stateAt_none_mono h hkn

theorem stateAt_live (ht : Tracked C X) (hg : g < L.threads) {n : Nat} {d : (C g).D}
    (hσ : stateAt C X g n = some (some d)) (hk : k ≤ n) :
    ∃ d', stateAt C X g k = some (some d') :=
  V5.Frame.stateAt_live ht hg hσ hk

theorem tracked_of
    (h : ∀ g k d e, g < L.threads → (X.tr g)[k]? = some e → stateAt C X g k = some (some d) →
      (C g).next d e ≠ some none) : Tracked C X :=
  V5.Frame.tracked_of h

theorem first_stop (ht : Tracked C X) (hg : g < L.threads) (hk : stateAt C X g k = none) :
    ∃ i d, i < k ∧ stateAt C X g i = some (some d) ∧ stateAt C X g (i + 1) = none :=
  V5.Frame.first_stop ht hg hk

theorem countP_take_succ_ite (P : Event → Bool) {l : List Event} {k : Nat} {e : Event}
    (he : l[k]? = some e) :
    (l.take (k + 1)).countP P = (l.take k).countP P + (if P e = true then 1 else 0) := by
  rw [List.take_add_one, he]
  simp [List.countP_append]

theorem stateAt_inv (I : Nat → (C g).D → Prop) (h0 : I 0 (C g).init)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → stateAt C X g k = some (some s) → I k s →
      (C g).next s e = some (some s') → I (k + 1) s') :
    ∀ k s, k ≤ (X.tr g).length → stateAt C X g k = some (some s) → I k s := by
  intro k
  induction k with
  | zero =>
    intro s _ h
    rw [stateAt_zero] at h
    cases h
    exact h0
  | succ k ih =>
    intro s' hk h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [stateAt_succ he] at h
    cases hσ : stateAt C X g k with
    | none => rw [hσ] at h; cases h
    | some o =>
      cases o with
      | none => rw [hσ] at h; cases h
      | some s =>
        rw [hσ] at h
        exact hs k e s s' he hσ (ih s (by omega) hσ) h

variable {mem0 : Mem0}
variable (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)

include hC hX

theorem fired {e : Event} (he : X.get (g, k) = some e) :
    (∃ σ o, stateAt C X g k = some σ ∧ (Ref.siteMachine (C g)).toMachine.Fired σ e o) ∨
      (stateAt C X g k = none ∧ ∃ pc f, e = ⟨pc, .ub f⟩) :=
  V5.Frame.fired (fun g hg => Ref.siteMachine_sound (hC g hg)) hX he

theorem fired_site {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d)) :
    ∃ t ins o, (C g).AtD d t ∧ (C g).inv d ∧ K.code[(C g).pc d]? = some ins ∧
      Fires ((C g).pc d) (eventTmpl A L g t ins.op) e o :=
  V5.Frame.fired_site (fun g hg => Ref.siteMachine_sound (hC g hg)) hX he hσ (.inl rfl)

theorem event_pc {d : (C g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : stateAt C X g k = some (some d)) : e.pc = (C g).pc d :=
  V5.Frame.event_pc (fun g hg => Ref.siteMachine_sound (hC g hg)) hX he hσ (.inl rfl)

theorem event_state (ht : Tracked C X) {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) : ∃ d, stateAt C X g k = some (some d) :=
  V5.Frame.event_state (fun g hg => Ref.siteMachine_sound (hC g hg)) hX ht he hub

theorem state_of_noUb (ht : Tracked C X) (hub : ¬ HasUb X) {e : Event}
    (he : X.get (g, k) = some e) : ∃ d, stateAt C X g k = some (some d) :=
  V5.Frame.state_of_noUb (fun g hg => Ref.siteMachine_sound (hC g hg)) hX ht hub he

omit hX

theorem end_at (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    {d : (C g).D} (hσ : stateAt C X g (X.tr g).length = some (some d)) :
    ∃ t1 ins, Relation.ReflTransGen (Tau K A L g) t t1 ∧ (C g).AtD d t1 ∧ (C g).inv d ∧
      K.code[(C g).pc d]? = some ins ∧ out K A L g t1 = .ev (eventTmpl A L g t1 ins.op) :=
  V5.Frame.end_at (fun g hg => Ref.siteMachine_sound (hC g hg)) hg hr hσ (.inl rfl)

theorem end_dead (hg : g < L.threads) {t : TState} (hr : Run K A L g {} (X.tr g) (some t))
    (hσ : stateAt C X g (X.tr g).length = none) :
    Machine.Dead (K := K) (A := A) (L := L) (g := g) t :=
  V5.Frame.end_dead (fun g hg => Ref.siteMachine_sound (hC g hg)) hg hr hσ

end PTX.Kernels.FlashKdaFwd.Frame

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX

variable {K : Kernel} {A : List Assumption} {L : Launch}
  {C : (g : Nat) → Flow.Code K A L g} {X : Execution} {g : Nat}

abbrev At (C : (g : Nat) → Flow.Code K A L g) (X : Execution) (g k : Nat)
    (s : (C g).D) : Prop :=
  Frame.stateAt C X g k = some (some s)

abbrev Phase (C : (g : Nat) → Flow.Code K A L g) (g : Nat) :=
  V5.Phase (fun g => siteMachine (C g)) g

theorem at_iff {k : Nat} {s : (C g).D} :
    V5.At (fun g => siteMachine (C g)) X g k s ↔ At C X g k s := Iff.rfl

theorem at_zero : At C X g 0 (C g).init := Frame.stateAt_zero

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

/-! # The literal parameter names are the specification's names

The thread machine names a parameter by the literal the decoded code carries (`paramName i`);
the specification's precondition names it `param "i"`, the kernel's name followed by
`_param_i`. Each equation is one kernel evaluation of that string (about a minute; the
elaborator cannot do it), so they are kept in this file, which nothing but `Start.lean` imports.
`paramName_15` is in `ParamNames.lean`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Kernels.FlashKdaFwd

theorem paramName_0 : paramName 0 = param "0" := by kernel_rfl
theorem paramName_10 : paramName 10 = param "10" := by kernel_rfl
theorem paramName_11 : paramName 11 = param "11" := by kernel_rfl
theorem paramName_12 : paramName 12 = param "12" := by kernel_rfl
theorem paramName_13 : paramName 13 = param "13" := by kernel_rfl
theorem paramName_16 : paramName 16 = param "16" := by kernel_rfl

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

/-! # Index facts of a thread, under the launch part of the precondition

The generated thread machine (`Proof/Thread/`) transliterates the code: its register file holds
the terms the instructions compute from the launch (`sreg ((L.tidOf g).get .x)`,
`paramBits L 15`, `sreg L.sharedBase`, …) and it derives nothing. The reference layer
(`Proof/Ref/`) states what these terms *are* for the launch that `Pre` describes. This file is
the part every phase of the program needs:

* the position of a thread: its index in its thread block (`tid g = g % 192`), its warp
  (`warp g`, 32 threads each, six per block), its lane in the warp (`lane g`), its thread block
  (`cta g = g / 192`; "CTA" is NVIDIA's word for a thread block), and the sequence and the head
  that this block works on (`seqOf`, `headOf`: the grid is `(sequences, heads, 1)`, so block `c`
  has `%ctaid.x = c % sequences` and `%ctaid.y = c / sequences`);
* the words the special registers read, as words of these numbers (`W n` is the 64-bit word of
  the number `n`, the normal form of `Lemmas/Flow/Arith32Word.lean`): `tidWord`, `ctaidX`,
  `ctaidY`, `clusterRank`, `sharedWord`;
* the scalar parameters in the form the machine uses (`paramBits L i`): `paramBits_15`;
* the comparisons of the thread index that decide the role of a thread, as decided
  propositions: `tid_lt128`, `tid_lt160`, `tid_and224`.

Role classes: the *compute* threads are `tid g < 128` (warps 0 to 3), the *load* warp is
`128 ≤ tid g < 160` (warp 4), the *store* warp is `160 ≤ tid g` (warp 5).

Every lemma takes the precondition `Pre P L mem0` and reads only its launch fields (`block`,
`ntid`, `grid`, `nclusters`, `clusterPlaces`, `sharedBase`, `sharedRange`, the parameters and
the ranges); none reads the memory. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

/-! ### Positions -/

/-- The index of thread `g` in its thread block (`%tid.x`). -/
@[expose]
def tid (g : Nat) : Nat := g % 192
/-- The warp of thread `g` in its thread block: 0 to 3 compute, 4 loads, 5 stores. -/
@[expose]
def warp (g : Nat) : Nat := g % 192 / 32
/-- The lane of thread `g` in its warp. -/
@[expose]
def lane (g : Nat) : Nat := g % 192 % 32
/-- The thread block ("CTA") of thread `g`. -/
@[expose]
def cta (g : Nat) : Nat := g / 192
/-- The sequence the thread block of `g` works on (`%ctaid.x`). -/
@[expose]
def seqOf (P : Params) (g : Nat) : Nat := g / 192 % P.sequences
/-- The head the thread block of `g` works on (`%ctaid.y`). -/
@[expose]
def headOf (P : Params) (g : Nat) : Nat := g / 192 / P.sequences

theorem tid_lt (g : Nat) : tid g < 192 := Nat.mod_lt _ (by decide)
theorem warp_lt (g : Nat) : warp g < 6 := by unfold warp; omega
theorem lane_lt (g : Nat) : lane g < 32 := Nat.mod_lt _ (by decide)
theorem tid_eq (g : Nat) : tid g = 32 * warp g + lane g := by unfold tid warp lane; omega

/-- The role classes by warp: compute threads are the warps 0 to 3. -/
theorem warp_lt4_iff (g : Nat) : warp g < 4 ↔ tid g < 128 := by unfold warp tid; omega
theorem warp_eq4_iff (g : Nat) : warp g = 4 ↔ 128 ≤ tid g ∧ tid g < 160 := by
  unfold warp tid; omega
theorem warp_eq5_iff (g : Nat) : warp g = 5 ↔ 160 ≤ tid g := by
  have := tid_lt g
  unfold warp tid at *; omega
theorem warp_eq0_iff (g : Nat) : warp g = 0 ↔ tid g < 32 := by unfold warp tid; omega

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- A launched thread is in a thread block of the grid. -/
theorem cta_lt (hpre : Pre P L mem0) (hg : g < L.threads) : cta g < P.sequences * P.heads := by
  unfold Launch.threads at hg
  rw [hpre.block, hpre.grid] at hg
  unfold cta
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hg)

theorem seqOf_lt (hpre : Pre P L mem0) (g : Nat) : seqOf P g < P.sequences :=
  Nat.mod_lt _ hpre.sequencesPos

theorem headOf_lt (hpre : Pre P L mem0) (hg : g < L.threads) : headOf P g < P.heads := by
  have h := cta_lt hpre hg
  unfold headOf
  unfold cta at h
  exact Nat.div_lt_of_lt_mul h

/-- The thread block of `g` is block `seq + sequences * head` of the grid. -/
theorem cta_eq (P : Params) (g : Nat) : cta g = seqOf P g + P.sequences * headOf P g := by
  unfold cta seqOf headOf
  exact (Nat.mod_add_div _ _).symm

/-- The plane `H * seq + head` of the state arrays (`mad.lo.s32` at instruction 328). -/
theorem plane_lt (hpre : Pre P L mem0) (hg : g < L.threads) :
    P.heads * seqOf P g + headOf P g < P.sequences * P.heads := by
  have h1 := seqOf_lt hpre g
  have h2 := headOf_lt hpre hg
  calc P.heads * seqOf P g + headOf P g < P.heads * seqOf P g + P.heads := by omega
    _ = P.heads * (seqOf P g + 1) := by ring
    _ ≤ P.heads * P.sequences := Nat.mul_le_mul_left _ h1
    _ = P.sequences * P.heads := Nat.mul_comm _ _

/-! ### What the launch gives each thread -/

theorem block_div (hpre : Pre P L mem0) : g / L.block = cta g := by rw [hpre.block]; rfl

theorem block_mod (hpre : Pre P L mem0) : g % L.block = tid g := by rw [hpre.block]; rfl

/-- `%tid.x` is the thread's index in its block. -/
theorem tid_x (hpre : Pre P L mem0) : (L.tidOf g).get .x = tid g := by
  simp [Launch.tidOf, Dim3.coord, Dim3.get, hpre.ntid, hpre.block, tid]

/-- The lane of Core (`laneOf`), which elections and shuffles use. -/
theorem laneOf_eq (hpre : Pre P L mem0) : laneOf L g = lane g := by
  simp [laneOf, hpre.block, lane]

/-- Every cluster of the launch is one thread block. -/
theorem unitClusters (hpre : Pre P L mem0) : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := by
  intro k
  rw [hpre.clusterPlaces]
  rfl

theorem cta_lt_nclusters (hpre : Pre P L mem0) (hg : g < L.threads) :
    g / L.block < L.nclusters := by
  rw [hpre.nclusters, hpre.grid, block_div hpre]
  exact cta_lt hpre hg

/-- `%cluster_ctarank` is 0: a thread block is its own cluster. -/
theorem rank_zero (hpre : Pre P L mem0) (hg : g < L.threads) : L.rankOfCta (g / L.block) = 0 :=
  Launch.rankOfCta_unit (unitClusters hpre) (cta_lt_nclusters hpre hg)

/-- `%ctaid.x` is the sequence. -/
theorem ctaid_x (hpre : Pre P L mem0) (hg : g < L.threads) :
    (L.ctaidOf (g / L.block)).get .x = seqOf P g := by
  have hc := Launch.clusterOfCta_unit (unitClusters hpre) (cta_lt_nclusters hpre hg)
  have hr := rank_zero hpre hg
  rw [hpre.block] at hc hr
  simp [Launch.ctaidOf, Launch.placeOf, Launch.clusterCtaidOf, hc, hr, hpre.clusterPlaces,
    gridPlace, Dim3.coord, Dim3.get, hpre.block, seqOf]

/-- `%ctaid.y` is the head. -/
theorem ctaid_y (hpre : Pre P L mem0) (hg : g < L.threads) :
    (L.ctaidOf (g / L.block)).get .y = headOf P g := by
  have hc := Launch.clusterOfCta_unit (unitClusters hpre) (cta_lt_nclusters hpre hg)
  have hr := rank_zero hpre hg
  have hh := headOf_lt hpre hg
  rw [hpre.block] at hc hr
  simp only [headOf] at hh
  simp [Launch.ctaidOf, Launch.placeOf, Launch.clusterCtaidOf, hc, hr, hpre.clusterPlaces,
    gridPlace, Dim3.coord, Dim3.get, hpre.block, headOf, Nat.mod_eq_of_lt hh]

/-! ### The words of the register file -/

/-- A special register's word is the word of its number. -/
theorem sreg_W {n : Nat} (h : n < 2 ^ 32) : sreg n = W n := by
  show truncBits 32 (BitVec.ofNat 64 n) = W n
  exact r32_W h

/-- The word of `%tid.x` (register `%r1`, written at instruction 13). -/
theorem tidWord (hpre : Pre P L mem0) : sreg ((L.tidOf g).get .x) = W (tid g) := by
  rw [tid_x hpre]
  exact sreg_W (by have := tid_lt g; omega)

/-- The word of the warp index `%tid.x >> 5` (register `%r2`, instruction 14). -/
theorem warpWord : shru (W (tid g)) 5 = W (warp g) := by
  have := tid_lt g
  rw [Ref.shru_word_imm (by omega) (by decide) (by decide)]
  rfl

/-- The word of `%ctaid.x` (register `%r3`, instruction 111). -/
theorem ctaidX (hpre : Pre P L mem0) (hg : g < L.threads) :
    sreg ((L.ctaidOf (g / L.block)).get .x) = W (seqOf P g) := by
  rw [ctaid_x hpre hg]
  exact sreg_W (by have := seqOf_lt hpre g; have := hpre.sequencesLt; omega)

/-- The word of `%ctaid.y` (register `%r4`, instruction 112). -/
theorem ctaidY (hpre : Pre P L mem0) (hg : g < L.threads) :
    sreg ((L.ctaidOf (g / L.block)).get .y) = W (headOf P g) := by
  rw [ctaid_y hpre hg]
  exact sreg_W (by have := headOf_lt hpre hg; have := hpre.headsLt; omega)

/-- The word of `%cluster_ctarank` (register `%r46`, instruction 86). -/
theorem clusterRank (hpre : Pre P L mem0) (hg : g < L.threads) :
    sreg (L.rankOfCta (g / L.block)) = W 0 := by
  rw [rank_zero hpre hg]
  rfl

/-- The shared window the kernel uses ends below `2 ^ 18`. -/
theorem shared_lt (hpre : Pre P L mem0) : P.sharedBase + 98392 ≤ 2 ^ 18 := hpre.sharedRange

/-- The word of `shared_mem`, the base address of the block's shared memory. -/
theorem sharedWord (hpre : Pre P L mem0) : sreg L.sharedBase = W P.sharedBase := by
  rw [hpre.sharedBase]
  exact sreg_W (by have := shared_lt hpre; omega)

/-- A shared address `shared_mem + off` computed by `add.s32` (offsets below `2 ^ 17`). -/
theorem sharedAddr (hpre : Pre P L mem0) {off : Nat} (ho : off ≤ 98392) :
    addi (W P.sharedBase) (off : Int) = W (P.sharedBase + off) := by
  have := shared_lt hpre
  exact addi_W (by omega) (by omega)

/-- The scalar parameter 15 (`cu_seqlens`, loaded at instruction 11) in the machine's form. -/
theorem paramBits_15 (hpre : Pre P L mem0) : paramBits L 15 = W P.offsetsBase := by
  rw [paramBits, paramName_15, hpre.paramOffsets]
  rfl

/-- The address of the offsets array is a 64-bit number. -/
theorem offsets_lt (hpre : Pre P L mem0) : P.offsetsBase + 8 * (P.sequences + 1) ≤ 2 ^ 64 :=
  hpre.offsetsRange

/-- The word of the pointer `cu_seqlens` (register `%rd1`: `cvta.to.global.u64` of the
parameter, instructions 11 and 12). -/
theorem offsetsWord (hpre : Pre P L mem0) : r64 (r64 (paramBits L 15)) = W P.offsetsBase := by
  rw [paramBits_15 hpre]
  apply BitVec.eq_of_toNat_eq
  simp [r64, truncBits, W]

/-! ### The comparisons that decide the role -/

/-- `setp.lt.u32 %p4, %r1, 128` (instruction 15): the thread is a compute thread. -/
theorem tid_lt128 : scmpi .lt .u (W (tid g)) 128 = decide (tid g < 128) := by
  have := tid_lt g
  rw [Ref.compare_u_word_imm .lt (by omega) (by decide) (by decide)]
  rfl

/-- `setp.lt.u32 %p5, %r1, 160` (instruction 16): the thread is not in the store warp. -/
theorem tid_lt160 : scmpi .lt .u (W (tid g)) 160 = decide (tid g < 160) := by
  have := tid_lt g
  rw [Ref.compare_u_word_imm .lt (by omega) (by decide) (by decide)]
  rfl

/-- The numbers below 192 with `n &&& 224 = 128` are those of warp 4. -/
theorem and224 : ∀ n < 192, (n &&& 224 = 128) = (n / 32 = 4) := by decide +kernel

/-- `and.b32 %r188, %r1, 224` and `setp.ne.b32 %p25, %r188, 128` (instructions 316 and 317):
the thread is outside the load warp. -/
theorem tid_and224 : scmpi .ne .b (andi (W (tid g)) 224) 128 = decide (warp g ≠ 4) := by
  have hlt := tid_lt g
  have h1 : andi (W (tid g)) 224 = W (tid g &&& 224) := by
    apply BitVec.eq_of_toNat_eq
    have h2 : tid g &&& 224 < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (by omega)
    have h4 : tid g % 4294967296 = tid g := Nat.mod_eq_of_lt (by omega)
    have h5 : tid g % 18446744073709551616 = tid g := Nat.mod_eq_of_lt (by omega)
    simp [andi, r32, i32, truncBits, W, h4, h5]
  have h3 : tid g &&& 224 < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (by omega)
  rw [h1, Ref.compare_b_word_imm .ne h3 (by decide) (by decide)]
  have h := and224 (tid g) hlt
  have hiff : (tid g &&& 224 ≠ Int.toNat 128) ↔ warp g ≠ 4 := by
    show ¬ (tid g &&& 224 = 128) ↔ ¬ (tid g / 32 = 4)
    rw [h]
  exact decide_eq_decide.mpr hiff

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- The thread machine, from the state `d0` (the generated entry is added with the
last sites). At the second event of an `ldmatrix` or `stmatrix` the thread is at
sub-step 1 with the bytes of the first event in its accumulator. -/
@[expose, reducible]
def codeFrom (L : Launch) (g : Nat) (d0 : D) :
    Flow.Code kernel Assumptions.all L g where
  D := D
  init := d0
  pc := (·.site.pc)
  facts := facts
  sub := (·.site.sub)
  acc := (·.site.acc)
  inv := fun _ => True
  next := next L g

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- The file at a thread's first site, as the code before it computes it, written over
a file `d` whose content does not matter (every register live at a first site is
assigned on the way). -/
@[expose]
def entry (L : Launch) (g : Nat) (d : D) : D :=
  -- 11: ld.param.b64 %rd16, [PARAM15]
  let r2262 : BitVec 64 := (r64 (paramBits L 15))
  -- 12: cvta.to.global.u64 %rd1, %rd16
  let r2247 : BitVec 64 := (r64 r2262)
  -- 13: mov.u32 %r1, %tid.x
  let r307 : BitVec 64 := (sreg ((L.tidOf g).get .x))
  -- 14: shr.u32 %r2, %r1, 5
  let r308 : BitVec 64 := (shru r307 5)
  -- 15: setp.lt.u32 %p4, %r1, 128
  let p4 : Bool := (scmpi .lt .u r307 128)
  -- 16: setp.lt.u32 %p5, %r1, 160
  let p5 : Bool := (scmpi .lt .u r307 160)
  -- 17: selp.b32 %r22, 1, 2, %p5
  let r328 : BitVec 64 := (sel p5 (i32 1) (i32 2))
  -- 18: selp.b32 %r21, 0, %r22, %p4
  let r327 : BitVec 64 := (sel p4 (i32 0) r328)
  -- 19: mov.pred %p84, 0
  let p84 : Bool := false
  -- 20: mov.pred %p83, -1
  let p83 : Bool := true
  -- 21: setp.eq.b32 %p6, %r21, 0
  let p6 : Bool := (scmpi .eq .b r327 0)
  if p6 then
    -- 42: mov.pred %p86, -1
    let p86 : Bool := true
    -- 43: mov.pred %p83, 0
    let p83 : Bool := false
    -- 44: mov.pred %p84, %p83
    let p84 : Bool := p83
    -- 45: mov.pred %p85, %p83
    let p85 : Bool := p83
    -- 46: mov.pred %p87, %p86
    let p87 : Bool := p86
    -- 47: mov.pred %p88, %p86
    let p88 : Bool := p86
    ⟨.shfl 0, setW [(2247, r2247), (307, r307), (308, r308)] d.w, setP [(86, p86), (83, p83), (84,
            p84), (85, p85), (87, p87), (88, p88)] d.p, d.x⟩
  else
    -- 23: setp.ne.b32 %p7, %r21, 1
    let p7 : Bool := (scmpi .ne .b r327 1)
    -- 24: mov.pred %p85, %p83
    let p85 : Bool := p83
    -- 25: mov.pred %p86, %p84
    let p86 : Bool := p84
    -- 26: mov.pred %p87, %p83
    let p87 : Bool := p83
    -- 27: mov.pred %p88, %p83
    let p88 : Bool := p83
    if p7 then
      ⟨.shfl 0, setW [(2247, r2247), (307, r307), (308, r308)] d.w, setP [(84, p84), (83, p83), (85,
              p85), (86, p86), (87, p87), (88, p88)] d.p, d.x⟩
    else
      -- 29: mov.b32 %r25, -1
      let r331 : BitVec 64 := (i32 (-1))
      -- 30: mov.b32 %r23, 0
      let r329 : BitVec 64 := (i32 0)
      -- 31: mov.b32 %r24, %r23
      let r330 : BitVec 64 := r329
      ⟨.elect 0, setW [(2247, r2247), (307, r307), (308, r308), (331, r331), (330, r330)] d.w, d.p,
          d.x⟩

/-- The state at a thread's first site. -/
@[expose]
def init (L : Launch) (g : Nat) : D :=
  entry L g ⟨.shfl 0, fun _ => 0, fun _ => false, fun _ => .pred false⟩

/-- The thread machine. -/
@[expose, reducible]
def code (L : Launch) (g : Nat) : Flow.Code kernel Assumptions.all L g :=
  codeFrom L g (init L g)

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.DataRefTrace

/-! ## Common.BiasEntry -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

private theorem add32_words {a b : Nat} (h : a + b < 2 ^ 32) :
    add32 (W a) (W b) = W (a + b) := by
  rw [add32, r32_W (by omega), r32_W (by omega), ← BitVec.ofNat_add]
  exact V5.Arith.trunc32_ofNat_lt h

private theorem sub32_words {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 32) :
    sub32 (W a) (W b) = W (a - b) := by
  change truncBits 32 (r32 (W a) - r32 (W b)) = W (a - b)
  rw [r32_W ha, r32_W (by omega), V5.Arith.ofNat_sub_ofNat hab (by omega)]
  exact V5.Arith.trunc32_ofNat_lt (by omega)

private theorem shru_seven {a : Nat} (ha : a < 2 ^ 32) :
    shru (W a) 7 = W (a / 2 ^ 7) := by
  have hs : (i32 7).toNat = 7 := rfl
  simp only [shru, hs, show ¬ (7 : Nat) ≥ 32 by decide, ↓reduceIte, r32_W ha]
  apply BitVec.eq_of_toNat_eq
  simp only [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hb := Nat.div_le_self a (2 ^ 7)
  omega

private theorem and_clear_low {a k : Nat} (ha : a < 2 ^ 32) (hk : k ≤ 32) :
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

private theorem andi_round_128 {a : Nat} (ha : a < 2 ^ 32) :
    andi (W a) (-128) = W (a - a % 128) := by
  have hm : (i32 (-128)).toNat = 2 ^ 32 - 128 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [andi, r32_W ha, BitVec.toNat_and, W, BitVec.toNat_ofNat, hm]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  have h : a &&& (2 ^ 32 - 128) = a - a % 128 := and_clear_low (k := 7) ha (by decide)
  rw [h, Nat.mod_eq_of_lt (show a - a % 128 < 2 ^ 64 by omega)]

private theorem addi_neg {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) :
    addi (W a) (-(k : Int)) = W ((a + 2 ^ 32 - k) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

private theorem positive_W (n : Nat) (h : n < 2 ^ 31) :
    Prologue.Control.positive (W n) = W n := by
  have test : scmpi .gt .s (W n) 0 = decide (n > 0) := by
    simp only [scmpi, compare, r32_W (by omega : n < 2 ^ 32), toSigned_W h]
    have zero : toSigned 32 (i32 0) = 0 := rfl
    rw [zero]
    exact decide_eq_decide.mpr (by omega)
  simp only [Prologue.Control.positive, test, decide_eq_true_eq, r32_W (show n < 2 ^ 32 by omega)]
  split
  · rfl
  · have hn : n = 0 := by omega
    rw [hn]; rfl

private theorem scmp_neg_W {a : Nat} (h : 2 ^ 31 ≤ a) (h2 : a < 2 ^ 32) :
    scmpi .gt .s (W a) 0 = false := by
  simp only [scmpi, PTX.compare, r32_W h2]
  have hn : ¬ a < 2 ^ (32 - 1) := by norm_num; omega
  have s1 : toSigned 32 (W a) = (a : Int) - 2 ^ 32 := by
    simp only [toSigned, W, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt h2]
    simp only [hn, ↓reduceIte]
  have s2 : toSigned 32 (i32 0) = 0 := by decide
  rw [s1, s2]
  simp only [decide_eq_false_iff_not]
  omega

private theorem sub_word (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 32) :
    Prologue.Control.subValue (b32 a) (b32 b) = b32 (a - b) := by
  change Value.bits 32 (sub32 (Lib.word (b32 a)) (Lib.word (b32 b))) = _
  have w1 : Lib.word (b32 a) = W a := r32_W ha
  have w2 : Lib.word (b32 b) = W b := r32_W (by omega)
  rw [w1, w2, sub32_words hab ha]
  rfl

/-- The bias block threshold of the entry: the first block with relative logits. -/
theorem entry_nbias {Q L m g w d} (hp : Pre Q L m) (hg : g < L.threads)
    (first : d.first = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)))
    (last : d.last = b32 (Q.qStart (((L.ctaidOf (g/L.block)).get .z) + 1)))
    (seq : d.seq = b32 (Q.seqK ((L.ctaidOf (g/L.block)).get .z))) :
    (dataEntry Q L g w d).nbias = Q.nBias ((L.ctaidOf (g/L.block)).get .z) ∧
    (dataEntry Q L g w d).biasOffset = Q.blocks ((L.ctaidOf (g/L.block)).get .z) * 128 := by
  obtain ⟨_, _, hr⟩ := Lib.coordinate_bounds hp hg
  generalize (L.ctaidOf (g/L.block)).get .z = r at *
  have bound := (Lib.qStart_mono hp (r := r + 1) (r' := Q.b) (by omega) le_rfl).trans hp.cuEnd
  have tok := hp.nTokRange
  have len := hp.qLenSeq r hr
  have seqBound := hp.seqRange r hr
  have mono := hp.cuMono r hr
  have prior : Prologue.Control.past d = W (Q.past r) := by
    unfold Prologue.Control.past
    rw [first, last, seq, sub_word _ _ mono (by omega)]
    change Lib.word (Prologue.Control.subValue (b32 (Q.seqK r)) (b32 (Q.qLen r))) = _
    rw [sub_word _ _ len (by omega)]
    exact r32_W (by omega)
  have pastLe : Q.past r ≤ Q.seqK r := Nat.sub_le _ _
  constructor
  · change (shru (Prologue.Control.positive (addi (Prologue.Control.past d) (-1023))) 7).toNat = _
    rw [prior]
    have h1 : addi (W (Q.past r)) (-1023) = W ((Q.past r + 2 ^ 32 - 1023) % 2 ^ 32) := by
      have := addi_neg (a := Q.past r) (k := 1023) (by omega) (by norm_num)
      simpa using this
    rw [h1]
    by_cases hc : 1023 ≤ Q.past r
    · rw [show (Q.past r + 2 ^ 32 - 1023) % 2 ^ 32 = Q.past r - 1023 by omega,
        positive_W _ (by omega), shru_seven (by omega)]
      have small : (Q.past r - 1023) / 2 ^ 7 < 2 ^ 64 := by
        have := Nat.div_le_self (Q.past r - 1023) (2 ^ 7)
        omega
      rw [V5.Arith.toNat_ofNat_of_lt small]
      rfl
    · rw [show (Q.past r + 2 ^ 32 - 1023) % 2 ^ 32 = Q.past r + 2 ^ 32 - 1023 by omega]
      have neg : scmpi .gt .s (W (Q.past r + 2 ^ 32 - 1023)) 0 = false :=
        scmp_neg_W (by omega) (by omega)
      simp only [Prologue.Control.positive, neg]
      have s0 : (shru 0 7).toNat = 0 := by decide
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [s0]
      have z : Q.nBias r = 0 := by
        have : Q.past r < 1023 := by omega
        unfold Params.nBias
        omega
      exact z.symm
  · change (andi (add32 (addi (Lib.word d.seq) 127)
      (shru (shrs (addi (Lib.word d.seq) 127) 31) 25)) (-128)).toNat = _
    have word : Lib.word (b32 (Q.seqK r)) = W (Q.seqK r) := r32_W (by omega)
    have a127 : addi (W (Q.seqK r)) 127 = W (Q.seqK r + 127) :=
      addi_W (n := 127) (by norm_num) (by omega)
    rw [seq, word, a127]
    have sh : shrs (W (Q.seqK r + 127)) 31 = W ((Q.seqK r + 127) / 2 ^ 31) :=
      toNat_shrs_W (by omega) (k := 31) (by norm_num)
    have q0 : (Q.seqK r + 127) / 2 ^ 31 = 0 := by omega
    rw [sh, q0]
    have sh2 : shru (W 0) 25 = W 0 := rfl
    rw [sh2, add32_words (by omega), Nat.add_zero]
    rw [andi_round_128 (by omega), V5.Arith.toNat_ofNat_of_lt (by omega)]
    unfold Params.blocks
    omega

private theorem block_late (s : Prologue.Site) (b : Fin 3) (h : s.block = some b) :
    41 < s.pc := by
  have h1 : ∀ b j, 41 < Prologue.pbPc b j := by decide
  have h2 : ∀ b, 41 < Prologue.arrPc b := by decide
  have h3 : ∀ b h, 41 < Prologue.lbPc b h := by decide
  have h4 : ∀ b, 41 < Prologue.pshPc b := by decide
  have h5 : ∀ b j, 41 < Prologue.pelPc b j := by decide
  have h6 : ∀ b j, 41 < Prologue.ptcPc b j := by decide
  cases s <;> simp only [Prologue.Site.block, reduceCtorEq] at h <;>
    simp only [Prologue.Site.pc] <;>
    first | exact h1 _ _ | exact h2 _ | exact h3 _ _ | exact h4 _ | exact h5 _ _ | exact h6 _ _

/-- **A prologue state at a site of a preload block is in a block the CTA preloads.** -/
theorem pro_gate {Q L m X g k w d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (.inr ⟨.inl (.prologue w), .inl d⟩, n)))
    (nu : Frame5.NoUbBefore X g k) :
    ∀ b : Fin 3, d.site.block = some b → b.val < Iface.preloadCount Q L (g / L.block) := by
  intro b hb
  have late := block_late d.site b hb
  have hist := (data_reference hp hX hk hs (prefix_ub_zero hs nu)).1
  have cap := Prologue.preload_count hp hg (hist.known.first (by omega))
    (hist.known.last (by omega)) (hist.known.seq (by omega))
  rw [← cap]
  exact lt_min b.isLt (hist.block b hb)

end PTX.Kernels.InklingRelDecode.Proof

end
end

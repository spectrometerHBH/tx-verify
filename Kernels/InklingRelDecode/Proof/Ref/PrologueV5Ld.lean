-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.ClearExcept
import Kernels.InklingRelDecode.Proof.Cert.Paths0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Ref.PrologueV5Ld -/

section

public section

/-! # The prologue's V5 steps: the entry, the three request loads and the fence

The entry (`Site.sMax`, pc 27) computes the CTA coordinates; the fence after the mbarrier
initializations (`Site.fnc0`, pc 179) precedes the gate's barrier. The data warps read
`cu_seqlens_q[req]` (pc 34, `Site.ld 0`), `cu_seqlens_q[req + 1]` (pc 37, `Site.ld 1`) and
`seq_lens[req]` (pc 41, `Site.ld 2`); the query length follows the second, the request values
of pcs 42 to 129 the third. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

private abbrev p7 : List (Nat × Instr) := Cert.Paths0.path_entry_7

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

set_option hygiene false in
/-- A closed fact about the lane index `n < 256`, by evaluation. -/
local macro "pclosed" : tactic =>
  `(tactic| (clear * - hn; revert hn; revert n; decide +kernel))

/-- A frame through an overlay with symbolic values. -/
local macro "pfrr" : tactic =>
  `(tactic| exact fun r hr => (over_frame (by rfl) r hr).trans rfl)

/-- A step that writes an unknown value. -/
local macro "pwr'" : tactic =>
  `(tactic| (
    apply walk_write
    · rfl
    · decide
    · rfl
    · rfl
    · intro u1 hu1
      first
        | exact local_int_shape rfl rfl rfl hu1
        | exact local_move_shape rfl rfl (by simp) hu1
        | exact local_cvt_shape rfl hu1
    intro v
    pnorm))

/-- pcs 43 to 49: the bias count and the past words divided by 128. -/
private theorem seg1 {regs : Nat → Option Value} {cf : Option Bool} {P : BitVec 64}
    {Post : TState → Prop} (h482 : regs 482 = some (.bits 32 P))
    (k : ∀ regs' : Nat → Option Value,
      regs' 483 = some (.bits 32 (shru (positive (addi P (-1023))) 7)) →
      regs' 484 = some (.bits 32 (div128 P)) →
      (∀ r, r ∉ [625, 626, 483, 627, 628, 629, 484] → regs' r = regs r) →
      Walk L g (p7.drop 8) ⟨50, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 1) ⟨43, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero] at k ⊢
  rw [regs_over' regs]
  pex_step (ex_addi (by prd [h482]))
  pex_step (ex_pos (by prd []))
  pex_step (ex_shru (by prd []))
  pex_step (ex_shrs (by prd [h482]))
  pex_step (ex_shru (by prd []))
  pex_step (ex_add (by prd [h482]) (by prd []))
  pex_step (ex_shrs (by prd []))
  exact k _ (by prd []) (by prd []) (by pfrr)

/-- pcs 51 to 55: the bias of `seq + 127` toward zero, the bias offset and the blocks of `seq`. -/
private theorem seg2 {regs : Nat → Option Value} {cf : Option Bool} {S : BitVec 64}
    {Post : TState → Prop} (h630 : regs 630 = some (.bits 32 S))
    (k : ∀ regs' : Nat → Option Value,
      regs' 485 = some (.bits 32 (andi (add32 S (shru (shrs S 31) 25)) (-128))) →
      regs' 634 = some (.bits 32 (div128 S)) →
      (∀ r, r ∉ [630, 631, 632, 633, 634, 485] → regs' r = regs r) →
      Walk L g (p7.drop 14) ⟨56, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 9) ⟨51, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero] at k ⊢
  rw [regs_over' regs]
  pex_step (ex_shrs (by prd [h630]))
  pex_step (ex_shru (by prd []))
  pex_step (ex_add (by prd [h630]) (by prd []))
  pex_step (ex_shrs (by prd []))
  pex_step (ex_andi (by prd []))
  exact k _ (by prd []) (by prd []) (by pfrr)

/-- pcs 56 to 60: `splits + ~split` and the signed and clamped block counts. -/
private theorem seg3 {regs : Nat → Option Value} {cf : Option Bool} {X S : Nat} {N : BitVec 64}
    {Post : TState → Prop} (h478 : regs 478 = some (u32 X)) (h532 : regs 532 = some (b32 S))
    (h634 : regs 634 = some (.bits 32 N))
    (k : ∀ regs' : Nat → Option Value,
      regs' 636 = some (.bits 32 (add32 (BitVec.ofNat 64 S)
        (not32 (BitVec.ofNat 64 (X % 2 ^ 32))))) →
      regs' 486 = some (.bits 32 (iters S (X % 2 ^ 32) N)) →
      regs' 487 = some (.bits 32 (positive (iters S (X % 2 ^ 32) N))) →
      (∀ r, r ∉ [635, 636, 637, 486, 487] → regs' r = regs r) →
      Walk L g (p7.drop 19) ⟨61, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 14) ⟨56, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero] at k ⊢
  rw [regs_over' regs]
  pex_step (ex_not (by prd [h478, u32, b32]))
  pex_step (ex_add (by prd [h532, b32]) (by prd []))
  pex_step (ex_add (by prd []) (by prd [h634]))
  refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => exec_div (n := S)
    (by prd []) (by prd [h532]) hu) ?_
  pnorm
  pex_step (ex_pos (by prd []))
  exact k _ (by prd []) (by prd []) (by prd []) (by pfrr)

private theorem mul6_u32 (Y : Nat) : truncBits 32 (truncBits 32 (BitVec.ofNat 64 (Y % 2 ^ 32)) *
    i32 6) = BitVec.ofNat 64 (Y * 6 % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have h6 : i32 6 = BitVec.ofNat 64 6 := by decide
  rw [h6]
  simp only [truncBits, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod Y 6]
  have hy : Y % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  generalize Y % 2 ^ 32 = y at hy ⊢
  have h1 : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (by omega)
  have h2 : y % 2 ^ 32 = y := Nat.mod_eq_of_lt hy
  have h3 : y * 6 % 2 ^ 64 = y * 6 := Nat.mod_eq_of_lt (by omega)
  simp only [h1, h2, h3, show (6 : Nat) % 2 ^ 32 = 6 from rfl]

/-- The guard of query row group `k` of lane `tid` for a query length `q`. -/
private def qOn (tid k : Nat) (q : BitVec 64) : Bool :=
  decide (tid / 8 % 16 + 16 * k < 60) &&
    scmp .gt .s q (BitVec.ofNat 64 ((tid / 8 % 16 + 16 * k) * 10923 / 65536))

private theorem queryOn_qOn (tid k : Nat) (d : D) : queryOn tid k d = qOn tid k (qlen d) := rfl

private theorem walk_abs {rest : List (Nat × Instr)} {pc : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {P : TState → Prop} (F : (Nat → Option Value) → Prop) (hF : F regs)
    (k : ∀ r, F r → Walk L g rest ⟨pc, r, cf, 0, [], none⟩ P) :
    Walk L g rest ⟨pc, regs, cf, 0, [], none⟩ P := k regs hF

/-- The registers pcs 61 to 129 write. -/
private abbrev w45 : List Nat :=
  [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
    189, 644, 81, 82, 83, 39, 84, 645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064,
    2065, 2066, 2067, 2068, 2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650,
    651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 1951, 1952, 1953,
    1954, 40]

/-- The row pointer of query row group `gp` as pcs 84 to 128 compute it. -/
private def qPtrW (n Yc S QB : Nat) (X : BitVec 64) (gp : Nat) : Nat :=
  (Yc * 6 + qSumN n gp % 8) % 2 ^ 32 * 128 % 2 ^ 32 * 2 +
    (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat))

set_option linter.unusedSimpArgs false in
/-- pcs 117 to 129: the head offsets, the row pointers of the query row groups and
`warp == 0`. -/
private theorem seg45c {r2 : Nat → Option Value} {cf : Option Bool} {n Yc S QB : Nat}
    {X : BitVec 64} {Post : TState → Prop} (hn : n < 256)
    (g650 : r2 650 = some (b32 (qSumN n 0 % 8))) (g652 : r2 652 = some (b32 (qSumN n 1 % 8)))
    (g654 : r2 654 = some (b32 (qSumN n 2 % 8))) (g656 : r2 656 = some (b32 (qSumN n 3 % 8)))
    (g490 : r2 490 = some (u32 (Yc * 6)))
    (gorg : ∀ gp : Fin 4, r2 (2064 + 2 * gp.val) =
      some (b64 (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat))))
    (h464'' : r2 464 = some (b32 (n / 32)))
    (k : ∀ regs' : Nat → Option Value,
      regs' 40 = some (.pred (decide (n < 32))) →
      (∀ gp : Fin 4, regs' (1951 + gp.val) = some (b64 (qPtrW n Yc S QB X gp.val))) →
      (∀ r, r ∉ [657, 658, 659, 660, 661, 662, 663, 664, 1951, 1952, 1953, 1954, 40] →
        regs' r = r2 r) →
      Walk L g [] ⟨130, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 75) ⟨117, r2, cf, 0, [], none⟩ Post := by
  simp only [p7, Cert.Paths0.path_entry_7, List.drop]
  rw [regs_over' r2]
  have g2064 := gorg 0
  have g2066 := gorg 1
  have g2068 := gorg 2
  have g2070 := gorg 3
  try simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] at g2064 g2066 g2068 g2070

  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g650, b32]))
  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g652, b32]))
  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g654, b32]))
  pex_step (ex_add (by prd [g490, u32, b32]) (by prd [g656, b32]))
  iterate 4 pwalk_step []
  pex_step (ex_madwu (by prd []) (by prd [g2064, b64]) (by decide))
  pex_step (ex_madwu (by prd []) (by prd [g2066, b64]) (by decide))
  pex_step (ex_madwu (by prd []) (by prd [g2068, b64]) (by decide))
  pex_step (ex_madwu (by prd []) (by prd [g2070, b64]) (by decide))
  pex_step (ex_seteq (by prd [h464'', b32]))
  refine k _ ?_ ?_ (by pfrr)
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq]
    pclosed
  · intro gp
    have h8 : ∀ gp : Fin 4, qSumN n gp % 8 < 8 := fun gp => Nat.mod_lt _ (by decide)
    fin_cases gp <;>
    · pread []
      simp only [qPtrW, b64, Option.some.injEq, Value.bits.injEq, true_and]
      generalize sx S * sx (add32 X _).toNat = P
      have := h8 0
      have := h8 1
      have := h8 2
      have := h8 3
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
        Nat.reduceMod] at *
      apply BitVec.eq_of_toNat_eq
      simp only [truncBits, r32, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, BitVec.toNat_ofInt, Nat.reducePow, Nat.cast_pow, Int.reducePow,
        Int.reduceMod, Int.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff, ↓reduceIte,
        Nat.cast_ofNat]
      omega

set_option linter.unusedSimpArgs false in
/-- pcs 85 to 116: the token rows, their origins and the head offset. -/
private theorem seg45b {r : Nat → Option Value} {cf : Option Bool} {n Yc S QB : Nat}
    {X : BitVec 64} {vf : Value} {Post : TState → Prop} (hn : n < 256)
    (f641 : r 641 = some (b32 (qTokN n 3))) (f642 : r 642 = some (b32 (qTokN n 2)))
    (f643 : r 643 = some (b32 (qTokN n 1))) (f644 : r 644 = some (b32 (qTokN n 0)))
    (f182 : r 182 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16))))
    (f185 : r 185 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16 + 48))))
    (f186 : r 186 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 3))))
    (f187 : r 187 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 2))))
    (f188 : r 188 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 1))))
    (f189 : r 189 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 0))))
    (h610' : r 610 = some vf) (hvf : bitsOf vf = some X) (h526' : r 526 = some (b32 S))
    (h2018' : r 2018 = some (b64 QB)) (h479' : r 479 = some (u32 Yc))
    (k : ∀ r2 : Nat → Option Value,
      r2 650 = some (b32 (qSumN n 0 % 8)) → r2 652 = some (b32 (qSumN n 1 % 8)) →
      r2 654 = some (b32 (qSumN n 2 % 8)) → r2 656 = some (b32 (qSumN n 3 % 8)) →
      r2 490 = some (u32 (Yc * 6)) →
      (∀ gp : Fin 4, r2 (2064 + 2 * gp.val) =
        some (b64 (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat)))) →
      (∀ x, x ∉ [645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068,
        2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654,
        655, 656] → r2 x = r x) →
      Walk L g (p7.drop 75) ⟨117, r2, cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 42) ⟨84, r, cf, 0, [], none⟩ Post := by
  simp only [p7, Cert.Paths0.path_entry_7, List.drop] at k ⊢
  rw [regs_over' r]
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f644, b32]))
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f643, b32]))
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f642, b32]))
  pex_step (ex_add_bits (by prd [h610']) hvf (by prd [f641, b32]))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_mulws (by prd [h526', b32]) (by prd []))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_shl64_1 (by prd [b64]))
  pex_step (ex_add64 (by prd [h2018', b64]) (by prd [b64]))
  pex_step (ex_mul6 (by prd [h479', u32, b32]))
  iterate 16 pwalk_step [f182, f185, f186, f187, f188, f189]
  refine walk_abs (F := fun r2 => r2 650 = some (b32 (qSumN n 0 % 8)) ∧
      r2 652 = some (b32 (qSumN n 1 % 8)) ∧ r2 654 = some (b32 (qSumN n 2 % 8)) ∧
      r2 656 = some (b32 (qSumN n 3 % 8)) ∧ r2 490 = some (u32 (Yc * 6)) ∧
      (∀ gp : Fin 4, r2 (2064 + 2 * gp.val) =
        some (b64 (QB + 2 * (sx S * sx (add32 X (BitVec.ofNat 64 (qTokN n gp))).toNat)))) ∧
      ∀ x, x ∉ [645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068,
        2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654,
        655, 656] → r2 x = r x)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, by pfrr⟩ ?_
  rotate_left 4
  · pread []
    simp only [u32, b32, mul6_u32]
  · intro gp
    fin_cases gp <;>
    · pread []
      simp only [BitVec.toNat_ofNat, sx_mod2_64, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
      rfl
  rotate_left 1
  all_goals try (pread []; simp only [b32, Option.some.injEq, Value.bits.injEq, true_and]; pclosed)
  rintro r2 ⟨g650, g652, g654, g656, g490, gorg, fr2⟩
  exact k r2 g650 g652 g654 g656 g490 gorg fr2

set_option linter.unusedSimpArgs false in
/-- pcs 61 to 83: the lane's row data and the query guards. -/
private theorem seg45a {regs : Nat → Option Value} {cf : Option Bool} {n : Nat}
    {Y : BitVec 64} {Post : TState → Prop} (hn : n < 256)
    (h462 : regs 462 = some (b32 n)) (h481 : regs 481 = some (.bits 32 Y))
    (k : ∀ r' : Nat → Option Value,
      r' 488 = some (b32 (n % 128)) →
      r' 81 = some (.pred (qOn n 0 (truncBits 32 Y))) →
      r' 82 = some (.pred (qOn n 1 (truncBits 32 Y))) →
      r' 83 = some (.pred (qOn n 2 (truncBits 32 Y))) →
      r' 84 = some (.pred (qOn n 3 (truncBits 32 Y))) → r' 489 = some (b32 (n % 8 * 8)) →
      r' 641 = some (b32 (qTokN n 3)) → r' 642 = some (b32 (qTokN n 2)) →
      r' 643 = some (b32 (qTokN n 1)) → r' 644 = some (b32 (qTokN n 0)) →
      r' 182 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16))) →
      r' 185 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16 + 48))) →
      r' 186 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 3))) →
      r' 187 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 2))) →
      r' 188 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 1))) →
      r' 189 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 0))) →
      (∀ x, x ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
        189, 644, 81, 82, 83, 39, 84] → r' x = regs x) →
      Walk L g (p7.drop 42) ⟨84, r', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 19) ⟨61, regs, cf, 0, [], none⟩ Post := by
  dsimp only [p7, Cert.Paths0.path_entry_7, List.drop_succ_cons, List.drop_zero]
  simp only [p7, Cert.Paths0.path_entry_7, List.drop] at k
  rw [regs_over' regs]
  pex_step (ex_andi (by prd [h462, b32]))
  refine walk_ev rfl (by decide) rfl rfl (exec_bfe (n := n) (by pread [h462]) (by omega)
    bfe_tid) ?_
  pnorm
  pex_step (ex_ori (by prd []))
  pwalk_step [h462, b32]
  pwalk_step []
  pex_step (ex_cvt16 (by prd []))
  pex_step (ex_or16 (by prd []))
  pex_step (ex_or16 (by prd []))
  pex_step (ex_setltu (by prd []))
  pex_step (ex_cvt16 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_mulhi16 (by prd []))
  pex_step (ex_cvt32 (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_setgt (by prd [h481]) (by prd []))
  pex_step (ex_andp (by prd []) (by prd []))
  refine walk_abs (F := fun r => r 488 = some (b32 (n % 128)) ∧
      r 81 = some (.pred (qOn n 0 (truncBits 32 Y))) ∧
      r 82 = some (.pred (qOn n 1 (truncBits 32 Y))) ∧
      r 83 = some (.pred (qOn n 2 (truncBits 32 Y))) ∧
      r 84 = some (.pred (qOn n 3 (truncBits 32 Y))) ∧ r 489 = some (b32 (n % 8 * 8)) ∧
      r 641 = some (b32 (qTokN n 3)) ∧ r 642 = some (b32 (qTokN n 2)) ∧
      r 643 = some (b32 (qTokN n 1)) ∧ r 644 = some (b32 (qTokN n 0)) ∧
      r 182 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16))) ∧
      r 185 = some (.bits 16 (BitVec.ofNat 64 (n / 8 % 16 + 48))) ∧
      r 186 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 3))) ∧
      r 187 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 2))) ∧
      r 188 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 1))) ∧
      r 189 = some (.bits 16 (BitVec.ofNat 64 (qTokN n 0))) ∧
      ∀ x, x ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
        189, 644, 81, 82, 83, 39, 84] → r x = regs x)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by pfrr⟩ ?_
  · pread []
    simp only [b32, Option.some.injEq, Value.bits.injEq, true_and]
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem,
      show n / 8 % 16 + 16 * 0 < 60 by omega, decide_true, Bool.true_and]
    congr 1
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem,
      show n / 8 % 16 + 16 * 1 < 60 by omega, decide_true, Bool.true_and]
    congr 1
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem,
      show n / 8 % 16 + 16 * 2 < 60 by omega, decide_true, Bool.true_and]
    congr 1
    pclosed
  · pread []
    simp only [Option.some.injEq, Value.pred.injEq, qOn, scmp, r32, truncBits_idem]
    congr 1
    · pclosed
    · congr 1
      pclosed
  all_goals try (pread []; simp only [b32, Option.some.injEq, Value.bits.injEq, true_and]; pclosed)
  rintro r ⟨f488, f81, f82, f83, f84, f489, f641, f642, f643, f644, f182, f185, f186, f187, f188,
    f189, fr⟩
  exact k r f488 f81 f82 f83 f84 f489 f641 f642 f643 f644 f182 f185 f186 f187 f188 f189 fr

/-- pcs 61 to 129: the lane's row data, the query guards, the head offset and `warp == 0`. -/
private theorem seg45 {regs : Nat → Option Value} {cf : Option Bool} {n Yc S QB : Nat}
    {Y X : BitVec 64} {vf : Value} {Post : TState → Prop} (hn : n < 256)
    (h462 : regs 462 = some (b32 n)) (h464 : regs 464 = some (b32 (n / 32)))
    (h479 : regs 479 = some (u32 Yc)) (h481 : regs 481 = some (.bits 32 Y))
    (h610 : regs 610 = some vf) (hvf : bitsOf vf = some X)
    (h526 : regs 526 = some (b32 S)) (h2018 : regs 2018 = some (b64 QB))
    (k : ∀ regs' : Nat → Option Value,
      regs' 488 = some (b32 (n % 128)) →
      regs' 81 = some (.pred (qOn n 0 (truncBits 32 Y))) →
      regs' 82 = some (.pred (qOn n 1 (truncBits 32 Y))) →
      regs' 83 = some (.pred (qOn n 2 (truncBits 32 Y))) →
      regs' 84 = some (.pred (qOn n 3 (truncBits 32 Y))) →
      regs' 490 = some (u32 (Yc * 6)) →
      regs' 40 = some (.pred (decide (n < 32))) →
      regs' 489 = some (b32 (n % 8 * 8)) →
      (∀ gp : Fin 4, regs' (1951 + gp.val) = some (b64 (qPtrW n Yc S QB X gp.val))) →
      (∀ r, r ∉ w45 → regs' r = regs r) →
      Walk L g [] ⟨130, regs', cf, 0, [], none⟩ Post) :
    Walk L g (p7.drop 19) ⟨61, regs, cf, 0, [], none⟩ Post := by
  refine seg45a hn h462 h481 fun r f488 f81 f82 f83 f84 f489 f641 f642 f643 f644 f182 f185 f186
    f187 f188 f189 fr => ?_
  have h464' : r 464 = some (b32 (n / 32)) := (fr 464 (by decide)).trans h464
  refine seg45b hn f641 f642 f643 f644 f182 f185 f186 f187 f188 f189
    ((fr 610 (by decide)).trans h610) hvf ((fr 526 (by decide)).trans h526)
    ((fr 2018 (by decide)).trans h2018) ((fr 479 (by decide)).trans h479)
    fun r2 g650 g652 g654 g656 g490 gorg fr2 => ?_
  refine seg45c hn g650 g652 g654 g656 g490 gorg ((fr2 464 (by decide)).trans h464')
    fun r3 h40 hptr fr3 => ?_
  refine k r3 ?_ ?_ ?_ ?_ ?_ ?_ h40 ?_ hptr ?_
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f488)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f81)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f82)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f83)
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f84)
  · exact (fr3 _ (by decide)).trans g490
  · exact (fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans f489)
  · intro x hx
    have s3 : x ∉ [657, 658, 659, 660, 661, 662, 663, 664, 1951, 1952, 1953, 1954, 40] :=
      fun hw => hx ((by decide : ∀ y ∈ _, y ∈ w45) x hw)
    have s2 : x ∉ [645, 646, 647, 648, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068,
        2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196, 197, 649, 650, 651, 652, 653, 654,
        655, 656] :=
      fun hw => hx ((by decide : ∀ y ∈ _, y ∈ w45) x hw)
    have s1 : x ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642, 188, 643,
        189, 644, 81, 82, 83, 39, 84] :=
      fun hw => hx ((by decide : ∀ y ∈ _, y ∈ w45) x hw)
    exact (fr3 x s3).trans ((fr2 x s2).trans (fr x s1))

private theorem not32_u32 (X : Nat) :
    not32 (BitVec.ofNat 64 (X % 2 ^ 32)) = not32 (BitVec.ofNat 64 X) := by
  simp only [not32, r32, trunc_u32]

private theorem iters_u32 (S X : Nat) (N : BitVec 64) : iters S (X % 2 ^ 32) N = iters S X N := by
  simp only [iters, not32_u32]

/-- The registers the prologue writes are prologue writes. -/
private theorem nw {r : Nat} (hr : r ∉ prologueWrites) {W : List Nat}
    (hW : W.all (fun k => decide (k ∈ prologueWrites)) = true) : r ∉ W := fun h =>
  hr (by simpa using List.all_eq_true.mp hW r h)

/-- `max.s32` of a pointer has no rule. -/
private theorem max_ptr {t u : TState} {d a : Nat} {k : Int} {pw : Nat} {gen : Bool}
    {sp : PtrTarget} {off : BitVec 64} (ha : t.regs a = some (.ptr pw gen sp off)) :
    execLocal L g t (.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm k]⟩) ≠
      .ok u := by
  have hrule : (Op.int ⟨.max false, .int .s 32, false, [some d], [.reg a, .imm k]⟩).rule =
      some .threadInt := rfl
  obtain ⟨f, hf⟩ := readBits_ptr (L := L) (g := g) (w := 32) ha
  simp only [execLocal, hrule, execInt, DType.width, hf, bind, Except.bind, ne_eq, reduceCtorEq,
    not_false_eq_true]

/-- A 64-bit address word of the request loads, by the numbers. -/
local macro "p64" : tactic => `(tactic| (
  try simp only [show (some IType.u == some IType.s) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, show (truncBits 32 (BitVec.ofInt 64 4)).toNat = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, ctaZ, reqOf,
    reqAddr, Fin.isValue, Int.reduceToNat, Int.reduceMod, Nat.cast_ofNat]
  omega))

private theorem sreg_ctaid (L : Launch) (g : Nat) (d : Dim) :
    sregValue L g ⟨.ctaid, some d⟩ = some ((L.ctaidOf (g / L.block)).get d) := rfl

/-- **The entry**: the `setmaxnreg` at pc 27, then the coordinates and the first address. -/
theorem step_sMax (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.sMax, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard0.instr_setMaxReg_0) Cert.Shard0.code_setMaxReg_0 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_set_max_reg Cert.Shard0.code_setMaxReg_0 Cert.Shard0.code_setMaxReg_0
    (by decide)] at hf
  obtain ⟨_, -, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, -⟩ := ha
  refine post_walk (d' := ⟨.ld 0, a, b, c, e, f⟩) rfl Cert.Paths0.path_entry_4_ok ?_
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 27 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  obtain ⟨h3, h462, h463, h464, h532, h531, h530, h529, h528, h2020, h1949, h534, h527, h526,
    h2022, h2021, h2019, h2018⟩ := entry_regs (regs := regs) hR hF
  rw [next_over]
  dsimp only [Cert.Paths0.path_entry_4]
  pwalk [sreg_ctaid, h2022]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ?_, ?_⟩
  · simp only [Regs, Coords, ReqRegs, rX, rY, rZ, rReq, rReq4]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ => ?_⟩ <;> pval []
    · p64
    · p64
  · exact hi.1
  · simp [Payload, Site.pc]

/-- **The fence after the initializations**: the gate's barrier follows. -/
theorem step_fnc0 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.fnc0, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard0.instr_fence_0) Cert.Shard0.code_fence_0 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_fence_proxy Cert.Shard0.code_fence_0 Cert.Shard0.code_fence_0] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  have h130 : 130 ≤ Site.pc .fnc0 := by decide
  refine .inr (.inl ⟨⟨.bar2, a, b, c, e, f⟩, rfl, reach_here ⟨⟨R0, ?_, hsub, hacc, hfl, hR, hF,
    hr⟩, trivial, payload_keep hi.2 h130 rfl rfl⟩⟩)
  show t.pc + 1 = _
  rw [hpc]
  rfl

/-- The shape of a request load: a weak global `ld.b32` into one register. -/
private theorem ld_shape (ins : Instr) (r base : Nat)
    (h : ins = ⟨none, .mem ⟨.load, some .global, .weak, none, .int .b 32, 1, .same, false, false,
      ⟨none, none, none, none, none⟩, ⟨.reg base 64, 0⟩, [some r], [], false⟩⟩) :
    ∃ a, ins = ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧ a.locSpace? = some .global ∧
      a.addr.base = .reg base 64 ∧ a.kind = .load ∧ a.sem = .weak ∧ a.nc = false ∧
      a.regs = [r] ∧ (Op.mem a).isLocal = false := by
  subst h; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The first request load** (`cu_seqlens_q[req]`, pc 34). -/
theorem step_ld0 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ld 0, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ :=
    ld_shape Cert.Shard0.instr_load_1 610 2055 rfl
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard0.code_load_1) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, h2055, h2058⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  replace h2058 : regs 2058 = some (b64 (4 * reqOf L g)) := by
    rw [← rReq4]; exact h2058 (by decide)
  replace h2055 : regs 2055 = some (b64 (reqAddr Q L g 0)) := by
    rw [show 2055 = regReq 0 from (rReq 0).symm]; exact h2055
  obtain rfl : pc = 34 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    have hn : next Q L g ⟨.ld 0, a, b, c, e, f⟩ ⟨Site.pc (.ld 0), .rd acc bs⟩ =
        some (some ⟨.ld 1, v, b, c, e, f⟩) := by
      simp [next, hv]; rfl
    rw [afterLoad_over hv]
    refine post_walk hn Cert.Paths0.path_entry_5_ok ?_
    simp only [Cert.Paths0.path_entry_5]
    pwalk [h2055]
    apply walk_nil
    obtain ⟨-, h1, h2⟩ := hi.1
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ⟨h1, h2⟩, ?_⟩
    · refine ⟨coords_keep hco (by pkeep), ?_, ?_, fun _ => ?_⟩
      · rw [rFirst]; pval []
      · rw [rReq]; pval [h2055]; p64
      · rw [rReq4]; pval [h2058]
    · simp [Payload, Site.pc]

/-- **The second request load** (`cu_seqlens_q[req + 1]`, pc 37) and the query length. -/
theorem step_ld1 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ld 1, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ :=
    ld_shape Cert.Shard0.instr_load_2 611 2056 rfl
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard0.code_load_2) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, h610, -, h2058⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  replace h2058 : regs 2058 = some (b64 (4 * reqOf L g)) := by
    rw [← rReq4]; exact h2058 (by decide)
  obtain rfl : pc = 37 := hpc
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  have h2021 := (entry_regs (regs := regs) hR hF).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  replace h610 : regs 610 = some a := by rw [← rFirst]; exact h610
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    have hn : next Q L g ⟨.ld 1, a, b, c, e, f⟩ ⟨Site.pc (.ld 1), .rd acc bs⟩ =
        some (some ⟨.ld 2, a, v, c, e, f⟩) := by
      simp [next, hv]; rfl
    rw [afterLoad_over hv]
    refine post_walk hn Cert.Paths0.path_entry_6_ok ?_
    simp only [Cert.Paths0.path_entry_6]
    refine walk_sub (va := v) (vb := a) rfl (by decide) rfl (by pread []) (by pread [h610])
      fun hbits _ => ?_
    pnorm
    pwalk [h2021, h2058]
    apply walk_nil
    obtain ⟨-, h2⟩ := hi.1
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, h2, ?_⟩
    · refine ⟨coords_keep hco (by pkeep), ?_, ?_, ?_, fun h => absurd h (by decide)⟩
      · rw [rFirst]; pval [h610]
      · rw [rLen]; pval [lenV]
      · rw [rReq]; pval []; p64
    · exact ⟨fun _ => hbits, fun h => absurd h (by simp [Site.pc])⟩

theorem step_ld2 (hp : Pre Q L m) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ld 2, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hr, hl, hb, hk, hs, hnc, hregs, hloc⟩ :=
    ld_shape Cert.Shard0.instr_load_3 612 2057 rfl
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard0.code_load_3) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires hr hl hb hk hs hnc hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, h610, h481, -⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : pc = 41 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  obtain rfl : fault = none := hfl
  replace h610 : regs 610 = some a := by rw [← rFirst]; exact h610
  replace h481 : regs 481 = some (subValue b a) := by rw [← rLen]; exact h481
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.mp (hi.2.1 (by simp [Site.pc]))
  obtain ⟨-, h462, -, h464, h532, -, -, -, -, -, -, -, -, h526, -, -, -, h2018⟩ :=
    entry_regs (regs := regs) hR hF
  obtain ⟨h478, h479, h480⟩ := coords_iff.mp hco
  replace h478 : regs 478 = some (u32 (ctaX L g)) := h478
  replace h479 : regs 479 = some (u32 (ctaY L g)) := h479
  replace h480 : regs 480 = some (u32 (ctaZ L g)) := h480
  have htid : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  rw [hregs]
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    have hn : next Q L g ⟨.ld 2, a, b, c, e, f⟩ ⟨Site.pc (.ld 2), .rd acc bs⟩ =
        some (some ⟨.el 0, a, b, v, e, f⟩) := by
      simp [next, hv]; rfl
    rw [afterLoad_over hv]
    refine post_walk hn Cert.Paths0.path_entry_7_ok ?_
    refine walk_sub (va := v) (vb := subValue b a) (rest := p7.drop 1) rfl (by decide) rfl
      (by prd []) (by prd [h481]) fun hlen hbits => ?_
    have hlen' : subValue b a = .bits 32 (sub32 (word b) (word a)) := by
      cases b <;> simp_all [subValue, bitsOf]
    by_cases hptr : ∃ pw gen sp off, v = .ptr pw gen sp off
    · obtain ⟨pw, gen, sp, off, rfl⟩ := hptr
      simp only [subValue]
      pnorm
      refine walk_local rfl (by decide) rfl rfl fun u1 hu => ?_
      have hrule : (Op.int ⟨.add, .int .s 32, false, [some 625], [.reg 482, .imm (-1023)]⟩).rule =
          some .threadInt := rfl
      simp only [execLocal, hrule] at hu
      obtain ⟨q, rfl⟩ := add_ptr (by prd []) hu
      pnorm
      exact walk_local rfl (by decide) rfl rfl fun u2 hu2 => absurd hu2 (max_ptr (by prd []))
    · have hnp : ∀ pw gen sp off, v ≠ .ptr pw gen sp off := fun pw gen sp off h =>
        hptr ⟨pw, gen, sp, off, h⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hbits hnp)
      have hsv : subValue v (subValue b a) = .bits 32 (sub32 (word v) (word (subValue b a))) := by
        cases v with
        | ptr => simp [bitsOf] at hx
        | _ => rfl
      rw [hsv, hlen']
      pnorm
      refine seg1 (by prd []) fun r1 h483 h484 f1 => ?_
      rw [regs_over' r1]
      refine walk_addi (va := v) (x := x) rfl (by decide) rfl
        ((f1 612 (by decide)).trans (by prd [])) hx ?_
      pnorm
      refine seg2 (by prd []) fun r2 h485 h634 f2 => ?_
      have f2' : ∀ r, r ∉ [630, 631, 632, 633, 634, 485] → r2 r = r1 r := fun r hr =>
        (f2 r hr).trans (over_frame (W := [630]) (by rfl) r
          (fun h => hr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))))
      refine seg3 (X := ctaX L g) (S := Q.splits)
        ((f2' 478 (by decide)).trans ((f1 478 (by decide)).trans (by prd [h478])))
        ((f2' 532 (by decide)).trans ((f1 532 (by decide)).trans (by prd [h532]))) h634
        fun r3 h636 h486 h487 f3 => ?_
      refine seg45 (n := g % L.block) (Yc := ctaY L g) htid
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h462]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h464]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h479]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h481, hlen']))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h610])))) hxa
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h526]))))
        ((f3 _ (by decide)).trans ((f2' _ (by decide)).trans ((f1 _ (by decide)).trans
          (by prd [h2018]))))
        fun r4 h488 hq0 hq1 hq2 hq3 h490 h40 h489 hptr f4 => ?_
      apply walk_nil
      have wv : word v = truncBits 32 x := by simp only [word, hx, Option.getD]
      have ch : ∀ r, r ∉ prologueWrites → r4 r = toRegsOver [(482, .bits 32 (sub32 (word v)
          (word (.bits 32 (sub32 (word b) (word a)))))), (612, v)] regs r := fun r hr => by
        rw [f4 _ (nw hr (by rw [writes_eq]; decide)), f3 _ (nw hr (by rw [writes_eq]; decide)),
          f2' _ (nw hr (by rw [writes_eq]; decide)), f1 _ (nw hr (by rw [writes_eq]; decide))]
      have via : ∀ r, r ∉ [488, 638, 639, 640, 489, 182, 183, 184, 38, 185, 186, 641, 187, 642,
          188, 643, 189, 644, 81, 82, 83, 39, 84, 645, 646, 647, 648, 2059, 2060, 2061, 2062,
          2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 490, 190, 191, 192, 193, 194, 195, 196,
          197, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664,
          1951, 1952, 1953, 1954, 40] → r ∉ [635, 636, 637, 486, 487] →
          r ∉ [630, 631, 632, 633, 634, 485] → r4 r = r1 r :=
        fun r h4 h3 h2 => (f4 r h4).trans ((f3 r h3).trans (f2' r h2))
      refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, fun r hr => (ch r hr).trans ?_, ?_⟩, trivial, ?_⟩
      · rw [over_frame (W := [482, 612]) (by rfl) r (nw hr (by rw [writes_eq]; decide))]
        exact hF r hr
      · refine ⟨coords_iff.mpr ⟨?_, ?_, ?_⟩, request_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd rfl h⟩
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h478]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h479]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h480]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h610]))
        · exact (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans (by prd [h481]))
        · refine (via _ (by decide) (by decide) (by decide)).trans
            ((f1 _ (by decide)).trans ?_)
          pread []
          simp only [priorV, lenV]
          rw [hsv, hlen']
        · refine (via _ (by decide) (by decide) (by decide)).trans (h483.trans ?_)
          simp only [priorV, lenV]
          rw [hsv, hlen']
          simp only [addi, r32, truncBits_idem, bitsOf, Option.getD_some]
        · refine (via _ (by decide) (by decide) (by decide)).trans (h484.trans ?_)
          simp only [priorV, lenV]
          rw [hsv, hlen']
          simp only [div128, add32, shrs, shru, r32, truncBits_idem, bitsOf, Option.getD_some]
        · refine (f4 _ (by decide)).trans ((f3 _ (by decide)).trans (h485.trans ?_))
          simp only [biased, seq127]
          rw [wv]
          simp only [addi, r32, truncBits_idem]
        · refine (f4 _ (by decide)).trans (h636.trans ?_)
          simp only [shiftW, not32_u32]
        · refine (f4 _ (by decide)).trans (h486.trans ?_)
          simp only [numW, seq127]
          rw [wv, iters_u32]
          simp only [addi, r32, truncBits_idem]
        · refine (f4 _ (by decide)).trans (h487.trans ?_)
          simp only [numW, seq127]
          rw [wv, iters_u32]
          simp only [addi, r32, truncBits_idem]
        · exact h488
        · exact h490
        · exact h40
        on_goal 5 =>
          refine ⟨?_, fun gp => ?_⟩
          · rw [rLaneCol]; exact h489
          · rw [rQPtr]
            change r4 (1951 + gp.val) = _
            rw [hptr gp]
            simp only [qPtrW, qPtrN, qHoffN, qOrigN, word, hxa, Option.getD_some, add32, r32,
              truncBits_idem, tidOf, ctaY]
        all_goals
          rw [queryOn_qOn]
          first
            | refine hq0.trans ?_
            | refine hq1.trans ?_
            | refine hq2.trans ?_
            | refine hq3.trans ?_
          simp only [qlen, hlen', word, bitsOf, Option.getD]
      · exact ⟨fun _ => by rw [hxa]; rfl, fun _ => ⟨_, hlen'⟩⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end

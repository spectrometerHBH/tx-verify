-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard3
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Base

/-! ## Ref.SoftmaxV5Num -/

section

public section

/-! # Word arithmetic of the softmax control code (`Ref/SoftmaxV5Num.lean`)

Every integer value the evaluation of a control path produces is rewritten to
`BitVec.ofNat 64 e` with `e` a natural-number expression (`nf_*`); an equation of two words is
then an equation modulo `2 ^ 64` for `omega`. Words that depend only on the thread index are
checked for each of the 256 threads (`forall_tid`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert

/-! ## Paths of the code shards -/

/-- The instruction at `pc` in the decoded softmax slices. -/
@[expose] def slook (pc : Nat) : Option Instr :=
  if pc < 1024 then
    shardInstr (
      Decoded.code16 ++ Decoded.code17 ++ Decoded.code18 ++ Decoded.code19 ++
      Decoded.code20 ++ Decoded.code21 ++ Decoded.code22 ++ Decoded.code23 ++
      Decoded.code24 ++ Decoded.code25 ++ Decoded.code26 ++ Decoded.code27 ++
      Decoded.code28 ++ Decoded.code29 ++ Decoded.code30 ++ Decoded.code31) 512 pc
  else if pc < 1536 then
    shardInstr (
      Decoded.code32 ++ Decoded.code33 ++ Decoded.code34 ++ Decoded.code35 ++
      Decoded.code36 ++ Decoded.code37 ++ Decoded.code38 ++ Decoded.code39 ++
      Decoded.code40 ++ Decoded.code41 ++ Decoded.code42 ++ Decoded.code43 ++
      Decoded.code44 ++ Decoded.code45 ++ Decoded.code46 ++ Decoded.code47) 1024 pc
  else if pc < 2048 then
    shardInstr (
      Decoded.code48 ++ Decoded.code49 ++ Decoded.code50 ++ Decoded.code51 ++
      Decoded.code52 ++ Decoded.code53 ++ Decoded.code54 ++ Decoded.code55 ++
      Decoded.code56 ++ Decoded.code57 ++ Decoded.code58 ++ Decoded.code59 ++
      Decoded.code60 ++ Decoded.code61 ++ Decoded.code62 ++ Decoded.code63) 1536 pc
  else if pc < 2560 then
    shardInstr (
      Decoded.code64 ++ Decoded.code65 ++ Decoded.code66 ++ Decoded.code67 ++
      Decoded.code68 ++ Decoded.code69 ++ Decoded.code70 ++ Decoded.code71 ++
      Decoded.code72 ++ Decoded.code73 ++ Decoded.code74 ++ Decoded.code75 ++
      Decoded.code76 ++ Decoded.code77 ++ Decoded.code78 ++ Decoded.code79) 2048 pc
  else
    shardInstr (
      Decoded.code80 ++ Decoded.code81 ++ Decoded.code82 ++ Decoded.code83 ++
      Decoded.code84 ++ Decoded.code85 ++ Decoded.code86 ++ Decoded.code87 ++
      Decoded.code88 ++ Decoded.code89) 2560 pc

/-- The path through the given pcs. -/
@[expose] def spath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc => (pc, (slook pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceSPath (spath _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

theorem slook_code {pc : Nat} {ins : Instr} (h : slook pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold slook at h
  split at h
  · exact shard_code Cert.Shard1.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard2.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard3.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard4.shardCode_ok h
  · exact shard_code Cert.Shard5.shardCode_ok h

/-- A path through pcs of the shards is certified. -/
theorem spath_table {pcs : List Nat} (h : (pcs.all fun pc => (slook pc).isSome) = true) :
    checkCodeTable kernel (spath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [spath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨slook_code hi, ih h.2⟩

/-- The instruction at a pc of the shards. -/
theorem code_at {pc : Nat} (h : (slook pc).isSome = true) :
    kernel.code[pc]? = some ((slook pc).getD ⟨none, .ret⟩) := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  rw [slook_code hi, hi]; rfl

/-- The pcs of a path lie in the softmax code. -/
theorem spath_region {pcs : List Nat}
    (h : (pcs.all fun pc => decide (574 ≤ pc ∧ pc < 2332) || decide (2560 ≤ pc ∧ pc < 2566)) =
      true) : ∀ e ∈ spath pcs, e.1 ∈ regionPcs := by
  intro e he
  obtain ⟨pc, hm, rfl⟩ := List.mem_map.mp he
  have := List.all_eq_true.mp h pc hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact mem_region this

theorem nf_ofInt (i : Int) :
    BitVec.ofInt 64 i = BitVec.ofNat 64 (i % 18446744073709551616).toNat := by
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
theorem nf_toNat (w a : Nat) : (BitVec.ofNat w a).toNat = a % 2 ^ w := by
  rw [BitVec.toNat_ofNat]
theorem nf_zero : (0 : BitVec 64) = BitVec.ofNat 64 0 := rfl
theorem nf_mod64_32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd a (by decide)
theorem nf_mod32_64 (a : Nat) : a % 4294967296 % 18446744073709551616 = a % 4294967296 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide))
theorem nf_eq (a b : Nat) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔
    a % 18446744073709551616 = b % 18446744073709551616 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- The signed value of a word below `2 ^ 31`. -/
theorem toSigned_small {a : Nat} (h : a < 2 ^ 31) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) = a := by
  unfold toSigned truncBits
  simp only [BitVec.toNat_ofNat]
  split <;> omega

/-- The signed value of a word below `2 ^ 32`: negative from `2 ^ 31`. -/
theorem toSigned_word {a : Nat} (h : a < 2 ^ 32) :
    toSigned 32 (truncBits 32 (BitVec.ofNat 64 a)) =
      if a < 2 ^ 31 then (a : Int) else a - 2 ^ 32 := by
  unfold toSigned truncBits
  simp only [BitVec.toNat_ofNat]
  split <;> split <;> omega

theorem ofInt_ofNat64 (k : Nat) : BitVec.ofInt 64 (Int.ofNat k) = BitVec.ofNat 64 k :=
  BitVec.ofInt_natCast 64 k

/-- A statement about every thread index of the 256 threads of a CTA, checked one by one. -/
theorem forall_tid {P : Nat → Prop} (h : ∀ k : Fin 256, P k.val) : ∀ n, n < 256 → P n :=
  fun n hn => h ⟨n, hn⟩

set_option hygiene false in
/-- Normalize words and signed readings, read the Boolean predicates as propositions, unfold
the row functions `ts`, then close by `omega`. Unhygienic: with hygiene the final `omega` fails
on goals that the same tactic sequence closes when written out at the use site. -/
macro "nf_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.pred.injEq, Value.bits.injEq, b32, b64, u32, true_and,
    BitVec.ofInt_natCast, BitVec.ofInt_ofNat, ofInt_ofNat64, nf_trunc, nf_add, nf_mul, nf_eq,
    BitVec.toNat_ofNat, toSigned, Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.add_sub_cancel,
    Nat.reducePow, Nat.reduceSub, Nat.reduceMod, $ts,*]
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals (try simp only [validRow, tokenFits, preEnabled, nextEnabled])
  all_goals (try rw [Bool.eq_iff_iff])
  all_goals (try simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
  all_goals (try simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMod, $ts,*])
  all_goals (try split_ifs)
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals (first | omega | (constructor <;> intro <;> omega))))

end PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax

end
end

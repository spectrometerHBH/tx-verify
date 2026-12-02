-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashAttn4Fwd.Data.CodeWindows
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Tactics.PccClose


public section

/-! # Shared path and register lemmas for the softmax warps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ## 1. Paths of the code shards -/

/-- The instruction at `pc` in the shards the softmax warps' paths cross. -/
@[expose] def slook (pc : Nat) : Option Instr :=
  if pc < 1536 then shardInstr Decoded.window2 1024 pc
  else if pc < 2048 then shardInstr Decoded.window3 1536 pc
  else if pc < 2560 then shardInstr Decoded.window4 2048 pc
  else if pc < 3072 then shardInstr Decoded.window5 2560 pc
  else if pc < 3584 then shardInstr Decoded.window6 3072 pc
  else if pc < 4096 then shardInstr Decoded.window7 3584 pc
  else shardInstr Decoded.window9 4608 pc

/-- The path through the given PCs. -/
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
  · exact shard_code Cert.Shard2.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard3.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard4.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard5.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard6.shardCode_ok h
  split at h
  · exact shard_code Cert.Shard7.shardCode_ok h
  · exact shard_code Cert.Shard9.shardCode_ok h

/-- A path through PCs of the shards is certified. -/
theorem spath_table {pcs : List Nat} (h : (pcs.all fun pc => (slook pc).isSome) = true) :
    checkCodeTable kernel (spath pcs) := by
  induction pcs with
  | nil => rfl
  | cons pc pcs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h.1
    simp only [spath, List.map_cons, checkCodeTable, List.cons.injEq, hi, Option.getD_some]
    exact ⟨slook_code hi, ih h.2⟩

/-- The instruction of a site, from the shards. -/
theorem code_at {pc : Nat} (h : (slook pc).isSome = true) :
    kernel.code[pc]? = some ((slook pc).getD ⟨none, .ret⟩) := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  rw [slook_code hi, hi]; rfl

/-! ## 2. Registers as overlays -/

theorem regsHold_iff {t : TState} : ∀ {l : List (Nat × Value)}, RegsHold t l ↔ Holds t.regs l
  | [] => Iff.rfl
  | (_, _) :: _ => and_congr Iff.rfl regsHold_iff

/-- A state of `d` is the overlay of its registers on its register file. -/
theorem atD_over {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t = ⟨d.site.pc, toRegsOver (regTbl L g d) t.regs, t.cf, d.site.sub, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr, -⟩ := h
  rw [toRegsOver_eq_of_holds (regsHold_iff.mp hr)]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-! ## 3. Register names as numbers -/

theorem regs_base : rTot = 3906 ∧ rWarp = 336 ∧ rSmem = 337 ∧ rLead = 342 ∧ rSk = 665 ∧
    rCluster = 3936 ∧ rB240 = 343 ∧ rB256 = 970 ∧ rB192 = 3250 ∧ rB272 = 3251 := by
  decide +kernel

theorem regs_loop : rTripsM1 = 404 ∧ rPLead = 405 ∧ rP2Lead = 406 ∧ rGrid = 407 ∧
    rNamed = 1017 ∧ rScale = 3901 ∧ rScalePair = 4109 ∧ rWork = 3930 ∧ rStatsPar = 3934 ∧
    rTilePar = 3935 := by
  decide +kernel

theorem regs_site : rStats0Bar = 1006 ∧ rStage = 1101 ∧ rScore0Bar = 1007 ∧ rMax = 3932 ∧
    rSum = 3933 ∧ rTrip = 3931 ∧ rStats1Bar = 1974 ∧ rStats1Par = 1975 ∧ rNoLoop = 278 ∧
    rScore1Bar = 1980 ∧ rRow0 = 2053 ∧ rTid = 2054 ∧ rScaleT = 3902 ∧ rAlphaAddr = 2395 ∧
    rLAddr = 2699 ∧ rStats2Bar = 2687 ∧ rStats3Bar = 2700 ∧ rMN = 512 ∧ rAlpha = 513 ∧
    rMExp = 2391 ∧ rMSel = 1682 := by
  decide +kernel

theorem regs_addr : rLdAddr false 0 = 1094 ∧ rLdAddr false 1 = 1096 ∧ rLdAddr false 2 = 1097 ∧
    rLdAddr false 3 = 1095 ∧ rStAddr false 0 = 1097 ∧ rStAddr false 1 = 1099 ∧
    rStAddr false 2 = 1095 ∧ rStAddr false 3 = 1098 ∧ rLdAddr true 0 = 2057 ∧
    rLdAddr true 1 = 2059 ∧ rLdAddr true 2 = 2060 ∧ rLdAddr true 3 = 2058 ∧
    rStAddr true 0 = 2060 ∧ rStAddr true 1 = 2062 ∧ rStAddr true 2 = 2058 ∧
    rStAddr true 3 = 2061 ∧ rPCnt false = 1955 ∧ rP2Cnt false = 1973 ∧ rPCnt true = 2668 ∧
    rP2Cnt true = 2686 := by
  decide +kernel

/-- Rewrite the register names of the scalar tables to numbers. -/
macro "sm_regs" : tactic => `(tactic|
  simp only [regs_base, regs_loop, regs_site, regs_addr] at *)

/-! ## 4. Normal forms of the integer values

Every value the integer rules compute is rewritten to `BitVec.ofNat 64 e` with `e` a `Nat`
expression; an equation of two values is then an equation modulo `2 ^ 64` for `omega`. -/

theorem nf_toNat (w a : Nat) : (BitVec.ofNat w a).toNat = a % 2 ^ w := by
  rw [BitVec.toNat_ofNat]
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
theorem nf_sub (a b : Nat) : BitVec.ofNat 64 a - BitVec.ofNat 64 b =
    BitVec.ofNat 64 (18446744073709551616 - b % 18446744073709551616 + a) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega
theorem nf_shl (a s : Nat) : BitVec.ofNat 64 a <<< s = BitVec.ofNat 64 (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
theorem nf_shr (a s : Nat) : BitVec.ofNat 64 a >>> s =
    BitVec.ofNat 64 (a % 18446744073709551616 / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _)
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_and (a b : Nat) : BitVec.ofNat 64 a &&& BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 &&& b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_or (a b : Nat) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 ||| b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 64))
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_xor (a b : Nat) : BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 ^^^ b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 64))
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
theorem nf_zero : (0 : BitVec 64) = BitVec.ofNat 64 0 := rfl
theorem nf_mod64_32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd a (by decide)
theorem nf_mod32_64 (a : Nat) : a % 4294967296 % 18446744073709551616 = a % 4294967296 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide))
theorem nf_mod16_64 (a : Nat) : a % 65536 % 18446744073709551616 = a % 65536 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide))
theorem land_m128 (a : Nat) : a &&& 4294967168 = a % 4294967296 / 128 * 128 :=
  CeilDiv.land_highMask a 32 7 (by decide)
theorem land_m4 (a : Nat) : a &&& 4294967292 = a % 4294967296 / 4 * 4 :=
  CeilDiv.land_highMask a 32 2 (by decide)
theorem land_127 (a : Nat) : a &&& 127 = a % 128 := Nat.and_two_pow_sub_one_eq_mod a 7
theorem land_3 (a : Nat) : a &&& 3 = a % 4 := Nat.and_two_pow_sub_one_eq_mod a 2
theorem land_lane (a : Nat) : a &&& 6291456 = a % 8388608 / 2097152 * 2097152 :=
  CeilDiv.land_highMask a 23 21 (by decide)
theorem lane_field (x : Nat) :
    x % 4294967296 * 65536 % 4294967296 % 8388608 / 2097152 = x / 32 % 4 := by omega
theorem lor_eq_add {x y k : Nat} (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : x ||| y = x + y := by
  have e : x = 2 ^ k * (x / 2 ^ k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
  rw [e, ← Nat.two_pow_add_eq_or_of_lt hy]
theorem or_lo7 {x y : Nat} (hx : x % 128 = 0) (hy : y < 128) : x ||| y = x + y :=
  lor_eq_add (k := 7) hx hy
theorem or_hi8 {x y : Nat} (hx : x < 256) (hy : y % 256 = 0) : x ||| y = x + y := by
  rw [Nat.or_comm, lor_eq_add (k := 8) hy hx]; omega
theorem kind_s_beq_s : (some IType.s == some IType.s) = true := rfl
theorem kind_u_beq_s : (some IType.u == some IType.s) = false := rfl
theorem kind_b_beq_s : (some IType.b == some IType.s) = false := rfl
theorem nf_eq (a b : Nat) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔
    a % 18446744073709551616 = b % 18446744073709551616 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Read registers of an overlay (`pcc_read_eval` without its closing `rfl`, which may unfold
launch data too deeply). -/
macro "sm_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
    PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
    PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
    PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
    PTX.V5.Cert.toRegs_insReg_apply,
    PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
    Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    beq_self_eq_true, ↓reduceIte, $ts,*])

/-- The normal form of the integer values, then `omega`. -/
macro "sm_nf" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [PTX.V5.Core.b32, Prologue.sb, Value.bits.injEq, Value.pred.injEq, Option.some.injEq,
    true_and,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Int.reduceNegSucc,
    nf_toNat, nf_ofInt, nf_trunc,
    nf_add, nf_mul, nf_sub, nf_shl, nf_shr, nf_and, nf_or, nf_xor, nf_zero, nf_eq, land_m128,
    land_m4, land_127, land_3, land_lane, lane_field,
    nf_mod64_32, nf_mod32_64, nf_mod16_64, Nat.mod_mod,
    kind_s_beq_s, kind_u_beq_s, kind_b_beq_s, toSigned, PTX.compare, Nat.min_def,
    ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide,
    decide_eq_true_eq, decide_eq_false_iff_not,
    ne_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceDiv, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Nat.reduceEqDiff,
    Int.reduceMod, Int.reduceToNat, Int.reduceNeg, Int.reducePow, ge_iff_le, ↓reduceIte,
    Bool.false_eq_true, PTX.DType.width, PTX.DType.kind?, Option.getD_some, $ts,*]
  all_goals (try simp (disch := omega) only [or_lo7, or_hi8])
  all_goals (try split_ifs)
  all_goals (try simp (disch := omega) only [Nat.mod_eq_of_lt])
  all_goals omega))

/-- `setp.gt.s32 p, w, 3` on a small word. -/
theorem setp_gt3 {w : Nat} (hw : w < 2 ^ 31) :
    decide (toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat 3))) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 w))) = decide (3 < w) := by
  sm_nf []

/-! ## 5. Pieces of paths

A piece of a path (`Seg`) runs from any registers holding `F` (at `pc`, between instructions)
to `stop` with registers holding `G`, and keeps every register it does not write
(`pathW`) outside `F`. Pieces compose (`Seg.comp`), each proved by its own evaluation. -/

/-- The registers the instructions at `pcs` write. -/
@[expose] def pathW (pcs : List Nat) : List Nat :=
  (spath pcs).flatMap fun p => instrWrites p.2

open Lean Meta in
dsimproc_decl reducePathW (pathW _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

theorem spath_append (a b : List Nat) : spath (a ++ b) = spath a ++ spath b :=
  List.map_append ..

theorem pathW_append (a b : List Nat) : pathW (a ++ b) = pathW a ++ pathW b := by
  simp [pathW, spath_append]

/-- A piece of a path between register facts. -/
@[expose] def Seg (L : Launch) (g : Nat) (pc : Nat) (pcs : List Nat)
    (F : List (Nat × Value)) (stop : Nat)
    (G : List (Nat × Value)) : Prop :=
  ∀ (regs : Nat → Option Value) (cf : Option Bool), Holds regs F → ∃ t',
    execPath asms L g (spath pcs) ⟨pc, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ Holds t'.regs G ∧
      ∀ r, r ∉ pathW pcs → r ∉ F.map Prod.fst → t'.regs r = regs r

theorem holds_mem {R : Nat → Option Value} : ∀ {F : List (Nat × Value)} {r : Nat} {v : Value},
    Holds R F → (r, v) ∈ F → R r = some v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (r', v') :: l, r, v, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.mp hm with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h1
    · exact holds_mem h2 h

theorem holds_append {R : Nat → Option Value} :
    ∀ {A B : List (Nat × Value)}, Holds R (A ++ B) ↔ Holds R A ∧ Holds R B
  | [], _ => by simp [Holds]
  | _ :: _, _ => by simp only [List.cons_append, Holds, holds_append, and_assoc]

theorem holds_frame {R R' : Nat → Option Value} {F : List (Nat × Value)}
    (h : Holds R F) (hf : ∀ r ∈ F.map Prod.fst, R' r = R r) : Holds R' F := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    obtain ⟨k, v⟩ := p
    exact ⟨(hf k (by simp)).trans h.1, ih h.2 fun r hr => hf r (by simp [hr])⟩

theorem Seg.comp {L : Launch} {g pc mid stop : Nat} {p q : List Nat}
    {F G H : List (Nat × Value)} (h1 : Seg L g pc p F mid G) (h2 : Seg L g mid q G stop H)
    (hG : ∀ r ∈ G.map Prod.fst, r ∉ pathW p → r ∈ F.map Prod.fst) :
    Seg L g pc (p ++ q) F stop H := by
  intro regs cf hF
  obtain ⟨t1, e1, hpc, hsub, hacc, hf, hG1, fr1⟩ := h1 regs cf hF
  obtain ⟨pc1, regs1, cf1, sub1, acc1, f1⟩ := t1
  simp only at hpc hsub hacc hf; subst hpc hsub hacc hf
  obtain ⟨t2, e2, hpc2, hsub2, hacc2, hf2, hH, fr2⟩ := h2 regs1 cf1 hG1
  refine ⟨t2, by rw [spath_append, execPath_append, e1, Option.bind_some, e2], hpc2, hsub2,
    hacc2, hf2, hH, fun r hr hrF => ?_⟩
  rw [pathW_append, List.mem_append, not_or] at hr
  have hrG : r ∉ G.map Prod.fst := fun hm => hrF (hG r hm hr.1)
  rw [fr2 r hr.2 hrG]; exact fr1 r hr.1 hrF

theorem holds_sub {R : Nat → Option Value} {F F' : List (Nat × Value)} (h : Holds R F')
    (hs : ∀ x ∈ F, x ∈ F') : Holds R F := by
  induction F with
  | nil => trivial
  | cons p F ih =>
    obtain ⟨k, v⟩ := p
    exact ⟨holds_mem h (hs _ (by simp)), ih fun x hx => hs x (by simp [hx])⟩

/-- A piece from more registers, to fewer. -/
theorem Seg.mono {L : Launch} {g pc stop : Nat} {p : List Nat} {F F' G G' : List (Nat × Value)}
    (h : Seg L g pc p F stop G) (hF : ∀ x ∈ F, x ∈ F') (hG : ∀ x ∈ G', x ∈ G) :
    Seg L g pc p F' stop G' := by
  intro regs cf hF'
  obtain ⟨t', e, h1, h2, h3, h4, hG1, fr⟩ := h regs cf (holds_sub hF' hF)
  refine ⟨t', e, h1, h2, h3, h4, holds_sub hG1 hG, fun r hr hrF => fr r hr fun hm => hrF ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨x, hF x hx, rfl⟩

/-- A piece carries the registers it neither reads nor writes. -/
theorem Seg.widen {L : Launch} {g pc stop : Nat} {p : List Nat} {F G : List (Nat × Value)}
    (h : Seg L g pc p F stop G) (H : List (Nat × Value))
    (hH : ∀ r ∈ H.map Prod.fst, r ∉ pathW p ∧ r ∉ F.map Prod.fst) :
    Seg L g pc p (F ++ H) stop (G ++ H) := by
  intro regs cf hFH
  have hF : Holds regs F := holds_sub hFH fun x hx => List.mem_append_left _ hx
  have hH' : Holds regs H := holds_sub hFH fun x hx => List.mem_append_right _ hx
  obtain ⟨t', e, h1, h2, h3, h4, hG1, fr⟩ := h regs cf hF
  refine ⟨t', e, h1, h2, h3, h4, ?_, fun r hr hrF => fr r hr fun hm => hrF ?_⟩
  · exact holds_append.mpr ⟨hG1, holds_frame hH' fun r hr => fr r (hH r hr).1 (hH r hr).2⟩
  · simp only [List.map_append, List.mem_append]; exact .inl hm

/-- Membership of the entries of one register list in another. -/
macro "sub_ok" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, List.cons_append, List.nil_append]
  and_intros
  all_goals (simp only [List.mem_cons, List.mem_append, Prod.mk.injEq, Nat.reduceEqDiff,
    false_and, false_or, or_false, true_and, List.not_mem_nil, eq_self_iff_true, or_true,
    true_or, and_self]; try simp)))

/-- The registers of `G` are written by `p` or held in `F` (checked by the kernel). -/
@[expose] def keysOk (p : List Nat) (F G : List (Nat × Value)) : Bool :=
  (G.map Prod.fst).all fun r => (pathW p).contains r || (F.map Prod.fst).contains r

theorem keysOk_spec {p : List Nat} {F G : List (Nat × Value)} (h : keysOk p F G = true) :
    ∀ r ∈ G.map Prod.fst, r ∉ pathW p → r ∈ F.map Prod.fst := by
  intro r hr hw
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact this.resolve_left hw

/-- Prove a piece by evaluation: the registers of `G` by the normal form (with the lemmas `ns`),
the frame by the written registers. -/
macro "seg_run" " [" ts:Lean.Parser.Tactic.simpLemma,* "]"
    " [" ns:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro regs cf hF
  rw [← toRegsOver_eq_of_holds hF]
  refine ⟨?tt, ?run, ?pc, ?sub, ?acc, ?flt, ?holds, ?frame⟩
  case run =>
    simp only [reduceSPath]
    pcc_unroll_run [$ts,*]
  case pc => rfl
  case sub => rfl
  case acc => rfl
  case flt => rfl
  case holds =>
    try dsimp only [TState.regs]
    simp only [Holds]; and_intros
    all_goals (try sm_read [$ts,*])
    all_goals first | exact True.intro | (simp only [Holds]; done) | with_reducible rfl |
      (simp only [PTX.V5.Core.b32]; done) |
      sm_nf [$ns,*]
  case frame =>
    intro r hr hrF
    simp only [reducePathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hr hrF
    try dsimp only [TState.regs]
    try simp only [PTX.next, PTX.V5.Cert.setReg_mk_toRegsOver, PTX.V5.Tactics.reduceInsReg,
      PTX.V5.Cert.next_mk, PTX.V5.Cert.skip_mk]
    try simp only [PTX.V5.Cert.toRegsOver_cons, PTX.V5.Cert.toRegsOver_nil]
    try simp (disch := omega) only [beq_eq_false_iff_ne.mpr, Bool.false_eq_true, ↓reduceIte]))

/-- One local instruction writing one register, as a piece. -/
theorem seg_one {L : Launch} {g pc d : Nat} {op : Op} {F : List (Nat × Value)} {v : Value}
    (hc : slook pc = some ⟨none, op⟩) (hloc : op.isLocal = true)
    (hx : ∀ regs cf, Holds regs F → execLocalA asms L g ⟨pc, regs, cf, 0, [], none⟩ op =
      .ok (PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d v)))
    (hw : pathW [pc] = [d]) (hd : d ∉ F.map Prod.fst) :
    Seg L g pc [pc] F (pc + 1) ((d, v) :: F) := by
  intro regs cf hF
  refine ⟨PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ d v), ?_, rfl, rfl, rfl, rfl,
    ⟨?_, holds_frame hF fun r hr => ?_⟩, fun r hr _ => ?_⟩
  · simp only [spath, List.map, hc, Option.getD_some]
    exact execPath_step rfl (execInstr_unguarded rfl hloc (hx regs cf hF)) rfl
  · simp [PTX.next, setReg]
  · have : r ≠ d := fun h => hd (h ▸ hr)
    simp [PTX.next, setReg, this]
  · rw [hw] at hr
    have : r ≠ d := fun h => hr (by simp [h])
    simp [PTX.next, setReg, this]

/-- `mapa` of a barrier `off` above the shared base to rank 0, as a piece. -/
theorem seg_mapa {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {pc dd ra rb off : Nat} {F : List (Nat × Value)}
    (hc : slook pc = some ⟨none, .addr (.mapa false 32 dd (.reg ra) (.reg rb))⟩)
    (hs : pc ∉ Correction.segPcs) (h1 : (ra, Prologue.sb L off) ∈ F) (h2 : (rb, b32 0) ∈ F)
    (hoff : off < 1024) (hw : pathW [pc] = [dd]) (hd : dd ∉ F.map Prod.fst) :
    Seg L g pc [pc] F (pc + 1) ((dd, leadPtr L g off) :: F) :=
  seg_one hc rfl (fun _ _ hF => Correction.exec_mapa_lead hpre hg hs (holds_mem hF h1) hoff
    (holds_mem hF h2)) hw hd

/-- The load of the scale parameter, as a piece. -/
theorem seg_scale {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    {pc dd : Nat} {F : List (Nat × Value)} {a : MemAccess}
    (hc : slook pc = some ⟨none, .mem a⟩) (hloc : (Op.mem a).isLocal = true)
    (hb : a.addr.base = .param (param "8") false) (hr : a.regs = [dd]) (hwd : a.elem.width = 32)
    (he : a.ext = .same) (hrule : (Op.mem a).rule = some .threadMove)
    (hs : pc ∉ Correction.segPcs) (hw : pathW [pc] = [dd]) (hd : dd ∉ F.map Prod.fst) :
    Seg L g pc [pc] F (pc + 1) ((dd, scaleV L) :: F) := by
  obtain ⟨bits, -, hp, -⟩ := hpre.paramScale
  refine seg_one hc hloc (fun regs cf _ => ?_) hw hd
  rw [Correction.local_core hs rfl rfl]
  simp [execLocal, hrule, execMove, hb, hr, hwd, he, hp, scaleV, MemExt.extendBits, pure,
    Except.pure]

/-! ## 6. The schedule under `Pre` -/

section
variable {P : Params} {L : Launch} {mem0 : Mem0}

theorem G_eq (hpre : Pre P L mem0) : Work.G L = P.clusters := by
  simp only [Work.G, hpre.grid, hpre.cluster]
  omega

theorem items_lt (hpre : Pre P L mem0) : P.items < 2 ^ 31 := by
  have := hpre.scheduleRange
  have := hpre.clustersPos
  omega

theorem totOf_eq' (hpre : Pre P L mem0) : totOf L = P.items := by
  have h := items_lt hpre
  simp only [totOf, hpre.paramItems, Option.getD_some, BitVec.toNat_ofNat]
  omega

/-- Item `i` exists exactly when its index is below the item count. -/
theorem lt_items_iff {g i : Nat} (hpre : Pre P L mem0) :
    i < items L g ↔ clusterOf L g + i * Work.G L < totOf L := by
  have hG : 0 < Work.G L := by rw [G_eq hpre]; exact hpre.clustersPos
  simp only [items, Work.T, StaticSchedule.count, Work.cid]
  constructor
  · intro h
    have h1 : (i + 1) * Work.G L ≤ totOf L - clusterOf L g + Work.G L - 1 :=
      (Nat.le_div_iff_mul_le hG).mp h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro h
    apply (Nat.le_div_iff_mul_le hG).mpr
    rw [Nat.succ_mul]
    omega

theorem items_pos_iff {g : Nat} (hpre : Pre P L mem0) :
    0 < items L g ↔ clusterOf L g < totOf L := by
  simpa using lt_items_iff (g := g) (i := 0) hpre

/-- The trip count is `sk / 128`. -/
theorem trips_eq (hpre : Pre P L mem0) : trips L = skOf L / 128 := by
  have := hpre.skDiv128
  have := hpre.skRange
  simp only [trips, Work.n, Work.sk, skOf_eq hpre]
  omega

end

/-- The invariant of a successor whose item, trip and row sum follow from the state's. -/
macro "inv_tac" hi:term : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, _, _, _⟩ := $hi
  constructor <;> simp_all [Site.inItem, Site.inTrip, Site.tile0]))

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem ldAddrTbl_0 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 0 =
    [(rLdAddr lp 0, b32 (tmem L g 0)), (rLdAddr lp 1, b32 (tmem L g 32)),
      (rLdAddr lp 2, b32 (tmem L g 64)), (rLdAddr lp 3, b32 (tmem L g 96))] := rfl

theorem stAddrTbl_0 (L : Launch) (g : Nat) (lp : Bool) : stAddrTbl L g lp 0 =
    [(rStAddr lp 0, b32 (tmem L g 64)), (rStAddr lp 1, b32 (tmem L g 80)),
      (rStAddr lp 2, b32 (tmem L g 96)), (rStAddr lp 3, b32 (tmem L g 112))] := rfl

/-- The load of the scale parameter to `d`. -/
abbrev scaleLd (d : Nat) : MemAccess :=
  { kind := .load, space := some .param, sem := .weak, elem := .int .b 32,
    addr := ⟨.param (param "8") false, 0⟩, dsts := [some d] }

/-- A firing that continues at the next instruction, then a piece of the path to `d'`. -/
theorem lands_seg {d d' : D} {t : TState} (hat : AtD L g d t) (hsub : d.site.sub = 0)
    {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)} (hpc : d.site.pc + 1 = pc)
    (hseg : Seg L g pc pcs F stop G) (hF : Holds t.regs F)
    (hd' : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      Holds t'.regs G → (∀ r, r ∉ pathW pcs → r ∉ F.map Prod.fst → t'.regs r = t.regs r) →
      AtD L g d' t') (hi : Inv L g d') :
    Lands (machine L g) (spath pcs) d' (PTX.next t) := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hp, hs, ha, hf, -⟩ := hat
  simp only at hp hs ha hf hF; subst hp hs ha hf
  obtain ⟨t', e, h1, h2, h3, h4, hG, fr⟩ := hseg regs cf hF
  refine ⟨t', ?_, hd' t' h1 h2 h3 h4 hG fr, hi⟩
  rw [← e, hsub, ← hpc]; rfl

section events
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

/-- A register of a state of `d`, read off its table. -/
theorem atD_reg {d : D} (h : AtD L g d t) {r : Nat} {v : Value} (hm : (r, v) ∈ regTbl L g d) :
    t.regs r = some v :=
  RegsHold.mem (atD_regs h) hm

/-- Read a register of a state's table (names and table unfolded to numbers). -/
macro "regv" h:term:max r:term:max v:term:max : term => `(atD_reg (r := $r) (v := $v) $h (by
  simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, tripLdTbl, tripTbl, pTbl,
    ldAddrTbl_0, stAddrTbl_0, List.cons_append, List.nil_append, List.append_assoc]
  simp only [regs_base, regs_loop, regs_site, regs_addr]
  simp))

theorem kOf_lt4 (L : Launch) (g : Nat) : kOf L g < 4 := Nat.mod_lt _ (by decide)

theorem ev_readBits_word {r x : Nat} (hr : t.regs r = some (b32 x)) (hx : x < 2 ^ 32) :
    readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 x) := readBits_b32 hr hx

theorem ev_wrap0 {a : Nat} (h : a < 2 ^ 32) : wrapAddr 32 (BitVec.ofNat 64 a) 0 = a := by
  rw [wrapAddr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    PTX.V5.Arith.truncBits_toNat, BitVec.toNat_ofNat]
  omega

end events

/-! ### Values of the stores -/

theorem ex2E_four (fz : Bool) (va : Value) : Four (ex2E fz va) := by
  intro v hv
  unfold ex2E at hv
  split at hv
  · rename_i r hr
    subst hv
    obtain ⟨x, -, hr⟩ := bindRead_ok hr
    simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hr
    subst hr; rfl
  · exact coreFloat_four rfl _ v hv

theorem alphaV_bytes (L : Launch) (d : D) : (alphaV L d).bytes = 4 := by
  unfold alphaV
  split
  · rfl
  · exact okVal_bytes (ex2E_four true _)

theorem exec_bind_ok' {α β : Type} {m : Exec α} {k : α → Exec β} {v : β}
    (h : (m >>= k) = .ok v) : ∃ a, m = .ok a ∧ k a = .ok v := by
  rcases m with e | a
  · cases h
  · exact ⟨a, rfl, h⟩

/-- Every value of `cvtPairE` is a pair of two-byte halves. -/
theorem cvtPairE_ok' {va vb v : Value} (h : V5.Domain.cvtPairE va vb = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 2 ∧ y.bytes = 2 := by
  have hcore : ∀ {w : Value}, V5.Domain.coreCvtPair va vb = .ok w →
      ∃ x y, w = .pair x y ∧ x.bytes = 2 ∧ y.bytes = 2 := by
    intro w hw
    unfold V5.Domain.coreCvtPair at hw
    obtain ⟨xa, -, hw⟩ := exec_bind_ok' hw
    obtain ⟨xb, -, hw⟩ := exec_bind_ok' hw
    obtain ⟨hi, -, hw⟩ := exec_bind_ok' hw
    obtain ⟨lo, -, hw⟩ := exec_bind_ok' hw
    cases hw
    exact ⟨_, _, rfl, V5.Domain.toValue_f16_bytes _, V5.Domain.toValue_f16_bytes _⟩
  unfold V5.Domain.cvtPairE at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨_, _, rfl, V5.Domain.erealValue_f16_bytes _, V5.Domain.erealValue_f16_bytes _⟩
    · exact hcore h
  · exact hcore h

theorem cvtV_bytes (a b : Value) : (cvtV a b).bytes = 4 := by
  rcases h : V5.Domain.cvtPairE a b with e | v
  · simp [cvtV, h, okVal, Value.bytes]
  · obtain ⟨x, y, rfl, hx, hy⟩ := cvtPairE_ok' h
    simp [cvtV, h, okVal, Value.bytes, hx, hy]

theorem cvtV_ns (a b : Value) : ∀ w o n, cvtV a b ≠ .slice w o n := by
  intro w o n
  rcases h : V5.Domain.cvtPairE a b with e | v
  · simp [cvtV, h, okVal]
  · obtain ⟨x, y, rfl, -, -⟩ := cvtPairE_ok' h
    simp [cvtV, h, okVal]

theorem stV_bytes (L : Launch) (lp : Bool) (d : D) (c k : Nat) : (stV L lp d c k).bytes = 4 := by
  have h := unpackOk_join (cvtV_bytes (probV L lp d (4 * (8 * c + k / 2) + 1))
    (probV L lp d (4 * (8 * c + k / 2)))) (cvtV_bytes (probV L lp d (4 * (8 * c + k / 2) + 3))
    (probV L lp d (4 * (8 * c + k / 2) + 2))) (cvtV_ns _ _)
  unfold stV cvtPackV
  split
  · exact h.2.1
  · exact h.2.2

/-! ### The Tensor Memory sites -/

set_option maxRecDepth 100000 in
theorem code_ld (lp : Bool) (c : Fin 4) :
    kernel.code[(Site.ld lp c).pc]? = some ⟨none, .tcLd ((List.range 32).map (rWord lp c))
      (rLdAddr lp c) .s32x32b none⟩ := by
  cases lp <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 100000 in
theorem code_pst (lp : Bool) (c : Fin 4) :
    kernel.code[(Site.pst lp c).pc]? = some ⟨none, .tcSt (rStAddr lp c)
      ((List.range 16).map fun k => .reg (rSt lp c k)) .s32x32b⟩ := by
  cases lp <;> fin_cases c <;> kernel_rfl

set_option maxRecDepth 100000 in
theorem noWait_pst (lp : Bool) (c : Fin 4) :
    asms.any (·.tcStWaitLd (Site.pst lp c).pc) = false := by
  cases lp <;> fin_cases c <;> kernel_rfl

theorem tmem_lt' {L : Launch} {g : Nat} (hw : warpOf L g < 8) {col : Nat} (h : col < 512) :
    tmem L g col < 2 ^ 32 := by
  have := kOf_lt4 L g
  simp only [tmem, stOf]
  omega

theorem tmem_ok {L : Launch} {g : Nat} (hb : L.block = 512) (hw : warpOf L g < 8) {col : Nat}
    (h : col < 128) : tcDataAddressOk L g .s32x32b (tmem L g col) = true := by
  have := kOf_lt4 L g
  have h1 : tmem L g col / 2 ^ 16 = 32 * kOf L g := by simp only [tmem, stOf]; omega
  simp only [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, h1, TcShape.lanes,
    kOf, warpOf, hb]
  simp
  omega

section
variable {t : TState}

theorem readBits_m1 : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := rfl

theorem ldAddrTbl_mem (L : Launch) (g : Nat) (lp : Bool) (c : Fin 4) :
    (rLdAddr lp c, b32 (tmem L g (32 * c.val))) ∈ ldAddrTbl L g lp c.val := by
  simp only [ldAddrTbl, List.mem_filterMap]
  exact ⟨c, List.mem_finRange c, by simp⟩

end

/-! ## Poll predicate registers -/

/-- The predicate register of the `mbarrier.try_wait` at `pc`. -/
abbrev waitP (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarWait p _ _ _ _ _ => p
  | _ => 0

theorem regs_wait : waitP (Site.pc (.statsW 0)) = 5470 ∧ waitP (Site.pc (.sW false)) = 5471 ∧
    waitP (Site.pc (.statsW 1)) = 5568 ∧ waitP (Site.pc (.sW true)) = 5569 ∧
    waitP (Site.pc (.statsW 2)) = 5666 ∧ waitP (Site.pc (.statsW 3)) = 5667 := by
  decide +kernel

/-! ## Register tables by site -/

theorem ldAddrTbl_1 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 1 =
    [(rLdAddr lp 1, b32 (tmem L g 32)), (rLdAddr lp 2, b32 (tmem L g 64)),
      (rLdAddr lp 3, b32 (tmem L g 96))] := rfl
theorem ldAddrTbl_2 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 2 =
    [(rLdAddr lp 2, b32 (tmem L g 64)), (rLdAddr lp 3, b32 (tmem L g 96))] := rfl
theorem ldAddrTbl_3 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 3 =
    [(rLdAddr lp 3, b32 (tmem L g 96))] := rfl
theorem stAddrTbl_1 (L : Launch) (g : Nat) (lp : Bool) : stAddrTbl L g lp 1 =
    [(rStAddr lp 1, b32 (tmem L g 80)), (rStAddr lp 2, b32 (tmem L g 96)),
      (rStAddr lp 3, b32 (tmem L g 112))] := rfl
theorem stAddrTbl_2 (L : Launch) (g : Nat) (lp : Bool) : stAddrTbl L g lp 2 =
    [(rStAddr lp 2, b32 (tmem L g 96)), (rStAddr lp 3, b32 (tmem L g 112))] := rfl
theorem stAddrTbl_3 (L : Launch) (g : Nat) (lp : Bool) : stAddrTbl L g lp 3 =
    [(rStAddr lp 3, b32 (tmem L g 112))] := rfl

theorem fin4_val3 : (3 : Fin 4).val = 3 := rfl

/-- Unfold the register tables of states to numbers (all sites). -/
macro "tbl_regs'" : tactic => `(tactic| (
  simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, tripLdTbl, tripTbl, pTbl,
    ldAddrTbl_0, stAddrTbl_0, ldAddrTbl_1, stAddrTbl_1, ldAddrTbl_2, stAddrTbl_2, ldAddrTbl_3,
    stAddrTbl_3, List.cons_append, List.nil_append, List.append_assoc, statsIdx, tileIdx,
    Site.tile0, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte,
    Bool.false_eq_true, reduceCtorEq, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin4_val3, mNV,
    alphaV, mExpV]
  simp only [regs_base, regs_loop, regs_site, regs_addr, regs_wait]))

/-- The registers of `rs` are outside `W` (checked by the kernel). -/
@[expose] def famOk (rs W : List Nat) : Bool := rs.all fun r => !W.contains r

theorem frame_of_ok {rs : List Nat} {p : List Nat} {F : List (Nat × Value)} {t' : TState}
    {R : Nat → Option Value} (hok : famOk rs (pathW p ++ F.map Prod.fst) = true)
    (fr : ∀ r, r ∉ pathW p → r ∉ F.map Prod.fst → t'.regs r = R r) :
    ∀ r ∈ rs, t'.regs r = R r := by
  intro r hr
  have h := List.all_eq_true.mp hok r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine fr r (fun hm => ?_) (fun hm => ?_)
  · have : (pathW p ++ F.map Prod.fst).contains r = true :=
      List.contains_iff_mem.mpr (List.mem_append_left _ hm)
    rw [this] at h; exact absurd h (by decide)
  · have : (pathW p ++ F.map Prod.fst).contains r = true :=
      List.contains_iff_mem.mpr (List.mem_append_right _ hm)
    rw [this] at h; exact absurd h (by decide)

/-- The probability registers of a tile. -/
abbrev probList (lp : Bool) : List Nat := (List.range 128).map (rProb lp)
/-- The pack registers of the stores after store `c`. -/
abbrev cvtList (lp : Bool) (c : Nat) : List Nat :=
  ((List.finRange 4).filter (c < ·.val)).flatMap fun c' => (List.range 8).map (rCvt lp c')

theorem probRegs_frame {lp : Bool} {d d' : D} {t t' : TState}
    (hv : ∀ j, probV L lp d' j = probV L lp d j) (h : ProbRegs L lp d t)
    (hfr : ∀ r ∈ probList lp, t'.regs r = t.regs r) : ProbRegs L lp d' t' := fun j => by
  rw [hfr _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩), hv]
  exact h j

theorem cvtRegs_frame {lp : Bool} {c0 c : Nat} {d d' : D} {t t' : TState} (hc : c0 ≤ c)
    (hv : ∀ q, cvtPackV L lp d' q = cvtPackV L lp d q) (h : CvtRegs L lp c0 d t)
    (hfr : ∀ r ∈ cvtList lp c, t'.regs r = t.regs r) : CvtRegs L lp c d' t' := fun c' hc' m => by
  rw [hfr _ (List.mem_flatMap.mpr ⟨c', List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using
      hc'⟩,
    List.mem_map.mpr ⟨m.val, List.mem_range.mpr m.isLt, rfl⟩⟩), hv]
  exact h c' (by omega) m


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

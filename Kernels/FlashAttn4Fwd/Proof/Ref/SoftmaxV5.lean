-- SPDX-License-Identifier: Apache-2.0
module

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
import Lemmas.V5.Cert.ShardLookup
import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Mem
import Tactics.PccClose

public section

/-! # The softmax warps' steps (V5)

The steps of the softmax site machine (`Softmax.machine`): a step fires the site's event and
runs the local code to the next site along a path of the code shards (`spath`), evaluated by
`pcc_*` symbolic execution over the registers of the state (`regTbl`, overlaid on the thread's
registers); the floating families are carried by their frames. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ## 1. Paths of the code shards -/

/-- The instruction at `pc` in the shards the softmax warps' paths cross. -/
def slook (pc : Nat) : Option Instr :=
  if pc < 1536 then shardInstr Cert.Shard2.shardCode 1024 pc
  else if pc < 2048 then shardInstr Cert.Shard3.shardCode 1536 pc
  else if pc < 2560 then shardInstr Cert.Shard4.shardCode 2048 pc
  else if pc < 3072 then shardInstr Cert.Shard5.shardCode 2560 pc
  else if pc < 3584 then shardInstr Cert.Shard6.shardCode 3072 pc
  else if pc < 4096 then shardInstr Cert.Shard7.shardCode 3584 pc
  else shardInstr Cert.Shard9.shardCode 4608 pc

/-- The path through the given PCs. -/
def spath (pcs : List Nat) : List (Nat × Instr) :=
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
def pathW (pcs : List Nat) : List Nat :=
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
def Seg (L : Launch) (g : Nat) (pc : Nat) (pcs : List Nat) (F : List (Nat × Value)) (stop : Nat)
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
def keysOk (p : List Nat) (F G : List (Nat × Value)) : Bool :=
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

/-! ## 4. The start -/

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem step_setMaxReg (d : D) (hs : d.site = .setMaxReg) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_setMaxReg_4) Cert.Shard2.code_setMaxReg_4 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  rw [tmpl_set_max_reg (A := asms) (L := L) (g := g) (t := t) Cert.Shard2.code_setMaxReg_4
    Cert.Shard2.code_setMaxReg_4 (by decide)] at hf
  obtain ⟨-, -, hu⟩ := hf
  cases hu
  rw [atD_over hat]
  refine Post.here (d' := (⟨.bar0, i, tt, w, m, l⟩ : D)) rfl ?_ ?_
  · refine ⟨rfl, rfl, rfl, rfl, ?_, trivial⟩
    simp only [regTbl, baseTbl, totTbl, List.cons_append, List.nil_append]
    sm_regs
    simp only [RegsHold]
    and_intros
    all_goals first | trivial | pcc_read_eval []
  · inv_tac hi

/-! ### The start's registers -/

/-- The start's intermediate registers: the stage test, the mask test, the warp's index in its
stage, `sk / 128`, the item test, the stage's barrier base. -/
abbrev rHiSt : Nat := dstAt 1208
abbrev rMaskP : Nat := dstAt 1221
abbrev rKIdx : Nat := dstAt 1213
abbrev rNT : Nat := dstAt 1217
abbrev rNoItem : Nat := dstAt 1231
abbrev rStB : Nat := dstAt 1225

theorem regs_start : rHiSt = 141 ∧ rMaskP = 144 ∧ rKIdx = 993 ∧ rNT = 997 ∧
    rNoItem = 145 ∧ rStB = 403 := by
  decide +kernel

/-- The hand-off registers with the item count. -/
abbrev startTbl (L : Launch) (g : Nat) : List (Nat × Value) := baseTbl L g ++ totTbl L

theorem bar0_A (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    Seg L g 1208 (List.range' 1208 14) (startTbl L g) 1222
      ([(rHiSt, .pred (decide (3 < warpOf L g))), (rMaskP, .pred false),
        (rKIdx, b32 (kOf L g)), (rNT, b32 (skOf L / 128))] ++ startTbl L g) := by
  have hsk := skOf_eq hpre
  have := hpre.skRange
  have := hpre.skDiv128
  simp only [startTbl, baseTbl, totTbl, List.cons_append, List.nil_append]
  simp only [regs_start, regs_base]
  seg_run [] [kOf]

abbrev rB144 : Nat := dstAt 1234
abbrev rB160 : Nat := dstAt 1236

theorem regs_start2 : rB144 = 1004 ∧ rB160 = 1005 := by decide +kernel

/-- Close the side condition of `Seg.comp` by the written registers. -/
macro "comp_ok" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro r hr hw
  simp only [$ts,*] at hr ⊢
  simp only [regs_start, regs_start2, regs_base, regs_loop, regs_site, regs_addr] at hr ⊢
  simp only [reducePathW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, List.cons_append, List.nil_append, List.append_nil, List.map_append,
    List.mem_append] at hr hw ⊢
  omega))


theorem ldAddrTbl_0 (L : Launch) (g : Nat) (lp : Bool) : ldAddrTbl L g lp 0 =
    [(rLdAddr lp 0, b32 (tmem L g 0)), (rLdAddr lp 1, b32 (tmem L g 32)),
      (rLdAddr lp 2, b32 (tmem L g 64)), (rLdAddr lp 3, b32 (tmem L g 96))] := rfl

theorem stAddrTbl_0 (L : Launch) (g : Nat) (lp : Bool) : stAddrTbl L g lp 0 =
    [(rStAddr lp 0, b32 (tmem L g 64)), (rStAddr lp 1, b32 (tmem L g 80)),
      (rStAddr lp 2, b32 (tmem L g 96)), (rStAddr lp 3, b32 (tmem L g 112))] := rfl

/-- The registers the start computes, in the order of the pieces. -/
abbrev b0A (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rHiSt, .pred (decide (3 < warpOf L g))), (rMaskP, .pred false), (rKIdx, b32 (kOf L g)),
    (rNT, b32 (skOf L / 128))]
abbrev b0B (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rNoItem, .pred (decide (totOf L ≤ clusterOf L g))), (rStB, Prologue.sb L (8 * stOf L g)),
    (rTripsM1, b32 (skOf L / 128 - 1)), (rNamed, b32 (kOf L g + 3 + 4 * stOf L g)),
    (rStatsPar, b32 1)]
abbrev b0C (L : Launch) (g : Nat) : List (Nat × Value) :=
  (rP2Lead, leadPtr L g (160 + 8 * stOf L g)) :: (rB160, Prologue.sb L (160 + 8 * stOf L g)) ::
    (rPLead, leadPtr L g (144 + 8 * stOf L g)) :: (rB144, Prologue.sb L (144 + 8 * stOf L g)) ::
    (b0B L g ++ startTbl L g)
abbrev b0E (L : Launch) (g : Nat) : List (Nat × Value) :=
  (rScale, scaleV L) ::
    ([(rStatsPar, b32 1), (rTilePar, b32 0), (rGrid, .bits 32 (Work.GW L))] ++ b0C L g)
abbrev b0F (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rScalePair, joinValue (scaleV L) (scaleV L)), (rWork, .bits 32 (Work.workW L g 0)),
    (rStats0Bar, Prologue.sb L (240 + 8 * stOf L g)), (rStage, Prologue.sb L (8 * stOf L g))] ++
    ldAddrTbl L g false 0 ++ stAddrTbl L g false 0

/-- Unfold the start's register lists to numbers. -/
macro "b0_regs" : tactic => `(tactic| (
  simp only [b0A, b0B, b0C, b0E, b0F, startTbl, baseTbl, totTbl, ldAddrTbl_0, stAddrTbl_0,
    List.cons_append, List.nil_append]
  simp only [regs_start, regs_start2, regs_base, regs_loop, regs_site, regs_addr]))

theorem bar0_B (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8) :
    Seg L g 1222 (List.range' 1222 11) (b0A L g ++ startTbl L g) 1233
      (b0B L g ++ startTbl L g) := by
  have hsk := skOf_eq hpre
  have := hpre.skRange
  have := hpre.skDiv128
  have := hpre.skPos
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hcl := clusterOf_lt hpre hg
  have htot := totOf_lt hpre
  have hcs := clusters_le hpre
  b0_regs
  by_cases h3 : 3 < warpOf L g <;> simp only [h3, decide_true, decide_false]
  · seg_run [] [kOf, stOf, h3]
  · seg_run [] [kOf, stOf, h3]

theorem bar0_C (hpre : Pre P L mem0) (hw : warpOf L g < 8) (hT : clusterOf L g < totOf L) :
    Seg L g 1233 [1233, 1234] (b0B L g ++ startTbl L g) 1235
      ((rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hd : decide (totOf L ≤ clusterOf L g) = false := by simp; omega
  b0_regs
  simp only [hd]
  seg_run [] [stOf]

theorem bar0_D (hpre : Pre P L mem0) (hw : warpOf L g < 8) :
    Seg L g 1236 [1236] ((rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) 1237
      ((rB160, Prologue.sb L (160 + 8 * stOf L g)) ::
        (rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  b0_regs
  seg_run [] [stOf]

theorem bar0_E (hpre : Pre P L mem0) :
    Seg L g 1238 [1238, 1239, 1240] (b0C L g) 1241
      ([(rStatsPar, b32 1), (rTilePar, b32 0), (rGrid, .bits 32 (Work.GW L))] ++ b0C L g) := by
  b0_regs
  seg_run [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1] [Work.GW, Work.G, Dim3.get]

theorem bar0_F1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) :
    Seg L g 1242 (List.range' 1242 17)
      (b0E L g) 1259 (b0F L g ++ b0E L g) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  b0_regs
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, Work.workW, hb, ← hwo]

theorem bar0_F0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) :
    Seg L g 1242 (List.range' 1242 17)
      (b0E L g) 1259 (b0F L g ++ b0E L g) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  b0_regs
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, Work.workW, hb, ← hwo]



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

theorem bar0_M1 (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8) :
    Seg L g 1235 [1235] ((rB144, Prologue.sb L (144 + 8 * stOf L g)) ::
        (b0B L g ++ startTbl L g)) 1236
      ((rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) :=
  seg_mapa hpre hg (pc := 1235) (dd := rPLead) (ra := rB144) (rb := rLead) (by kernel_rfl)
    (by decide) (List.mem_cons_self ..) (by b0_regs; simp)
    (by simp only [stOf]; omega) (by decide +kernel) (by b0_regs; simp)

theorem bar0_M2 (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8) :
    Seg L g 1237 [1237] ((rB160, Prologue.sb L (160 + 8 * stOf L g)) ::
        (rPLead, leadPtr L g (144 + 8 * stOf L g)) ::
        (rB144, Prologue.sb L (144 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) 1238 (b0C L g) :=
  seg_mapa hpre hg (pc := 1237) (dd := rP2Lead) (ra := rB160) (rb := rLead) (by kernel_rfl)
    (by decide) (List.mem_cons_self ..) (by b0_regs; simp)
    (by simp only [stOf]; omega) (by decide +kernel) (by b0_regs; simp)

theorem bar0_S (hpre : Pre P L mem0) :
    Seg L g 1241 [1241]
      ([(rStatsPar, b32 1), (rTilePar, b32 0), (rGrid, .bits 32 (Work.GW L))] ++ b0C L g) 1242
      (b0E L g) :=
  seg_scale hpre (pc := 1241) (dd := rScale) (a := scaleLd rScale) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide)
    (by decide +kernel) (by b0_regs; simp)

/-- The start with items: from the barrier to the first statistics poll. -/
theorem bar0_seg (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warpOf L g < 8)
    (hT : clusterOf L g < totOf L) :
    Seg L g 1208 (List.range' 1208 14 ++ List.range' 1222 11 ++ [1233, 1234] ++ [1235] ++
      [1236] ++ [1237] ++ [1238, 1239, 1240] ++ [1241] ++ List.range' 1242 17)
      (startTbl L g) 1259 (b0F L g ++ b0E L g) := by
  refine ((((((((bar0_A hpre hw).comp (bar0_B hpre hg hw) ?_).comp (bar0_C hpre hw hT) ?_).comp
    (bar0_M1 hpre hg hw) ?_).comp (bar0_D hpre hw) ?_).comp (bar0_M2 hpre hg hw) ?_).comp
    (bar0_E hpre) ?_).comp (bar0_S hpre) ?_).comp
    (if h3 : 3 < warpOf L g then bar0_F1 hpre hw h3 else bar0_F0 hpre hw h3) ?_
  all_goals exact keysOk_spec (by kernel_rfl)

theorem bar0_T (hT : ¬ clusterOf L g < totOf L) :
    Seg L g 1233 [1233] (b0B L g ++ startTbl L g) 3741 (b0B L g ++ startTbl L g) := by
  have hd : decide (totOf L ≤ clusterOf L g) = true := by simp; omega
  b0_regs
  seg_run [hd] []

theorem bar0_T1 (hpre : Pre P L mem0) (hw : warpOf L g < 8)
    (hT : ¬ clusterOf L g < totOf L) (h3 : 3 < warpOf L g) :
    Seg L g 3741 (List.range' 3741 5) (b0B L g ++ startTbl L g) 3746
      ((rStats3Bar, Prologue.sb L (240 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hd : decide (totOf L ≤ clusterOf L g) = true := by simp; omega
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  b0_regs
  seg_run [hd, hs, h3, decide_true, decide_false] [stOf, h3]

theorem bar0_T0 (hpre : Pre P L mem0) (hw : warpOf L g < 8)
    (hT : ¬ clusterOf L g < totOf L) (h3 : ¬ 3 < warpOf L g) :
    Seg L g 3741 (List.range' 3741 5) (b0B L g ++ startTbl L g) 3746
      ((rStats3Bar, Prologue.sb L (240 + 8 * stOf L g)) :: (b0B L g ++ startTbl L g)) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hd : decide (totOf L ≤ clusterOf L g) = true := by simp; omega
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  b0_regs
  seg_run [hd, hs, h3, decide_true, decide_false] [stOf, h3]

theorem step_bar0 (hpre : Pre P L mem0) (hg : g < L.threads) (d : D) (hs : d.site = .bar0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_bar_4) Cert.Shard2.code_bar_4 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard2.instr_bar_4; trivial) hf
  obtain ⟨rfl, rfl⟩ := hi.start (.inr rfl)
  have hw8 := hi.warp
  have hF : Holds t.regs (startTbl L g) := regsHold_iff.mp (atD_regs hat)
  by_cases hT : clusterOf L g < totOf L
  · have hT' : 0 < items L g := (items_pos_iff hpre).mpr hT
    refine .lands (d' := (⟨.statsW 0, 0, 0, w, m, l⟩ : D)) (by simp [next, hT'])
      (spath_table (by decide +kernel)) (lands_seg hat rfl rfl (bar0_seg hpre hg hw8 hT) hF ?_
        (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    refine ⟨h1, h2, h3, h4, regsHold_iff.mpr (holds_sub hG ?_), trivial⟩
    simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, statsIdx, tileIdx, trips_eq hpre,
      Site.tile0, b0F, b0E, b0C, b0B, startTbl, ldAddrTbl_0, stAddrTbl_0, List.cons_append,
      List.nil_append]
    simp only [regs_start, regs_start2, regs_base, regs_loop, regs_site, regs_addr]
    sub_ok
  · have hT' : items L g = 0 := by have := (items_pos_iff (g := g) hpre).not.mpr hT; omega
    refine .lands (d' := (⟨.statsW 3, 0, 0, w, m, l⟩ : D)) (by simp [next, hT'])
      (spath_table (by decide +kernel)) (lands_seg hat rfl rfl
        (((bar0_A hpre hw8).comp (bar0_B hpre hg hw8) (keysOk_spec (by kernel_rfl))).comp
          ((bar0_T hT).comp
          (if h3 : 3 < warpOf L g then bar0_T1 hpre hw8 hT h3 else bar0_T0 hpre hw8 hT h3)
          (keysOk_spec (by kernel_rfl))) (keysOk_spec (by kernel_rfl))) hF ?_
        ⟨hw8, by simp [Site.inItem], fun _ => ⟨hT'.symm, rfl⟩, by simp, by simp [Site.tile0],
          by simp [Site.inTrip], by simp, hi.lBytes⟩)
    intro t' h1 h2 h3 h4 hG _
    refine ⟨h1, h2, h3, h4, regsHold_iff.mpr (holds_sub hG ?_), trivial⟩
    simp only [regTbl, baseTbl, statsIdx, b0B, startTbl, baseTbl, totTbl, List.cons_append,
      List.nil_append]
    simp only [regs_start, regs_base, regs_loop, regs_site]
    sub_ok


/-! ## The events of the sites -/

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

/-- A poll of the thread's CTA's barrier at `off`. -/
theorem ev_waitOwn (hpre : Pre P L mem0) {pc p r q off x : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarWait p r 0 (.reg q) true .cta⟩)
    (hr : t.regs r = some (Prologue.sb L off)) (hq : t.regs q = some (b32 x)) (hx : x < 2 ^ 32)
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ∃ p ok acq sc, e.kind = .wait (ownLoc L g off) p ok acq sc := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hm := mbarLoc_b32 (L := L) (g := g) hr (by omega) (by omega)
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc hcode hm (ev_readBits_word hq hx) hf
  rw [he]
  exact ⟨_, ok, true, sc, rfl⟩

/-- An arrival of one on the leader CTA's barrier at `off`, through its `mapa` pointer. -/
theorem ev_arriveLead (hpre : Pre P L mem0) (hg : g < L.threads) {pc r c off : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .mbarArrive r 0 (.imm 0) (.reg c) true true .cta none⟩)
    (hr : t.regs r = some (leadPtr L g off)) (hcnt : t.regs c = some (b32 1))
    (hoff : off < 1024) (h8 : off % 8 = 0)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ∃ tx n rel sc, e.kind = .arrive (leadLoc L g off) tx n rel sc := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hcta : g / L.block < L.grid := cta_lt hg
  have hgr := hpre.grid
  have hcl := hpre.cluster
  have hv := hpre.oneDimLaunch.1
  have hm := mbarAt_clusterPtr (L := L) (g := g) (t := t) (base := r)
    (cta := 2 * (g / L.block / 2)) (ptrOff := BitVec.ofNat 64 (L.sharedBase + off)) (off := 0)
    hr hg (by omega)
    (by simp only [Launch.oneDim_clusterOfCta hv, hcl]; omega)
    (by simp only [BitVec.toNat_ofNat]; omega)
    (by rw [ev_wrap0 (by omega)]; omega)
  obtain ⟨sc, he, -⟩ := site_mbar_arrive_at hc hcode (by simpa using hm)
    (readBits_imm (n := 0) (by decide)) (ev_readBits_word hcnt (by decide)) hf
  have hw0 := ev_wrap0 (show L.sharedBase + off < 2 ^ 32 by omega)
  rw [he]
  exact ⟨_, _, true, sc, by rw [hw0]; rfl⟩

end events


section events2
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem ev_statsW (hpre : Pre P L mem0) (w : Fin 4) {d : D} (hs : d.site = .statsW w)
    (hat : AtD L g d t) (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  simp only at hs; subst hs
  have hw8 := hi.warp
  have hoff : 240 + 8 * stOf L g < 1024 := by simp only [stOf]; omega
  have h8 : (240 + 8 * stOf L g) % 8 = 0 := by omega
  rcases fin4_cases w with rfl | rfl | rfl | rfl
  · exact ev_waitOwn hpre hc Cert.Shard2.code_mbarWait_30
      (regv hat rStats0Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStatsPar (b32 (statsIdx L ⟨.statsW 0, i, tt, ww, m, l⟩ % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 0, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
          omega) hoff h8 hf
  · exact ev_waitOwn hpre hc Cert.Shard5.code_mbarWait_32
      (regv hat rStats1Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStats1Par (b32 ((statsIdx L ⟨.statsW 1, i, tt, ww, m, l⟩ + 1) % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 1, i, tt, ww, m, l⟩ + 1) (show 2 > 0 by decide)
          omega) hoff h8 hf
  · exact ev_waitOwn hpre hc Cert.Shard7.code_mbarWait_34
      (regv hat rStats2Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStatsPar (b32 (statsIdx L ⟨.statsW 2, i, tt, ww, m, l⟩ % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 2, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
          omega) hoff h8 hf
  · exact ev_waitOwn hpre hc Cert.Shard7.code_mbarWait_35
      (regv hat rStats3Bar (Prologue.sb L (240 + 8 * stOf L g)))
      (regv hat rStatsPar (b32 (statsIdx L ⟨.statsW 3, i, tt, ww, m, l⟩ % 2)))
      (by have := Nat.mod_lt (statsIdx L ⟨.statsW 3, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
          omega) hoff h8 hf

end events2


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

/-- A listed load that passes the data-flow check has the implicit wait. -/
theorem tcLdWait_of {pc : Nat} (hs : Assumptions.tcLdSites.contains pc = true)
    (hc : Assumption.ldConsumedAt kernel pc = true) : asms.any (·.tcLdWait pc) = true :=
  List.any_eq_true.mpr ⟨Assumptions.tcLd, by simp [asms, Assumptions.all],
    by simpa [Assumptions.tcLd, Assumption.tcLdDataflowAt, hc] using hs⟩

/-- The score loads have the implicit wait (the audit's data-flow checks). -/
theorem wait_ld (lp : Bool) (c : Fin 4) : asms.any (·.tcLdWait (Site.ld lp c).pc) = true := by
  have c0 := List.all_eq_true.mp Assumptions.tcLdSites_consumed_0c
  have d0 := List.all_eq_true.mp Assumptions.tcLdSites_consumed_0d
  cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact tcLdWait_of (pc := 1266) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0a0)
  · exact tcLdWait_of (pc := 1283) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0a1)
  · exact tcLdWait_of (pc := 1300) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0b0)
  · exact tcLdWait_of (pc := 1317) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0b1)
  · exact tcLdWait_of (pc := 2728) (by decide) (c0 _ (by simp))
  · exact tcLdWait_of (pc := 2745) (by decide) (c0 _ (by simp))
  · exact tcLdWait_of (pc := 2762) (by decide) (d0 _ (by simp))
  · exact tcLdWait_of (pc := 2779) (by decide) (d0 _ (by simp))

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


section events3
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem readBits_m1 : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := rfl

theorem ldAddrTbl_mem (L : Launch) (g : Nat) (lp : Bool) (c : Fin 4) :
    (rLdAddr lp c, b32 (tmem L g (32 * c.val))) ∈ ldAddrTbl L g lp c.val := by
  simp only [ldAddrTbl, List.mem_filterMap]
  exact ⟨c, List.mem_finRange c, by simp⟩

theorem stAddrTbl_mem (L : Launch) (g : Nat) (lp : Bool) (c : Fin 4) {c' : Nat}
    (h : c' ≤ c.val) : (rStAddr lp c, b32 (tmem L g (64 + 16 * c.val))) ∈ stAddrTbl L g lp c' := by
  simp only [stAddrTbl, List.mem_filterMap]
  exact ⟨c, List.mem_finRange c, by simp [h]⟩

theorem ev_mapM_ok {ss : List Opnd}
    (h : ∀ o ∈ ss, ∃ r v, o = .reg r ∧ t.regs r = some v ∧ v.bytes = 4) :
    ∃ vals, ss.mapM (readValue L g t 32) = .ok vals ∧ vals.all (·.bytes = 4) = true := by
  induction ss with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons o os ih =>
    obtain ⟨r, v, rfl, hr, hb⟩ := h o List.mem_cons_self
    obtain ⟨vals, hm, ha⟩ := ih (fun o ho => h o (List.mem_cons_of_mem _ ho))
    refine ⟨v :: vals, ?_, ?_⟩
    · simp [List.mapM_cons, readValue, readReg, hr, hm, bind, Except.bind, pure, Except.pure]
    · simp [hb, ha]

theorem ev_ld (hpre : Pre P L mem0) (lp : Bool) (c : Fin 4) {d : D} (hs : d.site = .ld lp c)
    (hat : AtD L g d t) (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  simp only at hs; subst hs
  have hw8 := hi.warp
  have hcol : 32 * c.val < 128 := by omega
  have hr : t.regs (rLdAddr lp c) = some (b32 (tmem L g (32 * c.val))) := by
    apply atD_reg hat
    cases lp
    · simp only [regTbl, siteTbl, List.mem_append]
      exact .inr (.inl (ldAddrTbl_mem L g false c))
    · simp only [regTbl, siteTbl, List.mem_append]
      exact .inr (.inl (.inr (ldAddrTbl_mem L g true c)))
  obtain ⟨vals, -, he, -⟩ := site_tc_ld_wait0 hc (code_ld lp c) (by rw [hat.1]; exact wait_ld lp c)
    hat.2.1 (fun _ => nofun) (by rw [hpre.block]) hr (tmem_lt' hw8 (by omega)) (by rfl)
    (tmem_ok hpre.block hw8 hcol) hf
  rw [he]
  exact ⟨vals, rfl⟩

end events3


section events4
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

theorem ev_pst (hpre : Pre P L mem0) (lp : Bool) (c : Fin 4) {d : D} (hs : d.site = .pst lp c)
    (hat : AtD L g d t) (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  simp only at hs; subst hs
  have hw8 := hi.warp
  have hcol : 64 + 16 * c.val < 128 := by omega
  have hr : t.regs (rStAddr lp c) = some (b32 (tmem L g (64 + 16 * c.val))) := by
    apply atD_reg hat
    cases lp
    · simp only [regTbl, siteTbl, pTbl, List.mem_append]
      exact .inr (.inr (stAddrTbl_mem L g false c le_rfl))
    · simp only [regTbl, siteTbl, pTbl, List.mem_append]
      exact .inr (.inr (stAddrTbl_mem L g true c le_rfl))
  have hst := (atD_fam hat).2.1
  obtain ⟨vals, hm, h4⟩ := ev_mapM_ok (L := L) (g := g) (t := t)
    (ss := (List.range 16).map fun k => .reg (rSt lp c k)) (by
      intro o ho
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
      exact ⟨_, _, rfl, hst ⟨k, List.mem_range.mp hk⟩, stV_bytes L lp _ c k⟩)
  obtain ⟨he, -⟩ := site_tc_st hc (code_pst lp c) (by rw [hat.1]; exact noWait_pst lp c)
    (fun _ => nofun) (by rw [hpre.block]) (by rfl) hr (tmem_lt' hw8 (by omega))
    (tmem_ok hpre.block hw8 hcol) hm h4 hf
  rw [he]
  exact ⟨vals, rfl⟩

/-- A store of the statistics word. -/
theorem ev_word (hpre : Pre P L mem0) {pc r src : Nat} {v : Value} {a : MemAccess}
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hr0 : a.rule = some .threadAccess) (hs0 : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg r 32) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hoff : a.addr.off = ((332 : Nat) : Int)) (hw : a.elem.width = 32) (hsrc : a.srcs = [.reg src])
    (hsub : t.sub = 0) (hr : t.regs r = some (Prologue.sb L (4 * tidOf L g)))
    (hv : t.regs src = some v) (hvb : v.bytes = 4)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    ∃ sz acq rel sc el rx bs, e.kind = .wr ⟨statsWord L g, sz, acq, rel, sc, el, rx⟩ bs := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have ht : tidOf L g < 512 := by simp only [tidOf, hpre.block]; exact Nat.mod_lt _ (by decide)
  have hd := effAddr_shared_off (L := L) (g := g) (k := 332) hr (by omega)
  rw [← hoff] at hd
  rw [tmpl_store_shared_1 (A := asms) (v := v) (sv := v) hc hcode hr0 hs0 hb hk hsem hd
    (by rw [hw]; decide) (by rw [hw]; dsimp only; omega) hsrc hsub
    (by simp [readValue, readReg, hv, pure, Except.pure])
    (storeValue_of_bytes (by rw [hvb, hw]))] at hf
  obtain ⟨he, -⟩ := hf
  have hloc : (⟨.shared, g / L.block, L.sharedBase + 4 * tidOf L g + 332⟩ : Loc) =
      statsWord L g := by
    simp only [statsWord, ownLoc, ctaOf, sb, Loc.mk.injEq, true_and]
    omega
  rw [he]
  dsimp only
  rw [hloc]
  exact ⟨_, _, _, _, _, _, _, rfl⟩

end events4


section events5
variable {t : TState} {e : Event} {o : Option TState} {ins : Instr}

/-- `bar.arrive r, 64` with `r` holding `id < 16`. -/
theorem ev_barReg (hpre : Pre P L mem0) {pc r id : Nat}
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some ⟨none, .barArrive (.reg r) (.imm 64) true⟩)
    (hr : t.regs r = some (b32 id)) (hid : id < 16)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .bar id (some 64) .arrive := by
  obtain ⟨he, -⟩ := site_bar_arrive hc hcode (ev_readBits_word hr (by omega))
    (by simp only [BitVec.toNat_ofNat]; omega) (readBits_imm (by decide)) (by decide) (by decide)
    hf
  rw [he, hpre.block]
  simp only [BitVec.toNat_ofNat]
  congr
  omega

theorem ev_site (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} (hat : AtD L g d t)
    (hi : Inv L g d) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) : Ev L g d e := by
  have hw8 := hi.warp
  have hst : stOf L g < 2 := by simp only [stOf]; omega
  have hk := kOf_lt4 L g
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  have hl : laneOf L g < 32 := by simp only [laneOf]; omega
  obtain ⟨s, i, tt, ww, m, l⟩ := d
  cases s with
  | setMaxReg =>
    obtain ⟨inst, he, -⟩ := site_set_max_reg hc Cert.Shard2.code_setMaxReg_4 (by decide) hf
    rw [he]; exact ⟨inst, rfl⟩
  | bar0 =>
    obtain ⟨he, -⟩ := site_bar_sync_n hc Cert.Shard2.code_bar_4 (readBits_imm (n := 2) (by decide))
      (by decide) (readBits_imm (n := 416) (by decide)) (by decide) hf
    rw [he, hpre.block]; rfl
  | statsW w => exact ev_statsW hpre w rfl hat hi hc hf
  | sW lp =>
    have hoff : 128 + 8 * stOf L g < 1024 := by omega
    cases lp
    · exact ev_waitOwn hpre hc Cert.Shard2.code_mbarWait_31
        (regv hat rScore0Bar (Prologue.sb L (128 + 8 * stOf L g)))
        (regv hat rTilePar (b32 (tileIdx L ⟨.sW false, i, tt, ww, m, l⟩ % 2)))
        (by have := Nat.mod_lt (tileIdx L ⟨.sW false, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
            omega) hoff (by omega) hf
    · exact ev_waitOwn hpre hc Cert.Shard5.code_mbarWait_33
        (regv hat rScore1Bar (Prologue.sb L (128 + 8 * stOf L g)))
        (regv hat rTilePar (b32 (tileIdx L ⟨.sW true, i, tt, ww, m, l⟩ % 2)))
        (by have := Nat.mod_lt (tileIdx L ⟨.sW true, i, tt, ww, m, l⟩) (show 2 > 0 by decide)
            omega) hoff (by omega) hf
  | ld lp c => exact ev_ld hpre lp c rfl hat hi hc hf
  | ldW lp c =>
    have hcode : kernel.code[(Site.ldW lp c).pc]? = some ⟨none, .tcLd
        ((List.range 32).map (rWord lp c)) (rLdAddr lp c) .s32x32b none⟩ := by
      cases lp
      · exact code_ld false c
      · exact code_ld true c
    have hw : asms.any (·.tcLdWait t.pc) = true := by
      rw [hat.1]
      cases lp
      · exact wait_ld false c
      · exact wait_ld true c
    obtain ⟨he, -⟩ := site_tc_ld_wait1 hc hcode hw (by rw [hat.2.1]; rfl) hf
    rw [he]; rfl
  | alphaSt =>
    exact ev_word hpre hc Cert.Shard5.code_store_0 rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rAlphaAddr (Prologue.sb L (4 * tidOf L g)))
      (regv hat rAlpha (alphaV L ⟨.alphaSt, i, tt, ww, m, l⟩)) (alphaV_bytes L _) hf
  | lSt =>
    exact ev_word hpre hc Cert.Shard7.code_store_1 rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rLAddr (Prologue.sb L (4 * tidOf L g))) (regv hat rSum l) hi.lBytes hf
  | gen j =>
    have hr : t.regs rNamed = some (b32 (kOf L g + 3 + 4 * stOf L g)) := by
      rcases fin3_cases j with rfl | rfl | rfl
      · exact regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
      · exact regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
      · exact regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
    rcases fin3_cases j with rfl | rfl | rfl
    · exact ev_barReg hpre hc Cert.Shard3.code_bar_5 hr (by omega) hf
    · exact ev_barReg hpre hc Cert.Shard5.code_bar_7 hr (by omega) hf
    · exact ev_barReg hpre hc Cert.Shard7.code_bar_9 hr (by omega) hf
  | pst lp c => exact ev_pst hpre lp c rfl hat hi hc hf
  | pwait lp h =>
    cases lp <;> rcases fin2_cases h with rfl | rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard4.code_tc_22 hb hf; rw [he]; rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard5.code_tc_24 hb hf; rw [he]; rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard6.code_tc_32 hb hf; rw [he]; rfl
    · obtain ⟨he, -⟩ := site_tc_wait_st hc Cert.Shard6.code_tc_34 hb hf; rw [he]; rfl
  | pArr lp =>
    have hoff : 144 + 8 * stOf L g < 1024 := by omega
    cases lp
    · exact ev_arriveLead hpre hg hc Cert.Shard4.code_mbarArrive_10
        (regv hat rPLead (leadPtr L g (144 + 8 * stOf L g))) (regv hat (rPCnt false) (b32 1))
        hoff (by omega) hf
    · exact ev_arriveLead hpre hg hc Cert.Shard6.code_mbarArrive_12
        (regv hat rPLead (leadPtr L g (144 + 8 * stOf L g))) (regv hat (rPCnt true) (b32 1))
        hoff (by omega) hf
  | p2Arr lp =>
    have hoff : 160 + 8 * stOf L g < 1024 := by omega
    cases lp
    · exact ev_arriveLead hpre hg hc Cert.Shard5.code_mbarArrive_11
        (regv hat rP2Lead (leadPtr L g (160 + 8 * stOf L g))) (regv hat (rP2Cnt false) (b32 1))
        hoff (by omega) hf
    · exact ev_arriveLead hpre hg hc Cert.Shard6.code_mbarArrive_13
        (regv hat rP2Lead (leadPtr L g (160 + 8 * stOf L g))) (regv hat (rP2Cnt true) (b32 1))
        hoff (by omega) hf
  | warpBar lp =>
    cases lp
    · obtain ⟨inst, he, -⟩ := site_warp_bar hc Cert.Shard5.code_bar_6 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, rfl⟩
    · obtain ⟨inst, he, -⟩ := site_warp_bar hc Cert.Shard6.code_bar_8 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, rfl⟩
  | el lp =>
    cases lp
    · obtain ⟨inst, ld, he, -⟩ := site_elect hc Cert.Shard5.code_elect_52 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, ld, rfl⟩
    · obtain ⟨inst, ld, he, -⟩ := site_elect hc Cert.Shard6.code_elect_53 readBits_m1
        (electMember_full hl) hf
      rw [he]; exact ⟨_, inst, ld, rfl⟩
  | barEnd =>
    obtain ⟨he, -⟩ := site_bar_arrive hc Cert.Shard7.code_bar_10
      (readBits_imm (n := 2) (by decide)) (by decide) (readBits_imm (n := 416) (by decide))
      (by decide) (by decide) hf
    rw [he, hpre.block]; rfl
  | exit =>
    obtain ⟨he, -⟩ := site_ret hc Cert.Shard9.code_exit_0 hf
    rw [he]; rfl

/-- **The event a softmax state fires is the event of its site.** -/
theorem site_event (hpre : Pre P L mem0) (hg : g < L.threads) : Shape (machine L g) (Ev L g) :=
  fun hat hi hc hf => ev_site hpre hg hat hi hc hf

end events5



/-! ## 8. The polls -/

/-- The predicate register of the `mbarrier.try_wait` at `pc`. -/
abbrev waitP (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .mbarWait p _ _ _ _ _ => p
  | _ => 0

theorem regs_wait : waitP (Site.pc (.statsW 0)) = 5470 ∧ waitP (Site.pc (.sW false)) = 5471 ∧
    waitP (Site.pc (.statsW 1)) = 5568 ∧ waitP (Site.pc (.sW true)) = 5569 ∧
    waitP (Site.pc (.statsW 2)) = 5666 ∧ waitP (Site.pc (.statsW 3)) = 5667 := by
  decide +kernel

/-- A poll that continues at the next instruction with its outcome, then a piece of the path. -/
theorem lands_wait {d d' : D} {t : TState} (hat : AtD L g d t) (hsub : d.site.sub = 0)
    {p : Nat} {b : Bool} {pc stop : Nat} {pcs : List Nat} {F G : List (Nat × Value)}
    (hpc : d.site.pc + 1 = pc) (hseg : Seg L g pc pcs ((p, .pred b) :: F) stop G)
    (hF : Holds t.regs F) (hp : p ∉ F.map Prod.fst)
    (hd' : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      Holds t'.regs G → (∀ r, r ∉ pathW pcs → r ≠ p → r ∉ F.map Prod.fst →
        t'.regs r = t.regs r) → AtD L g d' t') (hi : Inv L g d') :
    Lands (machine L g) (spath pcs) d' (PTX.next (setReg t p (.pred b))) := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hp0, hs, ha, hf, -⟩ := hat
  simp only at hp0 hs ha hf hF; subst hp0 hs ha hf
  have hF' : Holds (Function.update regs p (some (.pred b))) ((p, .pred b) :: F) :=
    ⟨by simp, holds_frame hF fun r hr => Function.update_of_ne (by rintro rfl; exact hp hr) _ _⟩
  obtain ⟨t', e, h1, h2, h3, h4, hG, fr⟩ := hseg _ cf hF'
  refine ⟨t', ?_, hd' t' h1 h2 h3 h4 hG fun r hr hrp hrF => ?_, hi⟩
  · rw [← e, hsub, ← hpc]; rfl
  · rw [fr r hr (by simp [hrp, hrF])]
    exact Function.update_of_ne hrp _ _

/-- Unfold a state's register table to numbers. -/
macro "tbl_regs" : tactic => `(tactic| (
  simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, tripLdTbl, tripTbl, pTbl,
    ldAddrTbl_0, stAddrTbl_0, List.cons_append, List.nil_append, List.append_assoc, statsIdx,
    tileIdx, Site.tile0, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte,
    Bool.false_eq_true, reduceCtorEq]
  simp only [regs_base, regs_loop, regs_site, regs_addr, regs_wait]))

theorem statsW0_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 1260 [1260, 1261] ((waitP (Site.pc (.statsW 0)), .pred false) ::
      regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) 1259 (regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem statsW0_ok (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 1260 ([1260] ++ [1262]) ((waitP (Site.pc (.statsW 0)), .pred true) ::
      regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) 1263 (regTbl L g ⟨.sW false, i, tt, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  refine Seg.comp (mid := 1262) (G := (waitP (Site.pc (.statsW 0)), .pred true) ::
    regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) ?_ ?_ (keysOk_spec (by kernel_rfl))
  · tbl_regs
    seg_run [] []
  · tbl_regs
    seg_run [] [stOf]


theorem step_statsW0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .statsW 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_mbarWait_30) Cert.Shard2.code_mbarWait_30 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.statsW 0)) ∉
      (regTbl L g ⟨.statsW 0, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5470 : Nat) = waitP (Site.pc (.statsW 0)) from regs_wait.1.symm]
  cases ok
  · refine .lands (d' := (⟨.statsW 0, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW0_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.sW false, i, tt, w, m, l⟩ : D))
      (by simp [next, statsOk_0, afterStats]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW0_ok hpre hi.warp i tt w m l) hF hp ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩


theorem sW0_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 1264 [1264, 1265] ((waitP (Site.pc (.sW false)), .pred false) ::
      regTbl L g ⟨.sW false, i, tt, w, m, l⟩) 1263 (regTbl L g ⟨.sW false, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem sW0_ok (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 1264 [1264] ((waitP (Site.pc (.sW false)), .pred true) ::
      regTbl L g ⟨.sW false, i, tt, w, m, l⟩) 1266 (regTbl L g ⟨.ld false 0, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem step_sW0 (d : D) (hs : d.site = .sW false) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard2.instr_mbarWait_31) Cert.Shard2.code_mbarWait_31 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.sW false, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.sW false)) ∉
      (regTbl L g ⟨.sW false, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5471 : Nat) = waitP (Site.pc (.sW false)) from by simp only [regs_wait]]
  cases ok
  · refine .lands (d' := (⟨.sW false, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW0_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.ld false 0, i, tt, w, m, l⟩ : D))
      (by simp [next]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW0_ok i tt w m l) hF hp ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem sW1_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2726 [2726, 2727] ((waitP (Site.pc (.sW true)), .pred false) ::
      regTbl L g ⟨.sW true, i, tt, w, m, l⟩) 2725 (regTbl L g ⟨.sW true, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem sW1_ok (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2726 [2726] ((waitP (Site.pc (.sW true)), .pred true) ::
      regTbl L g ⟨.sW true, i, tt, w, m, l⟩) 2728 (regTbl L g ⟨.ld true 0, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem step_sW1 (d : D) (hs : d.site = .sW true) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard5.instr_mbarWait_33) Cert.Shard5.code_mbarWait_33 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.sW true, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.sW true)) ∉
      (regTbl L g ⟨.sW true, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5569 : Nat) = waitP (Site.pc (.sW true)) from by simp only [regs_wait]]
  cases ok
  · refine .lands (d' := (⟨.sW true, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW1_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.ld true 0, i, tt, w, m, l⟩ : D))
      (by simp [next]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (sW1_ok i tt w m l) hF hp ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem statsW3_fail (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3747 [3747, 3748] ((waitP (Site.pc (.statsW 3)), .pred false) ::
      regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) 3746 (regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem statsW3_ok (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3747 [3747] ((waitP (Site.pc (.statsW 3)), .pred true) ::
      regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) 3749 (regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) := by
  tbl_regs
  seg_run [] []

theorem step_statsW3 (d : D) (hs : d.site = .statsW 3) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_mbarWait_35) Cert.Shard7.code_mbarWait_35 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have hF : Holds t.regs (regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩) :=
    regsHold_iff.mp (atD_regs hat)
  have hp : waitP (Site.pc (.statsW 3)) ∉
      (regTbl L g ⟨.statsW 3, i, tt, w, m, l⟩).map Prod.fst := by
    tbl_regs; simp
  rw [show (5667 : Nat) = waitP (Site.pc (.statsW 3)) from by simp only [regs_wait]]
  cases ok
  · refine .lands (d' := (⟨.statsW 3, i, tt, w, m, l⟩ : D)) (by simp [next])
      (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW3_fail i tt w m l) hF hp ?_ hi)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.barEnd, i, tt, w, m, l⟩ : D))
      (by simp [next, statsOk_3, afterStats]) (spath_table (by decide +kernel))
      (lands_wait hat rfl rfl (statsW3_ok i tt w m l) hF hp ?_ (⟨hi.warp, by simp [Site.inItem],
        fun _ => hi.tail (.inl rfl), by simp, by simp [Site.tile0],
        by simp [Site.inTrip], by simp, hi.lBytes⟩))
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr (holds_sub hG (by tbl_regs; sub_ok)), trivial⟩



/-! ## 9. The loads -/

theorem setRegs_skel (t : TState) : ∀ (ds : List Nat) (vs : List Value),
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
      (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | d :: ds, v :: vs => setRegs_skel (setReg t d v) ds vs

theorem setRegs_other (t : TState) : ∀ (ds : List Nat) (vs : List Value) {r : Nat}, r ∉ ds →
    (setRegs t ds vs).regs r = t.regs r
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: ds, v :: vs, r, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs, setRegs_other (setReg t d v) ds vs h.2]
    simp [setReg, Function.update_of_ne h.1]

theorem setRegs_get (t : TState) : ∀ (ds : List Nat) (vs : List Value), ds.Nodup →
    ds.length = vs.length → ∀ j, j < ds.length →
      (setRegs t ds vs).regs (ds.getD j 0) = some (vs.getD j (b32 0))
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _, _ => by simp at h
  | d :: ds, v :: vs, hn, hl, j, hj => by
    rw [List.nodup_cons] at hn
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [setRegs, setRegs_other _ ds vs hn.1]
      simp [setReg]
    | succ j =>
      simp only [List.getD_cons_succ]
      exact setRegs_get (setReg t d v) ds vs hn.2 (by simpa using hl) j (by simpa using hj)

set_option maxRecDepth 100000 in
theorem ld_nodup (lp : Bool) (c : Fin 4) : ((List.range 32).map (rWord lp c)).Nodup := by
  cases lp <;> fin_cases c <;> decide +kernel

/-- No pack register is a load destination (checked by the kernel). -/
def packsFresh (lp : Bool) (c : Fin 4) : Bool :=
  (List.finRange 4).all fun c' => (List.range 16).all fun k =>
    !((List.range 32).map (rWord lp c)).contains (rPack lp c' k)

theorem packV_loadW {w : Nat → Value} {c c' : Nat} {vals : List Value} (h : c' < c) (k : Nat)
    (hk : k < 16) : packV (loadW w c vals) c' k = packV w c' k := by
  simp only [packV, loadW]
  split_ifs <;> first | rfl | omega

theorem ld_packs (lp : Bool) (c : Fin 4) :
    ∀ c' : Fin 4, ∀ k : Fin 16, rPack lp c' k.val ∉ (List.range 32).map (rWord lp c) := by
  have h : packsFresh lp c = true := by revert lp c; decide +kernel
  intro c' k hm
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h c' (List.mem_finRange c')) k.val
    (List.mem_range.mpr k.isLt)
  have h3 : ((List.range 32).map (rWord lp c)).contains (rPack lp c' k.val) = true :=
    List.contains_iff_mem.mpr hm
  rw [h3] at h2
  exact absurd h2 (by decide)

/-- The registers of a load's table are not its destinations (checked by the kernel). -/
def tblFresh (F : List (Nat × Value)) (ds : List Nat) : Bool :=
  (F.map Prod.fst).all fun r => !ds.contains r

theorem tblFresh_spec {F : List (Nat × Value)} {ds : List Nat} (h : tblFresh F ds = true) :
    ∀ r ∈ F.map Prod.fst, r ∉ ds := by
  intro r hr hd
  have := List.all_eq_true.mp h r hr
  simp [hd] at this

theorem step_ld0 (c : Fin 4) (d : D) (hs : d.site = .ld false c) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hfresh : tblFresh (regTbl L g ⟨.ld false c, i, tt, w, m, l⟩)
      ((List.range 32).map (rWord false c)) = true := by
    fin_cases c <;> kernel_rfl
  have hmem : (rLdAddr false c, b32 (tmem L g (32 * c.val))) ∈
      regTbl L g ⟨.ld false c, i, tt, w, m, l⟩ := by
    simp only [regTbl, siteTbl, List.mem_append]
    exact .inr (.inl (ldAddrTbl_mem L g false c))
  refine stepAt_tcLdLoad (code_ld false c) (fun _ _ => rfl) (fun _ => nofun)
    (fun hat hi => ⟨by rw [hat.1]; exact wait_ld false c, hat.2.1, tmem L g (32 * c.val),
      atD_reg hat hmem, tmem_lt' hi.warp (by omega)⟩) ?_
  intro t a vals hat hi _ hlen
  rw [List.length_map, List.length_range] at hlen
  refine Post.here (d' := (⟨.ldW false c, i, tt, loadW w c.val vals, m, l⟩ : D))
    (by simp [next]) ?_ (by inv_tac hi)
  obtain ⟨hp, hsu, ha, hf⟩ := setRegs_skel (PTX.next t) ((List.range 32).map (rWord false c)) vals
  have hother : ∀ r, r ∉ (List.range 32).map (rWord false c) →
      (setRegs (PTX.next t) ((List.range 32).map (rWord false c)) vals).regs r = t.regs r :=
    fun r hr => setRegs_other _ _ _ hr
  refine ⟨hat.1, rfl, ha.trans hat.2.2.1, hf.trans hat.2.2.2.1, ?_, ?_⟩
  · have hreg : regTbl L g ⟨.ldW false c, i, tt, loadW w c.val vals, m, l⟩ =
        regTbl L g ⟨.ld false c, i, tt, w, m, l⟩ := rfl
    rw [hreg]
    exact regsHold_iff.mpr (holds_frame (regsHold_iff.mp (atD_regs hat)) fun r hr =>
      hother r (tblFresh_spec hfresh r hr))
  · have hfam := atD_fam hat
    refine ⟨fun c' hc' k => ?_, fun j => ?_⟩
    · show (setRegs _ _ vals).regs _ = _
      rw [hother _ (ld_packs false c c' k)]
      show _ = some (packV (loadW w c.val vals) c'.val k.val)
      rw [packV_loadW hc' k.val k.isLt]
      exact hfam c' hc' k
    · have hj := setRegs_get (PTX.next t) _ vals (ld_nodup false c)
        (by rw [List.length_map, List.length_range, hlen]) j.val
        (by rw [List.length_map, List.length_range]; exact j.isLt)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some] at hj
      show (setRegs (PTX.next t) _ vals).regs (rWord false c j.val) = _
      rw [hj]
      simp only [loadW, show (32 * c.val + j.val) / 32 = c.val by omega,
        show (32 * c.val + j.val) % 32 = j.val by omega, ↓reduceIte]

theorem step_ld1 (c : Fin 4) (d : D) (hs : d.site = .ld true c) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hfresh : tblFresh (regTbl L g ⟨.ld true c, i, tt, w, m, l⟩)
      ((List.range 32).map (rWord true c)) = true := by
    fin_cases c <;> kernel_rfl
  have hmem : (rLdAddr true c, b32 (tmem L g (32 * c.val))) ∈
      regTbl L g ⟨.ld true c, i, tt, w, m, l⟩ := by
    simp only [regTbl, siteTbl, List.mem_append]
    exact .inr (.inl (.inr (ldAddrTbl_mem L g true c)))
  refine stepAt_tcLdLoad (code_ld true c) (fun _ _ => rfl) (fun _ => nofun)
    (fun hat hi => ⟨by rw [hat.1]; exact wait_ld true c, hat.2.1, tmem L g (32 * c.val),
      atD_reg hat hmem, tmem_lt' hi.warp (by omega)⟩) ?_
  intro t a vals hat hi _ hlen
  rw [List.length_map, List.length_range] at hlen
  refine Post.here (d' := (⟨.ldW true c, i, tt, loadW w c.val vals, m, l⟩ : D))
    (by simp [next]) ?_ (by inv_tac hi)
  obtain ⟨hp, hsu, ha, hf⟩ := setRegs_skel (PTX.next t) ((List.range 32).map (rWord true c)) vals
  have hother : ∀ r, r ∉ (List.range 32).map (rWord true c) →
      (setRegs (PTX.next t) ((List.range 32).map (rWord true c)) vals).regs r = t.regs r :=
    fun r hr => setRegs_other _ _ _ hr
  refine ⟨hat.1, rfl, ha.trans hat.2.2.1, hf.trans hat.2.2.2.1, ?_, ?_⟩
  · have hreg : regTbl L g ⟨.ldW true c, i, tt, loadW w c.val vals, m, l⟩ =
        regTbl L g ⟨.ld true c, i, tt, w, m, l⟩ := rfl
    rw [hreg]
    exact regsHold_iff.mpr (holds_frame (regsHold_iff.mp (atD_regs hat)) fun r hr =>
      hother r (tblFresh_spec hfresh r hr))
  · have hfam := atD_fam hat
    refine ⟨fun c' hc' k => ?_, fun j => ?_⟩
    · show (setRegs _ _ vals).regs _ = _
      rw [hother _ (ld_packs true c c' k)]
      show _ = some (packV (loadW w c.val vals) c'.val k.val)
      rw [packV_loadW hc' k.val k.isLt]
      exact hfam c' hc' k
    · have hj := setRegs_get (PTX.next t) _ vals (ld_nodup true c)
        (by rw [List.length_map, List.length_range, hlen]) j.val
        (by rw [List.length_map, List.length_range]; exact j.isLt)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some] at hj
      show (setRegs (PTX.next t) _ vals).regs (rWord true c j.val) = _
      rw [hj]
      simp only [loadW, show (32 * c.val + j.val) / 32 = c.val by omega,
        show (32 * c.val + j.val) % 32 = j.val by omega, ↓reduceIte]



/-! ## 10. Sites followed by the next site -/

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

/-- A site whose event continues at the next instruction, the next site's. -/
theorem atD_next {d d' : D} {t : TState} (hat : AtD L g d t)
    (hpc : d'.site.pc = d.site.pc + 1) (hsub : d'.site.sub = 0) (hsub0 : d.site.sub = 0)
    (hR : ∀ x ∈ regTbl L g d', x ∈ regTbl L g d) (hF : FamRegs L d t → FamRegs L d' t) :
    AtD L g d' (PTX.next t) := by
  obtain ⟨hp, hs, ha, hf, hr, hfam⟩ := hat
  refine ⟨?_, hs.trans (hsub0.trans hsub.symm), ha, hf, ?_, hF hfam⟩
  · show t.pc + 1 = _
    rw [hp, hpc]
  · have h1 : Holds t.regs (regTbl L g d) := regsHold_iff.mp hr
    exact (regsHold_iff (t := PTX.next t)).mpr (holds_sub h1 hR)

/-- **A site followed by the next site**: its event continues at the next instruction. -/
theorem step_here {d d' : D} {ins : Instr} (hcode : kernel.code[d.site.pc]? = some ins)
    (hloc : ins.op.isLocal = false) (hg : ins.guard = none)
    (hcont : ∀ {t e u}, AtD L g d t → Inv L g d →
      Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u) → u = PTX.next t)
    (hn : ∀ e, next L g d e = some (some d')) (hpc : d'.site.pc = d.site.pc + 1)
    (hsub : d'.site.sub = 0) (hsub0 : d.site.sub = 0)
    (hR : ∀ x ∈ regTbl L g d', x ∈ regTbl L g d) (hF : ∀ t, FamRegs L d t → FamRegs L d' t)
    (hI : Inv L g d → Inv L g d') : (machine L g).StepAt d :=
  stepAt_of_post hcode hloc (fun _ _ => by rw [hg]; rfl) fun hat hi hf => by
    obtain rfl := hcont hat hi hf
    exact Post.here (hn _) (atD_next hat hpc hsub hsub0 hR (hF _)) (hI hi)

theorem step_pwait1_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait false 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  exact step_here (d' := ⟨.warpBar false, i, tt, w, m, l⟩) Cert.Shard5.code_tc_24 rfl rfl
    (fun _ _ hf => Option.some.inj
      (site_tc_wait_st Cert.Shard5.code_tc_24 Cert.Shard5.code_tc_24 hb hf).2)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_warpBar_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .warpBar false) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.el false, i, tt, w, m, l⟩) Cert.Shard5.code_bar_6 rfl rfl
    (fun _ hi hf => by
      obtain ⟨_, -, hu⟩ := site_warp_bar Cert.Shard5.code_bar_6 Cert.Shard5.code_bar_6 readBits_m1
        (electMember_full (by have := hi.warp; simp only [laneOf, hpre.block]; omega)) hf
      exact Option.some.inj hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_pst3_0 (d : D) (hs : d.site = .pst false 3) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait false 1, i, tt, w, m, l⟩) (code_pst false 3) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 3)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => (by simp only [FamRegs] at h ⊢; exact h.1 : _))
    (by intro hi; inv_tac hi)

theorem step_pst2_0 (d : D) (hs : d.site = .pst false 2) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait false 0, i, tt, w, m, l⟩) (code_pst false 2) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 2)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => by simp only [FamRegs] at h ⊢; exact ⟨h.1, h.2.2⟩)
    (by intro hi; inv_tac hi)

theorem step_pwait1_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait true 1) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  exact step_here (d' := ⟨.warpBar true, i, tt, w, m, l⟩) Cert.Shard6.code_tc_34 rfl rfl
    (fun _ _ hf => Option.some.inj
      (site_tc_wait_st Cert.Shard6.code_tc_34 Cert.Shard6.code_tc_34 hb hf).2)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_warpBar_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .warpBar true) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.el true, i, tt, w, m, l⟩) Cert.Shard6.code_bar_8 rfl rfl
    (fun _ hi hf => by
      obtain ⟨_, -, hu⟩ := site_warp_bar Cert.Shard6.code_bar_8 Cert.Shard6.code_bar_8 readBits_m1
        (electMember_full (by have := hi.warp; simp only [laneOf, hpre.block]; omega)) hf
      exact Option.some.inj hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_pst3_1 (d : D) (hs : d.site = .pst true 3) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait true 1, i, tt, w, m, l⟩) (code_pst true 3) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 3)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => (by simp only [FamRegs] at h ⊢; exact h.1 : _))
    (by intro hi; inv_tac hi)

theorem step_pst2_1 (d : D) (hs : d.site = .pst true 2) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.pwait true 0, i, tt, w, m, l⟩) (code_pst true 2) rfl rfl
    (fun hat _ hf => by
      obtain ⟨-, -, -, hu⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 2)
      exact hu)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok)
    (fun _ h => by simp only [FamRegs] at h ⊢; exact ⟨h.1, h.2.2⟩)
    (by intro hi; inv_tac hi)




/-- A store of the statistics word continues at the next instruction. -/
theorem store_cont (hpre : Pre P L mem0) {pc r src : Nat} {v : Value} {a : MemAccess}
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hr0 : a.rule = some .threadAccess) (hs0 : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg r 32) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hoff : a.addr.off = ((332 : Nat) : Int)) (hw : a.elem.width = 32) (hsrc : a.srcs = [.reg src])
    (hsub : t.sub = 0) (hr : t.regs r = some (Prologue.sb L (4 * tidOf L g)))
    (hv : t.regs src = some v) (hvb : v.bytes = 4)
    (hf : Fires pc (eventTmpl asms L g t ins.op) e (some u)) : u = PTX.next t := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have ht : tidOf L g < 512 := by simp only [tidOf, hpre.block]; exact Nat.mod_lt _ (by decide)
  have hd := effAddr_shared_off (L := L) (g := g) (k := 332) hr (by omega)
  rw [← hoff] at hd
  rw [tmpl_store_shared_1 (A := asms) (v := v) (sv := v) hc hcode hr0 hs0 hb hk hsem hd
    (by rw [hw]; decide) (by rw [hw]; dsimp only; omega) hsrc hsub
    (by simp [readValue, readReg, hv, pure, Except.pure])
    (storeValue_of_bytes (by rw [hvb, hw]))] at hf
  obtain ⟨-, hu⟩ := hf
  rw [Option.some.inj hu]
  obtain ⟨pc0, regs, cf, sub, acc, f⟩ := t
  simp only at hsub; subst hsub
  rfl

theorem step_alphaSt (hpre : Pre P L mem0) (d : D) (hs : d.site = .alphaSt) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.gen 1, i, tt, w, m, l⟩) Cert.Shard5.code_store_0 rfl rfl
    (fun hat _ hf => store_cont hpre (hc := Cert.Shard5.code_store_0) Cert.Shard5.code_store_0
      rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rAlphaAddr (Prologue.sb L (4 * tidOf L g)))
      (regv hat rAlpha (alphaV L ⟨.alphaSt, i, tt, w, m, l⟩)) (alphaV_bytes L _) hf)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ h => h) (by intro hi; inv_tac hi)

theorem step_lSt (hpre : Pre P L mem0) (d : D) (hs : d.site = .lSt) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact step_here (d' := ⟨.gen 2, i, tt, w, m, l⟩) Cert.Shard7.code_store_1 rfl rfl
    (fun hat hi hf => store_cont hpre (hc := Cert.Shard7.code_store_1) Cert.Shard7.code_store_1
      rfl rfl rfl rfl rfl rfl rfl rfl hat.2.1
      (regv hat rLAddr (Prologue.sb L (4 * tidOf L g))) (regv hat rSum l) hi.lBytes hf)
    (fun _ => rfl) rfl rfl rfl (by tbl_regs'; sub_ok) (fun _ _ => trivial)
    (by intro hi; inv_tac hi)


theorem barEnd_A (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3750 [3750, 3751] (regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) 3752
      ((dstAt 3751, .pred true) :: regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) := by
  have h3751 : dstAt 3751 = 290 := by decide +kernel
  rw [h3751]
  tbl_regs'
  seg_run [] []

theorem barEnd_B (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3752 [3752] ((dstAt 3751, .pred true) :: regTbl L g ⟨.barEnd, i, tt, w, m, l⟩) 4896
      (regTbl L g ⟨.exit, i, tt, w, m, l⟩) := by
  have h3751 : dstAt 3751 = 290 := by decide +kernel
  rw [h3751]
  tbl_regs'
  seg_run [] []

theorem step_barEnd (d : D) (hs : d.site = .barEnd) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_10) Cert.Shard7.code_bar_10 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := fires_async_next (by unfold Cert.Shard7.instr_bar_10; trivial) hf
  refine .lands (d' := (⟨.exit, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel)) (lands_seg hat rfl rfl
      ((barEnd_A hi.warp i tt w m l).comp (barEnd_B i tt w m l) (keysOk_spec (by kernel_rfl)))
      (regsHold_iff.mp (atD_regs hat)) ?_ (by inv_tac hi))
  intro t' h1 h2 h3 h4 _ _
  exact ⟨h1, h2, h3, h4, trivial, trivial⟩

theorem step_exit (d : D) (hs : d.site = .exit) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  exact stepAt_exit Cert.Shard9.code_exit_0 (.inl rfl) (fun _ _ => rfl)



/-! ## 11. The unpacks between the stores -/

/-- The packs a store's sources are split from, and the store's sources. -/
@[expose] def cvtTbl (L : Launch) (lp : Bool) (d : D) (c : Fin 4) : List (Nat × Value) :=
  (List.range 8).map fun m => (rCvt lp c m, cvtPackV L lp d (8 * c.val + m))
@[expose] def stTbl (L : Launch) (lp : Bool) (d : D) (c : Fin 4) : List (Nat × Value) :=
  (List.range 16).map fun k => (rSt lp c k, stV L lp d c.val k)

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
theorem range16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

theorem cvtPack_ok (L : Launch) (lp : Bool) (d : D) (q : Nat) : UnpackOk (cvtPackV L lp d q) :=
  unpackOk_join (cvtV_bytes _ _) (cvtV_bytes _ _) (cvtV_ns _ _)
theorem cvtPackV_bytes (L : Launch) (lp : Bool) (d : D) (q : Nat) :
    (cvtPackV L lp d q).bytes = 8 := (cvtPack_ok L lp d q).1
theorem cvtPackV_fst (L : Launch) (lp : Bool) (d : D) (q : Nat) :
    (splitValue 64 (cvtPackV L lp d q)).1.bytes = 4 := (cvtPack_ok L lp d q).2.1
theorem cvtPackV_snd (L : Launch) (lp : Bool) (d : D) (q : Nat) :
    (splitValue 64 (cvtPackV L lp d q)).2.bytes = 4 := (cvtPack_ok L lp d q).2.2

/-- The registers of `rs` are outside `W` (checked by the kernel). -/
def famOk (rs W : List Nat) : Bool := rs.all fun r => !W.contains r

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
theorem regs_pk_01 : rSt false 1 0 = 1937 ∧ rSt false 1 1 = 1938 ∧ rSt false 1 2 = 1931 ∧
    rSt false 1 3 = 1932 ∧ rSt false 1 4 = 1929 ∧ rSt false 1 5 = 1930 ∧ rSt false 1 6 = 1935 ∧
    rSt false 1 7 = 1936 ∧ rSt false 1 8 = 1923 ∧ rSt false 1 9 = 1924 ∧ rSt false 1 10 = 1933 ∧
    rSt false 1 11 = 1934 ∧ rSt false 1 12 = 1927 ∧ rSt false 1 13 = 1928 ∧ rSt false 1 14 = 1925 ∧
    rSt false 1 15 = 1926 ∧ rCvt false 1 0 = 4297 ∧ rCvt false 1 1 = 4293 ∧ rCvt false 1 2 = 4294 ∧
    rCvt false 1 3 = 4298 ∧ rCvt false 1 4 = 4292 ∧ rCvt false 1 5 = 4299 ∧ rCvt false 1 6 = 4295 ∧
    rCvt false 1 7 = 4296 := by
  decide +kernel

theorem regs_pk_02 : rSt false 2 0 = 1953 ∧ rSt false 2 1 = 1954 ∧ rSt false 2 2 = 1947 ∧
    rSt false 2 3 = 1948 ∧ rSt false 2 4 = 1945 ∧ rSt false 2 5 = 1946 ∧ rSt false 2 6 = 1951 ∧
    rSt false 2 7 = 1952 ∧ rSt false 2 8 = 1939 ∧ rSt false 2 9 = 1940 ∧ rSt false 2 10 = 1949 ∧
    rSt false 2 11 = 1950 ∧ rSt false 2 12 = 1943 ∧ rSt false 2 13 = 1944 ∧ rSt false 2 14 = 1941 ∧
    rSt false 2 15 = 1942 ∧ rCvt false 2 0 = 4347 ∧ rCvt false 2 1 = 4343 ∧ rCvt false 2 2 = 4344 ∧
    rCvt false 2 3 = 4348 ∧ rCvt false 2 4 = 4342 ∧ rCvt false 2 5 = 4349 ∧ rCvt false 2 6 = 4345 ∧
    rCvt false 2 7 = 4346 := by
  decide +kernel

theorem regs_pk_03 : rSt false 3 0 = 1970 ∧ rSt false 3 1 = 1971 ∧ rSt false 3 2 = 1968 ∧
    rSt false 3 3 = 1969 ∧ rSt false 3 4 = 1966 ∧ rSt false 3 5 = 1967 ∧ rSt false 3 6 = 1964 ∧
    rSt false 3 7 = 1965 ∧ rSt false 3 8 = 1962 ∧ rSt false 3 9 = 1963 ∧ rSt false 3 10 = 1960 ∧
    rSt false 3 11 = 1961 ∧ rSt false 3 12 = 1958 ∧ rSt false 3 13 = 1959 ∧ rSt false 3 14 = 1956 ∧
    rSt false 3 15 = 1957 ∧ rCvt false 3 0 = 4350 ∧ rCvt false 3 1 = 4351 ∧ rCvt false 3 2 = 4352 ∧
    rCvt false 3 3 = 4353 ∧ rCvt false 3 4 = 4354 ∧ rCvt false 3 5 = 4355 ∧ rCvt false 3 6 = 4356 ∧
    rCvt false 3 7 = 4357 := by
  decide +kernel

theorem regs_pk_11 : rSt true 1 0 = 2650 ∧ rSt true 1 1 = 2651 ∧ rSt true 1 2 = 2644 ∧
    rSt true 1 3 = 2645 ∧ rSt true 1 4 = 2642 ∧ rSt true 1 5 = 2643 ∧ rSt true 1 6 = 2648 ∧
    rSt true 1 7 = 2649 ∧ rSt true 1 8 = 2636 ∧ rSt true 1 9 = 2637 ∧ rSt true 1 10 = 2646 ∧
    rSt true 1 11 = 2647 ∧ rSt true 1 12 = 2640 ∧ rSt true 1 13 = 2641 ∧ rSt true 1 14 = 2638 ∧
    rSt true 1 15 = 2639 ∧ rCvt true 1 0 = 4615 ∧ rCvt true 1 1 = 4611 ∧ rCvt true 1 2 = 4612 ∧
    rCvt true 1 3 = 4616 ∧ rCvt true 1 4 = 4610 ∧ rCvt true 1 5 = 4617 ∧ rCvt true 1 6 = 4613 ∧
    rCvt true 1 7 = 4614 := by
  decide +kernel

theorem regs_pk_12 : rSt true 2 0 = 2666 ∧ rSt true 2 1 = 2667 ∧ rSt true 2 2 = 2660 ∧
    rSt true 2 3 = 2661 ∧ rSt true 2 4 = 2658 ∧ rSt true 2 5 = 2659 ∧ rSt true 2 6 = 2664 ∧
    rSt true 2 7 = 2665 ∧ rSt true 2 8 = 2652 ∧ rSt true 2 9 = 2653 ∧ rSt true 2 10 = 2662 ∧
    rSt true 2 11 = 2663 ∧ rSt true 2 12 = 2656 ∧ rSt true 2 13 = 2657 ∧ rSt true 2 14 = 2654 ∧
    rSt true 2 15 = 2655 ∧ rCvt true 2 0 = 4665 ∧ rCvt true 2 1 = 4661 ∧ rCvt true 2 2 = 4662 ∧
    rCvt true 2 3 = 4666 ∧ rCvt true 2 4 = 4660 ∧ rCvt true 2 5 = 4667 ∧ rCvt true 2 6 = 4663 ∧
    rCvt true 2 7 = 4664 := by
  decide +kernel

theorem regs_pk_13 : rSt true 3 0 = 2683 ∧ rSt true 3 1 = 2684 ∧ rSt true 3 2 = 2681 ∧
    rSt true 3 3 = 2682 ∧ rSt true 3 4 = 2679 ∧ rSt true 3 5 = 2680 ∧ rSt true 3 6 = 2677 ∧
    rSt true 3 7 = 2678 ∧ rSt true 3 8 = 2675 ∧ rSt true 3 9 = 2676 ∧ rSt true 3 10 = 2673 ∧
    rSt true 3 11 = 2674 ∧ rSt true 3 12 = 2671 ∧ rSt true 3 13 = 2672 ∧ rSt true 3 14 = 2669 ∧
    rSt true 3 15 = 2670 ∧ rCvt true 3 0 = 4668 ∧ rCvt true 3 1 = 4669 ∧ rCvt true 3 2 = 4670 ∧
    rCvt true 3 3 = 4671 ∧ rCvt true 3 4 = 4672 ∧ rCvt true 3 5 = 4673 ∧ rCvt true 3 6 = 4674 ∧
    rCvt true 3 7 = 4675 := by
  decide +kernel



/-- One unpack of a pack the unpack accepts, as a piece. -/
theorem seg_unpack {pc lo hi a : Nat} {F : List (Nat × Value)} {v : Value}
    (hc : slook pc = some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩)
    (hs : pc ∉ Correction.segPcs) (ha : (a, v) ∈ F) (hok : UnpackOk v)
    (hlo : lo ∉ F.map Prod.fst) (hhi : hi ∉ F.map Prod.fst) (hlh : lo ≠ hi)
    (hw : pathW [pc] = [lo, hi]) :
    Seg L g pc [pc] F (pc + 1) ((hi, (splitValue 64 v).2) :: (lo, (splitValue 64 v).1) :: F) := by
  intro regs cf hF
  have hx := exec_unpack (A := asms) (L := L) (g := g) (t := ⟨pc, regs, cf, 0, [], none⟩)
    (lo := lo) (hi := hi)
    (fun x hx L' g' t' ht' => Correction.asms_plain.noSeg x hx L' g' t' (ht' ▸ hs)) (holds_mem hF
        ha)
    (fun x hx => asms_localRule_none rfl rfl x hx)
  simp only [hok.1, hok.2.1, hok.2.2, and_self, ↓reduceIte] at hx
  refine ⟨PTX.next (setReg (setReg ⟨pc, regs, cf, 0, [], none⟩ lo (splitValue 64 v).1) hi
    (splitValue 64 v).2), ?_, rfl, rfl, rfl, rfl, ⟨?_, ?_, holds_frame hF fun r hr => ?_⟩, fun r
        hr _ => ?_⟩
  · simp only [spath, List.map, hc, Option.getD_some]
    exact execPath_step rfl (execInstr_unguarded rfl rfl hx) rfl
  · simp [PTX.next, setReg]
  · simp [PTX.next, setReg, hlh]
  · have h1 : r ≠ lo := fun h => hlo (h ▸ hr)
    have h2 : r ≠ hi := fun h => hhi (h ▸ hr)
    simp [PTX.next, setReg, h1, h2]
  · rw [hw] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [PTX.next, setReg, hr.1, hr.2]



theorem cvtTbl_mem (L : Launch) (lp : Bool) (d : D) (c : Fin 4) {m : Nat} (hm : m < 8) :
    (rCvt lp c m, cvtPackV L lp d (8 * c.val + m)) ∈ cvtTbl L lp d c :=
  List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩

/-- The instruction at `pc` is `mov.b64 {lo, hi}, a`. -/
def isUnpack (pc lo hi a : Nat) : Bool :=
  match slook pc with
  | some ⟨none, .move ⟨.unpack, .int .b 64, [some lo', some hi'], [.reg a']⟩⟩ =>
    lo' == lo && hi' == hi && a' == a
  | _ => false

theorem isUnpack_spec {pc lo hi a : Nat} (h : isUnpack pc lo hi a = true) :
    slook pc = some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩ := by
  unfold isUnpack at h
  split at h
  · rename_i lo' hi' a' hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact hc
  · cases h

theorem pathW_unpack {pc lo hi a : Nat} (h : isUnpack pc lo hi a = true) :
    pathW [pc] = [lo, hi] := by
  simp [pathW, spath, isUnpack_spec h, instrWrites, opWrites]

/-- The registers a run of unpacks writes, the last first. -/
def unpOut (V : Nat → Value) : List (Nat × Nat × Nat) → List (Nat × Value)
  | [] => []
  | (lo, hi, a) :: us => unpOut V us ++ [(hi, (splitValue 64 (V a)).2), (lo, (splitValue 64 (V
      a)).1)]

/-- The conditions of a run of unpacks from `pc` (checked by the kernel): each instruction is
its unpack off the segment sites, its destinations are fresh, its source is not an earlier
destination. -/
def unpOk (keys : List Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | pc, (lo, hi, a) :: us => isUnpack pc lo hi a && !Correction.segPcs.contains pc &&
      !keys.contains lo && !keys.contains hi && lo != hi &&
      us.all (fun u => u.2.2 != lo && u.2.2 != hi) && unpOk (hi :: lo :: keys) (pc + 1) us

theorem seg_unpacks {V : Nat → Value} : ∀ (us : List (Nat × Nat × Nat)) (pc : Nat)
    (F : List (Nat × Value)), unpOk (F.map Prod.fst) pc us = true →
    (∀ u ∈ us, (u.2.2, V u.2.2) ∈ F ∧ UnpackOk (V u.2.2)) →
    Seg L g pc (List.range' pc us.length) F (pc + us.length) (unpOut V us ++ F)
  | [], pc, F, _, _ => fun regs cf hF =>
    ⟨⟨pc, regs, cf, 0, [], none⟩, rfl, rfl, rfl, rfl, rfl, hF, fun _ _ _ => rfl⟩
  | (lo, hi, a) :: us, pc, F, hok, hs => by
    simp only [unpOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
      List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨hu, hseg⟩, hlo⟩, hhi⟩, hlh⟩, hsrc⟩, hrest⟩ := hok
    obtain ⟨ha, hok1⟩ := hs (lo, hi, a) List.mem_cons_self
    have h1 : Seg L g pc [pc] F (pc + 1)
        ((hi, (splitValue 64 (V a)).2) :: (lo, (splitValue 64 (V a)).1) :: F) :=
      seg_unpack (isUnpack_spec hu) (fun hm => by rw [List.contains_iff_mem.mpr hm] at hseg; cases
          hseg)
        ha hok1 (fun hm => by rw [List.contains_iff_mem.mpr hm] at hlo; cases hlo)
        (fun hm => by rw [List.contains_iff_mem.mpr hm] at hhi; cases hhi) hlh (pathW_unpack hu)
    have h2 := seg_unpacks us (pc + 1)
      ((hi, (splitValue 64 (V a)).2) :: (lo, (splitValue 64 (V a)).1) :: F)
      (by simpa using hrest) (fun u hu' => by
        obtain ⟨hm, hk⟩ := hs u (List.mem_cons_of_mem _ hu')
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm), hk⟩)
    have h3 := h1.comp h2 (fun r hr hw => by
      simp only [List.map_cons, List.mem_cons] at hr
      rw [pathW_unpack hu] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hr with rfl | rfl | hr
      · exact absurd rfl hw.2
      · exact absurd rfl hw.1
      · exact hr)
    simp only [List.length_cons, unpOut, List.append_assoc, List.cons_append, List.nil_append]
    rw [show pc + (us.length + 1) = pc + 1 + us.length by omega]
    exact h3



/-- The unpacks before store `1`. -/
abbrev unpList01 : List (Nat × Nat × Nat) :=
  [(rSt false 1 8, rSt false 1 9, rCvt false 1 4),
        (rSt false 1 14, rSt false 1 15, rCvt false 1 7),
        (rSt false 1 12, rSt false 1 13, rCvt false 1 6),
        (rSt false 1 4, rSt false 1 5, rCvt false 1 2),
        (rSt false 1 2, rSt false 1 3, rCvt false 1 1),
        (rSt false 1 10, rSt false 1 11, rCvt false 1 5),
        (rSt false 1 6, rSt false 1 7, rCvt false 1 3),
        (rSt false 1 0, rSt false 1 1, rCvt false 1 0)]

theorem unpacks_01 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2530 (List.range' 2530 8)
      (cvtTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst false 0, i, tt, w, m,
          l⟩) 2538
      (stTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst false 1, i, tt, w, m,
          l⟩) := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1).lookup r).getD (b32 0))
    unpList01 2530 (cvtTbl L false ⟨.pst false 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst false 0,
        i, tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_01]
      kernel_rfl) (by
      intro u hu
      simp only [unpList01, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_01]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_01]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `2`. -/
abbrev unpList02 : List (Nat × Nat × Nat) :=
  [(rSt false 2 8, rSt false 2 9, rCvt false 2 4),
        (rSt false 2 14, rSt false 2 15, rCvt false 2 7),
        (rSt false 2 12, rSt false 2 13, rCvt false 2 6),
        (rSt false 2 4, rSt false 2 5, rCvt false 2 2),
        (rSt false 2 2, rSt false 2 3, rCvt false 2 1),
        (rSt false 2 10, rSt false 2 11, rCvt false 2 5),
        (rSt false 2 6, rSt false 2 7, rCvt false 2 3),
        (rSt false 2 0, rSt false 2 1, rCvt false 2 0)]

theorem unpacks_02 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2539 (List.range' 2539 8)
      (cvtTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst false 1, i, tt, w, m,
          l⟩) 2547
      (stTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst false 2, i, tt, w, m,
          l⟩) := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2).lookup r).getD (b32 0))
    unpList02 2539 (cvtTbl L false ⟨.pst false 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst false 1,
        i, tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_02]
      kernel_rfl) (by
      intro u hu
      simp only [unpList02, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_02]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_02]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `3`. -/
abbrev unpList03 : List (Nat × Nat × Nat) :=
  [(rSt false 3 14, rSt false 3 15, rCvt false 3 7),
        (rSt false 3 12, rSt false 3 13, rCvt false 3 6),
        (rSt false 3 10, rSt false 3 11, rCvt false 3 5),
        (rSt false 3 8, rSt false 3 9, rCvt false 3 4),
        (rSt false 3 6, rSt false 3 7, rCvt false 3 3),
        (rSt false 3 4, rSt false 3 5, rCvt false 3 2),
        (rSt false 3 2, rSt false 3 3, rCvt false 3 1),
        (rSt false 3 0, rSt false 3 1, rCvt false 3 0)]

theorem unpacks_03 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2551 (List.range' 2551 8)
      (cvtTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr false, i, tt, w, m, l⟩)
          2559
      (stTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pst false 3, i, tt, w, m, l⟩)
          := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3).lookup r).getD (b32 0))
    unpList03 2551 (cvtTbl L false ⟨.pArr false, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr false, i,
        tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_03]
      kernel_rfl) (by
      intro u hu
      simp only [unpList03, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_03]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_03]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `1`. -/
abbrev unpList11 : List (Nat × Nat × Nat) :=
  [(rSt true 1 8, rSt true 1 9, rCvt true 1 4),
        (rSt true 1 14, rSt true 1 15, rCvt true 1 7),
        (rSt true 1 12, rSt true 1 13, rCvt true 1 6),
        (rSt true 1 4, rSt true 1 5, rCvt true 1 2), (rSt true 1 2, rSt true 1 3, rCvt true 1 1),
        (rSt true 1 10, rSt true 1 11, rCvt true 1 5),
        (rSt true 1 6, rSt true 1 7, rCvt true 1 3), (rSt true 1 0, rSt true 1 1, rCvt true 1 0)]

theorem unpacks_11 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3545 (List.range' 3545 8)
      (cvtTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst true 0, i, tt, w, m, l⟩)
          3553
      (stTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst true 1, i, tt, w, m, l⟩)
          := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1).lookup r).getD (b32 0))
    unpList11 3545 (cvtTbl L true ⟨.pst true 0, i, tt, w, m, l⟩ 1 ++ regTbl L g ⟨.pst true 0, i,
        tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_11]
      kernel_rfl) (by
      intro u hu
      simp only [unpList11, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_11]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_11]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `2`. -/
abbrev unpList12 : List (Nat × Nat × Nat) :=
  [(rSt true 2 8, rSt true 2 9, rCvt true 2 4),
        (rSt true 2 14, rSt true 2 15, rCvt true 2 7),
        (rSt true 2 12, rSt true 2 13, rCvt true 2 6),
        (rSt true 2 4, rSt true 2 5, rCvt true 2 2), (rSt true 2 2, rSt true 2 3, rCvt true 2 1),
        (rSt true 2 10, rSt true 2 11, rCvt true 2 5),
        (rSt true 2 6, rSt true 2 7, rCvt true 2 3), (rSt true 2 0, rSt true 2 1, rCvt true 2 0)]

theorem unpacks_12 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3554 (List.range' 3554 8)
      (cvtTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst true 1, i, tt, w, m, l⟩)
          3562
      (stTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst true 2, i, tt, w, m, l⟩)
          := by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2).lookup r).getD (b32 0))
    unpList12 3554 (cvtTbl L true ⟨.pst true 1, i, tt, w, m, l⟩ 2 ++ regTbl L g ⟨.pst true 1, i,
        tt, w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_12]
      kernel_rfl) (by
      intro u hu
      simp only [unpList12, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_12]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_12]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok

/-- The unpacks before store `3`. -/
abbrev unpList13 : List (Nat × Nat × Nat) :=
  [(rSt true 3 14, rSt true 3 15, rCvt true 3 7),
        (rSt true 3 12, rSt true 3 13, rCvt true 3 6),
        (rSt true 3 10, rSt true 3 11, rCvt true 3 5),
        (rSt true 3 8, rSt true 3 9, rCvt true 3 4), (rSt true 3 6, rSt true 3 7, rCvt true 3 3),
        (rSt true 3 4, rSt true 3 5, rCvt true 3 2), (rSt true 3 2, rSt true 3 3, rCvt true 3 1),
        (rSt true 3 0, rSt true 3 1, rCvt true 3 0)]

theorem unpacks_13 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3566 (List.range' 3566 8)
      (cvtTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr true, i, tt, w, m, l⟩) 3574
      (stTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pst true 3, i, tt, w, m, l⟩) :=
          by
  have h := seg_unpacks (L := L) (g := g)
    (V := fun r => ((cvtTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3).lookup r).getD (b32 0))
    unpList13 3566 (cvtTbl L true ⟨.pArr true, i, tt, w, m, l⟩ 3 ++ regTbl L g ⟨.pArr true, i, tt,
        w, m, l⟩) (by
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      tbl_regs'
      simp only [regs_pk_13]
      kernel_rfl) (by
      intro u hu
      simp only [unpList13, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [cvtTbl, range8, List.map_cons, List.map_nil]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [regs_pk_13]
         simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
         exact ⟨by simp, cvtPack_ok _ _ _ _⟩))
  refine Seg.mono h (fun _ h => h) ?_
  simp only [unpOut, stTbl, range16, List.map_cons, List.map_nil, stV, cvtTbl,
    range8, List.nil_append, List.cons_append]
  tbl_regs'
  simp only [regs_pk_13]
  simp only [List.lookup, Nat.reduceBEq, Option.getD_some]
  sub_ok



/-! ### Frames of the floating families -/

theorem holds_of_mem {R : Nat → Option Value} :
    ∀ {l : List (Nat × Value)}, (∀ x ∈ l, R x.1 = some x.2) → Holds R l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, holds_of_mem fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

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

theorem stRegs_of_tbl {lp : Bool} {c : Fin 4} {d d' : D} {t : TState}
    (hv : ∀ k, stV L lp d' c.val k = stV L lp d c.val k) (h : Holds t.regs (stTbl L lp d c)) :
    StRegs L lp c d' t := fun k => by
  rw [hv]
  exact holds_mem h (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)

theorem cvtTbl_holds {lp : Bool} {c0 : Nat} {c : Fin 4} {d : D} {t : TState}
    (h : CvtRegs L lp c0 d t) (hc : c0 < c.val) : Holds t.regs (cvtTbl L lp d c) :=
  holds_of_mem fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact h c hc ⟨m, List.mem_range.mp hm⟩


theorem step_pst0_0 (d : D) (hs : d.site = .pst false 0) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst false 0) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 0)
  have hfam : ProbRegs L false (⟨.pst false 0, i, tt, w, m, l⟩ : D) t ∧ StRegs L false 0 (⟨.pst
      false 0, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L false 0 (⟨.pst false 0, i, tt, w, m, l⟩ : D) t
          := atD_fam hat
  refine .lands (d' := (⟨.pst false 1, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_01 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L false (⟨.pst false 1, i, tt, w, m, l⟩ : D) t' ∧ StRegs L false 1 (⟨.pst false 1,
      i, tt, w, m, l⟩ : D) t' ∧ CvtRegs L false 1 (⟨.pst false 1, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩


theorem step_pst1_0 (d : D) (hs : d.site = .pst false 1) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst false 1) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst false 1)
  have hfam : ProbRegs L false (⟨.pst false 1, i, tt, w, m, l⟩ : D) t ∧ StRegs L false 1 (⟨.pst
      false 1, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L false 1 (⟨.pst false 1, i, tt, w, m, l⟩ : D) t
          := atD_fam hat
  refine .lands (d' := (⟨.pst false 2, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_02 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L false (⟨.pst false 2, i, tt, w, m, l⟩ : D) t' ∧ StRegs L false 2 (⟨.pst false 2,
      i, tt, w, m, l⟩ : D) t' ∧ CvtRegs L false 2 (⟨.pst false 2, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pArr_0 (d : D) (hs : d.site = .pArr false) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard4.instr_mbarArrive_10) Cert.Shard4.code_mbarArrive_10 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard4.instr_mbarArrive_10] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L false (⟨.pArr false, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L false 2 (⟨.pArr
      false, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pst false 3, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_03 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L false (⟨.pst false 3, i, tt, w, m, l⟩ : D) t' ∧ StRegs L false 3 (⟨.pst false 3,
      i, tt, w, m, l⟩ : D) t' ∧ CvtRegs L false 3 (⟨.pst false 3, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pst0_1 (d : D) (hs : d.site = .pst true 0) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst true 0) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 0)
  have hfam : ProbRegs L true (⟨.pst true 0, i, tt, w, m, l⟩ : D) t ∧ StRegs L true 0 (⟨.pst true
      0, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L true 0 (⟨.pst true 0, i, tt, w, m, l⟩ : D) t :=
          atD_fam hat
  refine .lands (d' := (⟨.pst true 1, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_11 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L true (⟨.pst true 1, i, tt, w, m, l⟩ : D) t' ∧ StRegs L true 1 (⟨.pst true 1, i,
      tt, w, m, l⟩ : D) t' ∧ CvtRegs L true 1 (⟨.pst true 1, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pst1_1 (d : D) (hs : d.site = .pst true 1) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (code_pst true 1) rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (by rw [hat.1]; exact noWait_pst true 1)
  have hfam : ProbRegs L true (⟨.pst true 1, i, tt, w, m, l⟩ : D) t ∧ StRegs L true 1 (⟨.pst true
      1, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L true 1 (⟨.pst true 1, i, tt, w, m, l⟩ : D) t :=
          atD_fam hat
  refine .lands (d' := (⟨.pst true 2, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_12 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L true (⟨.pst true 2, i, tt, w, m, l⟩ : D) t' ∧ StRegs L true 2 (⟨.pst true 2, i,
      tt, w, m, l⟩ : D) t' ∧ CvtRegs L true 2 (⟨.pst true 2, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pArr_1 (d : D) (hs : d.site = .pArr true) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard6.instr_mbarArrive_12) Cert.Shard6.code_mbarArrive_12 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard6.instr_mbarArrive_12] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L true (⟨.pArr true, i, tt, w, m, l⟩ : D) t ∧ CvtRegs L true 2 (⟨.pArr
      true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pst true 3, i, tt, w, m, l⟩ : D)) (by simp [next]) (spath_table (by
      decide +kernel))
    (lands_seg hat rfl rfl (unpacks_13 i tt w m l)
      (holds_append.mpr ⟨cvtTbl_holds hfam.2 (by decide), regsHold_iff.mp (atD_regs hat)⟩) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  obtain ⟨hst, hreg⟩ := holds_append.mp hG
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hreg, ?_⟩
  show ProbRegs L true (⟨.pst true 3, i, tt, w, m, l⟩ : D) t' ∧ StRegs L true 3 (⟨.pst true 3, i,
      tt, w, m, l⟩ : D) t' ∧ CvtRegs L true 3 (⟨.pst true 3, i, tt, w, m, l⟩ : D) t'
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    stRegs_of_tbl (fun _ => rfl) hst,
    cvtRegs_frame (by decide) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩


theorem xr1 (a : Nat) : a % 2 ^^^ 1 = (a + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  · have : (0 : Nat) ^^^ 1 = 1 := rfl
    omega
  · have : (1 : Nat) ^^^ 1 = 0 := rfl
    omega

theorem xr1' (a : Nat) : a % 2 % 18446744073709551616 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xr1 a

theorem xr1'' (a : Nat) : a % 2 % 4294967296 ^^^ 1 = (a + 1) % 2 := by
  rw [Nat.mod_eq_of_lt (a := a % 2) (by omega)]
  exact xr1 a

/-! ## The probability waits, the elections and the second arrivals -/

theorem pw0_seg0 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2549 [2549] (regTbl L g ⟨.pwait false 0, i, tt, w, m, l⟩) 2550
      (regTbl L g ⟨.pArr false, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem pw0_seg1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3564 [3564] (regTbl L g ⟨.pwait true 0, i, tt, w, m, l⟩) 3565
      (regTbl L g ⟨.pArr true, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem step_pwait0_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait false 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  refine stepAt_of_post (ins := Cert.Shard4.instr_tc_22) Cert.Shard4.code_tc_22 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := Option.some.inj
    (site_tc_wait_st Cert.Shard4.code_tc_22 Cert.Shard4.code_tc_22 hb hf).2
  have hfam : ProbRegs L false (⟨.pwait false 0, i, tt, w, m, l⟩ : D) t ∧
      CvtRegs L false 2 (⟨.pwait false 0, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pArr false, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl (pw0_seg0 i tt w m l) (regsHold_iff.mp (atD_regs hat)) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    cvtRegs_frame (le_refl _) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

theorem step_pwait0_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .pwait true 0) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  refine stepAt_of_post (ins := Cert.Shard6.instr_tc_32) Cert.Shard6.code_tc_32 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  obtain rfl := Option.some.inj
    (site_tc_wait_st Cert.Shard6.code_tc_32 Cert.Shard6.code_tc_32 hb hf).2
  have hfam : ProbRegs L true (⟨.pwait true 0, i, tt, w, m, l⟩ : D) t ∧
      CvtRegs L true 2 (⟨.pwait true 0, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.pArr true, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl (pw0_seg1 i tt w m l) (regsHold_iff.mp (atD_regs hat)) ?_
      (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact ⟨probRegs_frame (fun _ => rfl) hfam.1 (frame_of_ok (by kernel_rfl) fr),
    cvtRegs_frame (le_refl _) (fun _ => rfl) hfam.2 (frame_of_ok (by kernel_rfl) fr)⟩

/-- From the end of a first tile's arrivals to its second statistics poll. -/
theorem tail0_seg (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 2567 (List.range' 2567 7) (regTbl L g ⟨.el false, i, tt, w, m, l⟩) 2574
      (regTbl L g ⟨.statsW 1, i, tt, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hsk := skOf_eq hpre
  have := hpre.skRange
  have h1 : decide (trips L ≤ 1) = decide (trips L - 1 < 1) := by
    simp only [decide_eq_decide]; omega
  have htr : trips L - 1 < 2 ^ 31 := by rw [trips_eq hpre]; omega
  tbl_regs'
  rw [h1]
  by_cases h3 : 3 < warpOf L g
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3, xr1, xr1',
      xr1'']
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3, xr1, xr1',
      xr1'']

theorem st23 : decide (Site.statsW 2 = Site.statsW 3) = false := by decide

/-- From the end of a loop tile's arrivals to its statistics poll. -/
theorem tail1_seg (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 3582 (List.range' 3582 5) (regTbl L g ⟨.el true, i, tt, w, m, l⟩) 3587
      (regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  tbl_regs'
  simp only [st23, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : 3 < warpOf L g
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]

/-- An election, then a piece of the path from its two results. -/
theorem lands_el {d d' : D} {t : TState} (hat : AtD L g d t) (hsub : d.site.sub = 0)
    {p q : Nat} {b : Bool} {v : Value} {pc stop : Nat} {pcs : List Nat}
    {F G : List (Nat × Value)} (hpc : d.site.pc + 1 = pc)
    (hseg : Seg L g pc pcs ((p, .pred b) :: (q, v) :: F) stop G)
    (hF : Holds t.regs F) (hp : p ∉ F.map Prod.fst) (hq : q ∉ F.map Prod.fst) (hpq : p ≠ q)
    (hd' : ∀ t' : TState, t'.pc = stop → t'.sub = 0 → t'.acc = [] → t'.fault = none →
      Holds t'.regs G → (∀ r, r ∉ pathW pcs → r ∉ ((p, Value.pred b) :: (q, v) :: F).map
        Prod.fst → t'.regs r = t.regs r) → AtD L g d' t') (hi : Inv L g d') :
    Lands (machine L g) (spath pcs) d' (PTX.next (setReg (setReg t q v) p (.pred b))) := by
  obtain ⟨pc0, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hp0, hs, ha, hf, -⟩ := hat
  simp only at hp0 hs ha hf hF; subst hp0 hs ha hf
  have hF' : Holds (Function.update (Function.update regs q (some v)) p (some (.pred b)))
      ((p, .pred b) :: (q, v) :: F) :=
    ⟨by simp, by rw [Function.update_of_ne hpq.symm]; simp,
      holds_frame hF fun r hr => by
        rw [Function.update_of_ne (by rintro rfl; exact hp hr),
          Function.update_of_ne (by rintro rfl; exact hq hr)]⟩
  obtain ⟨t', e, h1, h2, h3, h4, hG, fr⟩ := hseg _ cf hF'
  refine ⟨t', ?_, hd' t' h1 h2 h3 h4 hG fun r hr hrF => ?_, hi⟩
  · rw [← e, hsub, ← hpc]; rfl
  · rw [fr r hr hrF]
    simp only [List.map_cons, List.mem_cons, not_or] at hrF
    simp [Function.update_of_ne hrF.1, Function.update_of_ne hrF.2.1]

/-- The leader tests the elections of the first and of a loop tile write (`elect.sync`'s second
destination, `electPAt`), as literals for the pieces' runs (checked by `el_regs`). -/
abbrev nElLead0 : Nat := 276
abbrev nElLead1 : Nat := 283

/-- The leader-test register of the `elect.sync` at `pc`. -/
abbrev electPAt (pc : Nat) : Nat :=
  match (instrAt pc).op with
  | .warp w => (w.dsts.getD 1 none).getD 0
  | _ => 0

theorem el_regs : electPAt (Site.pc (.el false)) = nElLead0 ∧
    electPAt (Site.pc (.el true)) = nElLead1 := by
  decide +kernel

theorem el_l0 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2563 [2563, 2564, 2565] ((nElLead0, .pred true) :: (1972, v) ::
      regTbl L g ⟨.el false, i, tt, w, m, l⟩) 2566
      (regTbl L g ⟨.p2Arr false, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem el_n0 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 2563 [2563, 2564] ((nElLead0, .pred false) :: (1972, v) ::
      regTbl L g ⟨.el false, i, tt, w, m, l⟩) 2567
      (regTbl L g ⟨.el false, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem el_l1 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3578 [3578, 3579, 3580] ((nElLead1, .pred true) :: (2685, v) ::
      regTbl L g ⟨.el true, i, tt, w, m, l⟩) 3581
      (regTbl L g ⟨.p2Arr true, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem el_n1 (v : Value) (i tt : Nat) (w : Nat → Value) (m l : Value) :
    Seg L g 3578 [3578, 3579] ((nElLead1, .pred false) :: (2685, v) ::
      regTbl L g ⟨.el true, i, tt, w, m, l⟩) 3582
      (regTbl L g ⟨.el true, i, tt, w, m, l⟩) := by
  tbl_regs'
  seg_run [] []

theorem step_el_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .el false) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard5.instr_elect_52) Cert.Shard5.code_elect_52 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have hl : laneOf L g < 32 := by simp only [laneOf, hpre.block]; omega
  obtain ⟨inst, ld, rfl, hu⟩ := site_elect Cert.Shard5.code_elect_52 Cert.Shard5.code_elect_52
    readBits_m1 (electMember_full hl) hf
  obtain rfl := Option.some.inj hu
  have hfam : ProbRegs L false (⟨.el false, i, tt, w, m, l⟩ : D) t := atD_fam hat
  have hF := regsHold_iff.mp (atD_regs hat)
  by_cases hld : laneOf L g = ld
  · have hb : (laneOf L g == ld) = true := by simp [hld]
    simp only [hb]
    refine .lands (d' := (⟨.p2Arr false, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel))
      (lands_el hat rfl rfl (el_l0 _ i tt w m l) hF (by tbl_regs'; simp) (by tbl_regs'; simp)
        (by decide) ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG fr
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG,
      probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)⟩
  · have hb : (laneOf L g == ld) = false := by simp [hld]
    simp only [hb]
    refine .lands (d' := (⟨.statsW 1, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel))
      (lands_el hat rfl rfl ((el_n0 _ i tt w m l).comp (tail0_seg hpre hw8 i tt w m l)
          (keysOk_spec (by kernel_rfl))) hF (by tbl_regs'; simp) (by tbl_regs'; simp)
        (by decide) ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG fr
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG,
      probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)⟩

theorem keys_el1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    (regTbl L g ⟨.el true, i, tt, w, m, l⟩).map Prod.fst = [336, 337, 342, 343, 665, 970, 3250,
      3251, 3936, 3906, 404, 405, 406, 407, 1017, 3901, 3930, 3934, 3935, 4109, 3931, 3933, 512,
      513] := by
  simp only [regTbl, baseTbl, totTbl, loopTbl, siteTbl, pTbl, tripTbl, List.map_cons,
    List.map_append, List.map_nil, List.cons_append, List.nil_append, ↓reduceIte]
  simp only [regs_base, regs_loop, regs_site]

/-- A loop tile's election, not the leader: to the statistics poll. -/
theorem el1_n (hpre : Pre P L mem0) {i tt : Nat} {w : Nat → Value} {m l : Value} {t : TState}
    (hat : AtD L g ⟨.el true, i, tt, w, m, l⟩ t) (hi : Inv L g ⟨.el true, i, tt, w, m, l⟩)
    (ld : Nat) :
    Lands (machine L g) (spath ([3578, 3579] ++ List.range' 3582 5))
      (⟨.statsW 2, i, tt, w, m, l⟩ : D)
      (PTX.next (setReg (setReg t 2685 (.bits 32 (BitVec.ofNat 64 ld))) 283 (.pred false))) := by
  have hfam : ProbRegs L true (⟨.el true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  have hF := regsHold_iff.mp (atD_regs hat)
  refine lands_el hat rfl rfl ((el_n1 _ i tt w m l).comp (tail1_seg hpre hi.warp i tt w m l)
      (keysOk_spec (by kernel_rfl))) hF (by rw [keys_el1]; decide) (by rw [keys_el1]; decide)
    (by decide) ?_ (by inv_tac hi)
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  have hk : ((283, Value.pred false) :: (2685, Value.bits 32 (BitVec.ofNat 64 ld)) ::
      regTbl L g ⟨.el true, i, tt, w, m, l⟩).map Prod.fst = [283, 2685, 336, 337, 342, 343,
        665, 970, 3250, 3251, 3936, 3906, 404, 405, 406, 407, 1017, 3901, 3930, 3934, 3935,
        4109, 3931, 3933, 512, 513] := by
    rw [List.map_cons, List.map_cons, keys_el1]
  have hok : famOk (probList true) (pathW ([3578, 3579] ++ List.range' 3582 5) ++
      ((283, Value.pred false) :: (2685, Value.bits 32 (BitVec.ofNat 64 ld)) ::
        regTbl L g ⟨.el true, i, tt, w, m, l⟩).map Prod.fst) = true := by
    rw [hk]
    decide +kernel
  exact probRegs_frame (fun _ => rfl) hfam (frame_of_ok hok fr)

theorem step_el_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .el true) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard6.instr_elect_53) Cert.Shard6.code_elect_53 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have hl : laneOf L g < 32 := by simp only [laneOf, hpre.block]; omega
  obtain ⟨inst, ld, rfl, hu⟩ := site_elect Cert.Shard6.code_elect_53 Cert.Shard6.code_elect_53
    readBits_m1 (electMember_full hl) hf
  obtain rfl := Option.some.inj hu
  have hfam : ProbRegs L true (⟨.el true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  have hF := regsHold_iff.mp (atD_regs hat)
  by_cases hld : laneOf L g = ld
  · have hb : (laneOf L g == ld) = true := by simp [hld]
    simp only [hb]
    refine .lands (d' := (⟨.p2Arr true, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel))
      (lands_el hat rfl rfl (el_l1 _ i tt w m l) hF (by rw [keys_el1]; decide)
        (by rw [keys_el1]; decide)
        (by decide) ?_ (by inv_tac hi))
    intro t' h1 h2 h3 h4 hG fr
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG,
      probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)⟩
  · have hb : (laneOf L g == ld) = false := by simp [hld]
    simp only [hb]
    exact .lands (d' := (⟨.statsW 2, i, tt, w, m, l⟩ : D)) (by simp [next, hld])
      (spath_table (by decide +kernel)) (el1_n hpre hat hi ld)

theorem step_p2Arr_0 (hpre : Pre P L mem0) (d : D) (hs : d.site = .p2Arr false) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard5.instr_mbarArrive_11) Cert.Shard5.code_mbarArrive_11
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard5.instr_mbarArrive_11] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L false (⟨.p2Arr false, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.statsW 1, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl ((tail0_seg hpre hi.warp i tt w m l).mono (by tbl_regs'; sub_ok)
      fun _ h => h) (regsHold_iff.mp (atD_regs hat)) ?_ (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)

theorem step_p2Arr_1 (hpre : Pre P L mem0) (d : D) (hs : d.site = .p2Arr true) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard6.instr_mbarArrive_13) Cert.Shard6.code_mbarArrive_13
    rfl (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  simp only [Cert.Shard6.instr_mbarArrive_13] at hf
  obtain rfl := Correction.fires_arrive_cont hf
  rw [mbarStateDest_none]
  have hfam : ProbRegs L true (⟨.p2Arr true, i, tt, w, m, l⟩ : D) t := atD_fam hat
  refine .lands (d' := (⟨.statsW 2, i, tt, w, m, l⟩ : D)) (by simp [next])
    (spath_table (by decide +kernel))
    (lands_seg hat rfl rfl ((tail1_seg hpre hi.warp i tt w m l).mono (by tbl_regs'; sub_ok)
      fun _ h => h) (regsHold_iff.mp (atD_regs hat)) ?_ (by inv_tac hi))
  intro t' h1 h2 h3 h4 hG fr
  refine ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, ?_⟩
  exact probRegs_frame (fun _ => rfl) hfam (frame_of_ok (by kernel_rfl) fr)

/-! ## The end of an item -/

theorem workW_eq' {g : Nat} (hpre : Pre P L mem0) :
    ∀ i, clusterOf L g + i * Work.G L < 2 ^ 32 →
      Work.workW L g i = BitVec.ofNat 64 (clusterOf L g + i * Work.G L)
  | 0, _ => by simp [Work.workW, Work.cid]
  | i + 1, h => by
    have he : (i + 1) * Work.G L = i * Work.G L + Work.G L := Nat.succ_mul i (Work.G L)
    have hG : Work.G L < 2 ^ 32 := by omega
    have hi : clusterOf L g + i * Work.G L < 2 ^ 32 := by omega
    rw [Work.workW, workW_eq' hpre i hi, Work.GW, Work.addW,
      Work.rd, PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hi,
      PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hG, Work.rd,
      PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hG, ← BitVec.ofNat_add, he,
      ← Nat.add_assoc]
    exact PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)

theorem gen2_par (L : Launch) {i tt : Nat} (ht : tt + 1 = trips L) (w : Nat → Value)
    (m l : Value) :
    statsIdx L ⟨.gen 2, i, tt, w, m, l⟩ % 2 =
      statsIdx L ⟨.statsW 0, i + 1, 0, w, m, l⟩ % 2 ∧
    tileIdx L ⟨.gen 2, i, tt, w, m, l⟩ % 2 =
      tileIdx L ⟨.statsW 0, i + 1, 0, w, m, l⟩ % 2 ∧
    statsIdx L ⟨.statsW 3, i + 1, 0, w, m, l⟩ =
      statsIdx L ⟨.statsW 0, i + 1, 0, w, m, l⟩ := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [statsIdx, Nat.mul_succ]
    omega
  · simp only [tileIdx, Site.tile0, Nat.mul_succ]
    simp
    omega

theorem regTbl_gen2 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.gen 2, i, tt, w, m, l⟩ =
      baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.gen 2, i, tt, w, m, l⟩ ++ [] := rfl

/-- The loop test after an item. -/
theorem gen2_br {a b tot : Nat} (ha : a + b < 2 ^ 31) (ht : tot < 2 ^ 31) :
    compare Cmp.lt ((DType.int IType.s 32).kind?.getD IType.b) (DType.int IType.s 32).width
      (truncBits (DType.int IType.s 32).width (truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) +
        truncBits 32 (BitVec.ofNat 64 b))))
      (truncBits (DType.int IType.s 32).width (BitVec.ofNat 64 tot)) = decide (a + b < tot) := by
  sm_nf []

/-- The item register and the loop test after item `i` with a next item. -/
theorem gen2_A (hpre : Pre P L mem0) {i tt : Nat} (ht : tt + 1 = trips L)
    (hT : i + 1 < items L g) (w : Nat → Value) (m l : Value) :
    Seg L g 3738 [3738, 3739, 3740] (regTbl L g ⟨.gen 2, i, tt, w, m, l⟩) 1244
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i + 1, 0, w, m, l⟩) := by
  obtain ⟨hp1, hp2, -⟩ := gen2_par (i := i) L ht w m l
  have h1 := (lt_items_iff (g := g) (i := i + 1) hpre).mp hT
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have htot := totOf_eq' hpre
  have hG := G_eq hpre
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hw0 := workW_eq' (g := g) hpre i (by omega)
  have hw1 := workW_eq' (g := g) hpre (i + 1) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hGW : Work.GW L = BitVec.ofNat 64 (Work.G L) :=
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)
  have hbr := gen2_br (a := clusterOf L g + i * Work.G L) (b := Work.G L) (tot := totOf L)
    (by omega) (by omega)
  have hd : decide (clusterOf L g + i * Work.G L + Work.G L < totOf L) = true := by
    simp only [decide_eq_true_eq]; omega
  rw [regTbl_gen2]
  simp only [loopTbl, hp1, hp2, hw0, hw1, hGW]
  tbl_regs'
  seg_run [hbr, hd] [Nat.add_mul, Nat.one_mul]

theorem gen2_B1 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : 3 < warpOf L g) (i : Nat)
    (w : Nat → Value) (m l : Value) :
    Seg L g 1244 (List.range' 1244 15)
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) 1259
      (regTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  tbl_regs'
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, hb, ← hwo]

theorem gen2_B0 (hpre : Pre P L mem0) (hw : warpOf L g < 8) (h3 : ¬ 3 < warpOf L g) (i : Nat)
    (w : Nat → Value) (m l : Value) :
    Seg L g 1244 (List.range' 1244 15)
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) 1259
      (regTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hb := hpre.block
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  have hwo : warpOf L g = g % 512 / 32 := by simp [warpOf, hb]
  tbl_regs'
  seg_run [Launch.oneDim_tidOf hpre.oneDimLaunch.1, hpre.oneDimLaunch.1.1, Dim3.get, hs, h3,
    decide_true, decide_false] [stOf, kOf, tmem, h3, hb, ← hwo]

theorem gen2_B (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 1244 (List.range' 1244 15)
      (baseTbl L g ++ totTbl L ++ loopTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) 1259
      (regTbl L g ⟨.statsW 0, i, 0, w, m, l⟩) :=
  if h3 : 3 < warpOf L g then gen2_B1 hpre hw h3 i w m l else gen2_B0 hpre hw h3 i w m l

/-- The item register and the loop test after the last item. -/
theorem gen2_C (hpre : Pre P L mem0) {i tt : Nat} (ht : tt + 1 = trips L)
    (hi : i < items L g) (hT : ¬ i + 1 < items L g) (w : Nat → Value) (m l : Value) :
    Seg L g 3738 [3738, 3739, 3740] (regTbl L g ⟨.gen 2, i, tt, w, m, l⟩) 3741
      (baseTbl L g ++ [(rStatsPar, b32 (statsIdx L ⟨.statsW 3, i + 1, 0, w, m, l⟩ % 2))]) := by
  obtain ⟨hp1, -, hp3⟩ := gen2_par (i := i) L ht w m l
  have h0 := (lt_items_iff (g := g) (i := i) hpre).mp hi
  have h1 := mt (lt_items_iff (g := g) (i := i + 1) hpre).mpr hT
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have htot := totOf_eq' hpre
  have hG := G_eq hpre
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hw0 := workW_eq' (g := g) hpre i (by omega)
  have hGW : Work.GW L = BitVec.ofNat 64 (Work.G L) :=
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)
  have hbr := gen2_br (a := clusterOf L g + i * Work.G L) (b := Work.G L) (tot := totOf L)
    (by omega) (by omega)
  have hd : decide (clusterOf L g + i * Work.G L + Work.G L < totOf L) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [regTbl_gen2]
  simp only [loopTbl, hp1, hp3, hw0, hGW]
  tbl_regs'
  seg_run [hbr, hd] [Nat.add_mul, Nat.one_mul]
theorem gen2_D (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i : Nat) (w : Nat → Value)
    (m l : Value) :
    Seg L g 3741 (List.range' 3741 5)
      (baseTbl L g ++ [(rStatsPar, b32 (statsIdx L ⟨.statsW 3, i, 0, w, m, l⟩ % 2))]) 3746
      (regTbl L g ⟨.statsW 3, i, 0, w, m, l⟩) := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hs := setp_gt3 (w := warpOf L g) (by omega)
  tbl_regs'
  by_cases h3 : 3 < warpOf L g
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]
  · seg_run [hs, h3, decide_true, decide_false] [stOf, h3]

theorem step_gen2 (hpre : Pre P L mem0) (d : D) (hs : d.site = .gen 2) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_of_post (ins := Cert.Shard7.instr_bar_9) Cert.Shard7.code_bar_9 rfl
    (fun _ _ => rfl) ?_
  intro t e u hat hi hf
  have hw8 := hi.warp
  have h16 : kOf L g + 3 + 4 * stOf L g < 16 := by simp only [kOf, stOf]; omega
  have hr := regv hat rNamed (b32 (kOf L g + 3 + 4 * stOf L g))
  obtain ⟨-, hu⟩ := site_bar_arrive Cert.Shard7.code_bar_9 Cert.Shard7.code_bar_9
    (ev_readBits_word hr (by omega)) (by simp only [BitVec.toNat_ofNat]; omega)
    (readBits_imm (by decide)) (by decide) (by decide) hf
  obtain rfl := Option.some.inj hu
  have ht : tt + 1 = trips L := hi.last (.inr rfl)
  have hii : i < items L g := hi.item rfl
  have hF := regsHold_iff.mp (atD_regs hat)
  by_cases hT : i + 1 < items L g
  · refine .lands (d' := (⟨.statsW 0, i + 1, 0, w, m, l⟩ : D)) (by simp [next, nextItem, hT])
      (spath_table (by decide +kernel))
      (lands_seg hat rfl rfl ((gen2_A hpre ht hT w m l).comp (gen2_B hpre hw8 (i + 1) w m l)
        (keysOk_spec (by kernel_rfl))) hF ?_
        ⟨hw8, fun _ => hT, by simp, by simp, fun _ => rfl, by simp [Site.inTrip], by simp,
          hi.lBytes⟩)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩
  · refine .lands (d' := (⟨.statsW 3, i + 1, 0, w, m, l⟩ : D)) (by simp [next, nextItem, hT])
      (spath_table (by decide +kernel))
      (lands_seg hat rfl rfl ((gen2_C hpre ht hii hT w m l).comp (gen2_D hpre hw8 (i + 1) w m l)
        (keysOk_spec (by kernel_rfl))) hF ?_
        ⟨hw8, by simp [Site.inItem], fun _ => ⟨by simp only; omega, rfl⟩, by simp,
          by simp [Site.tile0],
          by simp [Site.inTrip], by simp, hi.lBytes⟩)
    intro t' h1 h2 h3 h4 hG _
    exact ⟨h1, h2, h3, h4, regsHold_iff.mpr hG, trivial⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

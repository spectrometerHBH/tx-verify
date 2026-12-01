-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Proof.Ref.TileDef
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Lemmas.V5.Arith
public import Mathlib.Tactic.FinCases
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
public meta import Lean
public meta import Mathlib.Tactic.FinCases

public section

/-! # Case analysis of a site machine's steps by event shape

The proof tool of the counting ledgers (old `Flow.Ledger`'s `shape_cases`, over the site splitter
of `Flow.Step.SiteCases`), restated here without the Flow libraries:
`trace_shape_cases x … at hev hn unfolding [shape] trans [lemmas]` splits the site variables
`x …` (of a site type, `Fin`, `Bool` or an enumeration) into all their values, unfolds and
destructs the shape hypothesis `hev : Ev d e` (the event's kind fixed, the shape's remaining
facts named `hev`), evaluates the transition `hn : next d e = some (some d')` with the role's
transition lemmas, splits it on its conditions and substitutes the successor. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.TraceCases
open Lean Meta Elab Tactic

/-- An inductive type without parameters whose constructors take no arguments. -/
meta def isEnumType (ty : Expr) : MetaM Bool := do
  let some n := (← whnfR ty).getAppFn.constName? | return false
  let some (.inductInfo iv) := (← getEnv).find? n | return false
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec then return false
  iv.ctors.allM fun c => do
    let some (.ctorInfo ci) := (← getEnv).find? c | return false
    return ci.numFields == 0

/-- An inductive type without parameters whose constructors take `Fin`, `Bool` and enumeration
values only: the shape of a site type. -/
meta def isSiteType (ty : Expr) : MetaM Bool := do
  let some n := (← whnfR ty).getAppFn.constName? | return false
  let some (.inductInfo iv) := (← getEnv).find? n | return false
  if iv.numParams != 0 || iv.numIndices != 0 || iv.isRec || iv.ctors.length < 2 then
    return false
  iv.ctors.allM fun c => do
    let some (.ctorInfo ci) := (← getEnv).find? c | return false
    forallTelescope ci.type fun xs _ => xs.allM fun x => do
      let t ← whnfR (← inferType x)
      return t.isAppOfArity ``Fin 1 || t.isConstOf ``Bool || (← isEnumType t)

/-- Split every variable of `xs` (a site type, `Fin` or `Bool`) and the `Fin`, `Bool` and
enumeration fields of the site constructors into all their values. -/
meta partial def splitSites (g : MVarId) (xs : List FVarId) : MetaM (List MVarId) := do
  match xs with
  | [] => return [g]
  | x :: rest =>
    g.withContext do
    let ty ← whnfR (← instantiateMVars (← x.getType))
    if ty.isAppOfArity ``Fin 1 || ty.isConstOf ``Bool then
      let gs ← Lean.Elab.Tactic.finCasesAt g x
      return (← gs.mapM fun g => splitSites g rest).flatten
    if ← isSiteType ty then
      let subs ← g.cases x
      let mut out := []
      for sg in subs do
        let fs := sg.fields.toList.filterMap fun e => if e.isFVar then some e.fvarId! else none
        out := out ++ (← splitSites sg.mvarId (fs ++ rest))
      return out
    throwError "trace_shape_cases: {Expr.fvar x} is neither a site, a Fin nor a Bool"

/-- `trace_shape_cases x … at hev hn unfolding [shape] trans [lemmas]`: the steps of a site
machine by the shape of their event (see the module comment). -/
syntax "trace_shape_cases " (ident)* " at " ident ident
  " unfolding " "[" Lean.Parser.Tactic.simpLemma,* "]"
  " trans " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

set_option hygiene false in
elab_rules : tactic
  | `(tactic| trace_shape_cases $xs* at $hev $hn unfolding [$us,*] trans [$ls,*]) => do
    let fvs ← withMainContext do
      xs.toList.mapM fun x => do return (← getLocalDeclFromUserName x.getId).fvarId
    let gs ← splitSites (← getMainGoal) fvs
    setGoals gs
    evalTactic (← `(tactic| (
      all_goals try dsimp only [Fin.reduceFinMk, Fin.isValue] at *
      all_goals simp only [$us,*] at $hev:ident
      all_goals repeat' first
        | (obtain rfl := $hev:ident)
        | (obtain ⟨rfl, $hev:ident⟩ := $hev:ident)
        | (guard_hyp $hev:ident : ∃ _, _; obtain ⟨_, $hev:ident⟩ := $hev:ident)
        | (guard_hyp $hev:ident : _ ∧ _; obtain ⟨_, $hev:ident⟩ := $hev:ident)
      all_goals simp only [$ls,*] at $hn:ident
      all_goals repeat' split at $hn:ident
      all_goals try simp only [Option.some.injEq, reduceCtorEq] at $hn:ident
      all_goals try subst $hn:ident
      all_goals try simp only [Bool.not_eq_true] at *
      all_goals try subst_vars)))

end PTX.Kernels.FlashAttn4Fwd.Proof.TraceCases

-- ===== from LoaderWorkPre =====
/-! # The schedule under `Pre`

What the code's schedule registers mean for a launch satisfying `Pre`: the number of clusters
is `P.clusters`, the cluster index is below it, the item count is `P.items`, the item register
of item `i` is `c + i·G` while it is below the count, and the branches of the item loop
(`setp.ge.s32` at the start, `setp.lt.s32` after an item) decide `0 < T` and `i + 1 < T`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Work
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

theorem G_eq (hpre : Pre P L mem0) : G L = P.clusters := by
  simp only [G, hpre.grid, hpre.cluster]
  omega

theorem cid_lt (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) : cid L g < P.clusters := by
  have hb := hpre.block
  have hgr := hpre.grid
  simp only [Launch.threads] at hg
  simp only [cid, clusterOf, ctaOf, Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]
  have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  omega

theorem items_lt (hpre : Pre P L mem0) : P.items < 2 ^ 31 := by
  have := hpre.scheduleRange
  have := hpre.clustersPos
  omega

theorem totOf_eq' (hpre : Pre P L mem0) : totOf L = P.items := by
  have h := items_lt hpre
  simp only [totOf, hpre.paramItems, Option.getD_some, BitVec.toNat_ofNat]
  omega

theorem totW_eq (hpre : Pre P L mem0) : totW L = BitVec.ofNat 64 P.items := by
  rw [totW, totOf_eq' hpre]

theorem rd_ofNat {a : Nat} (ha : a < 2 ^ 32) : rd (BitVec.ofNat 64 a) = BitVec.ofNat 64 a :=
  PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) ha

theorem toSigned_of_lt {a : Nat} (ha : a < 2 ^ 31) : toSigned 32 (BitVec.ofNat 64 a) = a :=
  PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) ha

/-- Item `i` exists (`i < T`) exactly when its index is below the item count. -/
theorem lt_T_iff {g i : Nat} (hpre : Pre P L mem0) :
    i < T L g ↔ cid L g + i * G L < P.items := by
  have hG : 0 < G L := by rw [G_eq hpre]; exact hpre.clustersPos
  have htot : totOf L = P.items := totOf_eq' hpre
  simp only [T, StaticSchedule.count, htot]
  constructor
  · intro h
    have h1 : (i + 1) * G L ≤ P.items - cid L g + G L - 1 :=
      (Nat.le_div_iff_mul_le hG).mp h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro h
    apply (Nat.le_div_iff_mul_le hG).mpr
    rw [Nat.succ_mul]
    omega

/-- The item register of item `i` is its index while that index fits a word. -/
theorem workW_eq {g : Nat} (hpre : Pre P L mem0) :
    ∀ i, cid L g + i * G L < 2 ^ 32 → workW L g i = BitVec.ofNat 64 (cid L g + i * G L)
  | 0, _ => by simp [workW]
  | i + 1, h => by
    have he : (i + 1) * G L = i * G L + G L := Nat.succ_mul i (G L)
    have hG : G L < 2 ^ 32 := by omega
    have hi : cid L g + i * G L < 2 ^ 32 := by omega
    rw [workW, workW_eq hpre i hi, GW, addW, rd_ofNat hi,
      PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hG, rd_ofNat hG, ← BitVec.ofNat_add, he,
      ← Nat.add_assoc]
    exact PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)

/-- The branch past the item loop at the start: the cluster has no item. -/
theorem start_branch {g : Nat} (hpre : Pre P L mem0) (hg : g < L.threads) :
    PTX.compare .ge .s 32 (rd (BitVec.ofNat 64 (cid L g))) (rd (totW L)) =
      decide ¬ 0 < T L g := by
  have hc := cid_lt hpre hg
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have h0 := lt_T_iff (g := g) (i := 0) hpre
  rw [Nat.zero_mul, Nat.add_zero] at h0
  rw [totW_eq hpre, rd_ofNat (by omega), rd_ofNat (by omega)]
  simp only [PTX.compare, toSigned_of_lt (show cid L g < 2 ^ 31 by omega),
    toSigned_of_lt (show P.items < 2 ^ 31 by omega), h0]
  simp only [ge_iff_le, Nat.cast_le, not_lt]

/-- The branch back into the item loop after item `i`: item `i + 1` exists. -/
theorem loop_branch {g i : Nat} (hpre : Pre P L mem0) (hi : i < T L g) :
    PTX.compare .lt .s 32 (rd (workW L g (i + 1))) (rd (totW L)) = decide (i + 1 < T L g) := by
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have h0 := (lt_T_iff (g := g) hpre).mp hi
  have h1 := lt_T_iff (g := g) (i := i + 1) hpre
  have hG := G_eq hpre
  have hw : cid L g + (i + 1) * G L < 2 ^ 31 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [totW_eq hpre, workW_eq hpre (i + 1) (by omega), rd_ofNat (by omega), rd_ofNat (by omega)]
  simp only [PTX.compare, toSigned_of_lt hw, toSigned_of_lt (show P.items < 2 ^ 31 by omega), h1]
  simp only [Nat.cast_lt]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Work

-- ===== from LoaderCoords =====
/-! # The loader's item coordinates, as the exact split of its work item

The registers the loader's copies take their batch, head and query block from are the code's
`FastDivmod` sequences on the item register (`batchW`, `headW`, `mblkW`). Under `Pre` they hold
the coordinates `coordsOf` of the item's work item `workOf`, exactly: each of the code's 32-bit
operations on words below `2 ^ 32` is the corresponding operation of `FastDivmod`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Work.Dm
open PTX PTX.Proof

noncomputable section

private theorem W_eq : FastDivmod.W = 2 ^ 32 := rfl

/-! ### Normal form of integer values (from the old `Flow.Bits`) -/

private theorem nf_toNat (w a : Nat) : (BitVec.ofNat w a).toNat = a % 2 ^ w := by
  rw [BitVec.toNat_ofNat]
private theorem nf_ofInt (i : Int) :
    BitVec.ofInt 64 i = BitVec.ofNat 64 (i % 18446744073709551616).toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
private theorem nf_trunc (w a : Nat) :
    truncBits w (BitVec.ofNat 64 a) = BitVec.ofNat 64 (a % 18446744073709551616 % 2 ^ w) := by
  rw [truncBits, BitVec.toNat_ofNat]
private theorem nf_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega
private theorem nf_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, ← Nat.mul_mod]
private theorem nf_sub (a b : Nat) : BitVec.ofNat 64 a - BitVec.ofNat 64 b =
    BitVec.ofNat 64 (18446744073709551616 - b % 18446744073709551616 + a) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega
private theorem nf_neg (a : Nat) : -BitVec.ofNat 64 a =
    BitVec.ofNat 64 (18446744073709551616 - a % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
private theorem nf_shl (a s : Nat) : BitVec.ofNat 64 a <<< s = BitVec.ofNat 64 (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem nf_shr (a s : Nat) : BitVec.ofNat 64 a >>> s =
    BitVec.ofNat 64 (a % 18446744073709551616 / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _)
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
private theorem nf_and (a b : Nat) : BitVec.ofNat 64 a &&& BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 &&& b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
private theorem nf_or (a b : Nat) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b =
    BitVec.ofNat 64 (a % 18446744073709551616 ||| b % 18446744073709551616) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos 64))
    (Nat.mod_lt _ (Nat.two_pow_pos 64)))).symm
private theorem nf_zero : (0 : BitVec 64) = BitVec.ofNat 64 0 := rfl
private theorem nf_mod64_32 (a : Nat) : a % 18446744073709551616 % 4294967296 = a % 4294967296 :=
  Nat.mod_mod_of_dvd a (by decide)
private theorem nf_mod32_64 (a : Nat) : a % 4294967296 % 18446744073709551616 = a % 4294967296 :=
  Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt a (by decide)) (by decide))
private theorem nf_eq (a b : Nat) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔
    a % 18446744073709551616 = b % 18446744073709551616 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat]

theorem addW_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    addW (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (FastDivmod.add32 a b) := by
  simp only [addW, rd_ofNat ha, rd_ofNat hb, nf_add, nf_trunc, FastDivmod.add32, W_eq]
  congr 1
  omega

theorem subW_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    subW (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (FastDivmod.sub32 a b) := by
  simp only [subW, rd_ofNat ha, rd_ofNat hb, nf_sub, nf_trunc, FastDivmod.sub32, W_eq]
  congr 1
  omega

theorem mulLoW_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    mulLoW (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (FastDivmod.mulLo a b) := by
  simp only [mulLoW, rd_ofNat ha, rd_ofNat hb, nf_mul, nf_trunc, FastDivmod.mulLo, W_eq]
  congr 1
  generalize a * b = x
  omega

theorem mulHiW_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    mulHiW (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (FastDivmod.mulHi a b) := by
  have hlt : a * b / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (calc a * b ≤ a * 2 ^ 32 := Nat.mul_le_mul_left _ hb.le
      _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right ha (by positivity))
  have hm : FastDivmod.mulHi a b = a * b / 2 ^ 32 := by
    simp only [FastDivmod.mulHi, W_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hi : ((a : Int) * (b : Int)) / pow32 = ((a * b / 2 ^ 32 : Nat) : Int) := by
    simp only [pow32]
    push_cast
    rfl
  simp only [mulHiW, Bool.false_eq_true, ↓reduceIte, hm, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le ha (by decide : 2 ^ 32 ≤ 2 ^ 64)),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hb (by decide : 2 ^ 32 ≤ 2 ^ 64)), hi, BitVec.ofInt_natCast,
    rd_ofNat ha, rd_ofNat hb, nf_trunc]
  congr 1
  omega

theorem shrW_ofNat {a s : Nat} (ha : a < 2 ^ 32) (hs : s < 2 ^ 16) :
    shrW (BitVec.ofNat 64 a) (cvtW (BitVec.ofNat 64 s)) = BitVec.ofNat 64 (FastDivmod.shr32 a s) :=
  by
  have hc : cvtW (BitVec.ofNat 64 s) = BitVec.ofNat 64 s := by
    simp only [cvtW, nf_trunc]
    congr 1
    omega
  have hs' : (rd (BitVec.ofNat 64 s)).toNat = s := by
    rw [rd_ofNat (by omega), BitVec.toNat_ofNat]; omega
  simp only [shrW, hc, hs', rd_ofNat ha, FastDivmod.shr32, W_eq, Nat.mod_eq_of_lt ha]
  split_ifs with h
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h))]
    rfl
  · rw [nf_shr]
    congr 2
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le ha (by decide : 2 ^ 32 ≤ 2 ^ 64))

theorem mulHi_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    FastDivmod.mulHi a b < 2 ^ 32 := by
  simp only [FastDivmod.mulHi, W_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.div_lt_of_lt_mul (calc a * b ≤ a * 2 ^ 32 := Nat.mul_le_mul_left _ hb.le
    _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right ha (by positivity))

theorem sub32_lt (a b : Nat) : FastDivmod.sub32 a b < 2 ^ 32 := by
  simp only [FastDivmod.sub32, W_eq]; omega

theorem add32_lt (a b : Nat) : FastDivmod.add32 a b < 2 ^ 32 := by
  simp only [FastDivmod.add32, W_eq]; omega

theorem shr32_lt (a s : Nat) : FastDivmod.shr32 a s < 2 ^ 32 :=
  lt_of_le_of_lt (Nat.div_le_self _ _)
    (by simp only [FastDivmod.W]; exact Nat.mod_lt _ (by positivity))

/-- The code's quotient of a 32-bit dividend is `FastDivmod.quot`. -/
theorem quotW_ofNat {x m s1 s2 : Nat} (hx : x < 2 ^ 32) (hm : m < 2 ^ 32) (h1 : s1 < 2 ^ 16)
    (h2 : s2 < 2 ^ 16) :
    quotW (BitVec.ofNat 64 x) (BitVec.ofNat 64 m) (cvtW (BitVec.ofNat 64 s1))
      (cvtW (BitVec.ofNat 64 s2)) = BitVec.ofNat 64 (FastDivmod.quot m s1 s2 x) := by
  simp only [quotW, mulHiW_ofNat hx hm]
  rw [subW_ofNat hx (mulHi_lt hx hm), shrW_ofNat (sub32_lt _ _) h1,
    addW_ofNat (shr32_lt _ _) (mulHi_lt hx hm), shrW_ofNat (add32_lt _ _) h2]
  rfl

/-- The code's remainder is `FastDivmod.rem`. -/
theorem remW_ofNat {x q d : Nat} (hx : x < 2 ^ 32) (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) :
    remW (BitVec.ofNat 64 x) (BitVec.ofNat 64 q) (BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (FastDivmod.rem d q x) := by
  have hl : FastDivmod.mulLo q d < 2 ^ 32 := by
    simp only [FastDivmod.mulLo, W_eq]; exact Nat.mod_lt _ (by positivity)
  simp only [remW, mulLoW_ofNat hq hd]
  rw [subW_ofNat hx hl]
  rfl

theorem quot_lt (m s1 s2 n : Nat) : FastDivmod.quot m s1 s2 n < 2 ^ 32 := shr32_lt _ _

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The divmod words the code reads fit their registers. -/
theorem divmod_bounds (hpre : Pre P L mem0) :
    divWord L "11" 1 < 2 ^ 32 ∧ divShift L "11" 0 < 2 ^ 16 ∧ divShift L "11" 1 < 2 ^ 16 ∧
      divWord L "11" 0 = P.blocks ∧ divWord L "12" 1 < 2 ^ 32 ∧ divShift L "12" 0 < 2 ^ 16 ∧
      divShift L "12" 1 < 2 ^ 16 ∧ divWord L "12" 0 = P.h := by
  have hb := Schedule.blocks_lt hpre
  have hh := Schedule.heads_lt hpre
  obtain ⟨b0, b1, b2, b3⟩ := Schedule.divmod_words (by omega) hpre.paramBlockDivmod
    hpre.blockDivmod
  obtain ⟨h0, h1, h2, h3⟩ := Schedule.divmod_words (by omega) hpre.paramHeadDivmod
    hpre.headDivmod
  obtain ⟨-, hm, hs1, hs2, -⟩ := hpre.blockDivmod
  obtain ⟨-, hm', hs1', hs2', -⟩ := hpre.headDivmod
  refine ⟨?_, ?_, ?_, b0, ?_, ?_, ?_, h0⟩ <;> omega

theorem qbW_eq (hpre : Pre P L mem0) {g i : Nat} (hw : workOf L g i < 2 ^ 32) :
    qbW L g i = BitVec.ofNat 64 (FastDivmod.quot (divWord L "11" 1) (divShift L "11" 0)
      (divShift L "11" 1) (workOf L g i)) := by
  obtain ⟨hm, hs1, hs2, -⟩ := divmod_bounds hpre
  simp only [qbW, nbS1W, nbS2W]
  rw [workW_eq (g := g) hpre i hw]
  exact quotW_ofNat hw hm hs1 hs2

theorem batchW_eq (hpre : Pre P L mem0) {g i : Nat} (hw : workOf L g i < 2 ^ 32) :
    batchW L g i = BitVec.ofNat 64 (coordsOf L (workOf L g i)).1 := by
  obtain ⟨-, -, -, -, hm, hs1, hs2, -⟩ := divmod_bounds hpre
  simp only [batchW, hS1W, hS2W, coordsOf]
  rw [qbW_eq hpre hw]
  exact quotW_ofNat (quot_lt _ _ _ _) hm hs1 hs2

theorem headW_eq (hpre : Pre P L mem0) {g i : Nat} (hw : workOf L g i < 2 ^ 32) :
    headW L g i = BitVec.ofNat 64 (coordsOf L (workOf L g i)).2.1 := by
  obtain ⟨-, -, -, -, hm, hs1, hs2, hd⟩ := divmod_bounds hpre
  have hh := Schedule.heads_lt hpre
  simp only [headW, coordsOf]
  rw [batchW_eq hpre hw, qbW_eq hpre hw]
  simp only [coordsOf]
  exact remW_ofNat (quot_lt _ _ _ _) (quot_lt _ _ _ _) (by show divWord L "12" 0 < 2 ^ 32; omega)

theorem mblkW_eq (hpre : Pre P L mem0) {g i : Nat} (hw : workOf L g i < 2 ^ 32) :
    mblkW L g i = BitVec.ofNat 64 (coordsOf L (workOf L g i)).2.2 := by
  obtain ⟨-, -, -, hd, -⟩ := divmod_bounds hpre
  have hb := Schedule.blocks_lt hpre
  simp only [mblkW, coordsOf]
  rw [qbW_eq hpre hw, workW_eq (g := g) hpre i hw]
  exact remW_ofNat hw (quot_lt _ _ _ _) (by show divWord L "11" 0 < 2 ^ 32; omega)

/-- The bounds of an existing item's coordinates: its work item and its batch and head fit a
positive 32-bit integer, and its query block's 512 rows lie within `seqlen_q`. -/
theorem item_bounds (hpre : Pre P L mem0) {g i : Nat} (hi : i < T L g) :
    workOf L g i < 2 ^ 31 ∧ (coordsOf L (workOf L g i)).1 < 2 ^ 31 ∧
      (coordsOf L (workOf L g i)).2.1 < 2 ^ 31 ∧
      512 * (coordsOf L (workOf L g i)).2.2 + 512 ≤ P.sq := by
  have hw : workOf L g i < P.items := (lt_T_iff (g := g) hpre).mp hi
  have hsr := hpre.scheduleRange
  have hbl : 0 < P.blocks := by
    have := hpre.sqPos
    unfold Params.blocks; omega
  have hcl := hpre.clustersPos
  have hc := Schedule.coords_eq hpre (show workOf L g i < 2 ^ 32 by omega)
  have hl := Schedule.coords_lt hpre hw
  have hb : P.b ≤ P.items :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hbl hpre.hPos)
  have hh : P.h ≤ P.items := by
    unfold Params.items
    calc P.h ≤ P.blocks * P.h := Nat.le_mul_of_pos_left _ hbl
      _ ≤ P.blocks * P.h * P.b := Nat.le_mul_of_pos_right _ hpre.bPos
  have hs := hpre.sqDiv512
  have hq : P.sq = 512 * P.blocks := by unfold Params.blocks; omega
  rw [hc]
  simp only at hl ⊢
  omega

/-- The query row of the CTA's half of an item, as the code computes it. -/
theorem qRowW_eq (hpre : Pre P L mem0) {g i : Nat} (hw : workOf L g i < 2 ^ 32)
    (hm : 512 * (coordsOf L (workOf L g i)).2.2 + 512 < 2 ^ 31) :
    Loader.qRowW L g i =
      BitVec.ofNat 64 (128 * rank L g + 512 * (coordsOf L (workOf L g i)).2.2) := by
  have hr : rank L g < 2 := Nat.mod_lt _ (by decide)
  rw [Loader.qRowW, mblkW_eq hpre hw]
  generalize (coordsOf L (workOf L g i)).2.2 = m at hm ⊢
  generalize rank L g = r at hr ⊢
  simp only [addW, shlW, rd, nf_trunc, nf_shl, nf_add, nf_toNat, nf_ofInt, nf_mod64_32,
    Nat.reducePow, Nat.reduceMod, Nat.reduceLeDiff, Int.reduceMod, Int.reduceToNat, ge_iff_le,
    ↓reduceIte]
  rw [nf_eq]
  omega

/-- The query row of the item's second stage (`256` rows further). -/
theorem qRowW_eq' (hpre : Pre P L mem0) {g i : Nat} (hw : workOf L g i < 2 ^ 32)
    (hm : 512 * (coordsOf L (workOf L g i)).2.2 + 512 < 2 ^ 31) :
    addW (Loader.qRowW L g i) (BitVec.ofInt 64 256) =
      BitVec.ofNat 64 (128 * rank L g + 512 * (coordsOf L (workOf L g i)).2.2 + 256) := by
  have hr : rank L g < 2 := Nat.mod_lt _ (by decide)
  rw [qRowW_eq hpre hw hm]
  generalize (coordsOf L (workOf L g i)).2.2 = m at hm ⊢
  generalize rank L g = r at hr ⊢
  simp only [addW, rd, nf_trunc, nf_add, nf_ofInt, nf_mod64_32,
    Nat.reducePow, Nat.reduceMod, Int.reduceMod, Int.reduceToNat]
  rw [nf_eq]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Work.Dm

-- ===== from LoaderCounts =====
/-! # The loader's counts along its run (statement)

The loader's ledger of counts (`Ledger`, part of its run invariant `Counts`), with exact counts
as closed formulas in the item `i` and the trip `t` of its state. The KV uses of the cluster's
items are numbered in order, `2n` per item (the last K and V tiles, then K and V of each trip;
even uses are K tiles, odd ones V tiles), and continue through the drain's six polls; use `U` is
on slot `U % 6`. The state's ring registers are those of the next K use (`ring`). The loader's
successful polls of KV slot `s`'s empty barrier are the uses polled so far on that slot
(`slotCount`), those of the Q slot `st`'s empty barrier one per item (plus the drain's poll of
slot 1). Along a trace whose elections all returned the thread's lane (`ElectLead`) the leader
CTA's arrivals on its full barriers are the uses whose arrival is done, each expecting the bytes
of both CTAs' copies (32768 for a KV use, 65536 for a Q half), with one more arrival on Q slot 1
at the tail (none on the odd CTA); and every CTA's copies complete on the full barriers of the
even CTA of its pair, two per K tile and Q half and one per V tile. Along a trace whose
elections never returned the lane (`ElectNonLead`) there is no arrival and no copy.

Every tensor copy the loader issues is the copy `j` of a use of an item (`CopyId`): its map
parameter, its four coordinates (head-dimension offset, row, head, batch: the item's
`FastDivmod` split `coordsOf (workOf i)`, the KV block `n - 1 - t`, the CTA's rank), its
destination (the use's slot region plus the box offset, in the CTA's own window), its
completion barrier (the even CTA's full barrier of the use's slot) and its bytes (those the
tensor map's box holds, `copyBytes` of the barrier) are those of `CopyIs`, which also names its
descriptor (the launch's map at the map address), tile mode, `.shared::cluster` barrier address
and CTA group 2; and the copies
issued before it on its barrier number `copies` per earlier round of the barrier plus `j`
(`CopyId.before`), so its position among the barrier's copies names its use. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain Work

noncomputable section

/-- The uses `U < P` on slot `s` of a ring of six. -/
@[expose] def slotCount (P s : Nat) : Nat := (P + 5 - s) / 6

/-- The first KV use of item `i`. -/
@[expose] def uB (L : Launch) (i : Nat) : Nat := 2 * n L * i

theorem uB_succ (L : Launch) (i : Nat) : uB L (i + 1) = uB L i + 2 * n L := by
  unfold uB; rw [Nat.mul_succ]

theorem uB_even (L : Launch) (i : Nat) : uB L i % 2 = 0 := by
  unfold uB; rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _

/-- The use of the state's ring registers: the item's last K tile, or the trip's K tile. -/
@[expose] def kvB (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit => uB L (T L g)
  | .wait .k | .elA .k | .arrive .k | .elC .k _ | .copy .k _
  | .wait .v | .elA .v | .arrive .v | .elC .v _ | .copy .v _ => uB L d.i + 2 + 2 * d.t
  | _ => uB L d.i

/-- The items whose Q parity flip is done, plus one. -/
@[expose] def qB (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit => T L g + 1
  | .wait .v0 | .elA .v0 | .arrive .v0 | .elC .v0 _ | .copy .v0 _
  | .wait .k | .elA .k | .arrive .k | .elC .k _ | .copy .k _
  | .wait .v | .elA .v | .arrive .v | .elC .v _ | .copy .v _ => d.i
  | _ => d.i + 1

/-- The KV polls done at state `d`. -/
@[expose] def kvPolled (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain k => uB L (T L g) + k.val
  | .drainQ | .elTail | .arriveTail | .exit => uB L (T L g) + 6
  | .head | .wait .k0 => uB L d.i
  | .elA .v0 | .arrive .v0 | .elC .v0 _ | .copy .v0 _ => uB L d.i + 2
  | .wait .k => uB L d.i + 2 + 2 * d.t
  | .elA .k | .arrive .k | .elC .k _ | .copy .k _ | .wait .v => uB L d.i + 3 + 2 * d.t
  | .elA .v | .arrive .v | .elC .v _ | .copy .v _ => uB L d.i + 4 + 2 * d.t
  | _ => uB L d.i + 1

/-- The KV arrivals done at state `d` (leader CTA, leading lane). -/
@[expose] def kvArrived (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit => uB L (T L g)
  | .elA .k0 | .arrive .k0 => uB L d.i
  | .elA .v0 | .arrive .v0 => uB L d.i + 1
  | .elA .k | .arrive .k => uB L d.i + 2 + 2 * d.t
  | .elA .v | .arrive .v => uB L d.i + 3 + 2 * d.t
  | _ => kvPolled L g d

/-- The KV uses whose copies are all issued at state `d` (leading lane). -/
@[expose] def kvDone (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit => uB L (T L g)
  | .head | .wait .k0 | .elA .k0 | .arrive .k0 | .elC .k0 _ | .copy .k0 _ => uB L d.i
  | .wait .k | .elA .k | .arrive .k | .elC .k _ | .copy .k _ => uB L d.i + 2 + 2 * d.t
  | .wait .v | .elA .v | .arrive .v | .elC .v _ | .copy .v _ => uB L d.i + 3 + 2 * d.t
  | _ => uB L d.i + 1

/-- The copies of use `kvDone` issued at state `d`. -/
@[expose] def kvPart (d : D) : Nat :=
  if d.site = .elC .k0 1 ∨ d.site = .copy .k0 1 ∨ d.site = .elC .k 1 ∨ d.site = .copy .k 1 then 1
  else 0

/-- The copies issued on slot `s` at state `d`: two per K tile (even slots), one per V tile. -/
@[expose] def kvIssued (L : Launch) (g : Nat) (d : D) (s : Nat) : Nat :=
  slotCount (kvDone L g d) s + (if s % 2 = 0 then slotCount (kvDone L g d) s else 0) +
    if kvDone L g d % 6 = s then kvPart d else 0

/-- The Q polls of stage `st` done at state `d`. -/
@[expose] def qPolled (L : Launch) (g : Nat) (d : D) (st : Nat) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain _ | .drainQ => T L g
  | .elTail | .arriveTail | .exit => T L g + if st = 1 then 1 else 0
  | .head | .wait .k0 | .elA .k0 | .arrive .k0 | .elC .k0 _ | .copy .k0 _ | .wait .q0 => d.i
  | .elA .q0 | .arrive .q0 | .elC .q0 _ | .copy .q0 _ | .wait .q1 =>
    d.i + if st = 0 then 1 else 0
  | _ => d.i + 1

/-- The Q arrivals of stage `st` done at state `d` (leader CTA, leading lane). -/
@[expose] def qArrived (L : Launch) (g : Nat) (d : D) (st : Nat) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain _ | .drainQ | .elTail | .arriveTail => T L g
  | .exit => T L g + if st = 1 then 1 else 0
  | .head | .wait .k0 | .elA .k0 | .arrive .k0 | .elC .k0 _ | .copy .k0 _ | .wait .q0
  | .elA .q0 | .arrive .q0 => d.i
  | .elC .q0 _ | .copy .q0 _ | .wait .q1 | .elA .q1 | .arrive .q1 =>
    d.i + if st = 0 then 1 else 0
  | _ => d.i + 1

/-- The Q copies of stage `st` issued at state `d` (leading lane): two per item. -/
@[expose] def qIssued (L : Launch) (g : Nat) (d : D) (st : Nat) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit => 2 * T L g
  | .head | .wait .k0 | .elA .k0 | .arrive .k0 | .elC .k0 _ | .copy .k0 _ | .wait .q0
  | .elA .q0 | .arrive .q0 | .elC .q0 0 | .copy .q0 0 => 2 * d.i
  | .elC .q0 1 | .copy .q0 1 => 2 * d.i + if st = 0 then 1 else 0
  | .wait .q1 | .elA .q1 | .arrive .q1 | .elC .q1 0 | .copy .q1 0 =>
    2 * d.i + if st = 0 then 2 else 0
  | .elC .q1 1 | .copy .q1 1 => 2 * d.i + if st = 0 then 2 else 1
  | _ => 2 * d.i + 2

/-- The even CTA of the thread's pair, whose full barriers the copies complete on. -/
abbrev evenCta (L : Launch) (g : Nat) : Nat := 2 * (ctaOf L g / 2)

/-- A tensor copy of the loader: copy `j` of use `u` in item `i`, at trip `t` of the item's KV
loop (`t` is the trip of a `k` or `v` use and `0` otherwise). -/
structure CopyId where
  u : UseK
  j : Fin 2
  i : Nat
  t : Nat

namespace CopyId

/-- The KV use number of a KV copy: the item's `2n` uses in order, the last K and V tiles and
then K and V of each trip; `0` for a Q copy. -/
@[expose] def use (L : Launch) (c : CopyId) : Nat :=
  match c.u with
  | .k0 => uB L c.i
  | .v0 => uB L c.i + 1
  | .k => uB L c.i + 2 + 2 * c.t
  | .v => uB L c.i + 3 + 2 * c.t
  | .q0 | .q1 => 0

/-- The Q stage of a Q copy (`0` for a KV copy). -/
@[expose] def stage (c : CopyId) : Nat := if c.u = .q1 then 1 else 0

/-- The full barrier the copy completes on: the Q stage's, or the KV slot `use % 6`'s. -/
@[expose] def bar (L : Launch) (c : CopyId) : FBar :=
  match c.u with
  | .q0 => .qFull 0
  | .q1 => .qFull 1
  | _ => .kvFull ⟨c.use L % 6, Nat.mod_lt _ (by decide)⟩

/-- The KV block (of `128` rows) of a KV copy: the last one for the item's first K and V
tiles, then `n - 2 - t` for trip `t`. -/
@[expose] def block (L : Launch) (c : CopyId) : Nat :=
  match c.u with
  | .k0 | .v0 => n L - 1
  | _ => n L - 2 - c.t

/-- The name of the tensor-map parameter the copy reads: Q, K or V (`param_4` .. `param_6`). -/
@[expose] def map (c : CopyId) : String :=
  match c.u with
  | .q0 | .q1 => param "4"
  | .k0 | .k => param "5"
  | .v0 | .v => param "6"

/-- The copy's coordinates in the map's dimension order: head-dimension offset, row, head,
batch. A Q or K copy's `j` selects the 64-column half; a V copy's box is the CTA's half
(`64 * rank`). The row of a Q box is the CTA's half of the stage's 256 rows of the item's
query block, of a K box the CTA's half of the block. -/
@[expose] def coords (L : Launch) (g : Nat) (c : CopyId) : List Nat :=
  match c.u with
  | .q0 | .q1 =>
    [64 * c.j.val, 512 * (coordsOf L (workOf L g c.i)).2.2 + 128 * rank L g + 256 * c.stage,
      (coordsOf L (workOf L g c.i)).2.1, (coordsOf L (workOf L g c.i)).1]
  | .k0 | .k =>
    [64 * c.j.val, 128 * c.block L + 64 * rank L g, (coordsOf L (workOf L g c.i)).2.1,
      (coordsOf L (workOf L g c.i)).1]
  | .v0 | .v =>
    [64 * rank L g, 128 * c.block L, (coordsOf L (workOf L g c.i)).2.1,
      (coordsOf L (workOf L g c.i)).1]

/-- The destination of the copy's box, as a byte offset from the shared base: the slot's
region plus the box offset (16384 per Q box, 8192 per K box). -/
@[expose] def dst (L : Launch) (c : CopyId) : Nat :=
  match c.u with
  | .q0 | .q1 => 68608 + 32768 * c.stage + 16384 * c.j.val
  | .k0 | .k => 134144 + 16384 * (c.use L % 6) + 8192 * c.j.val
  | .v0 | .v => 134144 + 16384 * (c.use L % 6)

/-- The round of the copy's barrier it belongs to: the item for a Q stage, `use / 6` for a KV
slot. -/
@[expose] def round (L : Launch) (c : CopyId) : Nat :=
  match c.u with
  | .q0 | .q1 => c.i
  | _ => c.use L / 6

/-- The copies issued on the copy's barrier before it: the barrier's copies per use for each
earlier round, plus `j`. -/
@[expose] def before (L : Launch) (c : CopyId) : Nat := (c.bar L).copies * c.round L + c.j.val

end CopyId

/-- The copy `c` is the tensor copy event `(a, sp)` of thread `g`: it reads the map parameter
whose address is `a`, whose rank is 3, from the origin of its four coordinates, into the
thread's own CTA's shared window at its destination, completing on its barrier of the even CTA
of the pair, with the bytes of the map's box. -/
structure CopyIs (L : Launch) (g : Nat) (c : CopyId) (a : Nat) (sp : TensorCopy.Spec) : Prop where
  /-- The map operand is the parameter object `c.map`. -/
  map : ∃ decl, L.paramObjects c.map = some (decl, a)
  /-- The map is of rank 4 (outer rank 3). -/
  outer : sp.outer = 3
  /-- The box origin: the copy's four coordinates. -/
  origin : ∀ k : Fin (sp.outer + 1), sp.origin k = ((c.coords L g).getD k.val 0 : Nat)
  /-- The data destination: the thread's own CTA's window. -/
  dst : sp.sharedBase = ⟨.shared, ctaOf L g, L.sharedBase + c.dst L⟩
  /-- The completion barrier: the even CTA's full barrier. -/
  mbar : sp.mbar = (c.bar L).loc L (evenCta L g)
  /-- The bytes of the copy: the barrier's copy bytes. -/
  bytes : TensorTransfer.bytes sp.descriptor = (c.bar L).copyBytes
  /-- The descriptor: the launch's tensor map at the map address, in tile mode. -/
  desc : L.tensorMaps a = some ⟨sp.outer, sp.descriptor⟩
  /-- A tile-mode copy has no row coordinates. -/
  rows : sp.rows = none
  /-- The barrier is named by a `.shared::cluster` address. -/
  cluster : sp.clusterAddress = true
  /-- A `cta_group::2` copy. -/
  group : sp.group = .two

/-- The loader's ledger of counts at state `d` after the events `es` (the part of `Counts` that
the site step lemmas keep). -/
structure Ledger (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  /-- The ring registers are those of use `kvB` and of the Q parity `qB`. -/
  ring : d.s = kvB L g d % 6 ∧ d.ph = (kvB L g d / 6 + 1) % 2 ∧ d.qp = qB L g d % 2
  /-- Successful polls of each KV slot's empty barrier. -/
  kvPoll : ∀ s : Fin 6,
    okPolls (FBar.loc L (ctaOf L g) (.kvEmpty s)) es = slotCount (kvPolled L g d) s
  /-- Successful polls of each Q slot's empty barrier. -/
  qPoll : ∀ st : Fin 2, okPolls (FBar.loc L (ctaOf L g) (.qEmpty st)) es = qPolled L g d st
  /-- The leader CTA's arrivals on the KV full barriers. -/
  kvArr : ElectLead L g es → ∀ s : Fin 6, arrivals (FBar.loc L (ctaOf L g) (.kvFull s)) es =
    if rank L g = 0 then slotCount (kvArrived L g d) s else 0
  /-- The leader CTA's arrivals on the Q full barriers. -/
  qArr : ElectLead L g es → ∀ st : Fin 2, arrivals (FBar.loc L (ctaOf L g) (.qFull st)) es =
    if rank L g = 0 then qArrived L g d st else 0
  /-- Every arrival expects the bytes of both CTAs' copies of its use. -/
  arrTx : ∀ e ∈ es, ∀ m tx c rel sc, e.kind = .arrive m tx c rel sc →
    (tx = 32768 ∧ ∃ s : Fin 6, m = FBar.loc L (ctaOf L g) (.kvFull s)) ∨
      (tx = 65536 ∧ ∃ st : Fin 2, m = FBar.loc L (ctaOf L g) (.qFull st))
  /-- The copies completing on the even CTA's KV full barriers. -/
  kvIss : ElectLead L g es → ∀ s : Fin 6,
    es.countP (issuesTo (FBar.loc L (evenCta L g) (.kvFull s))) = kvIssued L g d s
  /-- The copies completing on the even CTA's Q full barriers. -/
  qIss : ElectLead L g es → ∀ st : Fin 2,
    es.countP (issuesTo (FBar.loc L (evenCta L g) (.qFull st))) = qIssued L g d st
  /-- Every tensor copy is the copy `j` of a use of an item (`CopyIs`), and the copies before it
  on its barrier, when every election returned the lane, number `CopyId.before`. -/
  copy : ∀ k e, es[k]? = some e → ∀ a sp, e.kind = .tensorIssue a sp →
    ∃ c : CopyId, CopyIs L g c a sp ∧
      (ElectLead L g (es.take k) → (es.take k).countP (issuesTo sp.mbar) = c.before L)
  /-- A lane no election returned neither arrives nor copies. -/
  quiet : ElectNonLead L g es → ∀ m, arrivals m es = 0 ∧ es.countP (issuesTo m) = 0
  /-- At an arrival or a copy (or the tail's arrival) the last election returned the lane. -/
  elect : (∃ u, d.site = .arrive u) ∨ (∃ u j, d.site = .copy u j) ∨ d.site = .arriveTail →
    ¬ ElectNonLead L g es
  /-- The role starts at item 0. -/
  start : d.site = .setMaxReg → d.i = 0 ∧ d.t = 0 ∧ d.s = 0 ∧ d.ph = 1 ∧ d.qp = 1

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

-- ===== from LoaderCountsBase =====
/-! # The loader's counts: one step

`counts_of` builds the ledger after one more event from the ledger before it and the event's
contribution to each count, given field by field; `ledger_step` (`LoaderCountsStep.lean`)
supplies these from the event's shape (`Ev`) and the site's transition, closing each count by
arithmetic (`cnt_arith`). A copy's position among its barrier's copies is the count of the
copies of its use's barrier so far (`copy_fact`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain Work

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- At the role's start, before any of its counted events. -/
theorem Ledger.init {es : List Event}
    (h0 : ∀ e ∈ es, ∀ m, okPoll m e = false ∧ arrivesOn m e = false ∧ issuesTo m e = false) :
    Ledger L g ⟨.setMaxReg, 0, 0, 0, 1, 1⟩ es := by
  have hc : ∀ (p : Event → Bool), (∀ e ∈ es, p e = false) → es.countP p = 0 := fun p hp =>
    List.countP_eq_zero.mpr fun e he => by simp [hp e he]
  refine ⟨by simp [kvB, qB], fun s => ?_, fun st => ?_, fun _ s => ?_, fun _ st => ?_,
    fun e he m tx c rel sc hk => ?_, fun _ s => ?_, fun _ st => ?_, fun k e hk a sp hke => ?_,
    fun _ m => ⟨?_, ?_⟩, fun h => by simp at h, fun _ => by simp⟩
  · simp [okPolls, hc _ fun e he => (h0 e he _).1, kvPolled, slotCount]; omega
  · simp [okPolls, hc _ fun e he => (h0 e he _).1, qPolled]
  · simp [arrivals, hc _ fun e he => (h0 e he _).2.1, kvArrived, kvPolled, slotCount]; omega
  · simp [arrivals, hc _ fun e he => (h0 e he _).2.1, qArrived]
  · have := (h0 e he m).2.1
    rw [arrivesOn_arrive (show e = ⟨e.pc, .arrive m tx c rel sc⟩ by rw [← hk])] at this
    simp at this
  · rw [hc _ fun e he => (h0 e he _).2.2]
    have h1 : kvDone L g ⟨.setMaxReg, 0, 0, 0, 1, 1⟩ = 0 := rfl
    have h2 : kvPart ⟨.setMaxReg, 0, 0, 0, 1, 1⟩ = 0 := by simp [kvPart]
    have h3 : (0 + 5 - (s : Nat)) / 6 = 0 := by omega
    simp only [kvIssued, h1, h2, slotCount, ite_self, h3]
  · simp [hc _ fun e he => (h0 e he _).2.2, qIssued]
  · have hm := (h0 e (List.mem_of_getElem? hk) sp.mbar).2.2
    simp [issuesTo, hke] at hm
  · simp [arrivals, hc _ fun e he => (h0 e he _).2.1]
  · simp [hc _ fun e he => (h0 e he _).2.2]

/-- The copy fact of event `e` after the events `pre`: if it is a tensor copy, it is the copy
of a use of an item, and, when every election returned the lane, the copies before it on its
barrier number `CopyId.before`. -/
@[expose] def CopyFact (L : Launch) (g : Nat) (pre : List Event) (e : Event) : Prop :=
  ∀ a sp, e.kind = .tensorIssue a sp → ∃ c : CopyId, CopyIs L g c a sp ∧
    (ElectLead L g pre → pre.countP (issuesTo sp.mbar) = c.before L)

/-- The copy fact of event `e` for the copy `c`: if it is a tensor copy, it is the copy `c`, and,
when every election returned the lane, the copies before it on its barrier number
`CopyId.before`. -/
@[expose]
def CopyFactOf (L : Launch) (g : Nat) (pre : List Event) (e : Event) (c : CopyId) : Prop :=
  ∀ a sp, e.kind = .tensorIssue a sp → CopyIs L g c a sp ∧
    (ElectLead L g pre → pre.countP (issuesTo sp.mbar) = c.before L)

theorem CopyFactOf.fact {pre : List Event} {e : Event} {c : CopyId}
    (h : CopyFactOf L g pre e c) : CopyFact L g pre e :=
  fun a sp hk => ⟨c, h a sp hk⟩

/-- The ledger after one more event, from its contribution to each count. -/
theorem counts_of {d d' : D} {pre : List Event} {e : Event} (hJ : Ledger L g d pre)
    (hring : d'.s = kvB L g d' % 6 ∧ d'.ph = (kvB L g d' / 6 + 1) % 2 ∧ d'.qp = qB L g d' % 2)
    (hkp : ∀ s : Fin 6, slotCount (kvPolled L g d') s = slotCount (kvPolled L g d) s +
      if okPoll (FBar.loc L (ctaOf L g) (.kvEmpty s)) e then 1 else 0)
    (hqp : ∀ st : Fin 2, qPolled L g d' st = qPolled L g d st +
      if okPoll (FBar.loc L (ctaOf L g) (.qEmpty st)) e then 1 else 0)
    (hka : ElectLead L g (pre ++ [e]) → ∀ s : Fin 6,
      (if rank L g = 0 then slotCount (kvArrived L g d') s else 0) =
        (if rank L g = 0 then slotCount (kvArrived L g d) s else 0) +
          if arrivesOn (FBar.loc L (ctaOf L g) (.kvFull s)) e then 1 else 0)
    (hqa : ElectLead L g (pre ++ [e]) → ∀ st : Fin 2,
      (if rank L g = 0 then qArrived L g d' st else 0) =
        (if rank L g = 0 then qArrived L g d st else 0) +
          if arrivesOn (FBar.loc L (ctaOf L g) (.qFull st)) e then 1 else 0)
    (htx : ∀ m tx c rel sc, e.kind = .arrive m tx c rel sc →
      (tx = 32768 ∧ ∃ s : Fin 6, m = FBar.loc L (ctaOf L g) (.kvFull s)) ∨
        (tx = 65536 ∧ ∃ st : Fin 2, m = FBar.loc L (ctaOf L g) (.qFull st)))
    (hki : ElectLead L g (pre ++ [e]) → ∀ s : Fin 6, kvIssued L g d' s = kvIssued L g d s +
      if issuesTo (FBar.loc L (evenCta L g) (.kvFull s)) e then 1 else 0)
    (hqi : ElectLead L g (pre ++ [e]) → ∀ st : Fin 2, qIssued L g d' st = qIssued L g d st +
      if issuesTo (FBar.loc L (evenCta L g) (.qFull st)) e then 1 else 0)
    (hq : ElectNonLead L g (pre ++ [e]) → ∀ m, arrivesOn m e = false ∧ issuesTo m e = false)
    (hel : (∃ u, d'.site = .arrive u) ∨ (∃ u j, d'.site = .copy u j) ∨ d'.site = .arriveTail →
      ¬ ElectNonLead L g (pre ++ [e]))
    (hst : d'.site = .setMaxReg → d'.i = 0 ∧ d'.t = 0 ∧ d'.s = 0 ∧ d'.ph = 1 ∧ d'.qp = 1)
    (hcp : CopyFact L g pre e) : Ledger L g d' (pre ++ [e]) := by
  obtain ⟨-, hkp0, hqp0, hka0, hqa0, htx0, hki0, hqi0, hcp0, hq0, -, -⟩ := hJ
  refine ⟨hring, fun s => ?_, fun st => ?_, fun hl s => ?_, fun hl st => ?_, ?_, fun hl s => ?_,
    fun hl st => ?_, ?_, fun hn m => ?_, hel, hst⟩
  · rw [okPolls_snoc, hkp0, hkp]
  · rw [okPolls_snoc, hqp0, hqp]
  · rw [arrivals_snoc, hka0 hl.of_snoc, hka hl]
  · rw [arrivals_snoc, hqa0 hl.of_snoc, hqa hl]
  · intro e' he' m tx c rel sc hk
    rcases List.mem_append.mp he' with he' | he'
    · exact htx0 e' he' m tx c rel sc hk
    · rw [List.mem_singleton.mp he'] at hk
      exact htx m tx c rel sc hk
  · rw [issues_snoc, hki0 hl.of_snoc, hki hl]
  · rw [issues_snoc, hqi0 hl.of_snoc, hqi hl]
  · intro k e' hk' a sp hke
    by_cases hk : k < pre.length
    · rw [List.getElem?_append_left hk] at hk'
      obtain ⟨c, hc, hcnt⟩ := hcp0 k e' hk' a sp hke
      refine ⟨c, hc, fun hl => ?_⟩
      rw [List.take_append_of_le_length hk.le] at hl ⊢
      exact hcnt hl
    · rw [List.getElem?_append_right (by omega)] at hk'
      have h0 : k - pre.length = 0 := by
        by_contra hne
        simp [hne] at hk'
      have hkl : k = pre.length := by omega
      subst hkl
      rw [h0] at hk'
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk'
      subst hk'
      rw [List.take_left]
      exact hcp a sp hke
  · obtain ⟨h1, h2⟩ := hq0 hn.of_snoc m
    obtain ⟨h3, h4⟩ := hq hn m
    rw [arrivals_snoc, issues_snoc, h1, h2, h3, h4]
    simp

/-- A KV full barrier's location, as `FBar.loc`. -/
macro "kv_loc" : tactic =>
  `(tactic| first | rfl | (simp only [FBar.loc, FBar.off, Loc.mk.injEq, true_and]; omega))

/-- Close a count equation: unfold the formulas and the barrier locations, then `omega`. -/
syntax "cnt_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| cnt_arith $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| (
      simp (config := { decide := true }) only [kvPolled, kvArrived, kvDone, kvPart, kvIssued,
        qPolled, qArrived, qIssued, kvB, qB, slotCount, FBar.loc, FBar.off, Loc.mk.injEq,
        true_and, and_true, Bool.true_and, Bool.false_and, decide_eq_true_eq, Bool.false_eq_true,
        ↓reduceIte, ↓reduceDIte, Nat.add_zero, Site.elC.injEq, Site.copy.injEq, reduceCtorEq,
        and_false, false_and, or_false, false_or, $extra,*]
      all_goals ((try split_ifs) <;> omega)))

/-- A 32-bit coordinate word of a value below `2 ^ 31`, as a copy reads it. -/
private theorem coordWord {x : Nat} (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 x)).toNat).toInt = (x : Int) := by
  rw [PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact PTX.V5.Core.toInt_ofNat_lt32 hx

/-- **The copy a copy site's operands name is the copy of its use** (`CopyIs`), when the ring
registers are those of its use: the coordinate words are the item's coordinates, the slot
region and the full barrier those of the use's slot. -/
theorem copyIs_of (hpre : Pre P L mem0) {d : D} {u : UseK} {j : Fin 2} {a : Nat}
    {sp : TensorCopy.Spec} (hi : Inv L g d) (hs : d.site = .copy u j)
    (hR : d.s = kvB L g d % 6) (h : CopyOf L g d u j a sp) :
    CopyIs L g ⟨u, j, d.i, d.t⟩ a sp := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  subst hs
  have hit : i < T L g := hi.item rfl
  obtain ⟨hw31, hb, hh, hm⟩ := Work.Dm.item_bounds hpre hit
  have hsq := hpre.sqRange
  have hsh := shape hpre
  have hr : rank L g < 2 := Nat.mod_lt _ (by decide)
  have hone := hi.one u j (.inr rfl)
  have hev := uB_even L i
  have hs6 : s < 6 := hi.s
  have hB := Work.Dm.batchW_eq hpre (g := g) (i := i) (by omega)
  have hH := Work.Dm.headW_eq hpre (g := g) (i := i) (by omega)
  have hj : j.val < 2 := j.isLt
  cases u <;> simp only [CopyOf] at h <;> simp only [kvB] at hR <;>
    obtain ⟨hmap, hout, horg, hdst, hmb, hby, hdesc, hrows, hcl, hgrp⟩ := h <;>
    refine ⟨hmap, hout, fun k => ?_, ?_, ?_, ?_, hdesc, hrows, hcl, hgrp⟩
  case' k0.refine_1 | k.refine_1 | q0.refine_1 | q1.refine_1 | v0.refine_1 | v.refine_1 =>
    rw [horg k]
    obtain ⟨k, hk⟩ := k
    rw [hout] at hk
    have htr := hi.trip
    simp only [copyWords]
    try rw [Work.Dm.qRowW_eq' hpre (g := g) (i := i) (by omega) (by omega)]
    simp only [CopyId.coords, CopyId.block, CopyId.stage, hB, hH, kRow,
      Work.Dm.qRowW_eq hpre (g := g) (i := i) (by omega) (by omega), Site.inTrip] at htr ⊢
    interval_cases k <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ, reduceCtorEq, ite_false, ite_true]
    all_goals exact (coordWord (by omega)).trans (by omega)
  case' k0.refine_2 | k.refine_2 | q0.refine_2 | q1.refine_2 | v0.refine_2 | v.refine_2 =>
    rw [hdst]
    simp only [CopyId.dst, CopyId.use, CopyId.stage, Loc.mk.injEq, true_and, snext,
      reduceCtorEq, ↓reduceIte]
    all_goals ((try split_ifs) <;> omega)
  case' k0.refine_3 | k.refine_3 | q0.refine_3 | q1.refine_3 | v0.refine_3 | v.refine_3 =>
    rw [hmb]
    simp only [CopyId.bar, CopyId.use, FBar.loc, FBar.off, evenCta, Loc.mk.injEq, true_and,
      snext]
    all_goals ((try split_ifs) <;> omega)
  all_goals
    rw [hby]
    simp only [CopyId.bar, CopyId.use, FBar.copyBytes]
    all_goals ((try split_ifs) <;> omega)

/-- **The copy fact of a copy site**: the event is the copy `CopyIs` of the site's use, item and
trip, and, when every election returned the lane, the copies before it on its barrier number
`CopyId.before` (the barrier's copies so far, `kvIss` and `qIss`). -/
theorem copy_fact (hpre : Pre P L mem0) {d : D} {u : UseK} {j : Fin 2} {pre : List Event}
    {e : Event} (hJ : Ledger L g d pre) (hi : Inv L g d) (hev : Ev L g d e)
    (hs : d.site = .copy u j) :
    CopyFactOf L g pre e ⟨u, j, d.i, d.t⟩ := by
  intro a sp hk
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  simp only at hs
  subst hs
  have hR := hJ.ring
  have hone := hi.one u j (.inr rfl)
  have hs6 : s < 6 := hi.s
  have hev2 := uB_even L i
  obtain ⟨a', sp', hk', hci⟩ := hev
  rw [hk] at hk'
  cases hk'
  have hci := copyIs_of hpre hi rfl hR.1 hci
  refine ⟨hci, fun hl => ?_⟩
  rw [hci.mbar]
  cases u <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [UseK.copies, Fin.isValue, Fin.val_one, Fin.val_zero] at hone <;> (try omega) <;>
    simp only [kvB, qB] at hR <;> have hN1 := ring_next hR.1 hR.2.1 <;>
    simp only [CopyId.bar, CopyId.use] <;> (first | rw [hJ.kvIss hl] | rw [hJ.qIss hl]) <;>
    cnt_arith [CopyId.before, CopyId.round, CopyId.bar, CopyId.use, FBar.copies, Fin.val_zero,
      Fin.val_one, Fin.isValue]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

-- ===== from LoaderCountsElect =====
/-! # The loader's elections

Every lane of the loader makes the elections of its sites: before each copy of a use (`elC`),
and, on the leader CTA, before the use's arrival (`elA`) and the tail's arrival (`elTail`). Before
the event of a state there are `electOf` of them (none in the prologue): `E` per item
(`itemElects`), the uses' before the state's use (`preElects`, the trip's `2 r0 + 3` per trip done)
and those of the state's use before it (`elects_step`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain Work

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

/-- One on the leader CTA of the pair. -/
@[expose] def r0 (L : Launch) (g : Nat) : Nat := if rank L g = 0 then 1 else 0

/-- The elections of a use: the arrival's on the leader CTA and one per copy. -/
@[expose] def useElects (L : Launch) (g : Nat) (u : UseK) : Nat := r0 L g + u.copies

/-- The elections of an item: its first four uses and `n - 1` trips of a K and a V use. -/
@[expose] def itemElects (L : Launch) (g : Nat) : Nat :=
  4 * r0 L g + 7 + (n L - 1) * (2 * r0 L g + 3)

/-- The elections of an item before use `u` at trip `t`. -/
@[expose] def preElects (L : Launch) (g : Nat) (u : UseK) (t : Nat) : Nat :=
  match u with
  | .k0 => 0
  | .q0 => r0 L g + 2
  | .q1 => 2 * r0 L g + 4
  | .v0 => 3 * r0 L g + 6
  | .k => 4 * r0 L g + 7 + t * (2 * r0 L g + 3)
  | .v => 4 * r0 L g + 7 + t * (2 * r0 L g + 3) + (r0 L g + 2)

/-- The loader's elections before the event of state `d`. -/
@[expose] def electOf (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .head => d.i * itemElects L g
  | .wait u | .elA u => d.i * itemElects L g + preElects L g u d.t
  | .arrive u => d.i * itemElects L g + preElects L g u d.t + 1
  | .elC u j => d.i * itemElects L g + preElects L g u d.t + r0 L g + j.val
  | .copy u j => d.i * itemElects L g + preElects L g u d.t + r0 L g + j.val + 1
  | .drain _ | .drainQ | .elTail => T L g * itemElects L g
  | .arriveTail => T L g * itemElects L g + 1
  | .exit => T L g * itemElects L g + r0 L g

/-- An election. -/
@[expose] def isElectE (e : Event) : Bool :=
  match e.kind with
  | .elect .. => true
  | _ => false

/-- The election sites. -/
@[expose] def Site.isElect : Site → Bool
  | .elA _ | .elC _ _ | .elTail => true
  | _ => false

/-- The elections of an item's end. -/
theorem electOf_itemEnd (d : D) (hit : d.i < T L g) :
    electOf L g (afterUse.itemEndOf L g d) = (d.i + 1) * itemElects L g := by
  unfold afterUse.itemEndOf
  split_ifs with h
  · simp [electOf]
  · simp only [electOf]
    rw [show T L g = d.i + 1 by omega]

/-- The elections of a use's end. -/
theorem electOf_afterUse (d : D) (u : UseK) (hit : d.i < T L g)
    (htr : (u = .k ∨ u = .v) → d.t + 2 ≤ n L) :
    electOf L g (afterUse L g d u) =
      d.i * itemElects L g + preElects L g u d.t + useElects L g u := by
  cases u <;> simp only [afterUse]
  · simp [electOf, preElects, useElects, UseK.copies]
  · simp [electOf, preElects, useElects, UseK.copies]; ring
  · simp [electOf, preElects, useElects, UseK.copies]; ring
  · split_ifs with hn
    · simp [electOf, preElects, useElects, UseK.copies]; ring
    · rw [electOf_itemEnd _ (by exact hit)]
      have hn1 : n L - 1 = 0 := by omega
      simp [preElects, useElects, UseK.copies, itemElects, hn1]; ring
  · simp [electOf, preElects, useElects, UseK.copies]; ring
  · have ht := htr (.inr rfl)
    split_ifs with hn
    · simp [electOf, preElects, useElects, UseK.copies]; ring
    · rw [electOf_itemEnd _ (by exact hit)]
      have hn1 : n L - 1 = d.t + 1 := by omega
      simp [preElects, useElects, UseK.copies, itemElects, hn1]; ring

/-- The elections after a copy or its skipped election. -/
theorem electOf_afterCopy (d : D) (u : UseK) (j : Fin 2) (hit : d.i < T L g)
    (htr : (u = .k ∨ u = .v) → d.t + 2 ≤ n L) (hj : j.val < u.copies) :
    electOf L g (afterCopy L g d u j) =
      d.i * itemElects L g + preElects L g u d.t + r0 L g + j.val + 1 := by
  unfold afterCopy
  split_ifs with h
  · have : j.val = 0 := by cases u <;> simp [UseK.copies] at h hj <;> omega
    simp [electOf, this]
  · rw [electOf_afterUse d u hit htr, useElects]
    cases u <;> simp [UseK.copies] at h hj ⊢ <;> omega

/-- **A loader step moves its elections by the site's.** -/
theorem electOf_next {d d' : D} {e : Event} (hi : Inv L g d)
    (hn : next L g d e = some (some d')) :
    electOf L g d' = electOf L g d + if d.site.isElect then 1 else 0 := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  have hit : site.inItem = true → i < T L g := hi.item
  have htrip : site.inTrip = true → tt + 2 ≤ n L := hi.trip
  have hlead : site.leadOnly = true → rank L g = 0 := hi.lead
  have hone := hi.one
  simp only at hit htrip hlead hone
  cases site <;> simp only [next] at hn <;>
    simp only [Site.isElect, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  case setMaxReg =>
    simp only [Option.some.injEq] at hn
    subst hn
    split_ifs with h
    · simp [electOf]
    · simp [electOf, show T L g = 0 by omega]
  case exit => cases hn
  case elC u j =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      have hj := hone u j (.inl rfl)
      split_ifs
      · simp [electOf]
      · rw [electOf_afterCopy _ u j (hit rfl) (fun h => htrip (by rcases h with rfl | rfl <;> rfl))
          hj]
        simp [electOf]
    · cases hn
  case copy u j =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      have hj := hone u j (.inr rfl)
      rw [electOf_afterCopy _ u j (hit rfl) (fun h => htrip (by rcases h with rfl | rfl <;> rfl))
        hj]
      simp [electOf]
    · cases hn
  case elA u =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      have hr := hlead rfl
      split_ifs <;> simp [electOf, r0, hr]
    · cases hn
  case arrive u =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      have hr := hlead rfl
      simp [electOf, r0, hr]
    · cases hn
  case elTail =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      have hr := hlead rfl
      split_ifs <;> simp [electOf, r0, hr]
    · cases hn
  case arriveTail =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      have hr := hlead rfl
      simp [electOf, r0, hr]
    · cases hn
  case wait u =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs <;> simp_all [electOf, r0]
    · cases hn
  case drainQ =>
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs <;> simp_all [electOf, r0]
    · cases hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp [electOf, preElects]

/-- **The elections after an event fired at a loader state.** -/
theorem elects_step {d d' : D} {pre : List Event} {e : Event}
    (hJ : pre.countP isElectE = electOf L g d) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) :
    (pre ++ [e]).countP isElectE = electOf L g d' := by
  rw [List.countP_append, hJ, electOf_next hi hn, List.countP_singleton]
  obtain ⟨epc, k⟩ := e
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  cases site <;> (try cases ‹UseK›) <;> simp only [Ev, PollIs, ArriveIs] at hev <;>
    repeat' (first | (obtain rfl := hev) | (obtain ⟨rfl, -⟩ := hev) | (obtain ⟨_, hev⟩ := hev))
  all_goals simp [isElectE, Site.isElect]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

-- ===== from LoaderCountsRounds =====
/-! # The loader's counts: the rounds of its polls

The loader's run invariant `Counts` is its ledger of counts (`Ledger`: polls, arrivals and copies
per barrier, the copy identities, the ring registers) and the rounds of its six item polls
(`rounds`): the successful polls at the position of use `u`'s poll are the uses `u` whose poll
completed, a closed formula in the item `i`, the trip `t` and the site of the state (`roundOf`):
one per item for the item's first four uses, one per trip for the trip's two (`n - 1` trips per
item). The site's position in an item (`Site.ord`) tells whether the state is past the use's poll
(`UseK.word`).

A successful poll counts only at its own position: the poll positions are listed
(`kernel_wait_pcs`) and each names one site (`wait_pc_inj`). Every other event keeps the rounds:
an item's last copy completes its trips (`round_itemEnd`), so the rounds pass continuously into
the next item and into the drain (`rounds_step`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain Work

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch} {g : Nat}

/-! ### The poll positions -/

/-- Whether an instruction is an mbarrier poll. -/
@[expose] def waitOp : Op → Bool
  | .mbarWait .. => true
  | _ => false

abbrev waitPcs : List Nat := Ref.Sites.mbarWait.toList

theorem kernel_wait_pcs : OpPcsFast kernel.code waitOp waitPcs = true := by
  decide +kernel

/-- A poll fires at a poll instruction. -/
theorem waitOp_of {A : List Assumption} {t : TState} {op : Op} {pc : Nat}
    {e : Event} {o : Option TState} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t op) e o) (hk : e.kind = .wait m p ok acq sc) :
    waitOp op = true := by
  by_contra hne
  refine fires_notWait (eventTmpl_notWait ?_) hf m p ok acq sc hk
  intro p b o par a s h
  subst h
  simp [waitOp] at hne

/-- The event of a firing is at its position. -/
theorem fires_pc {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState} (hf : Fires pc m e o) :
    e.pc = pc := by
  cases m <;> simp only [Fires] at hf <;> aesop

theorem site_wait (s : Site) (h : s.pc ∈ waitPcs) :
    (∃ u, s = .wait u) ∨ (∃ k, s = .drain k) ∨ s = .drainQ := by
  cases s
  case wait u => exact .inl ⟨u, rfl⟩
  case drain k => exact .inr (.inl ⟨k, rfl⟩)
  case drainQ => exact .inr (.inr rfl)
  all_goals (exfalso; revert h)
  all_goals (try cases ‹UseK›)
  all_goals (repeat' (first | revert ‹Fin _›))
  all_goals decide

/-- A poll site at use `u`'s poll position is that poll. -/
theorem wait_pc_inj (s : Site) (u : UseK) (h : s.pc ∈ waitPcs) (hp : s.pc = (Site.wait u).pc) :
    s = .wait u := by
  rcases site_wait s h with ⟨u', rfl⟩ | ⟨k, rfl⟩ | rfl
  · cases u <;> cases u' <;> first | rfl | (exfalso; revert hp; decide)
  · exfalso; revert hp; revert k; cases u <;> decide
  · exfalso; revert hp; cases u <;> decide

/-- **A successful poll at use `u`'s poll position** fires at that poll's site. -/
theorem okPollAt_site {A : List Assumption} {d : D} {e : Event} {t : TState} {ins : Instr}
    {o : Option TState} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl A L g t ins.op) e o) {u : UseK}
    (hok : okPollAt (Site.wait u).pc e = true) :
    d.site = .wait u ∧ ∃ m p acq sc, e.kind = .wait m p true acq sc := by
  have hpc := fires_pc hf
  obtain ⟨epc, k⟩ := e
  cases k with
  | wait m p ok acq sc =>
    cases ok
    · simp [okPollAt] at hok
    · simp only [okPollAt, beq_iff_eq] at hok
      simp only at hpc
      have hw := waitOp_of hf rfl
      exact ⟨wait_pc_inj d.site u (OpPcsFast.mem kernel_wait_pcs hc hw) (hpc ▸ hok),
        m, p, acq, sc, rfl⟩
  | _ => simp [okPollAt] at hok

/-! ### The rounds -/

/-- The position of a site in its item, from the item's rank broadcast. -/
@[expose] def Site.ord : Site → Nat
  | .head => 0
  | .wait .k0 => 1 | .elA .k0 => 2 | .arrive .k0 => 3 | .elC .k0 _ | .copy .k0 _ => 4
  | .wait .q0 => 5 | .elA .q0 => 6 | .arrive .q0 => 7 | .elC .q0 _ | .copy .q0 _ => 8
  | .wait .q1 => 9 | .elA .q1 => 10 | .arrive .q1 => 11 | .elC .q1 _ | .copy .q1 _ => 12
  | .wait .v0 => 13 | .elA .v0 => 14 | .arrive .v0 => 15 | .elC .v0 _ | .copy .v0 _ => 16
  | .wait .k => 17 | .elA .k => 18 | .arrive .k => 19 | .elC .k _ | .copy .k _ => 20
  | .wait .v => 21 | .elA .v => 22 | .arrive .v => 23 | .elC .v _ | .copy .v _ => 24
  | _ => 0

/-- The position of use `u`'s poll in its item. -/
@[expose] def UseK.word : UseK → Nat
  | .k0 => 1 | .q0 => 5 | .q1 => 9 | .v0 => 13 | .k => 17 | .v => 21

/-- Whether use `u` is a use of each trip. -/
@[expose] def UseK.trip : UseK → Bool
  | .k | .v => true
  | _ => false

/-- The completed polls of use `u` at state `d`: per item for the item's first four uses, per
trip (`n - 1` per item) for the trip's two. -/
@[expose] def roundOf (L : Launch) (g : Nat) (d : D) (u : UseK) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit =>
    if u.trip then T L g * (n L - 1) else T L g
  | s => if u.trip then
      d.i * (n L - 1) + (if s.inTrip then d.t + (if u.word < s.ord then 1 else 0) else 0)
    else d.i + (if u.word < s.ord then 1 else 0)

/-- The loader's counts at state `d` after the events `es`: its ledger, and the rounds of its
item polls. -/
structure Counts (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop extends Ledger L g d es
    where
  /-- The successful polls at use `u`'s poll position are the completed polls of the use. -/
  rounds : ∀ u : UseK, pollRound (Site.wait u).pc es = roundOf L g d u
  /-- The elections of every lane (`LoaderCountsElect`; none in the prologue). -/
  elects : es.countP isElectE = electOf L g d

/-- At the role's start, before any of its counted events. -/
theorem Counts.init {es : List Event}
    (h0 : ∀ e ∈ es, ∀ m, okPoll m e = false ∧ arrivesOn m e = false ∧ issuesTo m e = false)
    (hel : es.countP isElectE = 0) :
    Counts L g ⟨.setMaxReg, 0, 0, 0, 1, 1⟩ es where
  toLedger := Ledger.init h0
  rounds u := by
    simp only [roundOf, pollRound]
    refine List.countP_eq_zero.mpr fun e he => ?_
    have h := (h0 e he)
    obtain ⟨pc, k⟩ := e
    cases k with
    | wait m p ok acq sc =>
      cases ok
      · simp [okPollAt]
      · have := (h m).1
        simp [okPoll, sourceWaitSuccess] at this
    | _ => simp [okPollAt]
  elects := hel

/-- An item's end completes the item's polls. -/
theorem round_itemEnd (d : D) (u : UseK) (hi : d.i < T L g) :
    roundOf L g (afterUse.itemEndOf L g d) u =
      if u.trip then d.i * (n L - 1) + (n L - 1) else d.i + 1 := by
  unfold afterUse.itemEndOf
  by_cases h1 : d.i + 1 < T L g
  · simp only [h1, ↓reduceIte]
    cases u <;> simp [roundOf, Site.inTrip, Site.ord, UseK.word, UseK.trip, Nat.add_mul]
  · simp only [h1, ↓reduceIte]
    have hT : T L g = d.i + 1 := by omega
    cases u <;> simp [roundOf, UseK.trip, hT, Nat.add_mul]

/-- The rounds after a copy or a skipped election: those of the use's block. -/
theorem round_afterCopy {d : D} {u : UseK} {j : Fin 2} (hs : d.site = .elC u j ∨ d.site = .copy u j)
    (hi : Inv L g d) (u' : UseK) :
    roundOf L g (afterCopy L g d u j) u' = roundOf L g d u' := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  have hit : i < T L g := hi.item (by rcases hs with h | h <;> (simp only at h; rw [h]; rfl))
  rcases hs with hs | hs <;> simp only at hs <;> subst hs <;>
  · unfold afterCopy
    split_ifs with hj
    · cases u <;> cases u' <;> rfl
    · cases u <;> simp only [afterUse]
      · cases u' <;> rfl
      · cases u' <;> rfl
      · cases u' <;> rfl
      · split_ifs with hn
        · cases u' <;> simp [roundOf, Site.inTrip, Site.ord, UseK.word, UseK.trip]
        · rw [round_itemEnd _ _ hit]
          have hn0 : n L - 1 = 0 := by omega
          cases u' <;> simp [roundOf, Site.inTrip, Site.ord, UseK.word, UseK.trip, hn0]
      · cases u' <;> rfl
      · have htr := hi.trip rfl
        simp only at htr
        split_ifs with hn
        · cases u' <;> simp [roundOf, Site.inTrip, Site.ord, UseK.word, UseK.trip]
        · rw [round_itemEnd _ _ hit]
          cases u' <;> simp [roundOf, Site.inTrip, Site.ord, UseK.word, UseK.trip] <;> omega

/-- **Every event but a successful poll of use `u` keeps its rounds.** -/
theorem round_next {d d' : D} {e : Event} (hi : Inv L g d) (hn : next L g d e = some (some d'))
    (u : UseK) (hne : d.site = .wait u → ∀ m p acq sc, e.kind ≠ .wait m p true acq sc) :
    roundOf L g d' u = roundOf L g d u := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  cases site with
  | setMaxReg =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    split_ifs with h
    · cases u <;> simp [roundOf, Site.ord, Site.inTrip, UseK.word, UseK.trip]
    · have hT : T L g = 0 := by omega
      cases u <;> simp [roundOf, UseK.trip, hT]
  | exit => simp [next] at hn
  | elC u0 j =>
    simp only [next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · cases u0 <;> cases u <;> rfl
      · exact round_afterCopy (.inl rfl) hi u
    · cases hn
  | copy u0 j =>
    simp only [next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      exact round_afterCopy (.inr rfl) hi u
    · cases hn
  | wait u0 =>
    simp only [next] at hn
    split at hn
    · rename_i m p ok acq sc hk
      simp only [Option.some.injEq] at hn
      subst hn
      cases ok
      · simp
      · have hu : u0 ≠ u := fun h => hne (by rw [h]) m p acq sc hk
        split_ifs <;> cases u0 <;> cases u <;>
          simp_all [roundOf, Site.ord, Site.inTrip, UseK.word, UseK.trip]
    · cases hn
  | _ =>
    cases u
    all_goals simp only [next] at hn
    all_goals (repeat' split at hn)
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
    all_goals subst hn
    all_goals (try cases ‹UseK›)
    all_goals simp [roundOf, Site.ord, Site.inTrip, UseK.word, UseK.trip]

/-- **The rounds after an event fired at a loader state.** -/
theorem rounds_step {A : List Assumption} {d d' : D} {pre : List Event} {e : Event} {t : TState}
    {ins : Instr} {o : Option TState}
    (hJ : ∀ u, pollRound (Site.wait u).pc pre = roundOf L g d u) (hi : Inv L g d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl A L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    ∀ u, pollRound (Site.wait u).pc (pre ++ [e]) = roundOf L g d' u := by
  intro u
  have hu := hJ u
  simp only [pollRound, List.countP_append, List.countP_singleton] at hu ⊢
  rw [hu]
  by_cases hok : okPollAt (Site.wait u).pc e = true
  · obtain ⟨hs, m, p, acq, sc, hk⟩ := okPollAt_site hc hf hok
    simp only [hok, ↓reduceIte]
    obtain ⟨site, i, tt, s, ph, qp⟩ := d
    simp only at hs
    subst hs
    simp only [next, hk, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    split_ifs <;> cases u <;> simp [roundOf, Site.ord, Site.inTrip, UseK.word, UseK.trip] <;>
      omega
  · simp only [Bool.not_eq_true] at hok
    simp only [hok, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine (round_next hi hn u fun hs m p acq sc hk => ?_).symm
    have hpc := fires_pc hf
    obtain ⟨epc, k⟩ := e
    simp only at hk hpc
    subst hk
    rw [hs] at hpc
    simp [okPollAt, hpc] at hok

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

-- ===== from LoaderCountsStep =====
/-! # The loader's counts along its run

`counts_step`: every event fired at a loader state keeps `Counts`, the role's part of
`Code.run_inv` (with `Counts.init` at the role's start). The event has its site's shape
(`site_event`); the ledger moves by what that shape counts (`ledger_step`: per site, one case per
outcome of `next`, closed by arithmetic on the count formulas, `ledger_by`), the elections
likewise (`elects_step`); the rounds move at their own poll positions (`rounds_step`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain Work

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {i tt s ph qp : Nat} {d' : D}
  {pre : List Event} {e : Event}

/-- The outcome of the last event of `es ++ [e]`, when every election of the trace returned the
thread's lane: an election `e` returned it. -/
local macro "elect_outcome " hl:ident : tactic => `(tactic| (
  have hlane := (electLead_append.mp $hl).2
  simp [ElectLead] at hlane))

set_option hygiene false in
/-- The obligations of `counts_of` at one site and outcome: the ring registers and the counts by
arithmetic (with the outcome of the step's election, if it is one), an arrival's barrier and
bytes, the copy fact of a copy site. -/
local macro "ledger_close" : tactic => `(tactic| (
  refine counts_of hJ (by cnt_arith [uB_succ])
    (fun s' => by cnt_arith [okPoll, sourceWaitSuccess, uB_succ])
    (fun st => by cnt_arith [okPoll, sourceWaitSuccess])
    (fun hl s' => by
      elect_outcome hl
      cnt_arith [arrivesOn, sourceArrive, uB_succ])
    (fun hl st => by
      elect_outcome hl
      cnt_arith [arrivesOn, sourceArrive])
    (fun m tx c rel sc hk => by
      cases hk <;> first
        | exact .inl ⟨by rfl, ⟨_, hs6⟩, by kv_loc⟩
        | exact .inl ⟨by rfl, ⟨_, hsn⟩, by kv_loc⟩
        | exact .inr ⟨by rfl, 0, by kv_loc⟩
        | exact .inr ⟨by rfl, 1, by kv_loc⟩)
    (fun hl s' => by
      elect_outcome hl
      (try simp only [issuesTo, hmb])
      cnt_arith [issuesTo, uB_succ, CopyId.bar, CopyId.use])
    (fun hl st => by
      elect_outcome hl
      (try simp only [issuesTo, hmb])
      cnt_arith [issuesTo, CopyId.bar])
    (fun hn' m => by
      first
        | exact absurd hn'.of_snoc ‹¬ ElectNonLead L g pre›
        | exact absurd hn'.of_snoc (hEl (by simp))
        | exact ⟨by rfl, by rfl⟩)
    (fun hs hnl => by
      first
        | (simp at hs; done)
        | (have hn2 := (electNonLead_append.mp hnl).2
           simp [ElectNonLead] at hn2))
    (fun hs => by simp at hs)
    (by first | exact ‹CopyFact L g pre _› | exact fun a sp hk => by cases hk)))

set_option hygiene false in
/-- **The ledger after one step at the sites `xs` split into**: the facts the arithmetic uses
(the ring registers of the state's use, the launch, the state's bounds, the last event's
election outcome), then one case per site and outcome of `next` (`shape_cases`), each closed by
`ledger_close`. -/
local macro "ledger_by" xs:(ppSpace colGt ident)* : tactic => `(tactic| (
  have hsh := shape hpre
  have hR := hJ.ring
  have hEl := hJ.elect
  have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6
  have hit := hi.item
  have htr := hi.trip
  have hld := hi.lead
  have hev2 := uB_even L i
  have hevT := uB_even L (T L g)
  have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases $xs* at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hld hR hEl ⊢
  all_goals (try have hmb := (copyIs_of hpre hi rfl hR.1 hev).mbar)
  all_goals (try have hN1 := ring_next hR.1 hR.2.1)
  all_goals (try have hN2 := ring_after hR.1 hR.2.1 2)
  all_goals (try have hNk := ring_after hR.1 hR.2.1 ‹Fin 6›)
  all_goals ledger_close))

set_option hygiene false in
local macro "ledger_close_split" hpol:term:max harr:term:max hiss:term:max : tactic => `(tactic| (
  refine counts_of hJ (by cnt_arith [uB_succ])
    $hpol
    (fun st => by cnt_arith [okPoll, sourceWaitSuccess])
    $harr
    (fun hl st => by
      elect_outcome hl
      cnt_arith [arrivesOn, sourceArrive])
    (fun m tx c rel sc hk => by
      cases hk <;> first
        | exact .inl ⟨by rfl, ⟨_, hs6⟩, by kv_loc⟩
        | exact .inl ⟨by rfl, ⟨_, hsn⟩, by kv_loc⟩
        | exact .inr ⟨by rfl, 0, by kv_loc⟩
        | exact .inr ⟨by rfl, 1, by kv_loc⟩)
    $hiss
    (fun hl st => by
      elect_outcome hl
      (try simp only [issuesTo, hmb])
      cnt_arith [issuesTo, CopyId.bar])
    (fun hn' m => by
      first
        | exact absurd hn'.of_snoc ‹¬ ElectNonLead L g pre›
        | exact absurd hn'.of_snoc (hEl (by simp))
        | exact ⟨by rfl, by rfl⟩)
    (fun hs hnl => by
      first
        | (simp at hs; done)
        | (have hn2 := (electNonLead_append.mp hnl).2
           simp [ElectNonLead] at hn2))
    (fun hs => by simp at hs)
    (by first | exact ‹CopyFact L g pre _› | exact fun a sp hk => by cases hk)))

set_option hygiene false in
local macro "ledger_by_extra" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  have hsh := shape hpre
  have hR := hJ.ring
  have hEl := hJ.elect
  have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6
  have hit := hi.item
  have htr := hi.trip
  have hld := hi.lead
  have hev2 := uB_even L i
  have hevT := uB_even L (T L g)
  have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, $extra,*]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hld hR hEl ⊢
  all_goals (try have hmb := (copyIs_of hpre hi rfl hR.1 hev).mbar)
  all_goals (try have hN1 := ring_next hR.1 hR.2.1)
  all_goals (try have hN2 := ring_after hR.1 hR.2.1 2)
  all_goals (try have hNk := ring_after hR.1 hR.2.1 ‹Fin 6›)
  all_goals ledger_close))

variable (hpre : Pre P L mem0)
include hpre

omit hpre in
theorem uB_zero (L : Launch) : uB L 0 = 0 := by simp [uB]

theorem ledger_setMaxReg (hJ : Ledger L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.setMaxReg, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.setMaxReg, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  obtain ⟨hi0, -, hs0, hph0, hqp0⟩ := hJ.start rfl
  have hiu : uB L i = 0 := by simp only at hi0; rw [hi0, uB_zero]
  ledger_by

theorem ledger_head (hJ : Ledger L g ⟨.head, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.head, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.head, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.head, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by

theorem ledger_wait {u : UseK} (hJ : Ledger L g ⟨.wait u, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.wait u, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.wait u, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.wait u, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by u

theorem ledger_elA {u : UseK} (hJ : Ledger L g ⟨.elA u, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elA u, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elA u, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elA u, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by u

theorem ledger_arrive {u : UseK} (hJ : Ledger L g ⟨.arrive u, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.arrive u, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.arrive u, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.arrive u, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by u

private theorem ledger_elC_q0 {j : Fin 2} (hJ : Ledger L g ⟨.elC .q0 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .q0 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .q0 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .q0 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .q0 j (.inl rfl); ledger_by j

private theorem ledger_elC_q1 {j : Fin 2} (hJ : Ledger L g ⟨.elC .q1 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .q1 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .q1 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .q1 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .q1 j (.inl rfl); ledger_by j

private theorem ledger_elC_k0 {j : Fin 2} (hJ : Ledger L g ⟨.elC .k0 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .k0 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .k0 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .k0 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .k0 j (.inl rfl); ledger_by j

private theorem ledger_elC_v0 {j : Fin 2} (hJ : Ledger L g ⟨.elC .v0 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .v0 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .v0 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .v0 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .v0 j (.inl rfl); ledger_by j

private theorem ledger_elC_k {j : Fin 2} (hJ : Ledger L g ⟨.elC .k j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .k j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .k j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .k j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .k j (.inl rfl); ledger_by j

private theorem ledger_elC_v_0 (hJ : Ledger L g ⟨.elC .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .v 0, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .v 0 (.inl rfl); ledger_by

private theorem ledger_elC_v_1 (hJ : Ledger L g ⟨.elC .v 1, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC .v 1, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC .v 1, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC .v 1, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by have hone := hi.one .v 1 (.inl rfl); ledger_by

theorem ledger_elC {u : UseK} {j : Fin 2} (hJ : Ledger L g ⟨.elC u j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elC u j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elC u j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elC u j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  cases u with
  | q0 => exact ledger_elC_q0 hpre hJ hi hev hn
  | q1 => exact ledger_elC_q1 hpre hJ hi hev hn
  | k0 => exact ledger_elC_k0 hpre hJ hi hev hn
  | v0 => exact ledger_elC_v0 hpre hJ hi hev hn
  | k => exact ledger_elC_k hpre hJ hi hev hn
  | v =>
    fin_cases j
    · exact ledger_elC_v_0 hpre hJ hi hev hn
    · exact ledger_elC_v_1 hpre hJ hi hev hn

private theorem ledger_copy_q0 {j : Fin 2} (hJ : Ledger L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .q0 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .q0 j (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact; ledger_by j

private theorem ledger_copy_q1 {j : Fin 2} (hJ : Ledger L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .q1 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .q1 j (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact; ledger_by j

private theorem ledger_copy_k0 {j : Fin 2} (hJ : Ledger L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .k0 j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .k0 j (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact; ledger_by j

private theorem ledger_copy_v0_0a (hJ : Ledger L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : 2 ≤ n L) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .v0 0 (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact
  ledger_by_extra [h1]

private theorem ledger_copy_v0_0b1 (hJ : Ledger L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ 2 ≤ n L)
    (h2 : i + 1 < T L g) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .v0 0 (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact
  ledger_by_extra [h1, h2]

private theorem copy_v0_0b2_pol (hJ : Ledger L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ 2 ≤ n L)
    (h2 : ¬ i + 1 < T L g) (s' : Fin 6) :
    slotCount (kvPolled L g d') s' = slotCount (kvPolled L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) s' +
      if okPoll (FBar.loc L (ctaOf L g) (.kvEmpty s')) e then 1 else 0 := by
  have hone := hi.one .v0 0 (.inr rfl)
  have hsh := shape hpre; have hR := hJ.ring; have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6; have hit := hi.item; have htr := hi.trip
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hR ⊢
  all_goals cnt_arith [okPoll, sourceWaitSuccess, uB_succ]

private theorem copy_v0_0b2_arr (hJ : Ledger L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ 2 ≤ n L)
    (h2 : ¬ i + 1 < T L g) (hl : ElectLead L g (pre ++ [e])) (s' : Fin 6) :
    (if rank L g = 0 then slotCount (kvArrived L g d') s' else 0) =
      (if rank L g = 0 then slotCount (kvArrived L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) s' else 0) +
        if arrivesOn (FBar.loc L (ctaOf L g) (.kvFull s')) e then 1 else 0 := by
  have hone := hi.one .v0 0 (.inr rfl)
  have hsh := shape hpre; have hR := hJ.ring; have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6; have hit := hi.item; have htr := hi.trip
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hR ⊢
  all_goals elect_outcome hl
  all_goals cnt_arith [arrivesOn, sourceArrive, uB_succ]

private theorem copy_v0_0b2_iss (hJ : Ledger L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ 2 ≤ n L)
    (h2 : ¬ i + 1 < T L g) (hl : ElectLead L g (pre ++ [e])) (s' : Fin 6) :
    kvIssued L g d' s' = kvIssued L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ s' +
      if issuesTo (FBar.loc L (evenCta L g) (.kvFull s')) e then 1 else 0 := by
  have hone := hi.one .v0 0 (.inr rfl)
  have hsh := shape hpre; have hR := hJ.ring; have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6; have hit := hi.item; have htr := hi.trip
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hR ⊢
  all_goals (try have hmb := (copyIs_of hpre hi rfl hR.1 hev).mbar)
  all_goals elect_outcome hl
  all_goals (try simp only [issuesTo, hmb])
  all_goals cnt_arith [issuesTo, uB_succ, CopyId.bar, CopyId.use]

private theorem ledger_copy_v0_0b2 (hJ : Ledger L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v0 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ 2 ≤ n L)
    (h2 : ¬ i + 1 < T L g) :
    Ledger L g d' (pre ++ [e]) := by
  have hpol := copy_v0_0b2_pol hpre hJ hi hev hn h1 h2
  have harr := copy_v0_0b2_arr hpre hJ hi hev hn h1 h2
  have hiss := copy_v0_0b2_iss hpre hJ hi hev hn h1 h2
  have hone := hi.one .v0 0 (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact
  have hsh := shape hpre; have hR := hJ.ring; have hEl := hJ.elect
  have hs6 : s < 6 := hi.s; have hsn := snext_lt hs6
  have hit := hi.item; have htr := hi.trip; have hld := hi.lead
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hld hR hEl ⊢
  all_goals (try have hmb := (copyIs_of hpre hi rfl hR.1 hev).mbar)
  all_goals (try have hN1 := ring_next hR.1 hR.2.1)
  all_goals (try have hN2 := ring_after hR.1 hR.2.1 2)
  all_goals ledger_close_split hpol harr hiss

private theorem ledger_copy_k {j : Fin 2} (hJ : Ledger L g ⟨.copy .k j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .k j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .k j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .k j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .k j (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact; ledger_by j

private theorem ledger_copy_v_0a (hJ : Ledger L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : tt + 1 + 1 < n L) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .v 0 (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact
  ledger_by_extra [h1]

private theorem ledger_copy_v_0b1 (hJ : Ledger L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ tt + 1 + 1 < n L)
    (h2 : i + 1 < T L g) :
    Ledger L g d' (pre ++ [e]) := by
  have hone := hi.one .v 0 (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact
  ledger_by_extra [h1, h2]

private theorem copy_v_0b2_pol (hJ : Ledger L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ tt + 1 + 1 < n L)
    (h2 : ¬ i + 1 < T L g) (s' : Fin 6) :
    slotCount (kvPolled L g d') s' = slotCount (kvPolled L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) s' +
      if okPoll (FBar.loc L (ctaOf L g) (.kvEmpty s')) e then 1 else 0 := by
  have hone := hi.one .v 0 (.inr rfl)
  have hsh := shape hpre; have hR := hJ.ring; have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6; have hit := hi.item; have htr := hi.trip
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hR ⊢
  all_goals cnt_arith [okPoll, sourceWaitSuccess, uB_succ]

private theorem copy_v_0b2_arr (hJ : Ledger L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ tt + 1 + 1 < n L)
    (h2 : ¬ i + 1 < T L g) (hl : ElectLead L g (pre ++ [e])) (s' : Fin 6) :
    (if rank L g = 0 then slotCount (kvArrived L g d') s' else 0) =
      (if rank L g = 0 then slotCount (kvArrived L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) s' else 0) +
        if arrivesOn (FBar.loc L (ctaOf L g) (.kvFull s')) e then 1 else 0 := by
  have hone := hi.one .v 0 (.inr rfl)
  have hsh := shape hpre; have hR := hJ.ring; have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6; have hit := hi.item; have htr := hi.trip
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hR ⊢
  all_goals elect_outcome hl
  all_goals cnt_arith [arrivesOn, sourceArrive, uB_succ]

private theorem copy_v_0b2_iss (hJ : Ledger L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ tt + 1 + 1 < n L)
    (h2 : ¬ i + 1 < T L g) (hl : ElectLead L g (pre ++ [e])) (s' : Fin 6) :
    kvIssued L g d' s' = kvIssued L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ s' +
      if issuesTo (FBar.loc L (evenCta L g) (.kvFull s')) e then 1 else 0 := by
  have hone := hi.one .v 0 (.inr rfl)
  have hsh := shape hpre; have hR := hJ.ring; have hs6 : s < 6 := hi.s
  have hsn := snext_lt hs6; have hit := hi.item; have htr := hi.trip
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hR ⊢
  all_goals (try have hmb := (copyIs_of hpre hi rfl hR.1 hev).mbar)
  all_goals elect_outcome hl
  all_goals (try simp only [issuesTo, hmb])
  all_goals cnt_arith [issuesTo, uB_succ, CopyId.bar, CopyId.use]

private theorem ledger_copy_v_0b2 (hJ : Ledger L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy .v 0, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy .v 0, i, tt, s, ph, qp⟩ e = some (some d')) (h1 : ¬ tt + 1 + 1 < n L)
    (h2 : ¬ i + 1 < T L g) :
    Ledger L g d' (pre ++ [e]) := by
  have hpol := copy_v_0b2_pol hpre hJ hi hev hn h1 h2
  have harr := copy_v_0b2_arr hpre hJ hi hev hn h1 h2
  have hiss := copy_v_0b2_iss hpre hJ hi hev hn h1 h2
  have hone := hi.one .v 0 (.inr rfl)
  have hcf := (copy_fact hpre hJ hi hev rfl).fact
  have hsh := shape hpre; have hR := hJ.ring; have hEl := hJ.elect
  have hs6 : s < 6 := hi.s; have hsn := snext_lt hs6
  have hit := hi.item; have htr := hi.trip; have hld := hi.lead
  have hev2 := uB_even L i; have hevT := uB_even L (T L g); have hu0 := uB_zero L
  have hTu : T L g = i + 1 → uB L (T L g) = uB L i + 2 * n L := fun h => by rw [h, uB_succ]
  have hTz : T L g = 0 → uB L (T L g) = 0 := fun h => by rw [h, hu0]
  obtain ⟨epc, ek⟩ := e
  trace_shape_cases at hev hn unfolding [Ev, PollIs, ArriveIs]
    trans [next, afterCopy, afterUse, afterUse.itemEndOf, UseK.copies, Fin.isValue, Fin.val_zero,
      Fin.val_one, ↓reduceIte, ↓reduceDIte, h1, h2]
  all_goals simp only [Site.inItem, Site.inTrip, Site.leadOnly, kvB, qB, true_implies,
    Bool.false_eq_true, false_implies, Site.arrive.injEq, Site.copy.injEq, exists_eq',
    exists_const, reduceCtorEq, exists_false, or_false, false_or, or_true, true_or,
    and_self] at hit htr hld hR hEl ⊢
  all_goals (try have hmb := (copyIs_of hpre hi rfl hR.1 hev).mbar)
  all_goals (try have hN1 := ring_next hR.1 hR.2.1)
  all_goals (try have hN2 := ring_after hR.1 hR.2.1 2)
  all_goals ledger_close_split hpol harr hiss

theorem ledger_copy {u : UseK} {j : Fin 2} (hJ : Ledger L g ⟨.copy u j, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.copy u j, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.copy u j, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.copy u j, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by
  cases u with
  | q0 => exact ledger_copy_q0 hpre hJ hi hev hn
  | q1 => exact ledger_copy_q1 hpre hJ hi hev hn
  | k0 => exact ledger_copy_k0 hpre hJ hi hev hn
  | v0 =>
    fin_cases j
    · by_cases h1 : 2 ≤ n L
      · exact ledger_copy_v0_0a hpre hJ hi hev hn h1
      · by_cases h2 : i + 1 < T L g
        · exact ledger_copy_v0_0b1 hpre hJ hi hev hn h1 h2
        · exact ledger_copy_v0_0b2 hpre hJ hi hev hn h1 h2
    · have hone := hi.one .v0 1 (.inr rfl); simp [UseK.copies] at hone
  | k => exact ledger_copy_k hpre hJ hi hev hn
  | v =>
    fin_cases j
    · by_cases h1 : tt + 1 + 1 < n L
      · exact ledger_copy_v_0a hpre hJ hi hev hn h1
      · by_cases h2 : i + 1 < T L g
        · exact ledger_copy_v_0b1 hpre hJ hi hev hn h1 h2
        · exact ledger_copy_v_0b2 hpre hJ hi hev hn h1 h2
    · have hone := hi.one .v 1 (.inr rfl); simp [UseK.copies] at hone

theorem ledger_drain {k : Fin 6} (hJ : Ledger L g ⟨.drain k, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.drain k, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.drain k, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.drain k, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by

theorem ledger_drainQ (hJ : Ledger L g ⟨.drainQ, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.drainQ, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.drainQ, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.drainQ, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by

theorem ledger_elTail (hJ : Ledger L g ⟨.elTail, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.elTail, i, tt, s, ph, qp⟩) (hev : Ev L g ⟨.elTail, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.elTail, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by

theorem ledger_arriveTail (hJ : Ledger L g ⟨.arriveTail, i, tt, s, ph, qp⟩ pre)
    (hi : Inv L g ⟨.arriveTail, i, tt, s, ph, qp⟩)
    (hev : Ev L g ⟨.arriveTail, i, tt, s, ph, qp⟩ e)
    (hn : next L g ⟨.arriveTail, i, tt, s, ph, qp⟩ e = some (some d')) :
    Ledger L g d' (pre ++ [e]) := by ledger_by

/-- **Every event fired at a loader state keeps the ledger.** -/
theorem ledger_step {d : D} (hJ : Ledger L g d pre) (hi : Inv L g d) (hev : Ev L g d e)
    (hn : next L g d e = some (some d')) : Ledger L g d' (pre ++ [e]) := by
  obtain ⟨site, i, tt, s, ph, qp⟩ := d
  cases site with
  | setMaxReg => exact ledger_setMaxReg hpre hJ hi hev hn
  | head => exact ledger_head hpre hJ hi hev hn
  | wait u => exact ledger_wait hpre hJ hi hev hn
  | elA u => exact ledger_elA hpre hJ hi hev hn
  | arrive u => exact ledger_arrive hpre hJ hi hev hn
  | elC u j => exact ledger_elC hpre hJ hi hev hn
  | copy u j => exact ledger_copy hpre hJ hi hev hn
  | drain k => exact ledger_drain hpre hJ hi hev hn
  | drainQ => exact ledger_drainQ hpre hJ hi hev hn
  | elTail => exact ledger_elTail hpre hJ hi hev hn
  | arriveTail => exact ledger_arriveTail hpre hJ hi hev hn
  | exit => simp [next] at hn

omit hpre in
/-- **Every event of a loader state's shape keeps `Counts`** (fired at the site's instruction:
the rounds read the poll positions). -/
theorem counts_ev (hpre : Pre P L mem0) {A : List Assumption} {d : D} {t : TState}
    {ins : Instr} {o : Option TState} (hJ : Counts L g d pre) (hi : Inv L g d)
    (hev : Ev L g d e) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl A L g t ins.op) e o) (hn : next L g d e = some (some d')) :
    Counts L g d' (pre ++ [e]) :=
  ⟨ledger_step hpre hJ.toLedger hi hev hn, rounds_step hJ.rounds hi hc hf hn,
    elects_step hJ.elects hi hev hn⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

/-! ### The loader's counts along fired events -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Loader
open PTX PTX.Proof PTX.V5 PTX.V5.Core

noncomputable section

/-- **One fired step of a loader run keeps the run invariant**: the event is its site's
(`site_event`). -/
theorem counts_fired {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d d' : D} {pre : List Event} {e : Event} {t : TState} {ins : Instr}
    {o : Option TState} (hJ : Counts L g d pre) (h : AtD L g d t) (hi : Inv L g d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o)
    (hn : next L g d e = some (some d')) : Counts L g d' (pre ++ [e]) :=
  counts_ev hpre hJ hi (site_event hpre hg (d := d) h hi hc hf) hc hf hn

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Loader

-- ===== from MmaCounts =====
/-! # The run invariant of the MMA warp

`Mma.Counts` is the one run invariant of an MMA thread: the exact number of each of its
synchronizing events in the trace before the event of a state, as formulas in the item `i`, the
trip `t` and the site, with `n = trips L` KV trips per item.

* Successful polls (every lane): Q-full stage `k`, `i` plus one after the item's poll; KV-full
  slot `s`, the ring uses `U < 2 n i + u` with `U % 6 = s` (`slots`), `u` the uses polled in the
  item; P-ready (`+144 + 8 k`) and second P-ready (`+160 + 8 k`) stage `k`, `n i` plus the trips
  of the item past the poll; the hand-off barrier `+320`, once past `waitDealloc`.
* The hand-off arrival on the peer's `+320` barrier, once past `arrivePeer`.
* Under `ElectLead` (every election returned this lane): the commits to S-full stage `k`
  (`n` per item), to KV-empty slot `s` (the released ring uses, `slots`), to Q-empty and
  O-full stage `k` (one per item), and the MMAs (`32 n` per item).
* Under `ElectNonLead` (no election returned this lane): no commit and no MMA, and the site is
  none of the elected lane's.
* At a site of the elected lane (an MMA, a commit, the elected lane's inner P-ready poll): an
  earlier election with the full member mask returned this lane (`elected`).
* On the odd CTA: no commit and no MMA.
* The warp's start and end, on every lane: the paired Tensor Memory operations (the allocation,
  the relinquishment, the deallocation, `tmemA`), the events on barrier 2 (`bar2A`, each a
  `bar.sync 2, 416`), lane 0's address store right after the allocation, the read-back of the
  base word whose bytes rebuild the carried address `base`, and, past the item loop of the
  leader CTA, every item of the cluster done (`done`).
* Under `ElectLead`: all commits (`comA`, four per loop trip and four more per item).
* A commit site comes right after its election (`commitElect`).
* The elections of every lane (`elects`): the prologue's one, then those of the election sites
  (`elA`, eight per loop trip and four more per item).
* The successful polls at the position of each poll site (`pollsAt`, `pollCnt`): one per item
  for a site before or after the trip loop, one per trip for a site in it (`cntL`: `n - 1` per
  item), one for the hand-off wait.

Each count is `cnt L A m k d = (m n + k) i + A site + m t` (the last term in or after the
loop): `m` events per loop trip, `m n + k` per item, and `A` the events of the item before the
site apart from the done trips, read off an order of the item's sites (`Site.ord`): before the
loop `1 … 16`, a loop trip `100 … 129`, after the loop `200 … 225` (`t = n - 1`).

The step of `next` at the level of sites is `sStep` (`next_eq`), of the event's outcome (a
poll's or an election's) and the site's branch condition; `MmaCountsGen` checks every count's
formula along it by evaluation. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-! ### Positions -/

/-- Before the item loop (0), inside an item (1), the end (2). -/
@[expose] def Site.phase : Site → Nat
  | .setMaxReg | .alloc | .allocWrite | .bar0 | .ldBase | .shflQ => 0
  | .relinquish | .bar1 | .arrivePeer | .waitDealloc | .dealloc | .exit => 2
  | _ => 1

/-- The order of the first site of asm block `b` within the item. -/
@[expose] def mmaOrd : Fin 8 → Nat
  | 0 => 6 | 1 => 12 | 2 => 106 | 3 => 112 | 4 => 119 | 5 => 125 | 6 => 210 | 7 => 219

/-- The orders of the polls, broadcasts and elections within the item. -/
@[expose] def qOrd : Fin 2 → Nat
  | 0 => 1 | 1 => 9

@[expose] def kvOrd : Fin 4 → Nat
  | 0 => 2 | 1 => 100 | 2 => 109 | 3 => 204

@[expose] def pOrd : Fin 4 → Nat
  | 0 => 101 | 1 => 115 | 2 => 205 | 3 => 215

@[expose] def p2Ord : Fin 4 → Nat
  | 0 => 107 | 1 => 120 | 2 => 211 | 3 => 220

@[expose] def shflOrd : Fin 14 → Nat
  | 0 => 3 | 1 => 4 | 2 => 10 | 3 => 102 | 4 => 103 | 5 => 104 | 6 => 110 | 7 => 116
  | 8 => 117 | 9 => 206 | 10 => 207 | 11 => 208 | 12 => 216 | 13 => 217

@[expose] def elMOrd : Fin 8 → Nat
  | 0 => 5 | 1 => 11 | 2 => 105 | 3 => 111 | 4 => 118 | 5 => 124 | 6 => 209 | 7 => 218

@[expose] def elCOrd : Fin 12 → Nat
  | 0 => 7 | 1 => 13 | 2 => 15 | 3 => 113 | 4 => 122 | 5 => 126 | 6 => 128 | 7 => 200
  | 8 => 202 | 9 => 213 | 10 => 222 | 11 => 224

/-- The order of a site within an item (0 outside the items): before the loop `1 … 16`, in a
loop trip `100 … 129`, after the loop `200 … 225`. The MMAs of a PV block after its second
P-ready poll come after the poll; a commit follows its election. -/
@[expose] def Site.ord : Site → Nat
  | .qWait k => qOrd k
  | .kvWait k => kvOrd k
  | .pWait k => pOrd k
  | .p2Wait k _ => p2Ord k
  | .shfl k => shflOrd k
  | .elM b => elMOrd b
  | .mma b j => mmaOrd b + if isPv b = true ∧ 6 ≤ j.val then 2 else 0
  | .elC c => elCOrd c
  | .commit c => elCOrd c + 1
  | _ => 0

/-- One when the site is past the item position `x`. -/
@[expose] def Site.after (s : Site) (x : Nat) : Nat := if x < s.ord then 1 else 0

/-- One when the site is in a loop trip, past the position `x`. -/
@[expose] def Site.inTrip (s : Site) (x : Nat) : Nat := if x < s.ord ∧ s.ord < 200 then 1 else 0

/-- One when the site is in or after the loop: its trip `t` counts the loop trips done. -/
@[expose] def Site.loop (s : Site) : Nat := if 100 ≤ s.ord then 1 else 0

/-- The count of a site's events in the trip loop's part of an item before the site, without
the `t` done trips (`A`), with `m` events per loop trip and `m n + k` per item: before the
event of state `d`, `(m n + k) i + A + m t` (the last term in or after the loop). -/
@[expose] def cnt (L : Launch) (A : Site → Nat) (m k : Nat) (d : D) : Nat :=
  (m * trips L + k) * d.i + A d.site + m * (d.t * d.site.loop)

/-- A count of loop trips. -/
@[expose] def cntL (L : Launch) (A : Site → Nat) (d : D) : Nat :=
  (trips L - 1) * d.i + A d.site + d.t * d.site.loop

/-- Q-full polls of stage `k` in the item (`m = 0`, `k = 1`). -/
@[expose] def qA (k : Fin 2) (s : Site) : Nat := s.after (1 + 8 * k.val)

/-- KV-full polls in the item, the ring uses polled (`m = 2`). -/
@[expose] def kvA (s : Site) : Nat := s.after 2 + s.inTrip 100 + s.inTrip 109 + s.after 204

/-- P-ready polls of stage `k` (`m = 1`). -/
@[expose]
def pA (k : Fin 2) (s : Site) : Nat := s.inTrip (101 + 14 * k.val) + s.after (205 + 10 * k.val)

/-- Second P-ready polls of stage `k` (`m = 1`). -/
@[expose]
def p2A (k : Fin 2) (s : Site) : Nat := s.inTrip (107 + 13 * k.val) + s.after (211 + 9 * k.val)

/-- KV-empty commits, the ring uses released (`m = 2`). -/
@[expose] def relA (s : Site) : Nat := s.after 16 + s.inTrip 123 + s.inTrip 129 + s.after 225

/-- S-full commits of stage `k` (`m = 1`). -/
@[expose]
def sA (k : Fin 2) (s : Site) : Nat := s.after (8 + 6 * k.val) + s.inTrip (114 + 13 * k.val)

/-- Q-empty commits of stage `k` (`m = 0`, `k = 1`). -/
@[expose] def qeA (k : Fin 2) (s : Site) : Nat := s.after (201 + 2 * k.val)

/-- O-full commits of stage `k` (`m = 0`, `k = 1`). -/
@[expose] def ofA (k : Fin 2) (s : Site) : Nat := s.after (214 + 9 * k.val)

/-- MMAs of the current asm block before the site. -/
@[expose] def blockPos : Site → Nat
  | .mma _ j => j.val
  | .p2Wait _ _ => 6
  | _ => 0

/-- MMAs: eight per finished block, and those of the current block (`m = 32`). -/
@[expose] def mmaA (s : Site) : Nat :=
  8 * (s.after 6 + s.after 12) + 8 * (s.inTrip 108 + s.inTrip 112 + s.inTrip 121 +
    s.inTrip 125) + 8 * (s.after 212 + s.after 221) + blockPos s

/-- Successful polls of the own hand-off barrier. -/
@[expose] def deallocA : Site → Nat
  | .dealloc | .exit => 1
  | _ => 0

/-- Hand-off arrivals on the peer's barrier. -/
@[expose] def handoffA : Site → Nat
  | .waitDealloc | .dealloc | .exit => 1
  | _ => 0

/-- The ring uses `U < N` of slot `s` (`U % 6 = s`). -/
@[expose] def slots (N : Nat) (s : Fin 6) : Nat := (N + 5 - s.val) / 6

/-- Sites only an elected lane reaches. -/
@[expose] def Site.lead : Site → Bool
  | .mma _ _ | .commit _ | .p2Wait _ true => true
  | _ => false

/-- The paired Tensor Memory operations before a site: the allocation, the relinquishment,
the deallocation. -/
@[expose] def tmemA : Site → Nat
  | .setMaxReg | .alloc => 0
  | .bar1 | .arrivePeer | .waitDealloc | .dealloc => 2
  | .exit => 3
  | _ => 1

/-- The events on barrier 2 before a site: the `bar.sync` after the allocation and the one after
the relinquishment. -/
@[expose] def bar2A : Site → Nat
  | .setMaxReg | .alloc | .allocWrite | .bar0 => 0
  | .arrivePeer | .waitDealloc | .dealloc | .exit => 2
  | _ => 1

/-- The position of a site in the warp's start: before the allocation (0), at its request (1),
its address store (2), `bar.sync 2` (3), the read-back of the address (4), past it (5). -/
@[expose] def Site.start : Site → Nat
  | .setMaxReg => 0 | .alloc => 1 | .allocWrite => 2 | .bar0 => 3 | .ldBase => 4 | _ => 5

/-- All commits of the item before the site (`m = 4`, `k = 4`). -/
@[expose] def comA (s : Site) : Nat :=
  sA 0 s + sA 1 s + relA s + qeA 0 s + qeA 1 s + ofA 0 s + ofA 1 s

/-- A Tensor Core commit. -/
@[expose] def isTcCommit (e : Event) : Bool :=
  match e.kind with
  | .tc (.commit _) => true
  | _ => false

/-- An election. -/
@[expose] def isElectE (e : Event) : Bool :=
  match e.kind with
  | .elect .. => true
  | _ => false

/-- The elections of the item before a site: one at each election site (`m = 8`, `k = 4`). -/
@[expose] def elA (s : Site) : Nat :=
  s.after 5 + s.after 7 + s.after 11 + s.after 13 + s.after 15 +
    (s.inTrip 105 + s.inTrip 111 + s.inTrip 113 + s.inTrip 118 + s.inTrip 122 + s.inTrip 124 +
      s.inTrip 126 + s.inTrip 128) +
    (s.after 200 + s.after 202 + s.after 209 + s.after 213 + s.after 218 + s.after 222 +
      s.after 224)

/-- The poll sites. -/
@[expose] def Site.isPoll : Site → Bool
  | .qWait _ | .kvWait _ | .pWait _ | .p2Wait _ _ | .waitDealloc => true
  | _ => false

/-- The successful polls at the position of poll site `s0` before the event of state `d`. -/
@[expose] def pollCnt (L : Launch) (s0 : Site) (d : D) : Nat :=
  if s0 = .waitDealloc then deallocA d.site
  else if region s0 = 2 then cntL L (fun s => s.inTrip s0.ord) d
  else cnt L (fun s => s.after s0.ord) 0 1 d

/-- The base word of the thread's CTA, where the allocation stores the Tensor Memory address. -/
@[expose] def baseAt (L : Launch) (g : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + 328⟩

/-! ### The invariant -/

/-- The run invariant of an MMA thread with trace prefix `es` before the event of state `d`. -/
structure Counts (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  /-- Before the item loop the item is 0. -/
  pre : d.site.phase = 0 → d.i = 0
  qFull : ∀ k : Fin 2, okPolls (bar L g (.qFull k)) es = cnt L (qA k) 0 1 d
  kvFull : ∀ s : Fin 6, okPolls (bar L g (.kvFull s)) es = slots (cnt L kvA 2 0 d) s
  pReady : ∀ k : Fin 2, okPolls (bar L g (.pReady k)) es = cnt L (pA k) 1 0 d
  pReady2 : ∀ k : Fin 2, okPolls (bar L g (.pReady2 k)) es = cnt L (p2A k) 1 0 d
  dealloc : okPolls (bar L g .dealloc) es = deallocA d.site
  handoff : arrivals (FBar.loc L (peer L g) .dealloc) es = handoffA d.site
  sFull : ElectLead L g es → ∀ k : Fin 2,
    es.countP (commitsTo (bar L g (.sFull k))) = cnt L (sA k) 1 0 d
  kvEmpty : ElectLead L g es → ∀ s : Fin 6,
    es.countP (commitsTo (bar L g (.kvEmpty s))) = slots (cnt L relA 2 0 d) s
  qEmpty : ElectLead L g es → ∀ k : Fin 2,
    es.countP (commitsTo (bar L g (.qEmpty k))) = cnt L (qeA k) 0 1 d
  oFull : ElectLead L g es → ∀ k : Fin 2,
    es.countP (commitsTo (bar L g (.oFull k))) = cnt L (ofA k) 0 1 d
  mmas : ElectLead L g es → es.countP isMma = cnt L mmaA 32 0 d
  leadSite : ElectLead L g es → ∀ k, d.site ≠ .p2Wait k false
  nonLead : ElectNonLead L g es →
    d.site.lead = false ∧ (∀ m, es.countP (commitsTo m) = 0) ∧ es.countP isMma = 0
  odd : rank L g ≠ 0 → (∀ m, es.countP (commitsTo m) = 0) ∧ es.countP isMma = 0
  elected : d.site.lead = true → ∃ e ∈ es, ∃ inst, e.kind = .elect 4294967295 inst (laneOf L g)
  /-- The paired Tensor Memory operations. -/
  tmem : Tmem.Pair.tmemOps es = tmemA d.site
  /-- The events on barrier 2, each a `bar.sync 2, 416`. -/
  bar2 : es.countP (Execution.isBarId 2) = bar2A d.site
  bar2Sync : ∀ x ∈ es, Execution.isBarId 2 x = true → x.kind = .bar 2 (some 416) .sync
  /-- Lane 0's address store comes right after its allocation of 512 columns into the base
  word. -/
  allocWrite : d.site = .allocWrite → laneOf L g = 0 ∧
    ∃ x, es.getLast? = some x ∧ x.kind = .tc (.resource .two (some (baseAt L g)) (.alloc 512))
  /-- Past the address store, lane 0 has written the base word, four bytes. -/
  wrote : laneOf L g = 0 → 3 ≤ d.site.start →
    ∃ x ∈ es, ∃ a bs, x.kind = .wr a bs ∧ a.loc = baseAt L g ∧ a.size = 4
  /-- Past the read-back, the read of the base word rebuilds the carried address. -/
  baseRead : 5 ≤ d.site.start →
    ∃ x ∈ es, ∃ a bs, x.kind = .rd a bs ∧ a.loc = baseAt L g ∧ a.size = 4 ∧
      rebuild 3 bs = .ok d.base
  /-- Past the item loop of the leader CTA, every item of the cluster is done. -/
  done : d.site.phase = 2 → rank L g = 0 → totOf L ≤ work L g d.i
  /-- Under `ElectLead`: all commits. -/
  commits : ElectLead L g es → es.countP isTcCommit = cnt L comA 4 4 d
  /-- A commit site comes right after its election, with the full member mask, that returned
  the lane. -/
  commitElect : ∀ c, d.site = .commit c →
    ∃ x inst, es.getLast? = some x ∧ x.kind = .elect 4294967295 inst (laneOf L g)
  /-- The elections of every lane: the prologue's one and the role's. -/
  elects : es.countP isElectE = 1 + cnt L elA 8 4 d
  /-- The successful polls at the position of each poll site. -/
  pollsAt : ∀ s0 : Site, s0.isPoll = true → es.countP (okPollAt s0.pc) = pollCnt L s0 d

/-! ### The objects of a site's event -/

/-- The outcome of a poll (`false` for any other event). -/
@[expose] def waitOk (e : Event) : Bool :=
  match e.kind with
  | .wait _ _ ok _ _ => ok
  | _ => false

/-- Whether the site is an MMA. -/
@[expose] def Site.isMma : Site → Bool
  | .mma _ _ => true
  | _ => false

theorem bar_inj {L : Launch} {g : Nat} {b b' : FBar} : bar L g b = bar L g b' ↔ b = b' :=
  ⟨fun h => (FBar.loc_inj h).1, fun h => h ▸ rfl⟩

theorem okPoll_bar {L : Launch} {g : Nat} {e : Event} {B : FBar} {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (h : e.kind = .wait (bar L g B) p ok acq sc) (b : FBar) :
    okPoll (bar L g b) e = (waitOk e && decide (some B = some b)) := by
  obtain ⟨pc, k⟩ := e
  simp only at h
  subst h
  cases ok <;> simp [okPoll, sourceWaitSuccess, waitOk, bar_inj]

theorem notWait_of_quiet {e : Event} (h : ¬ ObjectKind e.kind) :
    ∀ l p ok acq sc, e.kind ≠ .wait l p ok acq sc :=
  fun _ _ _ _ _ he => h (by rw [he]; trivial)

theorem notCommit_of_quiet {e : Event} (h : ¬ ObjectKind e.kind) :
    ∀ sp, e.kind ≠ .tc (.commit sp) :=
  fun _ he => h (by rw [he]; trivial)

theorem notObject_of_mma {e : Event} (h : isMma e = true) : ¬ ObjectKind e.kind := by
  unfold isMma at h
  split at h
  · rename_i heq
    intro hk
    rw [heq] at hk
    exact hk
  · cases h

theorem isMma_of_kind {e : Event} {k : Kind} (h : e.kind = k)
    (hk : ∀ dst sp acc mask, k ≠ .tc (.mma dst sp acc mask)) : isMma e = false := by
  unfold isMma
  rw [h]
  split
  · exact absurd rfl (hk _ _ _ _)
  · rfl

/-- The successful polls of a site's event: on its poll barrier. -/
theorem okPoll_ev {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e) (b : FBar) :
    okPoll (bar L g b) e = (waitOk e && decide (pollBar L d = some b)) := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;> simp only [pollBar]
  case qWait k => obtain ⟨ok, acq, sc, h⟩ := hev; exact okPoll_bar h b
  case kvWait k => obtain ⟨ok, acq, sc, h⟩ := hev; exact okPoll_bar h b
  case pWait k => obtain ⟨ok, acq, sc, h⟩ := hev; exact okPoll_bar h b
  case p2Wait k _ => obtain ⟨ok, acq, sc, h⟩ := hev; exact okPoll_bar h b
  case waitDealloc => obtain ⟨ok, acq, sc, h⟩ := hev; exact okPoll_bar h b
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    simp [okPoll_notWait (m := bar L g b) (e := e) (fun _ _ _ _ _ he => by rw [h] at he; cases he)]
  case commit c => simp [okPoll_notWait (m := bar L g b) (e := e)
    (fun _ _ _ _ _ he => by rw [hev] at he; cases he)]
  case mma => simp [(quiet_of_kind (notObject_of_mma hev) (bar L g b)).1]
  all_goals simp [okPoll_notWait (m := bar L g b) (notWait_of_quiet hev.1)]

/-- The commits of a site's event: on its commit barrier. -/
theorem commitsTo_ev {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e) (b : FBar) :
    commitsTo (bar L g b) e = decide (commitBar L d = some b) := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;> simp only [commitBar]
  case commit c => simp [commitsTo_of_kind hev, cSpec, bar_inj]
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    simp [commitsTo_of_notCommit (m := bar L g b) (e := e)
      (fun _ he => by rw [h] at he; cases he)]
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    simp [commitsTo_of_notCommit (m := bar L g b) (e := e)
      (fun _ he => by rw [h] at he; cases he)]
  case mma => simp [(quiet_of_kind (notObject_of_mma hev) (bar L g b)).2.2.1]
  all_goals simp [commitsTo_of_notCommit (m := bar L g b) (notCommit_of_quiet hev.1)]

/-- A site that commits nothing commits to no barrier. -/
theorem commitsTo_none {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e)
    (h : commitBar L d = none) (m : Loc) : commitsTo m e = false := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;> simp only [commitBar] at h
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    exact commitsTo_of_notCommit fun _ he => by rw [h] at he; cases he
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    exact commitsTo_of_notCommit fun _ he => by rw [h] at he; cases he
  case commit c => cases h
  case mma => exact (quiet_of_kind (notObject_of_mma hev) m).2.2.1
  all_goals exact commitsTo_of_notCommit (notCommit_of_quiet hev.1)

/-- Only an MMA site fires an MMA. -/
theorem isMma_ev {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e)
    (h : d.site.isMma = false) : isMma e = false := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;> simp only [Site.isMma] at h
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    exact isMma_of_kind h fun _ _ _ _ he => by cases he
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    exact isMma_of_kind h fun _ _ _ _ he => by cases he
  case commit c => exact isMma_of_kind hev fun _ _ _ _ he => by cases he
  case mma b j => cases h
  all_goals exact hev.2

/-- An MMA site's event is an MMA. -/
theorem isMma_ev_mma {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e)
    (h : d.site.isMma = true) : isMma e = true := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Site.isMma, Bool.false_eq_true] at h
  exact hev

/-- The hand-off arrival is the only arrival on the peer's barrier. -/
theorem arrivesOn_ev {L : Launch} {g : Nat} {d : D} {e : Event} (hev : Ev L g d e) :
    arrivesOn (FBar.loc L (peer L g) .dealloc) e = decide (d.site = .arrivePeer) := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    simp [arrivesOn, sourceArrive, h]
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    simp [arrivesOn_notArrive (m := FBar.loc L (peer L g) .dealloc) (e := e)
      (fun _ _ _ _ _ he => by rw [h] at he; cases he)]
  case commit c =>
    simp [arrivesOn_notArrive (m := FBar.loc L (peer L g) .dealloc) (e := e)
      (fun _ _ _ _ _ he => by rw [hev] at he; cases he)]
  case mma b j =>
    simp [(quiet_of_kind (notObject_of_mma hev) (FBar.loc L (peer L g) .dealloc)).2.1]
  all_goals simp [(quiet_of_kind hev.1 (FBar.loc L (peer L g) .dealloc)).2.1]

/-! ### The successor at the level of sites -/

/-- How a step changes the item and the trip. -/
inductive Upd where
  | keep | trip | item | reset
  deriving DecidableEq

@[expose] def Upd.apply : Upd → Nat × Nat → Nat × Nat
  | .keep, p => p
  | .trip, (i, t) => (i, t + 1)
  | .item, (i, _) => (i + 1, 0)
  | .reset, _ => (0, 0)

/-- The site after commit election `c` (`y`: the branch of commits 2, 6, 11). -/
@[expose] def afterSite (c : Fin 12) (y : Bool) : Site × Upd :=
  match c with
  | 0 => (.qWait 1, .keep)
  | 1 => (.elC 2, .keep)
  | 2 => (if y then .elC 7 else .kvWait 1, .keep)
  | 3 => (.pWait 1, .keep)
  | 4 => (.elM 5, .keep)
  | 5 => (.elC 6, .keep)
  | 6 => (if y then .kvWait 1 else .elC 7, .trip)
  | 7 => (.elC 8, .keep)
  | 8 => (.kvWait 3, .keep)
  | 9 => (.pWait 3, .keep)
  | 10 => (.elC 11, .keep)
  | 11 => (if y then .qWait 0 else .relinquish, .item)

/-- The step of `next` at the level of sites: `x` is the outcome of a poll or of an election,
`y` the branch condition of the site (`cond`). -/
@[expose] def sStep : Site → Bool → Bool → Site × Upd
  | .setMaxReg, _, _ => (.alloc, .keep)
  | .alloc, _, y => (if y then .allocWrite else .bar0, .keep)
  | .allocWrite, _, _ => (.bar0, .keep)
  | .bar0, _, _ => (.ldBase, .keep)
  | .ldBase, _, _ => (.shflQ, .keep)
  | .shflQ, _, y => (if y then .qWait 0 else .relinquish, .reset)
  | .qWait k, x, _ => (if x then (if k = 0 then .kvWait 0 else .shfl 2) else .qWait k, .keep)
  | .kvWait k, x, _ => (if x then kvNext k else .kvWait k, .keep)
  | .pWait k, x, _ => (if x then pNext k else .pWait k, .keep)
  | .p2Wait k ld, x, _ => (if x then p2Next k ld else .p2Wait k ld, .keep)
  | .shfl k, _, _ => (shflNext k, .keep)
  | .elM b, x, _ => (if x then .mma b 0 else skipGrp b, .keep)
  | .mma b j, _, _ => (mmaNext b j, .keep)
  | .elC c, x, y => if x then (.commit c, .keep) else afterSite c y
  | .commit c, _, y => afterSite c y
  | .relinquish, _, _ => (.bar1, .keep)
  | .bar1, _, _ => (.arrivePeer, .keep)
  | .arrivePeer, _, _ => (.waitDealloc, .keep)
  | .waitDealloc, x, _ => (if x then .dealloc else .waitDealloc, .keep)
  | .dealloc, _, _ => (.exit, .keep)
  | .exit, _, _ => (.exit, .keep)

/-- The branch condition of a commit election. -/
@[expose] def condC (L : Launch) (g : Nat) (d : D) (c : Fin 12) : Bool :=
  if c = 2 then decide (trips L - 1 < 1)
  else if c = 6 then decide (d.t + 1 < trips L - 1)
  else if c = 11 then decide (work L g (d.i + 1) < totOf L)
  else false

/-- The branch condition of a site. -/
@[expose] def cond (L : Launch) (g : Nat) (d : D) : Bool :=
  match d.site with
  | .alloc => decide (laneOf L g = 0)
  | .shflQ => decide (rank L g = 0 ∧ work L g 0 < totOf L)
  | .elC c | .commit c => condC L g d c
  | _ => false

/-- Whether an election returned the thread's lane (`false` for any other event). -/
@[expose] def electLead (L : Launch) (g : Nat) (e : Event) : Bool :=
  match e.kind with
  | .elect _ _ ld => decide (laneOf L g = ld)
  | _ => false

/-- The outcome of an event: of a poll, or of an election. -/
@[expose] def outcome (L : Launch) (g : Nat) (e : Event) : Bool := waitOk e || electLead L g e

theorem waitOk_of {e : Event} {l : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : e.kind = .wait l p ok acq sc) : waitOk e = ok := by
  simp [waitOk, h]

/-- `next` is `sStep` of the event's outcome and the site's condition. -/
theorem next_eq {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hn : next L g d e = some (some d')) :
    d'.site = (sStep d.site (outcome L g e) (cond L g d)).1 ∧
      (d'.i, d'.t) = (sStep d.site (outcome L g e) (cond L g d)).2.apply (d.i, d.t) := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [next] at hn <;> simp only [sStep, cond]
  case commit c =>
    obtain rfl := Option.some.inj (Option.some.inj hn)
    fin_cases c <;> simp [afterCommit, afterSite, condC, Upd.apply] <;> split_ifs <;> simp
  case elC c =>
    split at hn
    · rename_i mk inst ld heq
      have ho : outcome L g e = decide (laneOf L g = ld) := by
        simp [outcome, waitOk, electLead, heq]
      rw [ho]
      split_ifs at hn with hl
      · obtain rfl := Option.some.inj (Option.some.inj hn)
        simp [hl, Upd.apply]
      · obtain rfl := Option.some.inj (Option.some.inj hn)
        fin_cases c <;> simp [hl, afterCommit, afterSite, condC, Upd.apply] <;> split_ifs <;>
          simp
    · cases hn
  all_goals repeat' split at hn
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try simp_all [outcome, waitOk, electLead, Upd.apply, firstItem])
  all_goals (split_ifs <;> simp_all)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

-- ===== from MmaCountsGen =====
/-! # One step of a count formula

A count formula `cnt L A m k` (`(m n + k) i + A site + m t`, the last term in or after the
loop) moves by one exactly at the sites `ev` names, along every step of the site machine, when
a finite check over the sites holds (`check`, decided by evaluation): on a step that keeps
the item and the trip, `A` moves by the event; on the step to the next loop trip, `A` drops
`m`; on the step to the next item, `A` drops `m + k`. The trip facts of `Inv` (`TripOk`) turn
these into the formula's step (`cnt_next`). Steps an invariant does not follow (an election
that skips the elected lane's part) are left out by `valid`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Every site. -/
@[expose] def allSites : List Site :=
  [.setMaxReg, .alloc, .allocWrite, .bar0, .ldBase, .shflQ, .relinquish, .bar1, .arrivePeer,
    .waitDealloc, .dealloc, .exit] ++ (List.finRange 2).map .qWait ++
    (List.finRange 4).map .kvWait ++ (List.finRange 4).map .pWait ++
    (List.finRange 4).flatMap (fun k => [.p2Wait k false, .p2Wait k true]) ++
    (List.finRange 14).map .shfl ++ (List.finRange 8).map .elM ++
    (List.finRange 8).flatMap (fun b => (List.finRange 8).map (.mma b)) ++
    (List.finRange 12).map .elC ++ (List.finRange 12).map .commit

theorem mem_allSites (s : Site) : s ∈ allSites := by
  cases s <;> simp [allSites]
  case p2Wait k ld => cases ld <;> simp

/-- The check of one step from site `s` with outcome `x` and branch `y`. -/
@[expose] def checkOne (A : Site → Nat) (m k : Nat) (ev valid : Site → Bool → Bool) (s : Site)
    (x y : Bool) : Bool :=
  !valid s x ||
    let r := sStep s x y
    let e := if ev s x then 1 else 0
    match r.2 with
    | .keep => A r.1 == A s + e && (r.1.loop == s.loop || region s == 1)
    | .trip => A r.1 + m == A s + e && s.loop == 1 && r.1.loop == 1
    | .item => A r.1 + m + k == A s + e && s.loop == 1 && region s == 3 && r.1.loop == 0
    | .reset => A r.1 == A s + e && r.1.loop == 0 && s.loop == 0 && s.phase == 0

/-- The check of every step. -/
@[expose] def check (A : Site → Nat) (m k : Nat) (ev valid : Site → Bool → Bool) : Bool :=
  allSites.all fun s => [false, true].all fun x => [false, true].all fun y =>
    checkOne A m k ev valid s x y

theorem checkOne_of {A : Site → Nat} {m k : Nat} {ev valid : Site → Bool → Bool}
    (hc : check A m k ev valid = true) (s : Site) (x y : Bool) :
    checkOne A m k ev valid s x y = true := by
  simp only [check, List.all_eq_true] at hc
  exact hc s (mem_allSites s) x (by cases x <;> simp) y (by cases y <;> simp)

/-- A count formula moves by the event along a step, under its check. -/
theorem cnt_next {L : Launch} {g : Nat} {d d' : D} {e : Event} {A : Site → Nat} {m k : Nat}
    {ev valid : Site → Bool → Bool} (hc : check A m k ev valid = true)
    (hi : Inv L g d) (hpre : d.site.phase = 0 → d.i = 0)
    (hn : next L g d e = some (some d')) (hv : valid d.site (outcome L g e) = true) :
    cnt L A m k d' = cnt L A m k d + if ev d.site (outcome L g e) then 1 else 0 := by
  obtain ⟨hs, hit⟩ := next_eq hn
  have h1 := checkOne_of hc d.site (outcome L g e) (cond L g d)
  have htr := hi.trip
  simp only [checkOne, hv, Bool.not_true, Bool.false_or] at h1
  unfold TripOk at htr
  unfold cnt
  rw [hs]
  generalize sStep d.site (outcome L g e) (cond L g d) = r at h1 hit
  generalize (if ev d.site (outcome L g e) = true then 1 else 0) = ee at h1 ⊢
  obtain ⟨s', u⟩ := r
  obtain ⟨site, i, t, base⟩ := d
  obtain ⟨site', i', t', base'⟩ := d'
  simp only at hit hpre htr ⊢
  cases u <;> simp only [Upd.apply, Prod.mk.injEq] at hit <;> obtain ⟨rfl, rfl⟩ := hit <;>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
  · obtain ⟨hA, hl | hr⟩ := h1
    · rw [hl]; omega
    · rw [hr] at htr; simp only at htr; subst htr; simp; omega
  · obtain ⟨⟨hA, hl⟩, hl'⟩ := h1
    rw [hl, hl']; simp only [Nat.mul_one, Nat.mul_add]; omega
  · obtain ⟨⟨⟨hA, hl⟩, hr⟩, hl'⟩ := h1
    rw [hr] at htr; simp only at htr
    rw [hl, hl', ← htr]
    simp only [Nat.mul_zero, Nat.mul_add, Nat.add_mul, Nat.mul_succ]
    omega
  · obtain ⟨⟨⟨hA, hl'⟩, hl⟩, hp⟩ := h1
    rw [hpre hp, hl, hl']; simp; omega

/-! ### Counts of the loop trips

A count with one event per loop trip and none outside the loop has `n - 1` events per item:
`cntL L A d = (n - 1) i + A site + t` (the last term in or after the loop). Its step check is
`check`'s with the item step keeping `A` (the item's `n - 1` events are the `t = n - 1` done
trips). -/

@[expose]
def checkLOne (A : Site → Nat) (ev valid : Site → Bool → Bool) (s : Site) (x y : Bool) : Bool :=
  !valid s x ||
    let r := sStep s x y
    let e := if ev s x then 1 else 0
    match r.2 with
    | .keep => A r.1 == A s + e && (r.1.loop == s.loop || region s == 1)
    | .trip => A r.1 + 1 == A s + e && s.loop == 1 && r.1.loop == 1
    | .item => A r.1 == A s + e && s.loop == 1 && region s == 3 && r.1.loop == 0
    | .reset => A r.1 == A s + e && r.1.loop == 0 && s.loop == 0 && s.phase == 0

@[expose] def checkL (A : Site → Nat) (ev valid : Site → Bool → Bool) : Bool :=
  allSites.all fun s => [false, true].all fun x => [false, true].all fun y =>
    checkLOne A ev valid s x y

/-- A count of loop trips moves by the event along a step, under its check. -/
theorem cntL_next {L : Launch} {g : Nat} {d d' : D} {e : Event} {A : Site → Nat}
    {ev valid : Site → Bool → Bool} (hc : checkL A ev valid = true)
    (hi : Inv L g d) (hpre : d.site.phase = 0 → d.i = 0)
    (hn : next L g d e = some (some d')) (hv : valid d.site (outcome L g e) = true) :
    cntL L A d' = cntL L A d + if ev d.site (outcome L g e) then 1 else 0 := by
  obtain ⟨hs, hit⟩ := next_eq hn
  have h1 : checkLOne A ev valid d.site (outcome L g e) (cond L g d) = true := by
    simp only [checkL, List.all_eq_true] at hc
    exact hc _ (mem_allSites _) _ (by cases outcome L g e <;> simp) _
      (by cases cond L g d <;> simp)
  have htr := hi.trip
  simp only [checkLOne, hv, Bool.not_true, Bool.false_or] at h1
  unfold TripOk at htr
  unfold cntL
  rw [hs]
  generalize sStep d.site (outcome L g e) (cond L g d) = r at h1 hit
  generalize (if ev d.site (outcome L g e) = true then 1 else 0) = ee at h1 ⊢
  obtain ⟨s', u⟩ := r
  obtain ⟨site, i, t, base⟩ := d
  obtain ⟨site', i', t', base'⟩ := d'
  simp only at hit hpre htr ⊢
  cases u <;> simp only [Upd.apply, Prod.mk.injEq] at hit <;> obtain ⟨rfl, rfl⟩ := hit <;>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
  · obtain ⟨hA, hl | hr⟩ := h1
    · rw [hl]; omega
    · rw [hr] at htr; simp only at htr; subst htr; simp; omega
  · obtain ⟨⟨hA, hl⟩, hl'⟩ := h1
    rw [hl, hl']; simp only [Nat.mul_one]; omega
  · obtain ⟨⟨⟨hA, hl⟩, hr⟩, hl'⟩ := h1
    rw [hr] at htr; simp only at htr
    rw [hl, hl']
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_add]
    omega
  · obtain ⟨⟨⟨hA, hl'⟩, hl⟩, hp⟩ := h1
    rw [hpre hp, hl, hl']; simp; omega

/-! ### The sites of each count -/

/-- Every step is followed. -/
@[expose] def allValid (_ : Site) (_ : Bool) : Bool := true

/-- The steps of the elected lane: an election that returned the lane, and none of the
other lanes' polls inside a PV block. -/
@[expose] def leadValid (s : Site) (x : Bool) : Bool :=
  match s with
  | .elM _ | .elC _ => x
  | .p2Wait _ false => false
  | _ => true

/-- A successful poll at a site of the given kind. -/
@[expose] def qEv (k : Fin 2) (s : Site) (x : Bool) : Bool :=
  x && match s with
  | .qWait k' => decide (k' = k)
  | _ => false

@[expose] def kvEv (s : Site) (x : Bool) : Bool :=
  x && match s with
  | .kvWait _ => true
  | _ => false

@[expose] def pEv (k : Fin 2) (s : Site) (x : Bool) : Bool :=
  x && match s with
  | .pWait k' => decide (k'.val % 2 = k.val)
  | _ => false

@[expose] def p2Ev (k : Fin 2) (s : Site) (x : Bool) : Bool :=
  x && match s with
  | .p2Wait k' _ => decide (k'.val % 2 = k.val)
  | _ => false

@[expose] def deallocEv (s : Site) (x : Bool) : Bool :=
  x && match s with | .waitDealloc => true | _ => false

@[expose] def handoffEv (s : Site) (_ : Bool) : Bool :=
  match s with | .arrivePeer => true | _ => false

/-- The class of commit `c`'s barrier: S-full 0/1, KV-empty, Q-empty 0/1, O-full 0/1. -/
@[expose] def cKind : Fin 12 → Nat
  | 0 | 3 => 0 | 1 | 5 => 1 | 2 | 4 | 6 | 11 => 2 | 7 => 3 | 8 => 4 | 9 => 5 | 10 => 6

/-- A commit of the given class. -/
@[expose] def cEv (j : Nat) (s : Site) (_ : Bool) : Bool :=
  match s with
  | .commit c => decide (cKind c = j)
  | _ => false

@[expose] def mmaEv (s : Site) (_ : Bool) : Bool := s.isMma

theorem check_q : ∀ k : Fin 2, check (qA k) 0 1 (qEv k) allValid = true := by decide +kernel
theorem check_kv : check kvA 2 0 kvEv allValid = true := by decide +kernel
theorem check_p : ∀ k : Fin 2, check (pA k) 1 0 (pEv k) allValid = true := by decide +kernel
theorem check_p2 : ∀ k : Fin 2, check (p2A k) 1 0 (p2Ev k) allValid = true := by
  decide +kernel
theorem check_dealloc : check deallocA 0 0 deallocEv allValid = true := by decide +kernel
theorem check_handoff : check handoffA 0 0 handoffEv allValid = true := by decide +kernel
theorem check_s : ∀ k : Fin 2, check (sA k) 1 0 (cEv k.val) leadValid = true := by
  decide +kernel
theorem check_rel : check relA 2 0 (cEv 2) leadValid = true := by decide +kernel
theorem check_qe : ∀ k : Fin 2, check (qeA k) 0 1 (cEv (3 + k.val)) leadValid = true := by
  decide +kernel
theorem check_of : ∀ k : Fin 2, check (ofA k) 0 1 (cEv (5 + k.val)) leadValid = true := by
  decide +kernel
theorem check_mma : check mmaA 32 0 mmaEv leadValid = true := by decide +kernel

/-- The paired Tensor Memory operations, the events on barrier 2 and the commits. -/
@[expose] def tmemEv (s : Site) (_ : Bool) : Bool :=
  match s with | .alloc | .relinquish | .dealloc => true | _ => false

@[expose] def bar2Ev (s : Site) (_ : Bool) : Bool :=
  match s with | .bar0 | .bar1 => true | _ => false

@[expose] def comEv (s : Site) (_ : Bool) : Bool :=
  match s with
  | .commit _ => true
  | _ => false

theorem check_tmem : check tmemA 0 0 tmemEv allValid = true := by decide +kernel
theorem check_bar2 : check bar2A 0 0 bar2Ev allValid = true := by decide +kernel
theorem check_com : check comA 4 4 comEv leadValid = true := by decide +kernel

/-- A successful poll at the position of poll site `s0`. -/
@[expose] def pollEv (s0 s : Site) (x : Bool) : Bool := x && s.isPoll && decide (s.pc = s0.pc)

/-- A count formula without per-item or per-trip terms is its site term. -/
theorem cnt_zero (L : Launch) (A : Site → Nat) (d : D) : cnt L A 0 0 d = A d.site := by
  simp [cnt]

/-! ### Site facts along the steps -/

@[expose] def Site.isElect : Site → Bool
  | .elM _ | .elC _ => true
  | _ => false

@[expose] def Site.p2Other : Site → Bool
  | .p2Wait _ false => true
  | _ => false

/-- The elections. -/
theorem check_elect : check elA 8 4 (fun s _ => s.isElect) allValid = true := by decide +kernel

/-- The sites before the item loop are entered only from such sites, keeping the item. -/
theorem check_pre : allSites.all (fun s => [false, true].all fun x => [false, true].all fun y =>
    (sStep s x y).1.phase != 0 || (s.phase == 0 && (sStep s x y).2 == .keep)) = true := by
  decide +kernel

/-- The elected lane's steps reach no other lane's poll. -/
theorem check_lead : allSites.all (fun s => [false, true].all fun x => [false, true].all fun y =>
    !leadValid s x || !(sStep s x y).1.p2Other) = true := by
  decide +kernel

/-- The other lanes' steps reach no elected lane's site. -/
theorem check_nonLead : allSites.all (fun s => [false, true].all fun x =>
    [false, true].all fun y => s.lead || (s.isElect && x) || !(sStep s x y).1.lead) = true := by
  decide +kernel

/-- The end is entered only from the end, from the start when the leader CTA has no item, or
from the last commit when the cluster has no next item. -/
theorem check_done : allSites.all (fun s => [false, true].all fun x => [false, true].all fun y =>
    (sStep s x y).1.phase != 2 || (s.phase == 2 && (sStep s x y).2 == .keep) ||
      (!y && (((match s with | .shflQ => true | _ => false) && (sStep s x y).2 == .reset) ||
        ((match s with | .elC 11 | .commit 11 => true | _ => false) &&
          (sStep s x y).2 == .item)))) = true := by
  decide +kernel

/-- The warp's start is passed in order: the address store only from the allocation of lane 0,
`bar.sync 2` from the store or from the allocation of another lane, past the read-back only from
it. -/
theorem check_start : allSites.all (fun s => [false, true].all fun x =>
    [false, true].all fun y =>
      (!(match (sStep s x y).1 with | .allocWrite => true | _ => false) ||
        ((match s with | .alloc => true | _ => false) && y)) &&
      (!decide (3 ≤ (sStep s x y).1.start) || decide (3 ≤ s.start) ||
        (match s with | .allocWrite => true | _ => false) ||
        ((match s with | .alloc => true | _ => false) && !y)) &&
      (!decide (5 ≤ (sStep s x y).1.start) || decide (5 ≤ s.start) ||
        (match s with | .ldBase => true | _ => false))) = true := by
  decide +kernel

/-- A commit site is entered only from its election, by the elected lane. -/
theorem check_commitElect : allSites.all (fun s => [false, true].all fun x =>
    [false, true].all fun y => (List.finRange 12).all fun c =>
      !(match (sStep s x y).1 with | .commit c' => decide (c' = c) | _ => false) ||
        ((match s with | .elC c' => decide (c' = c) | _ => false) && x)) = true := by
  decide +kernel

theorem check_pollsLoop : allSites.all (fun s0 => !(s0.isPoll && region s0 == 2) ||
    checkL (fun s => s.inTrip s0.ord) (pollEv s0) allValid) = true := by
  decide +kernel

theorem check_pollsItem : allSites.all (fun s0 =>
    !(s0.isPoll && region s0 != 2 && !(match s0 with | .waitDealloc => true | _ => false)) ||
    check (fun s => s.after s0.ord) 0 1 (pollEv s0) allValid) = true := by
  decide +kernel

theorem check_pollsDealloc : check deallocA 0 0 (pollEv .waitDealloc) allValid = true := by
  decide +kernel

theorem all_of {p : Site → Bool → Bool → Bool}
    (h : allSites.all (fun s => [false, true].all fun x => [false, true].all fun y => p s x y) =
      true) (s : Site) (x y : Bool) : p s x y = true := by
  simp only [List.all_eq_true] at h
  exact h s (mem_allSites s) x (by cases x <;> simp) y (by cases y <;> simp)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

-- ===== from MmaCountsEv =====
/-! # The counted events of a site

Each count of `Counts` moves on a site's event exactly as its site predicate (`qEv`, `kvEv`,
`cEv`, …) of the event's outcome says: the polls by the site's poll barrier (`okPoll_ev`), the
commits by its commit barrier (`commitsTo_ev`), the MMAs at the MMA sites (`isMma_eq`). The
KV ring's slot is the count of ring uses so far, modulo six (`kv_cnt`, `rel_cnt`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {g : Nat} {d : D} {e : Event}

/-- At a poll the outcome is the poll's. -/
theorem outcome_wait {l : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : e.kind = .wait l p ok acq sc) : outcome L g e = ok := by
  simp [outcome, waitOk, electLead, h]

/-- Opens the event of a poll site and closes the outcome. -/
macro "ev_cases" hev:ident : tactic => `(tactic| (
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at $hev:ident <;>
    simp only [pollBar, qEv, kvEv, pEv, p2Ev, deallocEv, Bool.and_false, decide_false,
      reduceCtorEq, Bool.false_and]
  all_goals first
    | (simp; done)
    | (obtain ⟨ok, acq, sc, h⟩ := $hev:ident
       simp [outcome_wait h, waitOk_of h, stOf, Fin.ext_iff])))

theorem okPoll_q (hev : Ev L g d e) (k : Fin 2) :
    okPoll (bar L g (.qFull k)) e = qEv k d.site (outcome L g e) := by
  rw [okPoll_ev hev]
  ev_cases hev

theorem okPoll_p (hev : Ev L g d e) (k : Fin 2) :
    okPoll (bar L g (.pReady k)) e = pEv k d.site (outcome L g e) := by
  rw [okPoll_ev hev]
  ev_cases hev

theorem okPoll_p2 (hev : Ev L g d e) (k : Fin 2) :
    okPoll (bar L g (.pReady2 k)) e = p2Ev k d.site (outcome L g e) := by
  rw [okPoll_ev hev]
  ev_cases hev

theorem okPoll_dealloc (hev : Ev L g d e) :
    okPoll (bar L g .dealloc) e = deallocEv d.site (outcome L g e) := by
  rw [okPoll_ev hev]
  ev_cases hev

/-- The ring use counted at KV poll `k` is the use it polls. -/
theorem kv_cnt (k : Fin 4) (i t : Nat) (b : Value) :
    cnt L kvA 2 0 ⟨.kvWait k, i, t, b⟩ = kvUse L i (kvU k t) := by
  fin_cases k <;>
    simp [cnt, kvA, Site.after, Site.inTrip, Site.loop, Site.ord, kvOrd, kvU, kvUse, kvBase] <;>
    ring

/-- The ring use a KV-empty commit releases. -/
@[expose] def relU (c : Fin 12) (t : Nat) : Nat :=
  if c = 2 then 0 else if c = 6 then 2 + 2 * t else 1 + 2 * t

theorem rel_cnt (c : Fin 12) (hc : cKind c = 2) (i t : Nat) (b : Value) :
    cnt L relA 2 0 ⟨.commit c, i, t, b⟩ = kvUse L i (relU c t) := by
  fin_cases c <;> simp [cKind] at hc <;>
    simp [cnt, relA, Site.after, Site.inTrip, Site.loop, Site.ord, elCOrd, relU, kvUse,
      kvBase] <;> ring

theorem okPoll_kv (hev : Ev L g d e) (s : Fin 6) :
    okPoll (bar L g (.kvFull s)) e =
      (kvEv d.site (outcome L g e) && decide (cnt L kvA 2 0 d % 6 = s.val)) := by
  rw [okPoll_ev hev]
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;>
    simp only [pollBar, kvEv, Bool.and_false, Bool.false_and, reduceCtorEq, decide_false]
  case kvWait k =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    rw [kv_cnt]
    simp [outcome_wait h, waitOk_of h, slotOf, kvSlot, Fin.ext_iff]
  all_goals simp

theorem cBar_class (L : Launch) (d : D) (c : Fin 12) :
    (∀ k : Fin 2, cBar L d c = .sFull k ↔ cKind c = k.val) ∧
    (∀ k : Fin 2, cBar L d c = .qEmpty k ↔ cKind c = 3 + k.val) ∧
    (∀ k : Fin 2, cBar L d c = .oFull k ↔ cKind c = 5 + k.val) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> fin_cases c <;> fin_cases k <;>
    simp [cBar, cKind]

/-- The commits of a site to a barrier of a class. -/
theorem commitsTo_class (hev : Ev L g d e) (j : Nat) (b : FBar)
    (hb : ∀ c : Fin 12, cBar L d c = b ↔ cKind c = j) :
    commitsTo (bar L g b) e = cEv j d.site (outcome L g e) := by
  rw [commitsTo_ev hev]
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [commitBar, cEv, reduceCtorEq, decide_false]
  case commit c => simp [hb c]

theorem commitsTo_kv (hev : Ev L g d e) (s : Fin 6) :
    commitsTo (bar L g (.kvEmpty s)) e =
      (cEv 2 d.site (outcome L g e) && decide (cnt L relA 2 0 d % 6 = s.val)) := by
  rw [commitsTo_ev hev]
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [commitBar, cEv, reduceCtorEq, decide_false, Bool.false_and]
  case commit c =>
    by_cases hc : cKind c = 2
    · rw [rel_cnt c hc]
      fin_cases c <;> simp [cKind] at hc <;>
        simp [cBar, cKind, relU, slotOf, kvSlot, Fin.ext_iff]
    · have : ∀ s', cBar L ⟨.commit c, i, t, base⟩ c ≠ .kvEmpty s' := by
        fin_cases c <;> simp [cKind] at hc <;> simp [cBar]
      simp [this, hc]

theorem isMma_eq (hev : Ev L g d e) :
    isMma e = mmaEv d.site (outcome L g e) := by
  simp only [mmaEv]
  cases h : d.site.isMma
  · exact isMma_ev hev h
  · exact isMma_ev_mma hev h

theorem arrivesOn_handoff (hev : Ev L g d e) :
    arrivesOn (FBar.loc L (peer L g) .dealloc) e = handoffEv d.site (outcome L g e) := by
  rw [arrivesOn_ev hev]
  cases d.site <;> simp [handoffEv]

/-- The commits of a site's event: at the commit sites. -/
theorem isTcCommit_ev (hev : Ev L g d e) : isTcCommit e = comEv d.site (outcome L g e) := by
  have hq : ¬ ObjectKind e.kind → isTcCommit e = false := fun h => by
    unfold isTcCommit
    split
    · rename_i sp hk
      exact absurd (by rw [hk]; trivial) h
    · rfl
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;> simp only [comEv]
  case commit c => simp [isTcCommit, hev]
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    simp [isTcCommit, h]
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    simp [isTcCommit, h]
  case mma b j => exact hq (notObject_of_mma hev)
  all_goals exact hq hev.1

/-- The successful polls at a position of a site's event: at a poll site of that position. -/
theorem okPollAt_ev (hev : Ev L g d e) (hpc : e.pc = d.site.pc) (s0 : Site) :
    okPollAt s0.pc e = pollEv s0 d.site (outcome L g e) := by
  obtain ⟨epc, ek⟩ := e
  simp only at hpc
  subst hpc
  have hq : ¬ ObjectKind ek → okPollAt s0.pc ⟨d.site.pc, ek⟩ = false := fun h => by
    unfold okPollAt
    split
    · rename_i heq
      simp only [Event.mk.injEq] at heq
      exact absurd (by rw [heq.2]; trivial) h
    · rfl
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Ev] at hev <;> simp only [pollEv, Site.isPoll, Bool.and_false,
    Bool.false_and]
  case qWait k | kvWait k | pWait k | p2Wait k _ | waitDealloc =>
    obtain ⟨ok, acq, sc, h⟩ := hev
    subst h
    cases ok <;> simp [okPollAt, outcome, waitOk, electLead]
    exact Bool.eq_iff_iff.mpr (by simp)
  case arrivePeer =>
    obtain ⟨rel, sc, h⟩ := hev
    subst h
    rfl
  case commit c =>
    subst hev
    rfl
  case mma b j => exact hq (notObject_of_mma hev)
  all_goals exact hq hev.1

/-- The ring uses `U < N + 1` of a slot. -/
theorem slots_succ (N : Nat) (s : Fin 6) :
    slots (N + 1) s = slots N s + if N % 6 = s.val then 1 else 0 := by
  have := s.isLt
  simp only [slots]
  split_ifs <;> omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

-- ===== from MmaFullCommitElect =====
/-! # The MMA warp's elections use the full member mask

Every election site of the MMA warp (`elM`, `elC`) is an `elect.sync` with the immediate member
mask `-1` (`elect_ops`). So the event of an election site whose outcome is the thread's lane is
an election with the member mask `0xffffffff` that returned the thread's lane
(`elect_lead_event`). The run invariant records such an election before every site of the
elected lane (`Counts.elected`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {g : Nat}

/-- The election sites. -/
@[expose] def electSites : List Site := (List.finRange 8).map .elM ++ (List.finRange 12).map .elC

theorem mem_electSites {s : Site} (h : s.isElect = true) : s ∈ electSites := by
  cases s <;> simp_all [Site.isElect, electSites]

/-- An `elect.sync` with a destination predicate and the immediate member mask `-1`. -/
@[expose] def fullElect : Op → Bool
  | .warp ⟨.elect, _, [_, some _], [], some (.imm m)⟩ => m == -1
  | _ => false

/-- Every election site is an `elect.sync` with the immediate member mask `-1`. -/
theorem elect_ops : ∀ s ∈ electSites,
    ((kernel.code[s.pc]?).map fun ins => fullElect ins.op) = some true := by
  decide +kernel

/-- **An election that returned the thread's lane** at an election site is an election with
the full member mask. -/
theorem elect_lead_event {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hs : d.site.isElect = true) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) (ho : outcome L g e = true) :
    ∃ inst, e.kind = .elect 4294967295 inst (laneOf L g) := by
  have h := elect_ops _ (mem_electSites hs)
  rw [hc] at h
  simp only [Option.map_some, Option.some.injEq] at h
  obtain ⟨gd, op⟩ := ins
  simp only at h hf
  unfold fullElect at h
  split at h
  · rename_i ty dst p m
    obtain rfl : m = -1 := by simpa using h
    rcases fires_elect_mask (bits := truncBits 32 (BitVec.ofInt 64 (-1))) rfl hf with
      ⟨inst, leader, rfl⟩ | ⟨f, rfl⟩
    · simp only [outcome, waitOk, electLead, Bool.false_or, decide_eq_true_eq] at ho
      exact ⟨inst, by rw [ho]; rfl⟩
    · simp [outcome, waitOk, electLead] at ho
  · cases h

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

-- ===== from MmaCountsSite (rewritten over the V5 `AtD`) =====
/-! # The start and end events of the MMA warp

The events of the sites that `Ev` leaves as "no object, no MMA", read off their instructions
(`Cert.Shard*`) and the state's registers (`AtD`), for a continuing event (one with a successor
state):

* the paired Tensor Memory operations are the allocation (`alloc_site`: 512 columns into the base
  word of the thread's CTA), the relinquishment and the deallocation (`dealloc_site`: of the
  column the carried address holds), and no other site makes one (`tmemOp_site`);
* the events on barrier 2 are the two `bar.sync 2, 416` (`bar2_site`);
* the allocation's address store writes the base word (`allocWrite_site`), the read-back reads
  it (`ldBase_site`), and no other site writes (`write_site`) or, before the read-back, reads
  (`read_site`);
* only the exit site exits (`exit_site`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {ins : Instr}
  {e : Event} {o : Option TState}

/-! ### The instructions of the sites -/

/-- The sites of the paired Tensor Memory instruction, of the two `bar.sync 2`, of the
allocation (whose second event stores), of `ret`. -/
@[expose] def Site.res : Site → Bool
  | .alloc | .allocWrite | .relinquish | .dealloc => true
  | _ => false

@[expose] def Site.isBar2 : Site → Bool
  | .bar0 | .bar1 => true
  | _ => false

@[expose] def Site.isAlloc : Site → Bool
  | .alloc | .allocWrite => true
  | _ => false

@[expose] def Site.isExit : Site → Bool
  | .exit => true
  | _ => false

/-- Whether an instruction is `ret` or `exit`. -/
@[expose] def retOp : Op → Bool
  | .ret | .exit => true
  | _ => false

/-- The instructions of every site but those `p` selects make `f` false. -/
@[expose] def OpsOff (p : Site → Bool) (f : Op → Bool) : Prop :=
  allSites.all (fun s => p s ||
    decide ((kernel.code[s.pc]?).map (fun ins => f ins.op) = some false))
    = true

theorem tmem_ops : OpsOff Site.res tmemOp := by
  unfold OpsOff
  decide +kernel

theorem bar_ops : OpsOff Site.isBar2 barOp := by
  unfold OpsOff
  decide +kernel

theorem write_ops : OpsOff Site.isAlloc writeOp := by
  unfold OpsOff
  decide +kernel

theorem ret_ops : OpsOff Site.isExit retOp := by
  unfold OpsOff
  decide +kernel

theorem OpsOff.op {p : Site → Bool} {f : Op → Bool} (h : OpsOff p f) {s : Site}
    (hp : p s = false) (hc : kernel.code[s.pc]? = some ins) : f ins.op = false := by
  unfold OpsOff at h
  have h := List.all_eq_true.mp h s (mem_allSites s)
  rw [hp, Bool.false_or, hc] at h
  simpa using h

/-- An `elect.sync` instruction. -/
@[expose] def electOp' : Op → Bool
  | .warp ⟨.elect, _, _, _, _⟩ => true
  | _ => false

theorem electSite_ops : OpsOff Site.isElect electOp' := by
  unfold OpsOff
  decide +kernel

/-- A continuing event is no undefined behaviour. -/
theorem notUb_of_some {pc : Nat} {m : Tmpl} (hf : Fires pc m e (some u)) : ∀ f, e.kind ≠ .ub f := by
  intro f hk
  cases m <;> simp only [Fires] at hf
  all_goals first
    | (obtain ⟨-, h⟩ := hf; cases h; done)
    | (obtain ⟨_, rfl, -⟩ := hf; cases hk)
    | (obtain ⟨_, _, rfl, -⟩ := hf; cases hk)
    | (obtain ⟨_, _, _, rfl, -⟩ := hf; cases hk)
    | (obtain ⟨rfl, -⟩ := hf; cases hk)

/-! ### Template facts (from the old `Flow.TmemOperands`, `Flow.LoadShared`) -/

/-- The allocation request names the address and the column count of its operands. -/
theorem fires_tcAlloc_at {A : List Assumption} {pc : Nat} {group : CtaGroup} {base : Nat}
    {off : Int} {nc : Opnd} {dst : Loc} {n : BitVec 64}
    (hd : effAddr L g t .shared base off = .ok dst)
    (hn : readBits L g t 32 nc = .ok n) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e (some u)) :
    e.kind = .tc (.resource group (some dst) (.alloc n.toNat)) := by
  simp only [eventTmpl, tcTmpl, hd, hn, hs, bind, Except.bind, pure, Except.pure] at hf
  split_ifs at hf
  all_goals simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
  all_goals first
    | (simp at hf; done)
    | (obtain ⟨rfl, -⟩ := hf
       rfl)

/-- The allocation's address store writes four bytes at the address of its operands. -/
theorem fires_tcAllocStore_at {A : List Assumption} {pc : Nat} {group : CtaGroup} {base : Nat}
    {off : Int} {nc : Opnd} {dst : Loc} (hd : effAddr L g t .shared base off = .ok dst)
    (hs : t.sub = 1) (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o)
    (hne : ∀ f, e.kind ≠ .ub f) :
    ∃ a bs, e.kind = .wr a bs ∧ a.loc = dst ∧ a.size = 4 ∧ bs.length = 4 := by
  simp only [eventTmpl, tcTmpl, hd, hs, bind, Except.bind, pure, Except.pure] at hf
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp only [hn] at hf
    split_ifs at hf <;> simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf <;>
      exact absurd (congrArg Event.kind hf.1) (hne _)
  | ok n =>
    simp only [hn] at hf
    split_ifs at hf
    all_goals simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
    all_goals first
      | contradiction
      | exact absurd (congrArg Event.kind hf.1) (hne _)
      | (obtain ⟨col, -, rfl, -⟩ := hf
         refine ⟨{ loc := dst, size := 4 }, _, rfl, rfl, rfl, ?_⟩
         simp [Value.toBytes, Value.bytes])

/-- The deallocation frees the column and the count of its operands. -/
theorem fires_tcDealloc_at {A : List Assumption} {pc : Nat} {group : CtaGroup} {ta nc : Opnd}
    {a n : BitVec 64} (ha : readBits L g t 32 ta = .ok a) (hn : readBits L g t 32 nc = .ok n)
    (hf : Fires pc (eventTmpl A L g t (.tcDealloc group ta nc)) e o)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    grp = group ∧ dst = none ∧ act = .dealloc a.toNat n.toNat := by
  simp only [eventTmpl, tcTmpl, ha, hn, bind, Except.bind, pure, Except.pure] at hf
  obtain ⟨epc, ek⟩ := e
  simp only at hk
  subst hk
  split_ifs at hf
  all_goals simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
  all_goals first
    | (simp at hf; done)
    | (simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hf
       obtain ⟨⟨-, rfl, rfl, rfl⟩, -⟩ := hf
       exact ⟨rfl, rfl, rfl⟩)

/-- A continuing event of a deallocation is its operation. -/
theorem fires_tcDealloc_some {A : List Assumption} {pc : Nat} {group : CtaGroup} {ta nc : Opnd}
    (hf : Fires pc (eventTmpl A L g t (.tcDealloc group ta nc)) e (some u)) :
    ∃ dst act, e.kind = .tc (.resource group dst act) := by
  rcases fires_tmemTmpl tmemTmpl_dealloc hf with ⟨f, rfl⟩ | ⟨dst, act, rfl⟩
  · exfalso
    cases h : eventTmpl A L g t (.tcDealloc group ta nc) <;> rw [h] at hf <;>
      simp only [Fires] at hf <;> simp_all
  · exact ⟨dst, act, rfl⟩

/-- A continuing event of a permit relinquishment is its operation. -/
theorem fires_tcRelinquish_some {A : List Assumption} {pc : Nat} {group : CtaGroup}
    (hf : Fires pc (eventTmpl A L g t (.tcRelinquish group)) e (some u)) :
    e.kind = .tc (.resource group none .relinquish) := by
  rcases fires_tmemTmpl tmemTmpl_relinquish hf with ⟨f, rfl⟩ | ⟨dst, act, rfl⟩
  · exfalso
    cases h : eventTmpl A L g t (.tcRelinquish group) <;> rw [h] at hf <;>
      simp only [Fires] at hf <;> simp_all
  · obtain ⟨-, rfl, rfl⟩ := fires_tcRelinquish_resource hf rfl
    rfl

/-- A `bar.sync id, n` with immediate operands, a count other than zero and the block size, fires
the arrival on `id` with count `n`. -/
theorem fires_barSyncN_imm {A : List Assumption} {pc id n : Nat} {al : Bool} (hid : id < 16)
    (hn : n < 2 ^ 32) (hn32 : n % 32 = 0) (hn0 : n ≠ 0) (hnb : n ≠ L.block)
    (hf : Fires pc (eventTmpl A L g t (.barSyncN (.imm id) (.imm n) al)) e o) :
    e = ⟨pc, .bar id (some n) .sync⟩ := by
  have himm : ∀ x : Nat, x < 2 ^ 32 →
      readBits L g t 32 (Opnd.imm (x : Int)) = .ok (BitVec.ofNat 64 x) := by
    intro x hx
    simp only [readBits, truncBits]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    omega
  simp only [eventTmpl, barTmpl, himm id (by omega), himm n hn, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show id < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show ¬ 16 ≤ id by omega, ↓reduceIte, hn32, hn0, hnb, or_self] at hf
  exact hf.1

/-- A 32-bit shared load at `a + off` reads there and continues with the bytes it read. -/
theorem fires_ld_shared {A : List Assumption} {pc d base a off : Nat} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        addr := ⟨.reg base 32, (off : Int)⟩, dsts := [some d] })) e (some u)) :
    ∃ ac bs, e = ⟨pc, .rd ac bs⟩ ∧ ac.loc = ⟨.shared, g / L.block, a + off⟩ ∧
      u = afterLoad t [d] bs := by
  rw [eventTmpl, memTmpl_load (sp := .shared) (base := base) (w := 32) (by cases ik <;> rfl) rfl
    rfl rfl rfl] at hf
  simp only [MemAccess.regs, DType.width, loadTmpl,
    effAddr_shared_off hr ha, bind, Except.bind, elemAcc, hs] at hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw, Fires] at hf; done)
    | (exfalso; simp_all; done)
    | (obtain ⟨bs, -, rfl, hu⟩ := hf
       exact ⟨_, bs, rfl, by simp [Loc.at], Option.some.inj hu⟩)

/-- A 32-bit shared load at `a + off` reads four bytes. -/
theorem fires_ld_shared_size {A : List Assumption} {pc d base a off : Nat} {ik : IType}
    (hr : t.regs base = some (b32 a)) (ha : a + off < 2 ^ 32) (hs : t.sub = 0)
    (hf : Fires pc (eventTmpl A L g t (.mem
      { kind := .load, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
        addr := ⟨.reg base 32, (off : Int)⟩, dsts := [some d] })) e (some u)) :
    ∀ ac bs, e.kind = .rd ac bs → ac.size = 4 := by
  intro ac bs hk
  rw [eventTmpl, memTmpl_load (sp := .shared) (base := base) (w := 32) (by cases ik <;> rfl) rfl
    rfl rfl rfl] at hf
  simp only [MemAccess.regs, DType.width, loadTmpl,
    effAddr_shared_off hr ha, bind, Except.bind, elemAcc, hs] at hf
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  split_ifs at hf
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw, Fires] at hf; done)
    | (exfalso; simp_all; done)
    | (obtain ⟨bs', -, rfl, -⟩ := hf
       simp only [Kind.rd.injEq] at hk
       rw [← hk.1])

/-! ### The registers of the start and end sites -/

theorem smem_reg (h : AtD L g d t) : t.regs 337 = some (b32 L.sharedBase) := by
  simpa [Prologue.sb] using (atD_base h).smem

/-! ### The events -/

/-- **The allocation** requests 512 columns into the base word of the thread's CTA. -/
theorem alloc_site (hpre : Pre P L mem0) (hd : d.site = .alloc) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) :
    e.kind = .tc (.resource .two (some (baseAt L g)) (.alloc 512)) := by
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hd hc hf h ⊢
  subst hd
  have hb := sb_bounds hpre
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_tc_0)
  have hn : t.regs 861 = some (b32 512) :=
    RegsHold.mem (atD_regs h) (by simp [regTbl, rCols])
  have he := fires_tcAlloc_at (effAddr_shared_off (k := 328) (smem_reg h) (by omega))
    (readBits_b32 hn (by norm_num)) (atD_sub h) hf
  rw [he]
  simp [baseAt]

/-- **The address store** writes the four bytes of the base word of the thread's CTA. -/
theorem allocWrite_site (hpre : Pre P L mem0) (hd : d.site = .allocWrite) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ a bs, e.kind = .wr a bs ∧ a.loc = baseAt L g ∧ a.size = 4 ∧ bs.length = 4 := by
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hd hc hf h ⊢
  subst hd
  have hb := sb_bounds hpre
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_tc_0)
  exact fires_tcAllocStore_at (effAddr_shared_off (k := 328) (smem_reg h) (by omega))
    (atD_sub h) hf (notUb_of_some hf)

/-- **The read-back** reads the four bytes of the base word of the thread's CTA. -/
theorem ldBase_site (hpre : Pre P L mem0) (hd : d.site = .ldBase) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = baseAt L g ∧ a.size = 4 := by
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hd hc hf h ⊢
  subst hd
  have hb := sb_bounds hpre
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_load_0)
  obtain ⟨ac, bs, rfl, hl, -⟩ := fires_ld_shared (off := 328) (smem_reg h) (by omega)
    (atD_sub h) hf
  exact ⟨ac, bs, rfl, hl, fires_ld_shared_size (off := 328) (smem_reg h) (by omega)
    (atD_sub h) hf ac bs rfl⟩

/-- **The deallocation** frees 512 columns at the column the carried address holds. -/
theorem dealloc_site (hd : d.site = .dealloc) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) :
    ∃ a, e.kind = .tc (.resource .two none (.dealloc a 512)) ∧
      ∀ col, d.base = b32 col → a = col % 2 ^ 32 := by
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hd hc hf h ⊢
  subst hd
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_tc_14)
  obtain ⟨dst, act, hk⟩ := fires_tcDealloc_some hf
  have hn : t.regs 960 = some (b32 512) :=
    RegsHold.mem (atD_regs h) (by simp [regTbl, rDeCols])
  obtain ⟨-, rfl, n, a, hn', rfl⟩ := fires_tcDealloc_resource hf hk
  rw [readBits_b32 hn (by norm_num)] at hn'
  obtain rfl := (Except.ok.inj hn').symm
  refine ⟨a, by rw [hk]; simp, fun col hcol => ?_⟩
  subst hcol
  have ha : t.regs 379 = some (b32 col) :=
    RegsHold.mem (atD_regs h) (by simp [regTbl, rBase])
  have hcol : readBits L g t 32 (.reg 379) = .ok (truncBits 32 (BitVec.ofNat 64 col)) := by
    simp [readBits, readReg, ha, b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨-, -, hact⟩ := fires_tcDealloc_at hcol (readBits_b32 hn (by norm_num)) hf hk
  simp only [Tmem.Request.dealloc.injEq] at hact
  rw [hact.1]
  simp [truncBits]
  omega

/-- **The paired Tensor Memory operations** are the allocation's, the relinquishment's and the
deallocation's. -/
theorem tmemOp_site (hpre : Pre P L mem0) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) :
    Tmem.Pair.isTmemOp e = tmemEv d.site (outcome L g e) := by
  have hoff : d.site.res = false → Tmem.Pair.isTmemOp e = false := fun hr => by
    have hop := tmem_ops.op hr hc
    unfold Tmem.Pair.isTmemOp
    split
    · rename_i grp dst act hk
      rw [fires_resource_op hf hk] at hop
      cases hop
    · rfl
  obtain ⟨site, i, tt, base⟩ := d
  cases site
  case alloc => rw [Tmem.Pair.isTmemOp, alloc_site hpre rfl h hc hf]; rfl
  case allocWrite =>
    obtain ⟨a, bs, hk, -⟩ := allocWrite_site hpre rfl h hc hf
    simp [Tmem.Pair.isTmemOp, hk, tmemEv]
  case relinquish =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_tc_13)
    rw [Tmem.Pair.isTmemOp, fires_tcRelinquish_some hf]
    rfl
  case dealloc =>
    obtain ⟨a, hk, -⟩ := dealloc_site rfl h hc hf
    simp [Tmem.Pair.isTmemOp, hk, tmemEv]
  all_goals rw [hoff rfl]; simp [tmemEv]

/-- **The events on barrier 2** are the two `bar.sync 2, 416`. -/
theorem bar2_site (hpre : Pre P L mem0) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) :
    Execution.isBarId 2 e = bar2Ev d.site (outcome L g e) ∧
      (Execution.isBarId 2 e = true → e.kind = .bar 2 (some 416) .sync) := by
  have hoff : d.site.isBar2 = false → Execution.isBarId 2 e = false := fun hr => by
    have hop := bar_ops.op hr hc
    unfold Execution.isBarId
    split
    · rename_i id' c m hk
      rw [fires_bar_op hf hk] at hop
      cases hop
    · rfl
  have hon : d.site.isBar2 = true → e.kind = .bar 2 (some 416) .sync := fun hr => by
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp only [Site.isBar2, Bool.false_eq_true] at hr
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_bar_2)
      rw [fires_barSyncN_imm (id := 2) (n := 416) (by omega) (by omega) (by omega) (by omega)
        (by rw [hpre.block]; omega) hf]
    · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_bar_3)
      rw [fires_barSyncN_imm (id := 2) (n := 416) (by omega) (by omega) (by omega) (by omega)
        (by rw [hpre.block]; omega) hf]
  cases hb : d.site.isBar2
  · rw [hoff hb]
    refine ⟨?_, fun h => by cases h⟩
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp_all [Site.isBar2, bar2Ev]
  · have hk := hon hb
    refine ⟨?_, fun _ => hk⟩
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp_all [Site.isBar2, bar2Ev, Execution.isBarId]

/-- **Only the allocation's address store writes.** -/
theorem write_site (hpre : Pre P L mem0) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) {a : Acc} {bs : List Byte}
    (hk : e.kind = .wr a bs) : d.site = .allocWrite := by
  cases ha : d.site.isAlloc
  · have hop := write_ops.op ha hc
    rw [fires_write_op hf hk] at hop
    cases hop
  · obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp only [Site.isAlloc, Bool.false_eq_true] at ha
    · rw [alloc_site hpre rfl h hc hf] at hk
      cases hk
    · rfl

/-- **Only the election sites elect.** -/
theorem notElect_site (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) (hs : d.site.isElect = false) :
    isElectE e = false := by
  unfold isElectE
  split
  · rename_i mask inst l hk
    obtain ⟨ty, dd, p, mk, hop, -⟩ := elect_op hf hk
    have h := electSite_ops.op hs hc
    rw [hop] at h
    cases h
  · rfl

/-- **Only the exit site exits.** -/
theorem exit_site (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) (hk : e.kind = .exit) :
    d.site = .exit := by
  cases hx : d.site.isExit
  · have hop := ret_ops.op hx hc
    rcases fires_exit_op hf hk with h | h <;> rw [h] at hop <;> cases hop
  · obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp_all [Site.isExit]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

-- ===== from MmaCountsStep =====
/-! # `Counts` along the MMA warp's run

`counts_init`: the invariant holds at the role's first state after a prologue without polls,
arrivals, commits or MMAs. `counts_step`: a step of the site machine keeps it (the `hs` premise
of `Code.run_inv`): each count moves by the site's event (`MmaCountsEv`) as its formula moves
along the step (`cnt_next`); the election conjuncts follow the election's outcome, and a step
into a site of the elected lane from another site is an election that returned the lane, with
the full member mask (`elect_lead_event`). The start and end conjuncts follow the site events
of `MmaCountsSite` and the site checks `check_start`, `check_done`; the carried address changes
only at the read-back (`next_base`, `next_ldBase`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section


variable {L : Launch} {g : Nat} {d d' : D} {e : Event} {pre : List Event}

/-- An election site continues only after an election. -/
theorem elect_of_next (hs : d.site.isElect = true) (hn : next L g d e = some (some d')) :
    ∃ mk inst ld, e.kind = .elect mk inst ld := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [Site.isElect, Bool.false_eq_true] at hs <;> simp only [next] at hn <;>
    split at hn <;> first | exact ⟨_, _, _, ‹_›⟩ | cases hn

theorem outcome_elect {mk inst ld : Nat} (h : e.kind = .elect mk inst ld) :
    outcome L g e = decide (laneOf L g = ld) := by
  simp [outcome, waitOk, electLead, h]

/-- The elected lane's step is one `leadValid` follows. -/
theorem lead_valid (hJ : ∀ k, d.site ≠ .p2Wait k false) (hL : ElectLead L g (pre ++ [e]))
    (hn : next L g d e = some (some d')) : leadValid d.site (outcome L g e) = true := by
  cases hs : d.site.isElect
  · obtain ⟨site, i, t, base⟩ := d
    cases site
    case p2Wait k ld =>
      cases ld
      · exact absurd rfl (hJ k)
      · rfl
    all_goals simp_all [Site.isElect, leadValid]
  · obtain ⟨mk, inst, ld, h⟩ := elect_of_next hs hn
    have hl := ((electLead_snoc_elect h).mp hL).2
    obtain ⟨site, i, t, base⟩ := d
    cases site <;> simp only [Site.isElect, Bool.false_eq_true] at hs <;>
      simp [leadValid, outcome_elect h, hl]

/-- The other lanes' elections return another lane. -/
theorem nonLead_outcome (hN : ElectNonLead L g (pre ++ [e]))
    (hn : next L g d e = some (some d')) : (d.site.isElect && outcome L g e) = false := by
  cases hs : d.site.isElect
  · rfl
  · obtain ⟨mk, inst, ld, h⟩ := elect_of_next hs hn
    have hl := ((electNonLead_snoc_elect h).mp hN).2
    simp [outcome_elect h, Ne.symm hl]

/-- A site that is no elected lane's commits nothing and fires no MMA. -/
theorem quiet_of_notLead (hev : Ev L g d e) (h : d.site.lead = false) :
    (∀ m, commitsTo m e = false) ∧ isMma e = false := by
  obtain ⟨site, i, t, base⟩ := d
  refine ⟨fun m => commitsTo_none hev ?_ m, isMma_ev hev ?_⟩ <;>
    cases site <;> simp_all [Site.lead, commitBar, Site.isMma]

/-- The odd CTA's sites commit nothing and fire no MMA. -/
theorem quiet_of_notItem (hev : Ev L g d e) (h : ¬ ItemSite d.site) :
    (∀ m, commitsTo m e = false) ∧ isMma e = false := by
  obtain ⟨site, i, t, base⟩ := d
  refine ⟨fun m => commitsTo_none hev ?_ m, isMma_ev hev ?_⟩ <;>
    cases site <;> simp_all [ItemSite, commitBar, Site.isMma]

theorem countP_snoc {p : Event → Bool} (es : List Event) (e : Event) :
    (es ++ [e]).countP p = es.countP p + if p e then 1 else 0 := by
  simp [List.countP_append]

theorem slots_step (N : Nat) (b : Bool) (s : Fin 6) :
    slots N s + (if (b && decide (N % 6 = s.val)) = true then 1 else 0) =
      slots (N + if b = true then 1 else 0) s := by
  cases b <;> simp [slots_succ]

/-- The carried address changes only at the read-back. -/
theorem next_base (hs : d.site ≠ .ldBase) (hn : next L g d e = some (some d')) :
    d'.base = d.base := by
  obtain ⟨site, i, t, base⟩ := d
  cases site <;> simp only [next] at hn
  case ldBase => exact absurd rfl hs
  case commit c =>
    obtain rfl := Option.some.inj (Option.some.inj hn)
    fin_cases c <;> simp [afterCommit] <;> split_ifs <;> rfl
  case elC c =>
    split at hn
    · split_ifs at hn
      · obtain rfl := Option.some.inj (Option.some.inj hn)
        rfl
      · obtain rfl := Option.some.inj (Option.some.inj hn)
        fin_cases c <;> simp [afterCommit] <;> split_ifs <;> rfl
    · cases hn
  all_goals repeat' split at hn
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try rfl)
  all_goals (try simp [firstItem]; split_ifs <;> rfl)

/-- At the read-back the carried address is the value its bytes rebuild. -/
theorem next_ldBase (hs : d.site = .ldBase) (hn : next L g d e = some (some d')) :
    ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok d'.base := by
  obtain ⟨site, i, t, base⟩ := d
  simp only at hs
  subst hs
  simp only [next] at hn
  split at hn
  · rename_i a bs hk
    split at hn
    · rename_i v hv
      obtain rfl := Option.some.inj (Option.some.inj hn)
      exact ⟨a, bs, hk, hv⟩
    · cases hn
  · cases hn

/-- One step of an MMA run keeps the run invariant. -/
theorem counts_step {P : Params} {mem0 : Mem0} {t : TState} {ins : Instr} {u : TState}
    (hpre : Pre P L mem0) (hJ : Counts L g d pre)
    (hat : AtD L g d t) (hi : Inv L g d) (hev : Ev L g d e)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u))
    (hn : next L g d e = some (some d')) : Counts L g d' (pre ++ [e]) := by
  have hP := hJ.pre
  refine
    { pre := fun h' => ?_
      qFull := fun k => ?_
      kvFull := fun s => ?_
      pReady := fun k => ?_
      pReady2 := fun k => ?_
      dealloc := ?_
      handoff := ?_
      sFull := fun hL k => ?_
      kvEmpty := fun hL s => ?_
      qEmpty := fun hL k => ?_
      oFull := fun hL k => ?_
      mmas := fun hL => ?_
      leadSite := fun hL k h' => ?_
      nonLead := fun hN => ?_
      odd := fun hr => ?_
      elected := fun h' => ?_
      tmem := ?_
      bar2 := ?_
      bar2Sync := fun x hx hb => ?_
      allocWrite := fun h' => ?_
      wrote := fun hl h' => ?_
      baseRead := fun h' => ?_
      done := fun h' hr => ?_
      commits := fun hL => ?_
      commitElect := fun c h' => ?_
      elects := ?_
      pollsAt := fun s0 hs0 => ?_ }
  · obtain ⟨hs, hit⟩ := next_eq hn
    have h := all_of check_pre d.site (outcome L g e) (cond L g d)
    rw [← hs] at h
    simp only [h', bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2] at hit
    simp only [Upd.apply, Prod.mk.injEq] at hit
    rw [hit.1]
    exact hP h.1
  · rw [okPolls_snoc, hJ.qFull k, okPoll_q hev, cnt_next (check_q k) hi hP hn rfl]
  · rw [okPolls_snoc, hJ.kvFull s, okPoll_kv hev, cnt_next check_kv hi hP hn rfl]
    exact slots_step _ _ s
  · rw [okPolls_snoc, hJ.pReady k, okPoll_p hev, cnt_next (check_p k) hi hP hn rfl]
  · rw [okPolls_snoc, hJ.pReady2 k, okPoll_p2 hev, cnt_next (check_p2 k) hi hP hn rfl]
  · have h := cnt_next (L := L) check_dealloc hi hP hn rfl
    simp only [cnt, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
    rw [okPolls_snoc, hJ.dealloc, okPoll_dealloc hev, h]
  · have h := cnt_next (L := L) check_handoff hi hP hn rfl
    simp only [cnt, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
    rw [arrivals_snoc, hJ.handoff, arrivesOn_handoff hev, h]
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    rw [countP_snoc, hJ.sFull hL.of_snoc k,
      commitsTo_class hev k.val _ fun c => (cBar_class L d c).1 k,
      cnt_next (check_s k) hi hP hn hv]
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    rw [countP_snoc, hJ.kvEmpty hL.of_snoc s, commitsTo_kv hev, cnt_next check_rel hi hP hn hv]
    exact slots_step _ _ s
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    rw [countP_snoc, hJ.qEmpty hL.of_snoc k,
      commitsTo_class hev (3 + k.val) _ fun c => (cBar_class L d c).2.1 k,
      cnt_next (check_qe k) hi hP hn hv]
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    rw [countP_snoc, hJ.oFull hL.of_snoc k,
      commitsTo_class hev (5 + k.val) _ fun c => (cBar_class L d c).2.2 k,
      cnt_next (check_of k) hi hP hn hv]
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    rw [countP_snoc, hJ.mmas hL.of_snoc, isMma_eq hev, cnt_next check_mma hi hP hn hv]
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    obtain ⟨hs, -⟩ := next_eq hn
    have h := all_of check_lead d.site (outcome L g e) (cond L g d)
    rw [← hs, h', hv] at h
    simp [Site.p2Other] at h
  · obtain ⟨hl, hc0, hm0⟩ := hJ.nonLead hN.of_snoc
    obtain ⟨hcq, hmq⟩ := quiet_of_notLead hev hl
    obtain ⟨hs, -⟩ := next_eq hn
    have h := all_of check_nonLead d.site (outcome L g e) (cond L g d)
    rw [← hs, hl, nonLead_outcome hN hn] at h
    simp only [Bool.false_or, Bool.not_eq_true'] at h
    refine ⟨h, fun m => ?_, ?_⟩
    · rw [countP_snoc, hc0 m, hcq m]
      rfl
    · rw [countP_snoc, hm0, hmq]
      rfl
  · obtain ⟨hc0, hm0⟩ := hJ.odd hr
    obtain ⟨hcq, hmq⟩ := quiet_of_notItem hev fun h => hr (hi.i h).2
    refine ⟨fun m => ?_, ?_⟩
    · rw [countP_snoc, hc0 m, hcq m]
      rfl
    · rw [countP_snoc, hm0, hmq]
      rfl
  · by_cases hl : d.site.lead = true
    · obtain ⟨e', hm, inst, hk⟩ := hJ.elected hl
      exact ⟨e', List.mem_append_left _ hm, inst, hk⟩
    · obtain ⟨hs, -⟩ := next_eq hn
      have h := all_of check_nonLead d.site (outcome L g e) (cond L g d)
      rw [← hs, h'] at h
      simp only [hl, Bool.false_or, Bool.not_true, Bool.or_false, Bool.and_eq_true] at h
      obtain ⟨inst, hk⟩ := elect_lead_event h.1 hc hf h.2
      exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), inst, hk⟩
  · have h := cnt_next (L := L) check_tmem hi hP hn rfl
    rw [cnt_zero, cnt_zero] at h
    have hJt := hJ.tmem
    unfold Tmem.Pair.tmemOps at hJt ⊢
    rw [countP_snoc, hJt, tmemOp_site hpre hat hc hf, h]
  · have h := cnt_next (L := L) check_bar2 hi hP hn rfl
    rw [cnt_zero, cnt_zero] at h
    rw [countP_snoc, hJ.bar2, (bar2_site hpre hc hf).1, h]
  · rcases List.mem_append.mp hx with hx | hx
    · exact hJ.bar2Sync x hx hb
    · rw [List.mem_singleton.mp hx] at hb ⊢
      exact (bar2_site hpre hc hf).2 hb
  · obtain ⟨hs, -⟩ := next_eq hn
    have h := all_of check_start d.site (outcome L g e) (cond L g d)
    rw [← hs, h'] at h
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨hda, hy⟩ := h.1.1
    have hda : d.site = .alloc := by cases hd : d.site <;> simp_all
    have hl : laneOf L g = 0 := by simpa [cond, hda] using hy
    refine ⟨hl, e, by simp, alloc_site hpre hda hat hc hf⟩
  · obtain ⟨hs, -⟩ := next_eq hn
    have h := all_of check_start d.site (outcome L g e) (cond L g d)
    rw [← hs] at h
    simp only [h', decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h.1.2 with (h3 | ha) | ⟨ha, hy⟩
    · obtain ⟨x, hx, hk⟩ := hJ.wrote hl h3
      exact ⟨x, List.mem_append_left _ hx, hk⟩
    · have ha : d.site = .allocWrite := by cases hd : d.site <;> simp_all
      obtain ⟨a, bs, hk, hloc, hsz, -⟩ := allocWrite_site hpre ha hat hc hf
      exact ⟨e, by simp, a, bs, hk, hloc, hsz⟩
    · have ha : d.site = .alloc := by cases hd : d.site <;> simp_all
      simp [cond, ha, hl] at hy
  · obtain ⟨hs, -⟩ := next_eq hn
    have h := all_of check_start d.site (outcome L g e) (cond L g d)
    rw [← hs] at h
    simp only [h', decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h.2 with h5 | hb
    · have hb : d.site ≠ .ldBase := fun hb => by rw [hb] at h5; simp [Site.start] at h5
      obtain ⟨x, hx, hk⟩ := hJ.baseRead h5
      rw [next_base hb hn]
      exact ⟨x, List.mem_append_left _ hx, hk⟩
    · have hb : d.site = .ldBase := by cases hd : d.site <;> simp_all
      obtain ⟨a, bs, hk, hloc, hsz⟩ := ldBase_site hpre hb hat hc hf
      obtain ⟨a', bs', hk', hv⟩ := next_ldBase hb hn
      rw [hk] at hk'
      obtain ⟨rfl, rfl⟩ := Kind.rd.inj hk'
      exact ⟨e, by simp, a, bs, hk, hloc, hsz, hv⟩
  · obtain ⟨hs, hit⟩ := next_eq hn
    have h := all_of check_done d.site (outcome L g e) (cond L g d)
    rw [← hs, h'] at h
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨hp, hk⟩ | ⟨hy, ⟨hq, hk⟩ | ⟨hq, hk⟩⟩
    · rw [hk] at hit
      simp only [Upd.apply, Prod.mk.injEq] at hit
      rw [hit.1]
      exact hJ.done hp hr
    · rw [hk] at hit
      simp only [Upd.apply, Prod.mk.injEq] at hit
      rw [hit.1]
      have hq : d.site = .shflQ := by cases hd : d.site <;> simp_all
      simp only [cond, hq, decide_eq_false_iff_not, not_and, not_lt] at hy
      exact hy hr
    · rw [hk] at hit
      simp only [Upd.apply, Prod.mk.injEq] at hit
      rw [hit.1]
      have hq : d.site = .elC 11 ∨ d.site = .commit 11 := by
        cases hd : d.site
        all_goals try (rename_i c; fin_cases c <;> simp_all)
        all_goals simp_all
      have hy' : condC L g d 11 = false := by
        rcases hq with hq | hq <;> simpa [cond, hq] using hy
      simpa [condC] using hy'
  · have hv := lead_valid (hJ.leadSite hL.of_snoc) hL hn
    rw [countP_snoc, hJ.commits hL.of_snoc, isTcCommit_ev hev, cnt_next check_com hi hP hn hv]
  · obtain ⟨hs, -⟩ := next_eq hn
    have h := all_of check_commitElect d.site (outcome L g e) (cond L g d)
    rw [← hs, h'] at h
    simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
    have h := h c
    simp only [decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨hd, ho⟩ := h
    have hd : d.site = .elC c := by
      cases hs' : d.site <;> simp_all
    obtain ⟨inst, hk⟩ := elect_lead_event (by rw [hd]; rfl) hc hf ho
    exact ⟨e, inst, by simp, hk⟩
  · have hev' : isElectE e = d.site.isElect := by
      cases hs : d.site.isElect
      · exact notElect_site hc hf hs
      · obtain ⟨mk, inst, ld, hk⟩ := elect_of_next hs hn
        simp [isElectE, hk]
    rw [countP_snoc, hJ.elects, hev', cnt_next (L := L) check_elect hi hP hn rfl, Nat.add_assoc]
  · rw [countP_snoc, hJ.pollsAt s0 hs0, okPollAt_ev hev (fires_pc hf)]
    by_cases h1 : s0 = .waitDealloc
    · subst h1
      have h := cnt_next (L := L) check_pollsDealloc hi hP hn rfl
      simp only [cnt, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
      simp only [pollCnt, ite_true]
      exact h.symm
    by_cases h2 : region s0 = 2
    · have hck : checkL (fun s => s.inTrip s0.ord) (pollEv s0) allValid = true := by
        have h := List.all_eq_true.mp check_pollsLoop s0 (mem_allSites s0)
        simpa [hs0, h2] using h
      simp only [pollCnt, h1, h2, ite_true, ite_false]
      exact (cntL_next hck hi hP hn rfl).symm
    · have hck : check (fun s => s.after s0.ord) 0 1 (pollEv s0) allValid = true := by
        have h := List.all_eq_true.mp check_pollsItem s0 (mem_allSites s0)
        simpa [hs0, h1, h2] using h
      simp only [pollCnt, h1, h2, ite_false]
      exact (cnt_next hck hi hP hn rfl).symm

/-- The invariant at the role's first state, after a prologue `pre` without successful polls,
arrivals, commits or MMAs. -/
theorem counts_init (base : Value) (hp : ∀ m, okPolls m pre = 0)
    (ha : ∀ m, arrivals m pre = 0) (hcm : ∀ m, pre.countP (commitsTo m) = 0)
    (hm : pre.countP isMma = 0) (hr : Tmem.Pair.tmemOps pre = 0)
    (hb : pre.countP (Execution.isBarId 2) = 0) (hel : pre.countP isElectE = 1) :
    Counts L g ⟨.setMaxReg, 0, 0, base⟩ pre := by
  have hc : ∀ (A : Site → Nat) (m k : Nat), A .setMaxReg = 0 →
      cnt L A m k ⟨.setMaxReg, 0, 0, base⟩ = 0 := by
    intro A m k h
    simp [cnt, h]
  refine
    { pre := fun _ => rfl
      qFull := fun k => by rw [hp, hc _ _ _ (by simp [qA, Site.after, Site.ord])]
      kvFull := fun s => by
        rw [hp, hc _ _ _ (by simp [kvA, Site.after, Site.inTrip, Site.ord])]
        simp [slots]
        omega
      pReady := fun k => by rw [hp, hc _ _ _ (by simp [pA, Site.after, Site.inTrip, Site.ord])]
      pReady2 := fun k => by
        rw [hp, hc _ _ _ (by simp [p2A, Site.after, Site.inTrip, Site.ord])]
      dealloc := by rw [hp]; rfl
      handoff := by rw [ha]; rfl
      sFull := fun _ k => by
        rw [hcm, hc _ _ _ (by simp [sA, Site.after, Site.inTrip, Site.ord])]
      kvEmpty := fun _ s => by
        rw [hcm, hc _ _ _ (by simp [relA, Site.after, Site.inTrip, Site.ord])]
        simp [slots]
        omega
      qEmpty := fun _ k => by rw [hcm, hc _ _ _ (by simp [qeA, Site.after, Site.ord])]
      oFull := fun _ k => by rw [hcm, hc _ _ _ (by simp [ofA, Site.after, Site.ord])]
      mmas := fun _ => by
        rw [hm, hc _ _ _ (by simp [mmaA, Site.after, Site.inTrip, Site.ord, blockPos])]
      leadSite := fun _ k h => by cases h
      nonLead := fun _ => ⟨rfl, hcm, hm⟩
      odd := fun _ => ⟨hcm, hm⟩
      elected := fun h => by cases h
      tmem := hr
      bar2 := hb
      bar2Sync := fun x hx hx2 => absurd hb (List.countP_pos_iff.mpr ⟨x, hx, hx2⟩).ne'
      allocWrite := fun h => by cases h
      wrote := fun _ h => by simp [Site.start] at h
      baseRead := fun h => by simp [Site.start] at h
      done := fun h => by cases h
      commits := fun _ => by
        rw [hc _ _ _ (by simp [comA, sA, relA, qeA, ofA, Site.after, Site.inTrip, Site.ord])]
        refine List.countP_eq_zero.mpr fun x hx hk => ?_
        unfold isTcCommit at hk
        split at hk
        · rename_i sp hsp
          have := List.countP_pos_iff.mpr ⟨x, hx, (commitsTo_of_kind hsp (m := sp.mbar)).trans
            (by simp)⟩
          rw [hcm] at this
          exact absurd this (by decide)
        · cases hk
      commitElect := fun _ h => by cases h
      elects := by
        rw [hel, hc _ _ _ (by simp [elA, Site.after, Site.inTrip, Site.ord])]
      pollsAt := fun s0 _ => by
        have h0 : pollCnt L s0 ⟨.setMaxReg, 0, 0, base⟩ = 0 := by
          unfold pollCnt cntL
          split_ifs <;> simp [deallocA, cnt, Site.after, Site.inTrip, Site.loop, Site.ord]
        rw [h0]
        refine List.countP_eq_zero.mpr fun x hx hk => ?_
        unfold okPollAt at hk
        split at hk
        · rename_i pc' l p acq sc
          have := List.countP_pos_iff.mpr ⟨_, hx, (show okPoll l ⟨pc', .wait l p true acq sc⟩ =
            true by simp [okPoll, sourceWaitSuccess])⟩
          rw [show pre.countP (okPoll l) = okPolls l pre from rfl, hp] at this
          exact absurd this (by decide)
        · cases hk }

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

-- ===== from MmaFullCommit =====
/-! # The MMA warp's commits name barriers of its own CTA

A commit fired at a state of the MMA role is the event of the state's commit site (`commit_site`):
`tcgen05.commit` with the multicast mask 3 on a barrier of the thread's CTA (`cSpec`, from the
site's register facts, `MmaEvents.commit_event`). Its targets are the barrier at that address in
both CTAs of the pair, so a target that is barrier `b` of CTA `c` names `b` of the thread's own
CTA, and `c`'s pair leader is the thread's CTA, since commit sites are reached on the leader CTA
only (`Inv.i`). A commit site is a site of the elected lane, before which the run invariant
records a full-mask election that returned the thread's lane (`Counts.elected`).

**The premise** (`CommitRun`): every commit event is fired by a thread of warp 12 from a state of
the MMA role's machine that satisfies the role's run invariant (`Counts`) over the thread's events
before it and the role's state invariant (`Inv`), with the state's register facts, at the
instruction of its site. The composition of the thread machine provides it.

**The fields** (`commit_fbar`; `sFull_commit` and `oFull_commit` are the fields
`SFullFacts.s_commit` and `OFullFacts.o_commit`): a commit notifying barrier `b` of CTA `c` is a
thread's of warp 12 of `c`'s pair leader, after a full-mask election that returned its lane, and
names `b` of its own CTA. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The MMA role's run at the commits**: every commit event is fired by a thread of warp 12 from
a state of the MMA role with the role's run invariant over the thread's earlier events, the state
invariant and the state's register facts, at the instruction of the state's site. -/
@[expose] def CommitRun (L : Launch) (X : Execution) : Prop :=
  ∀ {g k pc : Nat} {sp : TcCommit.Spec}, X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩ →
    warpOf L g = 12 ∧ ∃ (d : D) (t : TState) (ins : Instr) (o : Option TState),
      Counts L g d ((X.tr g).take k) ∧ Inv L g d ∧ AtD L g d t ∧
      kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl asms L g t ins.op) ⟨pc, .tc (.commit sp)⟩ o

/-- **A commit at an MMA state is its commit site's**, with the site's specification. -/
theorem commit_site_ev {d : D} {e : Event} {sp : TcCommit.Spec} (hev : Ev L g d e)
    (hk : e.kind = .tc (.commit sp)) :
    ∃ c, d.site = .commit c ∧ sp = cSpec L g (bar L g (cBar L d c)) := by
  cases hcb : commitBar L d with
  | none =>
    have := commitsTo_none hev hcb sp.mbar
    simp [commitsTo_of_kind hk] at this
  | some b =>
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp only [commitBar, reduceCtorEq] at hcb
    case commit c =>
      simp only [Ev] at hev
      rw [hk] at hev
      cases hev
      exact ⟨c, rfl, rfl⟩

/-- A state firing a commit is not at the deallocation (whose base word `BaseOk` speaks of). -/
theorem baseOk_of_commit {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    {sp : TcCommit.Spec} (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) (hk : e.kind = .tc (.commit sp)) :
    BaseOk d := by
  intro hs
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_tc_14)
  exact (fires_notCommit (eventTmpl_notCommit (commitOp_ne rfl)) hf sp hk).elim

/-- **A commit notifying barrier `b` of CTA `c`** is a thread's of warp 12 of `c`'s pair leader,
after a full-mask election that returned its lane, and names `b` of its own CTA. -/
theorem commit_fbar (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hR : CommitRun L X) {g k pc c : Nat} {sp : TcCommit.Spec} {r : Fin 16} {b : FBar}
    (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (ht : TcCommit.target sp r = some (b.loc L c)) :
    warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
      sp.mbar = b.loc L (ctaOf L g) := by
  have hg := event_thread_lt hX he
  obtain ⟨hw, d, t, ins, o, hJ, hi, h, hc, hf⟩ := hR he
  obtain ⟨cc, hs, rfl⟩ :=
    commit_site_ev (site_event hpre hg h ⟨hi, baseOk_of_commit hc hf rfl⟩ hc hf) rfl
  have hr0 : rank L g = 0 := (hi.i (by rw [hs]; trivial)).2
  obtain ⟨e', hm, inst, hk⟩ := hJ.elected (by rw [hs]; rfl)
  simp only [TcCommit.target, cSpec] at ht
  obtain ⟨hcond, ht⟩ := Option.ite_none_right_eq_some.mp ht
  have hloc : (cBar L d cc).loc L (g / L.block / 2 * 2 + r.val) = b.loc L c := by
    simpa only [Option.some.injEq, FBar.loc, bar] using ht
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hloc
  refine ⟨hw, ?_, ?_, rfl⟩
  · have hr := hcond.1
    simp only [rank] at hr0
    simp only [leadCta, ctaOf]
    omega
  · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
    have hjk : j < k := by
      have := hj
      rw [List.length_take] at this
      omega
    refine ⟨j, hjk, e'.pc, inst, ?_⟩
    show (X.tr g)[j]? = _
    rw [← List.getElem?_take_of_lt (j := k) hjk, List.getElem?_eq_getElem hj, hget, ← hk]

/-- **The field `SFullFacts.s_commit`.** -/
theorem sFull_commit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hR : CommitRun L X) {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}
    (_ : g < L.threads) (hst : st < 2) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (ht : TcCommit.target sp r = some (sFullBar L c st)) :
    warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
      sp.mbar = sFullBar L (ctaOf L g) st := by
  rw [show sFullBar L c st = sFullBar L c (⟨st, hst⟩ : Fin 2) from rfl, sFullBar_eq] at ht
  rw [show sFullBar L (ctaOf L g) st = sFullBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
    sFullBar_eq]
  exact commit_fbar hpre hX hR he ht

/-- **The field `OFullFacts.o_commit`.** -/
theorem oFull_commit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hR : CommitRun L X) {g k pc c st : Nat} {sp : TcCommit.Spec} {r : Fin 16}
    (_ : g < L.threads) (hst : st < 2) (he : X.get (g, k) = some ⟨pc, .tc (.commit sp)⟩)
    (ht : TcCommit.target sp r = some (oFullBar L c st)) :
    warpOf L g = 12 ∧ leadCta c = ctaOf L g ∧ LeadAt L X g k ∧
      sp.mbar = oFullBar L (ctaOf L g) st := by
  rw [show oFullBar L c st = oFullBar L c (⟨st, hst⟩ : Fin 2) from rfl, oFullBar_eq] at ht
  rw [show oFullBar L (ctaOf L g) st = oFullBar L (ctaOf L g) (⟨st, hst⟩ : Fin 2) from rfl,
    oFullBar_eq]
  exact commit_fbar hpre hX hR he ht


end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

/-! ### The MMA warp's counts along fired events -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core

noncomputable section

/-- **One fired step of an MMA run keeps the run invariant**: the event is its site's
(`site_event`). -/
theorem counts_fired {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d d' : D} {pre : List Event} {e : Event} {t : TState} {ins : Instr}
    {u : TState} (hJ : Counts L g d pre) (h : AtD L g d t) (hi : Inv L g d ∧ BaseOk d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u))
    (hn : next L g d e = some (some d')) : Counts L g d' (pre ++ [e]) :=
  counts_step hpre hJ h hi.1 (site_event hpre hg (d := d) h hi hc hf) hc hf hn

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma

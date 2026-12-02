-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Lemmas.Hw.Cluster.Unit
public import Lemmas.Hw.Tcgen05.TcMmaResultLayout
import Lemmas.V5.Domain.Ops
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Core.Tc.TcMmaValue
import Lemmas.Exec.Execution.ShapeExecution
public import Lemmas.V5.Cert.StaticTc
public import Kernels.FlashMlaSparseDecodeH64.Data.TensorMaps
public import Core.Async.Tensor.TensorCopy
import Mathlib.Tactic.Ring
public import Kernels.FlashMlaSparseDecodeH64.Assumptions.Numerics
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Gather
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
public import Core.Data.Events
public import Lemmas.Arith.Kit.CountAt
public import Lemmas.Exec.Quiet.StoreDrainAppend
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg1V5
public import Lemmas.Protocol.ClusterTrace

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # Words that are multiples of 8

The mbarrier words of a role are the shared base plus multiples of 8 (a slot times 8, a slot times
a multiple of 8, a constant offset), formed with 32-bit arithmetic. `M8 x` says the word is a
multiple of 8; it holds for the shared base and is kept by the 32-bit sums, shifts by 3 and
multiply-adds of such words, whatever the slot. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

/-- The word is a multiple of 8. -/
@[expose]
def M8 (x : BitVec 64) : Prop := x.toNat % 8 = 0

theorem m8_sbw {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) : M8 (sbw L) := by
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  unfold M8
  simp only [sbw, truncBits, BitVec.toNat_ofNat]
  omega

theorem m8_add32 {x y : BitVec 64} (hx : M8 x) (hy : M8 y) : M8 (add32 x y) := by
  unfold M8 at *
  simp only [add32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

theorem m8_addi {x : BitVec 64} {n : Int} (hx : M8 x) (hn : n % 8 = 0) : M8 (addi x n) := by
  unfold M8 at *
  simp only [addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

theorem m8_shl3 (x : BitVec 64) : M8 (shl x 3) := by
  unfold M8
  simp only [shl, i32, truncBits, r32, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    BitVec.toNat_shiftLeft]
  norm_num
  omega

theorem m8_mad32 {x y z : BitVec 64} (hy : M8 (r32 y)) (hz : M8 z) : M8 (mad32 x y z) := by
  unfold M8 at *
  simp only [mad32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_mul] at *
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hy
  rw [hk, show x.toNat % 2 ^ 32 % 2 ^ 64 * (8 * k) = 8 * (x.toNat % 2 ^ 32 % 2 ^ 64 * k) by ring]
  generalize x.toNat % 2 ^ 32 % 2 ^ 64 * k = w
  omega

theorem m8_i32 {n : Int} (hn : n % 8 = 0) : M8 (r32 (i32 n)) := by
  unfold M8
  simp only [r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The block count of a CTA, as a function of the launch

Every role that runs the block loop loads the row's two lengths (`%ctaid.y` is the row): the
top-k length and the extra top-k length, each the parameter (`topk`, `extra_topk`) unless its
length pointer is set, then the row's word of the length array (`lenWA`, `lenWB`). From the two
words each role computes the padded total and the block count with the same 32-bit code
(`roundsOf`: none for a padded total below 64). `blocksOf P L c` is that count for CTA `c`: the
count the roles' machines use (`Common/RoleWords.lean` ties each role's loaded words to `lenWA`,
`lenWB`), so a cross-role fact about the ring uses of a CTA has one block count. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The row (`%ctaid.y`) of CTA `c`. -/
@[expose]
def rowOf (L : Launch) (c : Nat) : Nat := (L.ctaidOf c).y % 2 ^ 32

theorem rowOf_cta (L : Launch) (g : Nat) : rowOf L (g / L.block) = ctaidY L g := rfl

/-- The top-k length word of CTA `c`: the parameter unless the pointer is set. -/
@[expose]
def lenWA (P : Params) (L : Launch) (c : Nat) : BitVec 64 :=
  if eqz64 (pw8 (P.topkLenBase.getD 0)) then pw P.topk else W (P.topkLen (rowOf L c))

/-- The extra top-k length word of CTA `c`: the parameter unless the pointer is set. -/
@[expose]
def lenWB (P : Params) (L : Launch) (c : Nat) : BitVec 64 :=
  if eqz64 (pw8 (P.extraTopkLenBase.getD 0)) then pw P.extra_topk
  else W (P.extraTopkLen (rowOf L c))

/-- The padded length `pad64 a`. -/
abbrev padL (a : BitVec 64) : BitVec 64 :=
  andi (add32 (addi a 63) (shru (shrs (addi a 63) 31) 26)) (-64)
/-- The padded total of the two lengths, as the code computes it. -/
abbrev totL (a b : BitVec 64) : BitVec 64 :=
  add32 (add32 (addi b 63) (max32 (padL a) (i32 64))) (sub32 (padL b) (addi b 63))
/-- The block count word. -/
abbrev nblkL (a b : BitVec 64) : BitVec 64 :=
  shrs (add32 (totL a b) (shru (shrs (totL a b) 31) 26)) 6

/-- The blocks two length words give (none for a padded total below 64). -/
@[expose]
def roundsOf (a b : BitVec 64) : Nat :=
  if scmpi .lt .s (totL a b) 64 then 0 else (nblkL a b).toNat

private theorem tr32 (v : BitVec 64) : (truncBits 32 v).toNat = v.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-- Adding `x` and subtracting it again, in 32-bit words. -/
theorem add32_sub32 (x y z : BitVec 64) : add32 (add32 x z) (sub32 y x) = add32 y z := by
  apply BitVec.eq_of_toNat_eq
  simp only [add32, sub32, r32, tr32, BitVec.toNat_add, BitVec.toNat_sub]
  generalize x.toNat = a
  generalize y.toNat = b
  generalize z.toNat = c
  omega

/-- The padded total is the padded second length plus `max(pad64 a, 64)`. -/
theorem totL_eq (a b : BitVec 64) : totL a b = add32 (padL b) (max32 (padL a) (i32 64)) :=
  add32_sub32 _ _ _

/-- **The block count of CTA `c`**: the blocks of its row's two length words. -/
@[expose]
def blocksOf (P : Params) (L : Launch) (c : Nat) : Nat := roundsOf (lenWA P L c) (lenWB P L c)

/-- **Every CTA is inside the batch**: the code's test `%ctaid.y >= b` (the early return of each
role) fails. -/
theorem batch_in {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) (g : Nat) :
    scmp .ge .s (r2W L g) (pw P.b) = false := by
  have h := (ctaid_lt hp g).2
  have := hp.bLt
  have h2 : ctaidY L g < 2 ^ 32 := by omega
  simp [scmp, r2W, pw, leNat_eq, PTX.compare, r32, truncBits, toSigned]
  split_ifs <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Every CTA has a block

`Pre.paddedRange` bounds each row's padded total `origPadded len + ceilToMultiple extra 64` below
`2 ^ 31`, and `origPadded` is at least one block (`64`). The code's 32-bit padded total
(`totL`) of the row's two length words is that number (each length is below `2 ^ 31`, so no
signed shift fires), so the test `tot < 64` that skips the roles' block loops fails and the block
count is at least one (`blocksOf_pos`). This sits next to `Lib/Rounds.lean` rather than in it, so
that adding it rebuilds nothing above. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0}

private theorem shru0 : shru (W 0) 26 = W 0 := by decide

private theorem shrs_hi {a : Nat} (h : a < 2 ^ 31) : shrs (W a) 31 = W 0 := by
  have := toNat_shrs_W (k := 31) h (by norm_num)
  rw [Nat.div_eq_of_lt (by omega)] at this
  exact_mod_cast this

/-- The code's padded length of a word below `2 ^ 31 - 63`. -/
theorem padL_W {a : Nat} (h : a + 63 < 2 ^ 31) :
    padL (W a) = W (a + 63 - (a + 63) % 64) := by
  have h1 : addi (W a) 63 = W (a + 63) := by
    have := addi_W (a := a) (n := 63) (by norm_num) (by omega)
    exact_mod_cast this
  simp only [padL, h1, shrs_hi h, shru0, add32_W (show a + 63 + 0 < 2 ^ 32 by omega),
    Nat.add_zero]
  exact andi_W_neg64 (by omega)

/-- **The block count of two lengths inside the padded range** is the data's total. -/
theorem rounds_val {a b : Nat}
    (h : FlashMlaSparseDecodeH64.origPadded a +
      FlashMlaSparseDecodeH64.ceilToMultiple b FlashMlaSparseDecodeH64.topkBlock < 2 ^ 31) :
    roundsOf (W a) (W b) = FlashMlaSparseDecodeH64.totalBlocks a b := by
  simp only [FlashMlaSparseDecodeH64.totalBlocks, FlashMlaSparseDecodeH64.origPadded,
    FlashMlaSparseDecodeH64.ceilToMultiple, FlashMlaSparseDecodeH64.topkBlock]
  simp only [FlashMlaSparseDecodeH64.origPadded, FlashMlaSparseDecodeH64.ceilToMultiple,
    FlashMlaSparseDecodeH64.topkBlock] at h
  have ha := Nat.div_mul_le_self (a + 64 - 1) 64
  have hb := Nat.div_mul_le_self (b + 64 - 1) 64
  have ha' := Nat.lt_div_mul_add (a := a + 64 - 1) (b := 64) (by norm_num)
  have hb' := Nat.lt_div_mul_add (a := b + 64 - 1) (b := 64) (by norm_num)
  have hA : a + 63 - (a + 63) % 64 = (a + 64 - 1) / 64 * 64 := by omega
  have hB : b + 63 - (b + 63) % 64 = (b + 64 - 1) / 64 * 64 := by omega
  have hmx : max ((a + 64 - 1) / 64 * 64) 64 < 2 ^ 31 := by omega
  have h64 : i32 (64 : Nat) = W 64 := i32_W (by norm_num)
  have htot : totL (W a) (W b) =
      W ((b + 64 - 1) / 64 * 64 + max ((a + 64 - 1) / 64 * 64) 64) := by
    rw [totL_eq, padL_W (by omega), padL_W (by omega), hA, hB]
    have h64' : i32 64 = W 64 := by exact_mod_cast h64
    rw [h64', max32_W (by omega) (by norm_num), add32_W (by omega)]
  generalize ht : (b + 64 - 1) / 64 * 64 + max ((a + 64 - 1) / 64 * 64) 64 = t at htot
  have ht1 : 64 ≤ t := by omega
  have ht2 : t < 2 ^ 31 := by omega
  have hlt : scmpi .lt .s (totL (W a) (W b)) 64 = false := by
    rw [htot, scmpi_s_W _ (by norm_num) (by norm_num)]
    rw [show (64 : Int).toNat = 64 from rfl, scmp_lt_W ht2 (by norm_num)]
    simp only [decide_eq_false_iff_not, Nat.not_lt]; exact ht1
  have hn : nblkL (W a) (W b) = W (t / 64) := by
    simp only [nblkL, htot, shrs_hi ht2, shru0, add32_W (show t + 0 < 2 ^ 32 by omega),
      Nat.add_zero]
    have := toNat_shrs_W (k := 6) ht2 (by norm_num)
    exact_mod_cast this
  simp only [roundsOf, hlt, Bool.false_eq_true, ite_false, hn, W, BitVec.toNat_ofNat]
  omega

/-- **The block count of two lengths inside the padded range is positive.** -/
theorem rounds_pos {a b : Nat}
    (h : FlashMlaSparseDecodeH64.origPadded a +
      FlashMlaSparseDecodeH64.ceilToMultiple b FlashMlaSparseDecodeH64.topkBlock < 2 ^ 31) :
    1 ≤ roundsOf (W a) (W b) := by
  rw [rounds_val h]
  simp only [FlashMlaSparseDecodeH64.totalBlocks, FlashMlaSparseDecodeH64.origPadded,
    FlashMlaSparseDecodeH64.ceilToMultiple, FlashMlaSparseDecodeH64.topkBlock] at h ⊢
  omega

private theorem eqz_W {x : Nat} (h0 : 0 < x) (h : x < 2 ^ 64) : eqz64 (W x) = false := by
  simp only [eqz64, PTX.compare, r64, truncBits, W, BitVec.toNat_ofNat, BitVec.ofInt_ofNat]
  simp only [decide_eq_false_iff_not]
  intro he
  omega

/-- A length word of a row is the row's length: the parameter (which every row's length equals)
when the pointer is null, else the row's word. -/
private theorem len_word {base : Option Nat} {par : Nat} {len : Nat} (hlt : len < 2 ^ 31)
    (hnone : base = none → len = par) (hsome : ∀ x, base = some x → 0 < x ∧ x < 2 ^ 64) :
    (if eqz64 (pw8 (base.getD 0)) then pw par else W len) = W len := by
  rcases base with _ | x
  · have he : eqz64 (pw8 ((none : Option Nat).getD 0)) = true := by decide
    simp only [he, ↓reduceIte, ← hnone rfl]
    simp only [pw, leNat_eq, pow_zero, Nat.div_one, W]
    rw [Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨h0, h1⟩ := hsome x rfl
    rw [Option.getD_some, pw8_eq x h1, eqz_W h0 h1]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- **A CTA's two length words are its row's lengths**, both at most their arrays' widths, and
the padded total is below `2 ^ 31`. -/
theorem len_words (hp : Pre P L m) (c : Nat) :
    lenWA P L c = W (P.topkLen (rowOf L c)) ∧ lenWB P L c = W (P.extraTopkLen (rowOf L c)) ∧
      FlashMlaSparseDecodeH64.origPadded (P.topkLen (rowOf L c)) +
        FlashMlaSparseDecodeH64.ceilToMultiple (P.extraTopkLen (rowOf L c))
          FlashMlaSparseDecodeH64.topkBlock < 2 ^ 31 ∧
      P.topkLen (rowOf L c) ≤ P.topk ∧ P.extraTopkLen (rowOf L c) ≤ P.extra_topk := by
  have hrow : rowOf L c < P.b := by
    have h := (ctaid_lt hp (c * L.block)).2
    rw [← rowOf_cta, Nat.mul_div_cancel _ (by rw [hp.block]; norm_num)] at h
    exact h
  have hr := hp.paddedRange _ hrow
  have hA : P.topkLen (rowOf L c) < 2 ^ 31 := by
    simp only [FlashMlaSparseDecodeH64.origPadded, FlashMlaSparseDecodeH64.ceilToMultiple,
      FlashMlaSparseDecodeH64.topkBlock] at hr
    have := Nat.lt_div_mul_add (a := P.topkLen (rowOf L c) + 64 - 1) (b := 64) (by norm_num)
    omega
  have hB : P.extraTopkLen (rowOf L c) < 2 ^ 31 := by
    simp only [FlashMlaSparseDecodeH64.origPadded, FlashMlaSparseDecodeH64.ceilToMultiple,
      FlashMlaSparseDecodeH64.topkBlock] at hr
    have := Nat.lt_div_mul_add (a := P.extraTopkLen (rowOf L c) + 64 - 1) (b := 64) (by norm_num)
    omega
  have hpa := hp.paramTopkLen
  have hpb := hp.paramExtraTopkLen
  refine ⟨?_, ?_, hr, ?_, ?_⟩
  · refine len_word hA (fun hb => ?_) (fun x hx => ⟨hp.topkLenNonNull x hx, hp.topkLenBaseLt x hx⟩)
    rw [hb] at hpa
    exact hpa.2 _ hrow
  · refine len_word hB (fun hb => ?_)
      (fun x hx => ⟨hp.extraTopkLenNonNull x hx, hp.extraTopkLenBaseLt x hx⟩)
    rw [hb] at hpb
    exact hpb.2 _ hrow
  · cases hb : P.topkLenBase with
    | none => rw [hb] at hpa; exact (hpa.2 _ hrow).le
    | some x => rw [hb] at hpa; exact (hpa.2.2 _ hrow 0 (by norm_num)).2 _ hrow
  · cases hb : P.extraTopkLenBase with
    | none => rw [hb] at hpb; exact (hpb.2 _ hrow).le
    | some x => rw [hb] at hpb; exact (hpb.2.2 _ hrow 0 (by norm_num)).2 _ hrow

/-- **Every CTA has at least one block**: the padded total of its row is at least `64`. -/
theorem blocksOf_pos (hp : Pre P L m) (c : Nat) : 1 ≤ blocksOf P L c := by
  obtain ⟨hwa, hwb, hr, -, -⟩ := len_words hp c
  rw [blocksOf, hwa, hwb]
  exact rounds_pos hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The Tensor Memory cells of the MMA warp's operations

Pure geometry of the MMA row's operands (`TmemRow.MmaTc`): the descriptor words decode to M 64,
N 128 (QK) and M 64, N 256 (PV), `.ws`, two column blocks, so

* a QK result cell (D at 400) lies in columns `[400, 464)` of the low CTA (`qk_resultCell`);
* a PV result cell (D at `128 (k % 2)`) lies in columns `[b, b + 128)` of the low CTA
  (`pv_resultCell`);
* QK MMA `k`'s A cells (A at `256 + 8 k`, 128 rows of 32 bytes) lie in columns `[256 + 8 k,
  264 + 8 k)` of the low or high CTA (`qk_aCell`);
* copy `k`'s cells (`128x256b` to `256 + 8 k`) lie in columns `[256 + 8 k, 264 + 8 k)`
  (`cp_cell`);
* a written cell is a result cell (`writeCell_result`).

The four column ranges `[0, 256)`, `[256, 384)`, `[400, 464)` are disjoint. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
open PTX

noncomputable section

/-- The QK descriptor's layout numbers. -/
theorem qk_desc : (TcMma.decode .one true .f16 qkIdesc).map (fun d =>
    (d.m, d.n, d.group.size, TcMma.halfDatapath d, TcMma.columnBlocks d, d.kind.k * d.kind.width,
      TcMma.Operand.rows .a d)) = some (64, 128, 1, false, 2, 32, 128) := by
  rfl

/-- The PV descriptor's layout numbers. -/
theorem pv_desc : (TcMma.decode .one true .f16 pvIdesc).map (fun d =>
    (d.m, d.n, d.group.size, TcMma.halfDatapath d, TcMma.columnBlocks d)) =
      some (64, 256, 1, false, 2) := by
  rfl

/-- A written cell is a result cell. -/
theorem writeCell_result {s : TcMma.OperandSpec} {base : Nat} {mask : List Nat} {row col : Nat}
    {cell : TcMma.Cell} (h : TcMma.writeCell s base mask row col = some cell) :
    TcMma.resultCell s base row col = some cell := by
  simp only [TcMma.writeCell] at h
  split at h
  · cases h
  · cases hr : TcMma.resultCell s base row col with
    | none => simp [hr] at h
    | some c =>
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
      cases hw : (mask[((row / (s.descriptor.m / s.descriptor.group.size)) * 128 + c.lane) / 32]?)
        <;> simp only [hw, Option.bind_none, Option.bind_some, reduceCtorEq] at h
      split at h
      · exact (Option.some.inj h) ▸ rfl
      · cases h

/-- The result cells of a `.ws` M-64 descriptor with two column blocks and `n` columns, D at
`base` (lane field 0): columns `[base, base + n / 2)` of the low CTA. -/
theorem resultCell_m64 {s : TcMma.OperandSpec} {base row col n : Nat} {cell : TcMma.Cell}
    (hm : s.descriptor.m = 64) (hn : s.descriptor.n = n) (hg : s.descriptor.group.size = 1)
    (hh : TcMma.halfDatapath s.descriptor = false) (hb : TcMma.columnBlocks s.descriptor = 2)
    (h2 : 2 ≤ n) (hbase : base < 2 ^ 16) (h : TcMma.resultCell s base row col = some cell) :
    cell.cta = s.lowCta ∧ base ≤ cell.column ∧ cell.column < base + n / 2 := by
  simp only [TcMma.resultCell, hm, hn, hg, hh, hb, Nat.div_one] at h
  split at h
  · rename_i hok
    obtain ⟨-, -, hr, hc, -⟩ := hok
    simp only [show ¬ (64 = 128 * 1) by decide, ↓reduceIte, Bool.false_eq_true,
      show row < 64 from hr, Option.some.injEq] at h
    subst h
    have : col % (n / 2) < n / 2 := Nat.mod_lt _ (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · simp only [Nat.mod_eq_of_lt hbase]
      omega
    · simp only [Nat.mod_eq_of_lt hbase]
      omega
  · cases h

/-- **A QK result cell** lies in columns `[400, 464)` of the low CTA. -/
theorem qk_resultCell {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {aT : Option Nat}
    {row col : Nat} {cell : TcMma.Cell} (hs : MmaOps L g s aT qkIdesc)
    (h : TcMma.resultCell s 400 row col = some cell) :
    cell.cta = s.lowCta ∧ 400 ≤ cell.column ∧ cell.column < 464 := by
  obtain ⟨-, hd, -⟩ := hs
  have hq := qk_desc
  rw [hd] at hq
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨hm, hn, hg, hh, hb, -, -⟩ := hq
  exact resultCell_m64 hm hn hg hh hb (by decide) (by decide) h

/-- **A PV result cell** (D at `b`, `b ≤ 128`) lies in columns `[b, b + 128)` of the low CTA. -/
theorem pv_resultCell {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {aT : Option Nat}
    {b row col : Nat} {cell : TcMma.Cell} (hs : MmaOps L g s aT pvIdesc) (hb : b ≤ 128)
    (h : TcMma.resultCell s b row col = some cell) :
    cell.cta = s.lowCta ∧ b ≤ cell.column ∧ cell.column < b + 128 := by
  obtain ⟨-, hd, -⟩ := hs
  have hq := pv_desc
  rw [hd] at hq
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨hm, hn, hg, hh, hbk⟩ := hq
  exact resultCell_m64 hm hn hg hh hbk (by decide) (by omega) h

/-- **QK MMA `k`'s A cell of byte `index`**: lane `index / 32`, column `256 + 8 k + index % 32 / 4`,
in the low CTA for the first 64 rows and the high CTA after. -/
theorem qk_aCell_cell {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {k index b : Nat}
    {cell : TcMma.Cell} (hk : k < 16) (hs : MmaOps L g s (some (256 + 8 * k)) qkIdesc)
    (h : TcMma.aCell s index = some (cell, b)) :
    index < 4096 ∧ cell = ⟨if index / 32 < 64 then s.lowCta else s.highCta, index / 32,
      256 + 8 * k + index % 32 / 4⟩ := by
  obtain ⟨ha, hd, -⟩ := hs
  have hq := qk_desc
  rw [hd] at hq
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨hm, -, hg, hh, -, hw, hrows⟩ := hq
  simp only [TcMma.aCell, ha, Option.bind_some, hw, hm, hg, hh, hrows, Nat.div_one] at h
  split at h
  · rename_i hok
    obtain ⟨-, hr, -⟩ := hok
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have h1 : (256 + 8 * k) % 2 ^ 16 = 256 + 8 * k := Nat.mod_eq_of_lt (by omega)
    have h3 : index / 32 < 128 := hr
    refine ⟨by omega, ?_⟩
    simp only [h1, Nat.mod_eq_of_lt h3]
  · cases h

/-- **QK MMA `k`'s A cells** lie in columns `[256 + 8 k, 264 + 8 k)` of the low CTA. -/
theorem qk_aCell {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {k index b : Nat}
    {cell : TcMma.Cell} (hk : k < 16) (hs : MmaOps L g s (some (256 + 8 * k)) qkIdesc)
    (h : TcMma.aCell s index = some (cell, b)) :
    (cell.cta = s.lowCta ∨ cell.cta = s.highCta) ∧ 256 + 8 * k ≤ cell.column ∧
      cell.column < 264 + 8 * k := by
  obtain ⟨-, rfl⟩ := qk_aCell_cell hk hs h
  have : index % 32 < 32 := Nat.mod_lt _ (by omega)
  refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **Copy `k`'s cells** lie in columns `[256 + 8 k, 264 + 8 k)`. -/
theorem cp_cell {k cta lane index : Nat} (hk : k < 16) :
    256 + 8 * k ≤ (TcCopy.cell .s128x256b (256 + 8 * k) cta lane index).column ∧
      (TcCopy.cell .s128x256b (256 + 8 * k) cta lane index).column < 264 + 8 * k := by
  have h1 : (256 + 8 * k) % 2 ^ 16 = 256 + 8 * k := Nat.mod_eq_of_lt (by omega)
  simp only [TcCopy.cell, h1, TcCpShape.rowBytes]
  have : index % 32 < 32 := Nat.mod_lt _ (by omega)
  omega

/-- **Every cell of the D columns of an `M 64`, two column block MMA is written**: with lane field
0, D at `base`, all output lanes enabled, the cell of CTA `s.lowCta`, lane `l < 128`, column
`base + c` (`c < n / 2`) is the cell of row `l % 64`, column `n / 2 * (l / 64) + c`. -/
theorem writeCell_m64_ex {s : TcMma.OperandSpec} {base n : Nat} {cell : TcMma.Cell}
    (hm : s.descriptor.m = 64) (hn : s.descriptor.n = n) (hg : s.descriptor.group.size = 1)
    (hh : TcMma.halfDatapath s.descriptor = false) (hb : TcMma.columnBlocks s.descriptor = 2)
    (hv : TcMma.Valid s.descriptor) (hla : TcMma.LaneAligned s.descriptor (base / 2 ^ 16))
    (hmk : TcMma.OutputMaskValid s.descriptor.group [0, 0, 0, 0])
    (hbase : base < 2 ^ 16) (hcols : base + n / 2 ≤ 512) (hn2 : n % 2 = 0)
    (hcta : cell.cta = s.lowCta) (hl : cell.lane < 128) (h1 : base ≤ cell.column)
    (h2 : cell.column < base + n / 2) :
    ∃ row col, TcMma.writeCell s base [0, 0, 0, 0] row col = some cell := by
  have hdiv : n / 2 * (cell.lane / 64) + (cell.column - base) < n := by
    have : cell.lane / 64 < 2 := by omega
    have h3 : n / 2 * (cell.lane / 64) ≤ n / 2 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨cell.lane % 64, n / 2 * (cell.lane / 64) + (cell.column - base), ?_⟩
  have hrc : TcMma.resultColumns s.descriptor = n / 2 := by
    simp only [TcMma.resultColumns, hm, hn, hg, hh, hb]
    simp
  have hrc' : TcMma.resultCell s base (cell.lane % 64)
      (n / 2 * (cell.lane / 64) + (cell.column - base)) = some cell := by
    have hlt : cell.lane % 64 < 64 := Nat.mod_lt _ (by omega)
    have hcol : base % 2 ^ 16 + TcMma.resultColumns s.descriptor ≤ 512 := by
      rw [hrc, Nat.mod_eq_of_lt hbase]; omega
    simp only [TcMma.resultCell, hm, hn, hg, hh, hb, Nat.div_one, hv, hla, hlt, hdiv, hcol,
      and_true]
    have hdn : 0 < n / 2 := by omega
    have hq : (n / 2 * (cell.lane / 64) + (cell.column - base)) / (n / 2) = cell.lane / 64 := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hdn, Nat.div_eq_of_lt (by omega)]
      simp
    have hr : (n / 2 * (cell.lane / 64) + (cell.column - base)) % (n / 2) =
        cell.column - base := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬ (64 = 128 * 1) by decide, ↓reduceIte,
      Bool.false_eq_true, hq, hr]
    obtain ⟨c0, l0, k0⟩ := cell
    simp only [Nat.mod_eq_of_lt hbase] at *
    simp only [Option.some.injEq, TcMma.Cell.mk.injEq]
    omega
  have hw : [0, 0, 0, 0][cell.lane / 32]? = some 0 := by
    have : cell.lane / 32 < 4 := by omega
    generalize cell.lane / 32 = q at this ⊢
    interval_cases q <;> rfl
  simp only [TcMma.writeCell, hmk, not_true_eq_false, ↓reduceIte, hrc', hm, hg,
    Nat.div_one]
  rw [Nat.div_eq_of_lt (by omega : cell.lane % 64 < 64)]
  simp [hw]

/-- The descriptors are valid, lane field 0 aligned, with the all-enabled mask valid. -/
theorem qk_desc_ok : (TcMma.decode .one true .f16 qkIdesc).map (fun d =>
    decide (TcMma.Valid d ∧ TcMma.LaneAligned d 0 ∧ TcMma.OutputMaskValid d.group [0, 0, 0, 0])) =
      some true := by
  decide +kernel

theorem pv_desc_ok : (TcMma.decode .one true .f16 pvIdesc).map (fun d =>
    decide (TcMma.Valid d ∧ TcMma.LaneAligned d 0 ∧ TcMma.OutputMaskValid d.group [0, 0, 0, 0])) =
      some true := by
  decide +kernel

/-- **A QK MMA writes every cell of columns `[400, 464)`, lanes below 128, of its CTA.** -/
theorem qk_writeCell {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {aT : Option Nat}
    {cell : TcMma.Cell} (hs : MmaOps L g s aT qkIdesc) (hcta : cell.cta = s.lowCta)
    (hl : cell.lane < 128) (h1 : 400 ≤ cell.column) (h2 : cell.column < 464) :
    ∃ row col, TcMma.writeCell s 400 [0, 0, 0, 0] row col = some cell := by
  obtain ⟨-, hd, -⟩ := hs
  have hq := qk_desc
  have ho := qk_desc_ok
  rw [hd] at hq ho
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hq ho
  obtain ⟨hm, hn, hg, hh, hb, -, -⟩ := hq
  obtain ⟨hv, hla, hmk⟩ := ho
  exact writeCell_m64_ex (n := 128) hm hn hg hh hb hv hla hmk (by decide) (by decide) (by decide)
    hcta hl h1 (by omega)

/-- **A PV MMA with D at `128 kk` writes every cell of columns `[128 kk, 128 kk + 128)`, lanes
below 128, of its CTA.** -/
theorem pv_writeCell {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {aT : Option Nat}
    {kk : Nat} {cell : TcMma.Cell} (hs : MmaOps L g s aT pvIdesc) (hkk : kk < 2)
    (hcta : cell.cta = s.lowCta) (hl : cell.lane < 128) (h1 : 128 * kk ≤ cell.column)
    (h2 : cell.column < 128 * kk + 128) :
    ∃ row col, TcMma.writeCell s (128 * kk) [0, 0, 0, 0] row col = some cell := by
  obtain ⟨-, hd, -⟩ := hs
  have hq := pv_desc
  have ho := pv_desc_ok
  rw [hd] at hq ho
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hq ho
  obtain ⟨hm, hn, hg, hh, hb⟩ := hq
  obtain ⟨hv, hla, hmk⟩ := ho
  have hk : 128 * kk < 2 ^ 16 := by omega
  have hla' : TcMma.LaneAligned s.descriptor (128 * kk / 2 ^ 16) := by
    rw [Nat.div_eq_of_lt hk]; exact hla
  exact writeCell_m64_ex (n := 256) hm hn hg hh hb hv hla' hmk hk (by omega) (by decide) hcta hl
    h1 (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
end
end

section
public section

/-! # The kernel's Tensor Memory stores and groups

* `code_noShift`, `code_stLen` (static): the code has no `tcgen05.shift`, and every
  `tcgen05.st` has 64 source registers (`.32x32b.x64`);
* `ctaGroup_self`: a CTA's group of qualifier `one` is the CTA itself (single-CTA clusters);
* `stCell`: register `j` of warpgroup 0's `32x32b` store at column `64 c` of thread `g`
  is in `g`'s CTA, in lane `32 w + l` for its warp `w < 4` and lane `l`, at column `64 c + j`;
* `writeCell_zeroMask`, `resultCell_indices` (moved from the old tree): with zero output masks
  every result cell of an M 64 group-one MMA is written. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Static check**: no instruction of the kernel is a `tcgen05.shift`. -/
theorem code_noShift : kernel.code.all (fun ins => !V5.Cert.Scan.tcShiftOp ins.op) = true := by
  decide +kernel

/-- **Static check**: every `tcgen05.st` of the kernel has 64 source operands. -/
theorem code_stLen : kernel.code.all (fun ins => match ins.op with
    | .tcSt _ ss _ => ss.length == 64
    | _ => true) = true := by
  decide +kernel

/-- The instruction at a store's pc has 64 source operands. -/
theorem stLen_of_code {pc : Nat} {ins : Instr} {ta : Nat} {ss : List Opnd} {sh : TcShape}
    (hc : kernel.code[pc]? = some ins) (hop : ins.op = .tcSt ta ss sh) : ss.length = 64 := by
  have h := List.all_eq_true.mp code_stLen ins (List.mem_of_getElem? hc)
  rw [hop] at h
  simpa using h

/-- **A CTA's group of qualifier `one` is the CTA.** -/
theorem ctaGroup_self (hpre : Pre P L mem0) {c : Nat} (hc : c < L.grid) :
    L.ctaGroup c .one = some [c] := by
  have hs : ∀ k, (L.clusterPlaces k).shape = ⟨1, 1, 1⟩ := fun k => by
    rw [hpre.clusterPlaces]
    rfl
  have hn : c < L.nclusters := by rw [hpre.nclusters]; exact hc
  rw [Launch.ctaGroup_one, Launch.rankOfCta_unit hs hn, Launch.peerCta_unit hs hn hc]
  rfl

/-- **The cell of register `j` of a `32x32b` store of warpgroup 0 at column `64 c`.** -/
theorem stCell (hpre : Pre P L mem0) {g c j : Nat} (hw : MbarRow.warp L g < 4) (hc : c < 4) :
    (tcDataCell L g .s32x32b (64 * c) j).cta = g / L.block ∧
      (tcDataCell L g .s32x32b (64 * c) j).lane = g % 384 ∧
      (tcDataCell L g .s32x32b (64 * c) j).column = 64 * c + j := by
  have hx := tidOf_x_eq hpre g
  unfold MbarRow.warp at hw
  rw [hx] at hw
  have hb := hpre.block
  simp only [tcDataCell, TcShape.base, TcShape.laneIn, TcShape.columnIn, TcShape.lanes,
    laneBase, PTX.laneOf, chunkOffset, hb]
  exact ⟨trivial, by omega, by omega⟩

/-- A represented result cell lies inside the logical matrix dimensions. -/
theorem resultCell_indices {s : TcMma.OperandSpec} {base row col : Nat} {cell : TcMma.Cell}
    (h : TcMma.resultCell s base row col = some cell) :
    row < s.descriptor.m ∧ col < s.descriptor.n := by
  unfold TcMma.resultCell at h
  dsimp only at h
  split at h
  · rename_i hguard
    obtain ⟨-, -, hr, hc, -⟩ := hguard
    exact ⟨hr, hc⟩
  · cases h

/-- **Zero output masks write every result cell** of an M 64 group-one MMA. -/
theorem writeCell_zeroMask {s : TcMma.OperandSpec} {base row col : Nat}
    {cell : TcMma.Cell} (hg : s.descriptor.group = .one) (hm : s.descriptor.m = 64)
    (hc : TcMma.resultCell s base row col = some cell) :
    TcMma.writeCell s base [0, 0, 0, 0] row col = some cell := by
  have hr : row < 64 := hm ▸ (resultCell_indices hc).1
  have hl : cell.lane < 128 := (TcMma.resultCell_bounds hc).1
  have hv : TcMma.OutputMaskValid s.descriptor.group [0, 0, 0, 0] := by
    rw [hg]
    decide
  have hrow : row / (s.descriptor.m / s.descriptor.group.size) = 0 := by
    rw [hm, hg]
    exact Nat.div_eq_of_lt hr
  have hword : ([0, 0, 0, 0] : List Nat)[cell.lane / 32]? = some 0 := by
    have he : cell.lane / 32 < 4 := by omega
    interval_cases cell.lane / 32 <;> rfl
  simp only [TcMma.writeCell, hv, not_true_eq_false, ite_false, hc, hrow, Nat.zero_mul,
    Nat.zero_add, bind, Option.bind, hword, Nat.zero_div, Nat.zero_mod, ite_true]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The kernel's Tensor Memory loads

* `code_ldShape` (static): every `tcgen05.ld` of the kernel is `.32x32b`, without reduction, with
  at most 64 destination registers (the score loads are `.x32` at `400 + 32 k`, the chunk loads
  `.x64` at `64 c`: the largest column loaded is `432 + 63 < 512`);
* `ldLen`: so a load event of a consistent execution returns at most 64 words;
* `dataCell`: register `j` of a `32x32b` access of warpgroup 0 at column `a` of thread `g` is in
  `g`'s CTA, in lane `g % 384`, at column `a + j`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- A Tensor Memory load event identifies the load instruction and its result length. -/
theorem tcLoadSource {X : Execution} (hX : Consistent L kernel Assumptions.all mem0 X)
    {i : EvId} {e : Event} (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) :
    ∃ ins ds ta shape red, kernel.code[e.pc]? = some ins ∧ ins.op = .tcLd ds ta shape red ∧
      ((∀ s, shape ≠ .packed16 s) → vals.length = ds.length) := by
  rcases V5.Core.get_source hX he with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · rw [hf] at hk
    cases hk
  · have hclass : V5.opEventClass ins.op = .tcLd := by
      have h := hk ▸ V5.fires_eventClass hf
      generalize V5.opEventClass ins.op = c at h ⊢
      cases c <;> first | rfl | cases h
    cases hop : ins.op
    all_goals simp only [hop, V5.opEventClass] at hclass
    all_goals try contradiction
    all_goals try (split at hclass <;> contradiction)
    rename_i ds ta shape red
    rw [hop] at hf
    exact ⟨ins, ds, ta, shape, red, hc, hop, fun hs => V5.Domain.fires_tcLd_len hs hf hk⟩

/-- **Static check**: every `tcgen05.ld` is `.32x32b`, unreduced, of at most 64 registers. -/
theorem code_ldShape : kernel.code.all (fun ins => match ins.op with
    | .tcLd ds _ .s32x32b none => decide (ds.length ≤ 64)
    | .tcLd .. => false
    | _ => true) = true := by
  decide +kernel

/-- **A Tensor Memory load event returns at most 64 words.** -/
theorem ldLen (_hpre : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) : vals.length ≤ 64 := by
  obtain ⟨ins, ds, ta, sh', red, hc, hop, hl⟩ := tcLoadSource hX he hk
  have h := List.all_eq_true.mp code_ldShape ins (List.mem_of_getElem? hc)
  rw [hop] at h
  cases sh' <;> cases red <;> simp at h
  rw [hl (by intro s hs; cases hs)]
  exact h

/-- **Static check**: the score loads (pcs 278, 280, 283, 285) are `.32x32b`, unreduced, of 32
registers. -/
theorem code_scoreLd : [278, 280, 283, 285].all (fun pc => match kernel.code[pc]? with
    | some ins => match ins.op with
      | .tcLd ds _ .s32x32b none => decide (ds.length = 32)
      | _ => false
    | none => false) = true := by
  decide +kernel

/-- **A score load returns 32 words.** -/
theorem scoreLdLen (_hpre : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) (hpc : e.pc ∈ [278, 280, 283, 285]) :
    vals.length = 32 := by
  obtain ⟨ins, ds, ta, sh', red, hc, hop, hl⟩ := tcLoadSource hX he hk
  have h := List.all_eq_true.mp code_scoreLd e.pc hpc
  simp only [hc] at h
  rw [hop] at h
  cases sh' <;> cases red <;> simp at h
  rw [hl (by intro s hs; cases hs)]
  exact h

/-- **The cell of register `j` of a `32x32b` access of warpgroup 0 at column `a`.** -/
theorem dataCell (hpre : Pre P L mem0) {g a j : Nat} (hw : MbarRow.warp L g < 4)
    (ha : a < 65536) :
    (tcDataCell L g .s32x32b a j).cta = g / L.block ∧
      (tcDataCell L g .s32x32b a j).lane = g % 384 ∧
      (tcDataCell L g .s32x32b a j).column = a + j := by
  have hx := tidOf_x_eq hpre g
  unfold MbarRow.warp at hw
  rw [hx] at hw
  have hb := hpre.block
  simp only [tcDataCell, TcShape.base, TcShape.laneIn, TcShape.columnIn, TcShape.lanes,
    laneBase, PTX.laneOf, chunkOffset, hb]
  exact ⟨trivial, by omega, by omega⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The Tensor Memory words that stores, copies and shifts leave are 4 bytes wide

A `tcgen05.st` of the program never has the packed 16-bit shape (a static scan), so it stores
4-byte values (`tcSt_value_bytes_of_scan`); a `tcgen05.cp` word is four bytes (`cpWord_bytes`);
the program issues no `tcgen05.shift` (a static scan). So every Tensor Memory write leaves a
4-byte word as soon as the MMA results do (`tmem_words`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5.Cert PTX.TcMma

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private theorem notPackedCode : kernel.code.all (fun i => notPackedTcSt i.op) = true := by
  decide +kernel

/-- The values of a Tensor Memory store are the words read from its source operands. -/
theorem tcStoreReads {L : Launch} {g pc a : Nat}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} {vals : List Value} {sh : TcShape}
    (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hk : e.kind = .tc (.st a vals sh)) :
    ∃ ta ss shape, ins.op = .tcSt ta ss shape ∧ ss.mapM (readValue L g t 32) = .ok vals := by
  have he : e = ⟨pc, .tc (.st a vals sh)⟩ := by
    cases e
    exact congrArg₂ Event.mk (PTX.Proof.fires_event_pc hf) hk
  subst e
  have hclass : V5.opEventClass ins.op = .tcSt := by
    have h := V5.fires_eventClass hf
    generalize V5.opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  have hn := List.all_eq_true.mp notPackedCode ins (List.mem_of_getElem? hc)
  cases hop : ins.op
  all_goals simp only [hop, V5.opEventClass] at hclass
  all_goals try contradiction
  all_goals try (split at hclass <;> contradiction)
  rename_i ta ss shape
  refine ⟨ta, ss, shape, rfl, ?_⟩
  have hplain : ∀ s, shape ≠ .packed16 s := by
    rintro s rfl
    simp [hop, V5.Cert.notPackedTcSt] at hn
  have reads {u : TState}
      (hh : Fires pc (tcTmpl L g u (.tcSt ta ss shape)) ⟨pc, .tc (.st a vals sh)⟩ o) :
      ss.mapM (readValue L g u 32) = .ok vals := by
    rw [tcTmpl_tcSt_plain hplain] at hh
    cases ha : readBits L g u 32 (.reg ta) <;> cases hm : ss.mapM (readValue L g u 32) <;>
      simp only [ofExec, ha, hm, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hh <;>
      split_ifs at hh <;> simp [Fires] at hh
    obtain ⟨⟨_, rfl, _⟩, _⟩ := hh
    rfl
  rw [hop] at hf
  simp only [eventTmpl, tcStTmpl] at hf
  split at hf
  · split at hf
    · split at hf <;> simp [Fires] at hf
    · exact reads (u := { t with sub := 0 }) hf
  · exact reads hf

/-- **A copy's word is four bytes wide.** -/
theorem cpWord_bytes {c : TcCopy.Spec} {bytes : List (Option Byte)} {row col : Nat} {v : Value}
    (h : TcCopy.cpWord c bytes row col = some v) : v.bytes = 4 :=
  PTX.V5.Cert.cpWord_bytes h

/-- **A store's value is four bytes wide.** -/
theorem tcSt_value_bytes (hX : Consistent l kernel A m X) {st : EvId} {a : Nat}
    {vals : List Value} {sh : TcShape} (hs : X.TSt st a vals sh) {v : Value} (hv : v ∈ vals) :
    v.bytes = 4 :=
  tcSt_value_bytes_of_scan hX notPackedCode hs hv

/-- An MMA cell of kind `f16` with bf16 inputs and an f32 accumulator is evaluated by the ideal
real rule (`idealArith`, the first assumption), whose results are f32 words. -/
theorem eval_bytes {d : Descriptor} (hk : d.kind = .f16 .bf16 .f32) {acc : Bool}
    {a b : List (Option Byte)} {old : Option Value} {row col : Nat} {v : Value}
    (h : eval Assumptions.all d acc a b old row col = .ok v) : v.bytes = 4 := by
  simp only [eval, hk, Assumptions.all, Assumptions.idealArith, Assumption.idealReal,
    List.findSome?_cons, List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte,
    Option.getD_some] at h
  simp only [Assumption.execIdealMma, hk, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | split at h | cases h)
  all_goals rfl

/-- **The MMA results are 4-byte words** when every MMA has kind `f16` with an f32
accumulator. -/
theorem result_bytes
    (hkind : ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32) :
    ∀ s cell v, Result l Assumptions.all X s cell v → v.bytes = 4 := by
  intro s cell v h
  cases h with
  | overwrite hi _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he
  | accumulate hi _ _ _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he
  | accumulateStored hi _ _ _ _ he => exact eval_bytes (hkind _ _ _ _ _ hi) he

/-- **Every Tensor Memory write leaves a 4-byte word**, given that every MMA has kind `f16` with
an f32 accumulator. -/
theorem tmem_words (hX : Consistent l kernel Assumptions.all m X)
    (hkind : ∀ i d s acc mask, X.MmaIssue i d s acc mask → s.descriptor.kind = .f16 .bf16 .f32) :
    ∀ s cell v, Wrote l Assumptions.all X s cell v → v.bytes = 4 := by
  intro s cell v h
  rcases h with h | ⟨a, vals, sh, j, hs, hj, -⟩ |
    ⟨c, k, cta, ops, row, col, lane, h1, h2, h3, h4, h5, h6, h7, hw⟩ | ⟨-, -, ⟨⟨sp, hsp, -⟩, -⟩, -⟩
  · exact result_bytes hkind s cell v h
  · exact tcSt_value_bytes hX hs (List.mem_of_getElem? hj)
  · exact cpWord_bytes hw
  · obtain ⟨pc, he⟩ := hsp
    exact (V5.Cert.no_shift_of_code hX code_noShift he sp rfl).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section
-- Merged from TmemACell.lean
/-! # QK MMA `k`'s A cells are copy `k`'s cells

The A byte `index` of QK MMA `k` (A at column `256 + 8 k`, M 64, 128 rows of 32 bytes) is in the
cell that byte `index` of a `128x256b` copy to column `256 + 8 k` writes: lane `index / 32`,
column `256 + 8 k + index % 32 / 4`, in the issuing CTA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
open PTX

noncomputable section

/-- **The A cell of a QK MMA is the cell of the copy** of the same column. -/
theorem qk_aCell_eq {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {k index b cta : Nat}
    {cell : TcMma.Cell} (hk : k < 16) (hs : MmaOps L g s (some (256 + 8 * k)) qkIdesc)
    (hlo : s.lowCta = cta) (hhi : s.highCta = cta)
    (h : TcMma.aCell s index = some (cell, b)) :
    index < 4096 ∧ cell = TcCopy.cell .s128x256b (256 + 8 * k) cta (index / 32) index := by
  obtain ⟨hidx, rfl⟩ := qk_aCell_cell hk hs h
  refine ⟨hidx, ?_⟩
  have h1 : (256 + 8 * k) % 2 ^ 16 = 256 + 8 * k := Nat.mod_eq_of_lt (by omega)
  have h2 : (256 + 8 * k) / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [TcCopy.cell, TcCpShape.rowBytes, h1, h2, hlo, hhi, Nat.zero_add]
  split <;> rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
end

public section
-- Merged from ProbAddr.lean
/-! # The address of a PV MMA's A byte

A byte of a PV MMA's A operand (the P tile, `probDesc B k`: K-major, no swizzle, leading offset
1024, stride 128, start `B + 2048 (k / 2)`) at element `(r, kk)`, `r < 128` the A row of the read
(`.ws` with M = 64: shared row `r % 64`), `kk < 16`, byte `z < 2`, is at
`B + 2048 (k / 2) + 16 (r % 64) + 1024 (kk / 8) + 2 (kk % 8) + z` (`prob_addr`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

/-- **The address of an A byte of a PV MMA.** -/
theorem prob_addr {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {B k : Nat}
    (hs : s.a = probDesc B k) (haT : s.aTmem = none) {r kk z : Nat} {l : Loc}
    (hkk : kk < 16) (hz : z < 2) (h : s.byteLoc .a (2 * (r * 16 + kk) + z) = some l) :
    l.addr = B + 2048 * (k / 2) + 16 * (r % 64) + 1024 * (kk / 8) + 2 * (kk % 8) + z := by
  unfold TcMma.OperandSpec.byteLoc at h
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs, haT,
    TcMma.Kind.k, TcMma.Kind.width] at h
  have hv := pvD_valid
  simp only [pvD] at hv
  simp [hv] at h
  obtain ⟨hrow, h⟩ := h
  obtain ⟨a, hba, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := (Option.some.inj h).symm
  have h1 := TcShared.byteAddress_none_eq rfl hba
  simp only [TcShared.linear, TcShared.Swizzle.sectors, probDesc, ↓reduceIte] at h1
  show a = _
  rw [h1]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

public section
-- Merged from PvBTile.lean
/-! # The geometry of the value tile a PV MMA reads

B byte `32 col + 2 kk + z` of PV MMA `k'` (column `col < 256`, element `kk < 16`, byte `z < 2`) is
the swizzled linear byte of token `16 (k' / 2) + kk`, feature `256 (k' % 2) + col` of the tile at
`B` (`pv_b_loc`: MN-major, 128-byte swizzle, leading offset 8192, stride 1024, start
`B + 2048 (k' / 2) + 32768 (k' % 2)`: the layout of the key tile read the other way). Its place in
the dequantizer's chunks is `pv_b_addr`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
open PTX MmaFoot

/-- **The location of a PV MMA's B byte.** -/
theorem pv_b_loc {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {B k col kk z : Nat}
    (hs : s.b = valueDesc B k) (hc : col < 256) (hkk : kk < 16) (hz : z < 2) :
    s.byteLoc .b (32 * col + 2 * kk + z) =
      some ⟨.shared, s.lowCta, TensorSwizzle.offset .b128 0
        (linear B (16 * (k / 2) + kk) (256 * (k % 2) + col) z)⟩ := by
  have hv := pvD_valid
  unfold TcMma.OperandSpec.byteLoc
  simp only [hD, pvD, TcMma.Operand.extent, TcMma.Operand.major, CtaGroup.size, hs,
    TcMma.Kind.k, TcMma.Kind.width] at hv ⊢
  have h1 : (32 * col + 2 * kk + z) / 32 = col := by omega
  simp [hv, h1, TcShared.byteAddress, TcShared.linear, TcShared.Swizzle.sectors, valueDesc,
    linear, pvDelta, TcShared.Swizzle.offset]
  refine ⟨hc, ?_⟩
  have h2 : (32 * col + 2 * kk + z) % 2 ≤ 1 := by omega
  simp only [h2, hc, ↓reduceIte, Option.bind_some]
  congr 3
  omega

/-- **A PV MMA's B byte is a byte of a dequantizer chunk**: the byte `2 (F % 8) + z` of the chunk
`(ks, F / 64)` of lane `8 kk + F % 64 / 8`, `ks = k' / 2`, `F = 256 (k' % 2) + col` the feature. -/
theorem pv_b_addr {Bt k col kk z : Nat} (hB : Bt % 1024 = 0) (hkk : kk < 16) (hz : z < 2) :
    TensorSwizzle.offset .b128 0 (linear Bt (16 * (k / 2) + kk) (256 * (k % 2) + col) z) =
      Bt + MemRow.dqChunk (8 * kk + (256 * (k % 2) + col) % 64 / 8) (k / 2)
        ((256 * (k % 2) + col) / 64) + (2 * ((256 * (k % 2) + col) % 8) + z) := by
  have h := dq_swz (Bt := Bt) (y := 16 * (k / 2) + kk) (s := (256 * (k % 2) + col) / 64)
    (c := (256 * (k % 2) + col) % 64 / 8) (w := 2 * ((256 * (k % 2) + col) % 8) + z) hB
    (by omega) (by omega)
  rw [show 8 * ((16 * (k / 2) + kk) % 16) + (256 * (k % 2) + col) % 64 / 8 =
    8 * kk + (256 * (k % 2) + col) % 64 / 8 by omega,
    show (16 * (k / 2) + kk) / 16 = k / 2 by omega] at h
  rw [← h]
  congr 1
  simp only [linear]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.QueryTile
end

public section
-- Merged from PvCellGeom.lean
/-! # The cell of a PV result

A written cell of a PV MMA (M 64, N 256, `.ws`, two column blocks, D at `128 b`, `b < 2`) for
output `(row, col)` is lane `row + 64 (col / 128)`, column `128 b + col % 128` (`pv_cell_geom`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

noncomputable section

/-- **The geometry of a PV result cell.** -/
theorem pv_cell_geom {s : TcMma.OperandSpec} (hD : s.descriptor = pvD) {b row col : Nat}
    (hb : b < 2) {cell : TcMma.Cell}
    (h : TcMma.writeCell s (128 * b) [0, 0, 0, 0] row col = some cell) :
    row < 64 ∧ col < 256 ∧ cell.lane = row + 64 * (col / 128) ∧
      cell.column = 128 * b + col % 128 := by
  have hr : TcMma.resultCell s (128 * b) row col = some cell := by
    simp only [TcMma.writeCell] at h
    split at h
    · cases h
    · cases hr : TcMma.resultCell s (128 * b) row col with
      | none => simp [hr] at h
      | some c =>
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        cases hw : ([0, 0, 0, 0] : List Nat)[((row / (s.descriptor.m /
          s.descriptor.group.size)) * 128 + c.lane) / 32]? <;>
          simp only [hw, Option.bind_none, Option.bind_some, reduceCtorEq] at h
        split at h
        · exact (Option.some.inj h) ▸ rfl
        · cases h
  simp only [TcMma.resultCell, hD, pvD] at hr
  split at hr
  · rename_i hok
    obtain ⟨-, -, hrow, hcol, -⟩ := hok
    simp only [TcMma.columnBlocks, TcMma.halfDatapath] at hr hrow hcol
    simp at hr hrow hcol
    have hs : (CtaGroup.one).size = 1 := rfl
    simp only [hs, show ¬ (64 = 128 * 1) by decide, ↓reduceIte, Nat.div_one,
      Option.some.injEq] at hr
    subst hr
    refine ⟨hrow, hcol, ?_, ?_⟩
    · simp only [show 128 / 64 = 2 by decide, Nat.mod_eq_of_lt hrow]
    · simp only [show 128 / 64 = 2 by decide]
      omega
  · cases hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end

public section
-- Merged from QkAEx.lean
/-! # Every A byte of a QK MMA has a Tensor Memory cell

QK MMA `k` (A at column `256 + 8 k`, M 64, `.ws`, 128 rows of 32 bytes) has for each byte
`index < 4096` of its A operand the cell of `qk_aCell_cell` and byte `index % 4` of its word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
open PTX

/-- **The A cell of byte `index < 4096` of a QK MMA exists**, with byte position `index % 4`. -/
theorem qk_aCell_ex {L : Launch} {g : Nat} {s : TcMma.OperandSpec} {k index : Nat}
    (hk : k < 16) (hs : MmaOps L g s (some (256 + 8 * k)) qkIdesc) (hi : index < 4096) :
    ∃ cell, TcMma.aCell s index = some (cell, index % 4) := by
  obtain ⟨ha, hd, -⟩ := hs
  have hq := qk_desc
  have ho := qk_desc_ok
  rw [hd] at hq ho
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hq ho
  obtain ⟨hm, hn, hg, hh, hb, hw, hrows⟩ := hq
  obtain ⟨hv, -, -⟩ := ho
  have h1 : (256 + 8 * k) % 2 ^ 16 = 256 + 8 * k := Nat.mod_eq_of_lt (by omega)
  have h2 : (256 + 8 * k) / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [TcMma.aCell, ha, Option.bind_some, hw, hm, hg, hh, hrows, Nat.div_one, h1, h2]
  split
  · exact ⟨_, by
      have : index % 32 % 4 = index % 4 := by omega
      rw [this]⟩
  · rename_i hn
    exfalso
    apply hn
    have hws : s.descriptor.ws = true := by rw [MmaFoot.qkD_eq hd]; rfl
    exact ⟨hv, by omega, by omega, .inr (.inr ⟨hws, by omega, trivial⟩)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmemRow
end

public section
-- Merged from QkCellGeom.lean
/-! # The cell of a QK result

A written cell of a QK MMA (M 64, N 128, `.ws`, two column blocks, D at 400) for output
`(row, col)` is lane `row + 64 (col / 64)`, column `400 + col % 64`; the A row of the output is
that lane (`qk_cell_geom`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
open PTX

noncomputable section

/-- **The geometry of a QK result cell.** -/
theorem qk_cell_geom {s : TcMma.OperandSpec} (hD : s.descriptor = qkD) {row col : Nat}
    {cell : TcMma.Cell} (h : TcMma.writeCell s 400 [0, 0, 0, 0] row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell.lane = row + 64 * (col / 64) ∧ cell.column = 400 + col % 64 ∧
      TcMma.operandRow s.descriptor row col = cell.lane := by
  have hr : TcMma.resultCell s 400 row col = some cell := by
    simp only [TcMma.writeCell] at h
    split at h
    · cases h
    · cases hr : TcMma.resultCell s 400 row col with
      | none => simp [hr] at h
      | some c =>
        simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
        cases hw : ([0, 0, 0, 0] : List Nat)[((row / (s.descriptor.m /
          s.descriptor.group.size)) * 128 + c.lane) / 32]? <;>
          simp only [hw, Option.bind_none, Option.bind_some, reduceCtorEq] at h
        split at h
        · exact (Option.some.inj h) ▸ rfl
        · cases h
  simp only [TcMma.resultCell, hD, qkD] at hr
  split at hr
  · rename_i hok
    obtain ⟨-, -, hrow, hcol, -⟩ := hok
    simp only [TcMma.columnBlocks, TcMma.halfDatapath] at hr hrow hcol
    simp at hr hrow hcol
    have hs : (CtaGroup.one).size = 1 := rfl
    simp only [hs, show ¬ (64 = 128 * 1) by decide, ↓reduceIte, Nat.div_one,
      Option.some.injEq] at hr
    subst hr
    refine ⟨hrow, hcol, ?_, rfl, ?_⟩
    · simp only [show 128 / 64 = 2 by decide, Nat.mod_eq_of_lt hrow]
    · simp only [hD, TcMma.operandRow, qkD, TcMma.columnBlocks, hs, Nat.div_one,
        Nat.mod_eq_of_lt hrow]
      simp
  · cases hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.MmaFoot
end
end

end

section

section
public section

/-! # The shared source bytes of an output tile store

An output store's box is the O map's (`mapO`: 64 two-byte columns by 64 rows, 128-byte swizzle).
From a 1024-byte aligned shared base, the slot of column `x`, row `h` and byte `byte` reads the
byte at `128 h + 16 ((x / 8) ^^^ h % 8) + 2 (x % 8) + byte` (`outBox_sharedLoc`), which is byte
`b` of the 4-byte element `el` of the 16-byte chunk `k` of row `h` (`k = x / 8`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- The 128-byte swizzle at a 1024-byte aligned base, within a 128-byte row `h`. -/
theorem swizzle128_row {base h x byte : Nat} (hbase : base % 1024 = 0) (hx : x < 64)
    (hb : byte < 2) :
    TensorSwizzle.offset .b128 base (h * 128 + x * 2 + byte) =
      128 * h + 16 * ((x / 8) ^^^ (h % 8)) + 2 * (x % 8) + byte := by
  have hrow : (h * 128 + x * 2 + byte) / 128 = h := by omega
  have hchunk : (h * 128 + x * 2 + byte) / 16 % 8 = x / 8 := by omega
  have hmask : (base / 128 + h) % 8 = h % 8 := by omega
  have hbyte : (h * 128 + x * 2 + byte) % 16 = 2 * (x % 8) + byte := by omega
  simp only [TensorSwizzle.offset, TensorSwizzle.chunk, TensorSwizzle.mask,
    TensorSwizzle.sectors, BitVec.toNat_xor, hrow, BitVec.toNat_ofNat, hchunk, hmask,
    Nat.mod_mod, hbyte]
  omega

/-- **The source byte of an output store's slot**: a tensor box whose descriptor is an O map
at a 1024-byte aligned base reads byte `b` of element `el` of chunk `k ^^^ h % 8` of row `h`. -/
theorem outBox_sharedLoc {b : TensorBox} {base sH sS sB sq bt : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨b.outer, b.descriptor⟩ : Σ n, Descriptor n) =
      ⟨3, mapO base sH sS sB sq bt fill cls⟩)
    (hal : b.sharedBase.addr % 1024 = 0) (slot : TensorTransfer.Slot b.descriptor) :
    ∃ h < 64, ∃ k < 8, ∃ el < 4, ∃ y < 4, b.sharedLoc slot =
      { b.sharedBase with
        addr := b.sharedBase.addr + (128 * h + 16 * (k ^^^ h % 8) + 4 * el + y) } := by
  obtain ⟨outer, desc, origin, sb, rows⟩ := b
  simp only [Sigma.mk.injEq] at hd
  obtain ⟨rfl, hd⟩ := hd
  cases hd
  have hc : TensorTile.count (mapO base sH sS sB sq bt fill cls).box 0 = 64 := by
    simp [mapO, encodeTiled, TensorTile.count, TensorTile.step]
  have hr : TensorTile.rows (mapO base sH sS sB sq bt fill cls).box = 64 := by
    simp [mapO, encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step]
  obtain ⟨⟨x, hx⟩, ⟨h, hh⟩, ⟨y, hy⟩⟩ := slot
  rw [hc] at hx
  rw [hr] at hh
  have hy2 : y < 2 := by simpa [mapO, encodeTiled, Format.bytes] using hy
  refine ⟨h, hh, x / 8, by omega, (2 * (x % 8) + y) / 4, by omega, (2 * (x % 8) + y) % 4,
    by omega, ?_⟩
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes]
  have hp : TensorTile.count (mapO base sH sS sB sq bt fill cls).box 0 *
      (mapO base sH sS sB sq bt fill cls).format.bytes ⊔
        TensorTile.swizzleWidth (mapO base sH sS sB sq bt fill cls).swizzle = 128 := by
    simp [mapO, encodeTiled, TensorTile.count, TensorTile.step, Format.bytes,
      TensorTile.swizzleWidth]
  have hsw : (mapO base sH sS sB sq bt fill cls).swizzle = .b128 := by
    simp [mapO, encodeTiled]
  have hby : (mapO base sH sS sB sq bt fill cls).format.bytes = 2 := by
    simp [mapO, encodeTiled, Format.bytes]
  rw [hp, hsw, hby, swizzle128_row hal hx hy2]
  congr 1
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The source byte of an output slot, as an equation

`outBox_sharedLoc` (`Lib/OutBox.lean`) only names the parts of the source address; here the slot
at column `x`, row `h` and byte `z` of an output box at a 1024-byte aligned base reads exactly
`base + 128 h + 16 ((x / 8) ^^^ h % 8) + 2 (x % 8) + z` (`outBox_sharedLoc_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- The O map's box has 64 columns. -/
theorem mapO_count (base sH sS sB sq bt : Nat) (fill : Fill) (cls : AllocationClass) :
    TensorTile.count (mapO base sH sS sB sq bt fill cls).box 0 = 64 := by
  simp [mapO, encodeTiled, TensorTile.count, TensorTile.step]

/-- The O map's box has 64 rows. -/
theorem mapO_rows (base sH sS sB sq bt : Nat) (fill : Fill) (cls : AllocationClass) :
    TensorTile.rows (mapO base sH sS sB sq bt fill cls).box = 64 := by
  simp [mapO, encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]

/-- The O map's elements have two bytes. -/
theorem mapO_bytes (base sH sS sB sq bt : Nat) (fill : Fill) (cls : AllocationClass) :
    (mapO base sH sS sB sq bt fill cls).format.bytes = 2 := by
  simp [mapO, encodeTiled, Format.bytes]

/-- **The source byte of an output store's slot**, explicitly. -/
theorem outBox_sharedLoc_eq {b : TensorBox} {base sH sS sB sq bt : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨b.outer, b.descriptor⟩ : Σ n, Descriptor n) =
      ⟨3, mapO base sH sS sB sq bt fill cls⟩)
    (hal : b.sharedBase.addr % 1024 = 0) (slot : TensorTransfer.Slot b.descriptor) :
    b.sharedLoc slot = { b.sharedBase with addr := b.sharedBase.addr +
      (128 * slot.2.1.val + 16 * ((slot.1.val / 8) ^^^ (slot.2.1.val % 8)) +
        2 * (slot.1.val % 8) + slot.2.2.val) } := by
  obtain ⟨outer, desc, origin, sb, rows⟩ := b
  simp only [Sigma.mk.injEq] at hd
  obtain ⟨rfl, hd⟩ := hd
  cases hd
  have hc := mapO_count base sH sS sB sq bt fill cls
  have hr := mapO_rows base sH sS sB sq bt fill cls
  obtain ⟨⟨x, hx⟩, ⟨h, hh⟩, ⟨y, hy⟩⟩ := slot
  rw [hc] at hx
  rw [hr] at hh
  have hy2 : y < 2 := by simpa [mapO, encodeTiled, Format.bytes] using hy
  have hp : TensorTile.count (mapO base sH sS sB sq bt fill cls).box 0 *
      (mapO base sH sS sB sq bt fill cls).format.bytes ⊔
        TensorTile.swizzleWidth (mapO base sH sS sB sq bt fill cls).swizzle = 128 := by
    simp [mapO, encodeTiled, TensorTile.count, TensorTile.step, Format.bytes,
      TensorTile.swizzleWidth]
  have hsw : (mapO base sH sS sB sq bt fill cls).swizzle = .b128 := by
    simp [mapO, encodeTiled]
  have hby : (mapO base sH sS sB sq bt fill cls).format.bytes = 2 := by
    simp [mapO, encodeTiled, Format.bytes]
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes]
  rw [hp, hsw, hby, swizzle128_row hal hx hy2]

/-- **A slot of an output map's descriptor**: column `x < 64`, row `y < 64`, byte `z < 2` is
in range. -/
theorem outDesc_slot {o : Nat} {d : Descriptor o} {base sH sS sB sq bt : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨o, d⟩ : Σ n, Descriptor n) = ⟨3, mapO base sH sS sB sq bt fill cls⟩)
    {x y z : Nat} (hx : x < 64) (hy : y < 64) (hz : z < 2) :
    ∃ slot : TensorTransfer.Slot d, slot.1.val = x ∧ slot.2.1.val = y ∧ slot.2.2.val = z ∧
      TensorTransfer.slotAt d x y z = some slot := by
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hd
  cases hd
  have hc := mapO_count base sH sS sB sq bt fill cls
  have hr := mapO_rows base sH sS sB sq bt fill cls
  have hb := mapO_bytes base sH sS sB sq bt fill cls
  have h1 : x < TensorTile.count (mapO base sH sS sB sq bt fill cls).box 0 := by omega
  have h2 : y < TensorTile.rows (mapO base sH sS sB sq bt fill cls).box := by omega
  have h3 : z < (mapO base sH sS sB sq bt fill cls).format.bytes := by omega
  exact ⟨⟨⟨x, h1⟩, ⟨y, h2⟩, ⟨z, h3⟩⟩, rfl, rfl, rfl, by
    simp only [TensorTransfer.slotAt, h1, h2, h3, dite_true]⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The global byte of an output store's slot

A tensor store through the output map (`mapO`) whose box has the origin `(x₀, 0, q, e)` writes
its slot at column `x`, row `y`, byte `z` to byte `z` of the element `(e, q, y, x₀ + x)` of the
`(b, s_q, 64, 512)` view at the map's base (`out_dest`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- A byte of the query or output view, past the map's origin, is one of its `2 b s_q 64 512`. -/
theorem view_lt {b sq e q hh t y : Nat} (he : e < b) (hq : q < sq) (hh' : hh < 64)
    (ht : t < 512) (hy : y < 2) :
    2 * (((e * sq + q) * 64 + hh) * 512 + t) + y < 2 * b * sq * 64 * 512 := by
  have h1 : e * sq + q + 1 ≤ b * sq := by
    calc e * sq + q + 1 ≤ e * sq + sq := by omega
      _ = (e + 1) * sq := by ring
      _ ≤ b * sq := Nat.mul_le_mul_right _ he
  have h2 : 2 * b * sq * 64 * 512 = 65536 * (b * sq) := by ring
  generalize e * sq + q = x at h1
  rw [h2]
  omega

/-- The issuer of a memory access: a thread's event or one stage of an asynchronous event. -/
abbrev Accessor : Type := AsyncCopy.Ref

/-- **A cache row's byte is inside the cache**. -/
theorem kv_lt {nb bs r y : Nat} (hr : r < nb * (bs / 528)) (hy : y < 528) :
    r * 528 + y < nb * bs := by
  have h1 : (r + 1) * 528 ≤ nb * (bs / 528) * 528 := Nat.mul_le_mul_right _ hr
  have h2 : nb * (bs / 528) * 528 ≤ nb * bs := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self bs 528)
  omega

/-- **The destination of an output store's slot**. -/
theorem out_dest {s : TensorStore.Spec} {base sq b : Nat} {fill : Fill} {cls : AllocationClass}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨3, mapO base 512 32768 (sq * 32768) sq b fill cls⟩)
    {x₀ q e : Nat} (ho : BoxOrigin s.origin [x₀, 0, q, e]) (hr : s.rows = none)
    {x y z : Nat} {l : Loc} (h : TensorStore.writeLoc s x y z = some l) :
    x < 64 ∧ y < 64 ∧ z < 2 ∧ x₀ + x < 512 ∧ q < sq ∧ e < b ∧
      l = ⟨.global, 0, base + 2 * (((e * sq + q) * 64 + y) * 512 + (x₀ + x)) + z⟩ := by
  obtain ⟨⟨outer, desc, org, sb, rows⟩, red⟩ := s
  simp only at hd ho hr
  subst hr
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp hd
  cases hd
  simp only [TensorStore.writeLoc, TensorStore.destination, TensorBox.globalAddress,
    TensorTransfer.globalAddress, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨slot, hsl, addr, hlk, rfl⟩ := h
  have hv : slot.1.val = x ∧ slot.2.1.val = y ∧ slot.2.2.val = z := by
    unfold TensorTransfer.slotAt at hsl
    split_ifs at hsl
    cases hsl
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hx, hy, hz, hco⟩ := tile_coord (d := mapO base 512 32768 (sq * 32768) sq b fill cls)
    (base := base) (sq := sq) (b := b) (fill := fill) (cls := cls) (sH := 512) (sS := 32768)
    (sB := sq * 32768) rfl ho slot
  obtain ⟨e', he, q', hq, y', hy', t, ht, z', hz', c0, c1, c2, c3, c4, ha⟩ :=
    tiled_coord (d := mapO base 512 32768 (sq * 32768) sq b fill cls) rfl hlk
  rw [hco] at c0 c1 c2 c3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at c0 c1 c2 c3
  obtain ⟨hx', hy'', hz''⟩ := hv
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have et : t = x₀ + x := by omega
  have ey : y' = y := by omega
  have eq : q' = q := by omega
  have ee : e' = e := by omega
  have ez : z' = z := by omega
  simp only [Loc.mk.injEq, true_and]
  rw [ha, et, ey, eq, ee, ez]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section
-- Merged from OutCol.lean
/-! # Columns of the output and the bytes of a staged pair

An output column `d < 512` is `128 w + off c + i` (warp `w < 2`, chunk `c < 4`, `i < 64`,
`off = [0, 64, 256, 320]`, `col_decomp`). The slot at column `i` and byte `z` reads byte
`(2 (i % 8) + z) % 4` of the staging word `(2 (i % 8) + z) / 4` of the 16-byte chunk `i / 8`; that
word holds the columns `2 (4 (i / 8) + el)` and the next (`col_word`), and the byte is the byte
`z` of the low column for an even `i` and of the high column for an odd one (`pair_byte`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **An output column** is a warp's, a chunk's and an index of the 64 columns. -/
theorem col_decomp {d : Nat} (hd : d < 512) :
    ∃ w c i, w < 2 ∧ c < 4 ∧ i < 64 ∧ d = 128 * w + [0, 64, 256, 320].getD c 0 + i := by
  rcases (by omega : d < 64 ∨ (64 ≤ d ∧ d < 128) ∨ (128 ≤ d ∧ d < 192) ∨ (192 ≤ d ∧ d < 256) ∨
      (256 ≤ d ∧ d < 320) ∨ (320 ≤ d ∧ d < 384) ∨ (384 ≤ d ∧ d < 448) ∨ 448 ≤ d) with
    h | h | h | h | h | h | h | h
  · exact ⟨0, 0, d, by omega, by omega, by omega, by simp⟩
  · exact ⟨0, 1, d - 64, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 0, d - 128, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 1, d - 192, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨0, 2, d - 256, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨0, 3, d - 320, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 2, d - 384, by omega, by omega, by omega, by simp; omega⟩
  · exact ⟨1, 3, d - 448, by omega, by omega, by omega, by simp; omega⟩

/-- **The word of a slot's byte**: byte `z` of column `i` is byte `s` of the word `el` of the chunk
`i / 8`, whose low column is `i` (even `i`, `s = z`) or `i - 1` (odd `i`, `s = z + 2`). -/
theorem col_word {i z : Nat} (hz : z < 2) :
    ((2 * (i % 8) + z) % 4 = z ∧ i % 2 = 0 ∧ 2 * (4 * (i / 8) + (2 * (i % 8) + z) / 4) = i) ∨
    ((2 * (i % 8) + z) % 4 = z + 2 ∧ i % 2 = 1 ∧
      2 * (4 * (i / 8) + (2 * (i % 8) + z) / 4) + 1 = i) := by
  omega

/-- **A byte of a staged pair** (`bf16Pair`): bytes 0 and 1 of the low number, 2 and 3 of the
high one. -/
theorem pair_byte (x y : ℝ) {s : Nat} (hs : s < 4) :
    (Assumptions.bf16Pair x y).toBytes[s]? =
      some (if s < 2 then (Value.float .bf16 x, s) else (Value.float .bf16 y, s - 2)) := by
  interval_cases s <;>
    simp [Assumptions.bf16Pair, Value.toBytes, Value.bytes, Value.byteAt, FloatFmt.bytes]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OutGeom.lean
/-! # An output slot's source byte is one staging store's word

The output tensor store of warp `w` and chunk `c` reads slot `(x, y, z)` (column, row, byte) at
`16384 w + wg0OutOff c + 128 y + 16 ((x / 8) ^^^ y % 8) + 2 (x % 8) + z` of the staging area; the
staging store `k`, element `el` of thread `t` writes the four bytes at
`16384 (t / 64) + 128 (t % 64) + 16 (k ^^^ t % 8) + wg0OutOff c' + 4 el`. When the byte `s` of the
word is the slot's byte, the thread is `64 w + y`, the chunk and the swizzled 16-byte chunk
agree, and the word is element `(2 (x % 8) + z) / 4` (`out_geom`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- **The staging word of a slot's byte.** -/
theorem out_geom {w c c' x y z t k el s : Nat} (hw : w < 2) (hc : c < 4) (hc' : c' < 4)
    (hx : x < 64) (hy : y < 64) (hz : z < 2) (ht : t < 128) (hk : k < 8) (hel : el < 4)
    (hs : s < 4)
    (h : 16384 * w + MemRow.wg0OutOff c + (128 * y + 16 * ((x / 8) ^^^ (y % 8)) +
        2 * (x % 8) + z) =
      16384 * (t / 64) + 128 * (t % 64) + 16 * (k ^^^ t % 8) + MemRow.wg0OutOff c' +
        4 * el + s) :
    t / 64 = w ∧ t % 64 = y ∧ c' = c ∧ k = x / 8 ∧ el = (2 * (x % 8) + z) / 4 ∧
      s = (2 * (x % 8) + z) % 4 := by
  have hA : (x / 8) ^^^ (y % 8) < 8 := MemRow.swz_lt (t := y) (by omega)
  have hB : k ^^^ t % 8 < 8 := MemRow.swz_lt hk
  have hcc : c' = c ∧ t / 64 = w := by
    interval_cases c <;> interval_cases c' <;> interval_cases w <;>
      simp only [MemRow.wg0OutOff, List.getD_cons_zero, List.getD_cons_succ] at h <;> omega
  obtain ⟨rfl, hw'⟩ := hcc
  have hty : t % 64 = y := by omega
  have hA' : (x / 8) ^^^ (y % 8) = k ^^^ t % 8 := by omega
  have hm : t % 8 = y % 8 := by omega
  rw [hm] at hA'
  have hk' : k = x / 8 := by
    have := congrArg (· ^^^ (y % 8)) hA'
    simpa [Nat.xor_assoc] using this.symm
  refine ⟨hw', hty, rfl, hk', ?_, ?_⟩ <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OutLdLen.lean
/-! # The output loads return 64 words

The four chunk loads of the epilogue (pcs 1201, 1361, 1519, 1676) are `.32x32b`, unreduced, of
64 registers, so their events return 64 words. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Static check**: the epilogue's chunk loads are `.32x32b`, unreduced, of 64 registers. -/
theorem code_outLd : [1201, 1361, 1519, 1676].all (fun pc => match kernel.code[pc]? with
    | some ins => match ins.op with
      | .tcLd ds _ .s32x32b none => decide (ds.length = 64)
      | _ => false
    | none => false) = true := by
  decide +kernel

/-- **An epilogue chunk load returns 64 words.** -/
theorem outLdLen (_hpre : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) (hpc : e.pc ∈ [1201, 1361, 1519, 1676]) :
    vals.length = 64 := by
  obtain ⟨ins, ds, ta, sh', red, hc, hop, hl⟩ := tcLoadSource hX he hk
  have h := List.all_eq_true.mp code_outLd e.pc hpc
  simp only [hc] at h
  rw [hop] at h
  cases sh' <;> cases red <;> simp at h
  rw [hl (by intro s hs; cases hs)]
  exact h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OutWrite.lean
/-! # An in-range slot of an output store has a destination

A tile store through the output map with the origin `(x₀, 0, q, e)`, `x₀ + 64 ≤ 512`, `q < s_q`,
`e < b` (`tile_inBounds`) writes each slot `(x, y, z)` of its box (`x, y < 64`, `z < 2`):
`writeLoc` is a location (`out_writeLoc_some`), and `out_dest` names it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor

/-- **Every in-range slot of an in-bounds output store has a destination.** -/
theorem out_writeLoc_some {s : TensorStore.Spec} {base sq b : Nat} {fill : Fill}
    {cls : AllocationClass}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) =
      ⟨3, mapO base 512 32768 (sq * 32768) sq b fill cls⟩)
    {x₀ q e : Nat} (ho : BoxOrigin s.origin [x₀, 0, q, e]) (hr : s.rows = none)
    (hx₀ : x₀ + 64 ≤ 512) (hq : q < sq) (he : e < b) {x y z : Nat} (hx : x < 64) (hy : y < 64)
    (hz : z < 2) : ∃ l, TensorStore.writeLoc s x y z = some l := by
  obtain ⟨⟨outer, desc, org, sb, rows⟩, red⟩ := s
  simp only at hd ho hr
  subst hr
  obtain ⟨slot, -, -, -, hsl⟩ := outDesc_slot hd hx hy hz
  have hob := tile_inBounds hd hx₀ hq he ho
  have hin : TensorAddress.InBounds (geometry desc) (TensorTransfer.coord desc org none slot) := by
    by_contra hn
    exact hob ⟨slot, hn⟩
  obtain ⟨rfl, hd'⟩ := Sigma.mk.inj_iff.mp hd
  cases hd'
  have hby : slot.2.2.val <
      (geometry (mapO base 512 32768 (sq * 32768) sq b fill cls)).elementBytes := by
    simp only [geometry, mapO, encodeTiled, Format.bytes]
    have := slot.2.2.isLt
    simpa [mapO, encodeTiled, Format.bytes] using this
  simp only [TensorStore.writeLoc, hsl, Option.bind_some, TensorStore.destination,
    TensorBox.globalAddress, TensorTransfer.globalAddress, TensorAddress.lookup, hby,
    and_true]
  split_ifs with hc
  · exact ⟨_, rfl⟩
  · exact absurd hin hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from RsLdLen.lean
/-! # The length of the rescale loads

The four chunk loads of the rescale arm (pcs 716, 817, 918, 1019) are `.32x32b`, unreduced, of 64
registers, so their events return 64 words (as the epilogue's, `outLdLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Static check**: the rescale arm's chunk loads are `.32x32b`, unreduced, of 64 registers. -/
theorem code_rsLd : [716, 817, 918, 1019].all (fun pc => match kernel.code[pc]? with
    | some ins => match ins.op with
      | .tcLd ds _ .s32x32b none => decide (ds.length = 64)
      | _ => false
    | none => false) = true := by
  decide +kernel

/-- **A rescale chunk load returns 64 words.** -/
theorem rsLdLen (_hpre : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) {i : EvId} {e : Event}
    (he : X.get i = some e) {a : Nat} {vals : List Value} {sh : TcShape}
    (hk : e.kind = .tc (.ld a vals sh)) (hpc : e.pc ∈ [716, 817, 918, 1019]) :
    vals.length = 64 := by
  obtain ⟨ins, ds, ta, sh', red, hc, hop, hl⟩ := tcLoadSource hX he hk
  have h := List.all_eq_true.mp code_rsLd e.pc hpc
  simp only [hc] at h
  rw [hop] at h
  cases sh' <;> cases red <;> simp at h
  rw [hl (by intro s hs; cases hs)]
  exact h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

section
public section

/-! # The sites and control registers of the index warp

Warp 7 of warpgroup 1 (all 32 lanes; pcs 2332–2586 and the `ret` at 3611) has 19 event
instructions and the return. Its sites, read from the PTX:

* the two length loads (`lenA`, `lenB`, `ld.global.nc.s32`, each skipped for a null pointer);
* the main cache's blocks: the first block's index pair (`pre`, `ld.global.nc.v2.s32`, before the
  loop), the next block's pair (`pf`, skipped on the last block), the wait on
  `valid_coord_free[slot]` (`wA`), the two butterfly shuffles of the validity bits (`sA1`, `sA2`),
  the coordinate pair's store (`stA`, `st.shared.v2.b32`), the quad's validity byte (`bA`,
  `st.shared.b8`, lanes `0 mod 4`) and the arrival on `valid_coord_ready[slot]` (`arrA`);
* the extra cache's blocks, the same sites (`xpre`, `xpf`, `wB`, `sB1`, `sB2`, `stB`, `bB`,
  `arrB`), continuing the same 4-slot ring;
* named barrier 12 (`bar`) and the return (`exit`).

`sites_pcs`: the sites' pcs are exactly the region's event instructions (by evaluation of the
decoded program). Since this file is below the roles, the warpgroup-1 head (`Wg1/`) can name the
index warp's first event (`Lib/IndexVal.lean`).

**Control registers** (`ixCtl`): the index values the loads return and everything computed from
them (the coordinates, the validity bits and the shuffles' words) are data, havocked by the
control machine: no branch, no event address and no store address reads them (read from the
PTX); so is the lane's mask shift `%r40`. The lengths, the loops' counters, the ring's slot and
parity, the barrier words, the store addresses, the parameters the index warp reads (strides,
pages, the index arrays' bases), the index rows' offsets and the pair loads' addresses and
position words are control registers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

inductive IxSite where
  | lenA | lenB
  | pre | pf | wA | sA1 | sA2 | stA | bA | arrA
  | xpre | xpf | wB | sB1 | sB2 | stB | bB | arrB
  | bar | exit
  deriving DecidableEq

@[expose]
def IxSite.pc : IxSite → Nat
  | .lenA => 2360 | .lenB => 2365
  | .pre => 2403 | .pf => 2429 | .wA => 2446 | .sA1 => 2464 | .sA2 => 2467 | .stA => 2471
  | .bA => 2474 | .arrA => 2476
  | .xpre => 2501 | .xpf => 2517 | .wB => 2534 | .sB1 => 2553 | .sB2 => 2556 | .stB => 2560
  | .bB => 2563 | .arrB => 2565
  | .bar => 2585 | .exit => 3611

/-- The number of elements of a site's access: the index pairs' loads and the coordinate pairs'
stores have two. -/
@[expose]
def IxSite.elems : IxSite → Nat
  | .pre | .pf | .stA | .xpre | .xpf | .stB => 2
  | _ => 1

/-- Every site, in program order. -/
@[expose]
def IxSite.all : List IxSite :=
  [.lenA, .lenB, .pre, .pf, .wA, .sA1, .sA2, .stA, .bA, .arrA, .xpre, .xpf, .wB, .sB1, .sB2,
    .stB, .bB, .arrB, .bar, .exit]

/-- The index warp's region (the region `Common/Sites.lean` names `index`). -/
@[expose]
def ixRegion : SiteRegion := ⟨[(2332, 2588), (3611, 3612)], [2587, 3611]⟩

/-- **The sites are the region's event instructions**, in program order. -/
theorem IxSite.sites_pcs : IxSite.all.map IxSite.pc = SiteRegion.sites kernel ixRegion := by
  kernel_rfl

/-- The data registers of the index warp (ranges of register ids): the registers that are not
control words, the index pairs' words (`%r2515`-`%r2518`, `%r2523`-`%r2526`) and the values the
code computes from them that live across an event (the quotients and remainders by the page size,
the stored coordinates) being named by the facts (`ixPairs`, `Lib/IndexVal.lean`). -/
@[expose]
def ixData : List (Nat × Nat) :=
  [(21, 28), (36, 43), (562, 562), (580, 580), (582, 584), (590, 590),
   (593, 593), (599, 599), (603, 603), (611, 611), (620, 622), (628, 628), (631, 631),
   (637, 637), (639, 639), (642, 642), (3027, 3032), (3034, 3040), (3042, 3042), (3044, 3044)]

/-- A control register of the index warp: not a data register. -/
@[expose]
def ixCtl (r : Nat) : Bool := !ixData.any fun (a, b) => Nat.ble a r && Nat.ble r b

/-- The control registers live at program counter `pc`. -/
@[expose]
noncomputable def ixLive (pc : Nat) : List Nat := (Regs.liveBefore pc).filter ixCtl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The index warp's control words, register table and first event

A state of the index warp's control machine (`Index/Machine.lean`) carries the control words
`IxCtl`: the two lengths (`l0`, `l1`: `%r2968`, `%r2969`, the parameters unless a length pointer
is set, then the loaded word), the main loop's block counter and negative counter (`cnt`, `neg`:
`%r2972`, `%r2970`), the ring's slot and parity (`slot`, `par`: `%r2977`, `%rs456`, shared by the
two loops; the code keeps them in `0..3` and `0..1`, so they are a `Fin 4` and a `Bool`: a step
proof splits on them where the code `selp`s on them, and every slot and parity word is a
literal), and the extra loop's block counter and negative counter (`xb`, `xn`: `%r2980`, which
starts as the main cache's block count, and `%r2978`). `ixVals` states each control register as
the code's term over the launch, the parameters and these words.

`ixFirst`: the warp's first event after the parameter prefix (pcs 2332–2359), which warpgroup 1's
head walks: the return for a CTA beyond the batch, else the first length load a set pointer asks
for, else the lengths are the parameters and the code's tests on them decide (`ixLens`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The index warp's control words. -/
structure IxCtl where
  l0 : BitVec 64 := 0
  l1 : BitVec 64 := 0
  cnt : BitVec 64 := 0
  neg : BitVec 64 := 0
  slot : Fin 4 := 0
  par : Bool := false
  xb : BitVec 64 := 0
  xn : BitVec 64 := 0
  /-- The main loop's position word (`%r2513`), its pair load's address (`%rd1040`) and the
  extra loop's position word (`%r2521`): set to their first values at the loops' entries,
  advanced by the code's own operations at a block's end. -/
  wpos : BitVec 64 := 0
  aptr : BitVec 64 := 0
  xa : BitVec 64 := 0
  /-- The main loop's current pair (`%r2516`, `%r2515`: `m0`, `m1`) and next pair (`%r2518`,
  `%r2517`: `n0`, `n1`), and the extra loop's (`%r2524`, `%r2523`: `e0`, `e1`; `%r2526`,
  `%r2525`: `f0`, `f1`): the words the pair loads returned. -/
  m0 : BitVec 64 := 0
  m1 : BitVec 64 := 0
  n0 : BitVec 64 := 0
  n1 : BitVec 64 := 0
  e0 : BitVec 64 := 0
  e1 : BitVec 64 := 0
  f0 : BitVec 64 := 0
  f1 : BitVec 64 := 0
  /-- The words the block's two shuffles received (`%r149`, `%r152` of the code's names; the
  registers 607 and 610, 646 and 649 of the extra loop): the partner lanes' sent words, kept raw
  because the machine does not know a received value to be a 32-bit word. -/
  rv1 : Value := .pred false
  rv2 : Value := .pred false

/-! ### The code's terms -/

/-- The padded length (pcs 2366–2370, 2372–2376), its floor at 64 (`%r568`), the padded total
(`%r576`), the block count (`%r503`), the main cache's block count (`%r2980`) and the main loop's
(`%r504`). -/
abbrev ixPad (a : BitVec 64) : BitVec 64 :=
  andi (add32 (addi a 63) (shru (shrs (addi a 63) 31) 26)) (-64)
abbrev ixMax (a : BitVec 64) : BitVec 64 := max32 (ixPad a) (i32 64)
abbrev ixTot (a b : BitVec 64) : BitVec 64 :=
  add32 (add32 (addi b 63) (ixMax a)) (sub32 (ixPad b) (addi b 63))
abbrev ixNblk (a b : BitVec 64) : BitVec 64 :=
  shrs (add32 (ixTot a b) (shru (shrs (ixTot a b) 31) 26)) 6
abbrev ixNmain (a : BitVec 64) : BitVec 64 := shru (ixMax a) 6
abbrev ixNmin (a b : BitVec 64) : BitVec 64 := min32 (ixNmain a) (ixNblk a b)

/-- The lane (`%r466`), the lane's coordinate pair in a slot (`%r505`), a slot's barrier base
(`%r507`, `%r510`), the parity word of a wait (`%r586`), and whether the lane skips the validity
byte (`%p20`, `%p35`: not `0 mod 4`). -/
abbrev ixLane (L : Launch) (g : Nat) : BitVec 64 := andi (tw L g) 31
abbrev ixRowB (L : Launch) (g : Nat) : BitVec 64 := add32 (sbw L) (shl (ixLane L g) 3)
abbrev ixSlotW (s : Fin 4) : BitVec 64 := i32 (s.val : Int)
@[expose, reducible] def ixParB : Bool → BitVec 64
  | true => i16 1
  | false => i16 0
abbrev ixSlotB (L : Launch) (s : Fin 4) : BitVec 64 := add32 (sbw L) (shl (ixSlotW s) 3)
abbrev ixParW (p : Bool) : BitVec 64 := andi (zext16w (xor16 (ixParB p))) 255
abbrev ixSkipB (L : Launch) (g : Nat) : Bool := scmpi .ne .b (andi (tw L g) 3) 0

/-- The index rows' words (pcs 2335–2393, 2410–2413, 2504–2507): the CTA's offsets into the two
index arrays (`%rd24`, `%rd25`), a block's token row stride (`%r48`, `%r51`: the block stride
divided by 528) and the first pair loads' addresses (`%rd44`, `%rd52`). -/
abbrev ixCtaX (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (ctaidX L g)
abbrev ixRow0 (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (sext (mul32 (pw P.topk) (ixCtaX L g))) (sext (mul32 (pw (P.s_q * P.topk)) (r2W L g)))
abbrev ixRow1 (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (pw8 P.extraIndicesBase) (shl64 (add64 (sext (mul32 (pw P.extra_topk) (ixCtaX L g)))
    (mulWideR .s (pw (P.s_q * P.extra_topk)) (r2W L g))) 2)
abbrev ixDiv528 (x : BitVec 64) : BitVec 64 :=
  add32 (shrs (mulhi x 1041204193) 7) (shru (mulhi x 1041204193) 31)
abbrev ixLane2 (L : Launch) (g : Nat) : BitVec 64 := shl (ixLane L g) 1
abbrev ixAddr0 (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (add64 (pw8 P.indicesBase) (shl64 (ixRow0 P L g) 2)) (mulWide .u (ixLane2 L g) 4)
abbrev ixAddr1 (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (ixRow1 P L g) (mulWide .u (ixLane2 L g) 4)
/-- The first values of the loop words `wpos`, `aptr`, `xa` (pcs 2414–2419, 2508). -/
abbrev ixPos0 (L : Launch) (g : Nat) : BitVec 64 := addi (ixLane2 L g) 1
abbrev ixApB (P : Params) (L : Launch) (g : Nat) : BitVec 64 :=
  add64 (add64 (mulWide .u (ixLane L g) 8) (shl64 (ixRow0 P L g) 2)) (pw8 P.indicesBase)
abbrev ixAp0 (P : Params) (L : Launch) (g : Nat) : BitVec 64 := addi64 (ixApB P L g) 256
abbrev ixXa0 (L : Launch) (g : Nat) : BitVec 64 := or32 (ixLane2 L g) (i32 64)

/-- The ring's parity after a block (pcs 2477–2481): it flips after slot 3. The slot advances
mod 4 (pcs 2482–2487). -/
@[expose]
def ixParNext (p : Bool) (s : Fin 4) : Bool := p != decide (s = 3)

/-! ### The register table -/

section
variable (P : Params) (L : Launch) (g : Nat) (c : IxCtl)

/-- The launch's and the set-up's control registers: the lane's words, the length pointers and
addresses, the lengths and block counts, and the branch predicates on them. -/
@[expose]
def ixSetup : List (Nat × Value) :=
  [(460, w32 (r2W L g)), (466, w32 (ixLane L g)), (Regs.param0Base, .ptr 64 false
        (.param (param "0")) 0),
   (459, w32 (BitVec.ofNat 64 (ctaidX L g))), (461, w32 (tw L g)), (559, w32 (pw P.b)),
   (499, w32 (shl (ixLane L g) 3)), (500, w32 (andi (tw L g) 3)),
   (498, w32 (andi (shl (tw L g) 1) 6)),
   (501, w32 (shru (ixLane L g) 2)), (505, w32 (ixRowB L g)),
   (Regs.ixSkipExtraA, .pred (ixSkipB L g)), (Regs.ixSkipExtraB, .pred (ixSkipB L g)),
   (Regs.ixPastBatch, .pred (scmp .ge .s (r2W L g) (pw P.b))),
   (3009, .bits 64 (pw8 (P.topkLenBase.getD 0))),
   (Regs.ixNoMainLen, .pred (eqz64 (pw8 (P.topkLenBase.getD 0)))),
   (3010, .bits 64 (pw8 (P.extraTopkLenBase.getD 0))),
   (Regs.ixNoExtraLen, .pred (eqz64 (pw8 (P.extraTopkLenBase.getD 0)))),
   (3023, .bits 64 (add64 (pw8 (P.topkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (3025, .bits 64 (add64 (pw8 (P.extraTopkLenBase.getD 0)) (mulWide .u (r2W L g) 4))),
   (2968, w32 c.l0), (2969, w32 c.l1), (503, w32 (ixNblk c.l0 c.l1)),
   (504, w32 (ixNmin c.l0 c.l1)),
   (Regs.ixNoMainBlock, .pred (scmpi .lt .s (ixNmin c.l0 c.l1) 1)), (Regs.ixSkipMain, .pred
       (scmpi .lt .s (ixNmin c.l0 c.l1) 1)),
   (659, w32 (i32 12)), (660, w32 (i32 384)),
   (490, w32 (pw P.blockStride)), (491, w32 (pw P.extraBlockStride)),
   (492, w32 (pw (P.s_q * P.topk))), (493, w32 (mul32 (pw P.topk) (ixCtaX L g))),
   (494, w32 (pw (P.s_q * P.extra_topk))), (495, w32 (mul32 (pw P.extra_topk) (ixCtaX L g))),
   (496, w32 (ixLane2 L g)), (560, w32 (pw P.topk)), (561, w32 (pw P.extra_topk)),
   (497, w32 (pw P.page)),
   (502, w32 (pw P.extraPage)), (506, w32 (ixDiv528 (pw P.blockStride))),
   (509, w32 (ixDiv528 (pw P.extraBlockStride))),
   (3011, .bits 64 (pw8 P.indicesBase)), (3012, .bits 64 (pw8 P.extraIndicesBase)),
   (3013, .bits 64 (ixRow0 P L g)), (3014, .bits 64 (ixRow1 P L g)),
   (3033, .bits 64 (ixAddr0 P L g)), (3041, .bits 64 (ixAddr1 P L g))]

/-- The loops' control registers: counters, slot and parity, the waits' and arrivals' words, the
store addresses and the back-edges' tests. -/
@[expose]
def ixLoop : List (Nat × Value) :=
  [(456, .bits 16 (ixParB c.par)), (2977, w32 (ixSlotW c.slot)), (2970, w32 c.neg),
   (2972, w32 c.cnt),
   (2980, w32 c.xb), (2978, w32 c.xn),
   (Regs.ixMainDone, .pred (scmp .ge .s c.cnt (ixNmin c.l0 c.l1))), (Regs.ixMainRemain, .pred
       (scmpi .ne .b c.neg 0)),
   (Regs.ixNoExtraBlock, .pred (scmp .ge .s c.xb (ixNblk c.l0 c.l1))),
   (Regs.ixSkipExtra, .pred (scmp .ge .s c.xb (ixNblk c.l0 c.l1))),
   (Regs.ixExtraDone, .pred (scmp .ge .s c.xb (ixNblk c.l0 c.l1))), (Regs.ixExtraRemain, .pred
       (scmpi .ne .b c.xn 0)),
   (507, w32 (ixSlotB L c.slot)), (510, w32 (ixSlotB L c.slot)),
   (585, w32 (addi (ixSlotB L c.slot) 222872)), (623, w32 (addi (ixSlotB L c.slot) 222872)),
   (586, w32 (ixParW c.par)), (624, w32 (ixParW c.par)),
   (587, w32 (i32 10000000)), (625, w32 (i32 10000000)),
   (612, w32 (add32 (ixRowB L g) (shl (ixSlotW c.slot) 8))),
   (651, w32 (add32 (ixRowB L g) (shl (ixSlotW c.slot) 8))),
   (613, w32 (add32 (ixSlotB L c.slot) (shru (ixLane L g) 2))),
   (652, w32 (add32 (ixSlotB L c.slot) (shru (ixLane L g) 2))),
   (614, w32 (addi (ixSlotB L c.slot) 222840)), (653, w32 (addi (ixSlotB L c.slot) 222840)),
   (2979, w32 c.xa)]

/-- The extra loop's next pair's address (`%rd54`, pcs 2515–2516) for the position word `x`. -/
abbrev ixXad (x : BitVec 64) : BitVec 64 := add64 (ixRow1 P L g) (mulWide .u x 4)

/-- The loops' position words and next pairs' addresses. -/
@[expose]
def ixMainW : List (Nat × Value) :=
  [(2971, w32 c.wpos), (4029, .bits 64 c.aptr), (3043, .bits 64 (ixXad P L g c.xa))]

/-- The unsigned quotient of the low 32 bits of two index words. -/
abbrev divu32 (x y : BitVec 64) : BitVec 64 :=
  intBits 32 ((intOf .u 32 (truncBits 32 x)).tdiv (intOf .u 32 (truncBits 32 y)))

/-- The received value's bit pattern as a word, with zero for a value without a pattern. -/
@[expose]
def rvw (v : Value) : BitVec 64 :=
  match v with
  | .bits _ x => x
  | _ => (v.bitPattern.map (BitVec.ofNat 64)).getD 0

/-- The coordinate word the code stores for an index word `x` with the page size `pg`, the block's
token rows `bs` and the validity `ok` of its position: `x / pg * bs + (x - x / pg * pg)`, else
`-1` (pcs 2453-2454, 2460-2461, 2541-2542, 2549-2550). -/
abbrev ixCoord (x pg bs : BitVec 64) (ok : Bool) : BitVec 64 :=
  sel ok (mad32 (divu32 x pg) bs (sub32 x (mul32 (divu32 x pg) pg))) (i32 (-1))

/-- The validity of a main word at position `p`: the index is not `-1` and `p` is below the
length (pcs 2449-2451, 2455-2457). -/
abbrev ixOk (x p len : BitVec 64) : Bool := scmpi .ne .b x (-1) && scmp .lt .s p len

/-- The index pairs' words and what the code computes from them across an event: the positions
below the lengths (`%r588`, `%r626`), the quotients and remainders by the page size (pcs
2432-2437, 2520-2525) and the two stored coordinates (`%r142`, `%r146` and their extra twins). -/
@[expose]
def ixPairs : List (Nat × Value) :=
  [(2974, w32 c.m0), (2973, w32 c.m1), (2976, w32 c.n0), (2975, w32 c.n1),
   (2982, w32 c.e0), (2981, w32 c.e1), (2984, w32 c.f0), (2983, w32 c.f1),
   (588, w32 (addi c.wpos (-1))),
   (589, w32 (divu32 c.m0 (pw P.page))), (592, w32 (divu32 c.m1 (pw P.page))),
   (591, w32 (sub32 c.m0 (mul32 (divu32 c.m0 (pw P.page)) (pw P.page)))),
   (594, w32 (sub32 c.m1 (mul32 (divu32 c.m1 (pw P.page)) (pw P.page)))),
   (600, w32 (ixCoord c.m0 (pw P.page) (ixDiv528 (pw P.blockStride))
     (ixOk c.m0 (addi c.wpos (-1)) c.l0))),
   (604, w32 (ixCoord c.m1 (pw P.page) (ixDiv528 (pw P.blockStride)) (ixOk c.m1 c.wpos c.l0))),
   (626, w32 (addi c.xa (-64))),
   (627, w32 (divu32 c.e0 (pw P.extraPage))), (630, w32 (divu32 c.e1 (pw P.extraPage))),
   (629, w32 (sub32 c.e0 (mul32 (divu32 c.e0 (pw P.extraPage)) (pw P.extraPage)))),
   (632, w32 (sub32 c.e1 (mul32 (divu32 c.e1 (pw P.extraPage)) (pw P.extraPage)))),
   (638, w32 (ixCoord c.e0 (pw P.extraPage) (ixDiv528 (pw P.extraBlockStride))
     (ixOk c.e0 (addi c.xa (-64)) c.l1))),
   (643, w32 (ixCoord c.e1 (pw P.extraPage) (ixDiv528 (pw P.extraBlockStride))
     (ixOk c.e1 (addi c.xa (-63)) c.l1)))]

/-- The first and second positions' tests of the main loop's lane, of the extra loop's. -/
abbrev okM0 (c : IxCtl) : Bool := ixOk c.m0 (addi c.wpos (-1)) c.l0
abbrev okM1 (c : IxCtl) : Bool := ixOk c.m1 c.wpos c.l0
abbrev okE0 (c : IxCtl) : Bool := ixOk c.e0 (addi c.xa (-64)) c.l1
abbrev okE1 (c : IxCtl) : Bool := ixOk c.e1 (addi c.xa (-63)) c.l1

/-- The validity bits of a lane's pair of positions, shifted to its place in the quad's byte
(`%r140`-`%r147` of the code: `selp` 1 or 0 on the first position's test, 2 or 0 on the second's,
their `or`, shifted left by twice the lane's place in its quad (`%r498`)). -/
abbrev ixQuadW (L : Launch) (g : Nat) (a b : Bool) : BitVec 64 :=
  shlr (or32 (sel b (i32 2) (i32 0)) (sel a (i32 1) (i32 0))) (andi (shl (tw L g) 1) 6)

/-- The shuffled words and the validity byte (pcs 2462-2474, 2551-2563): the lane's shifted bits
(`%r605`, `%r644`), the word its first shuffle sends (`cvt.s32.s8` of it: `%r606`, `%r645`), the
word after the first received word (`%r608`, `%r647`) and the word its second shuffle sends
(`%r609`, `%r648`), and the byte the quad's lane stores (`%r508`, `%r511`). -/
@[expose]
def ixQuad : List (Nat × Value) :=
  let a := ixQuadW L g (okM0 c) (okM1 c)
  let x := ixQuadW L g (okE0 c) (okE1 c)
  [(598, w32 (sel (okM0 c) (i32 1) (i32 0))), (601, w32 (sel (okM1 c) (i32 2) (i32 0))),
   (602, w32 (or32 (sel (okM1 c) (i32 2) (i32 0)) (sel (okM0 c) (i32 1) (i32 0)))),
   (636, w32 (sel (okE0 c) (i32 1) (i32 0))), (640, w32 (sel (okE1 c) (i32 2) (i32 0))),
   (641, w32 (or32 (sel (okE1 c) (i32 2) (i32 0)) (sel (okE0 c) (i32 1) (i32 0)))),
   (605, w32 a), (606, cvts8 a), (608, w32 (or32 (rvw c.rv1) a)),
   (609, cvts8 (or32 (rvw c.rv1) a)), (508, w32 (or32 (or32 (rvw c.rv1) a) (rvw c.rv2))),
   (644, w32 x), (645, cvts8 x), (647, w32 (or32 (rvw c.rv1) x)),
   (648, cvts8 (or32 (rvw c.rv1) x)), (511, w32 (or32 (or32 (rvw c.rv1) x) (rvw c.rv2)))]

/-- **The register table.** -/
@[expose]
def ixVals : List (Nat × Value) :=
  ixLoop L g c ++ ixSetup P L g c ++ ixMainW P L g c ++ ixPairs P c ++ ixQuad L g c

/-- The value of register `r` for the control words `c`. A `match` rather than `Option.getD`: two
tables' values are compared after the lookups reduce, not by their lists' remaining entries. -/
@[expose]
def ixVal (r : Nat) : Value :=
  match (ixVals P L g c).lookup r with
  | some v => v
  | none => .pred false

/-- The facts at site `s` with the control words `c`: the control registers live there. -/
abbrev ixFacts (s : IxSite) : List (Nat × Value) := factsFrom (ixLive s.pc) (ixVal P L g c)
end

/-! ### The first event -/

/-- After the main cache's blocks (pcs 2495–2503; the extra loop's current pair is zeroed at
pcs 2496-2497): named barrier 12 when the extra cache has no block, else the extra cache's first
index pair. -/
@[expose, irreducible] def ixMainDone (c : IxCtl) : IxSite × IxCtl :=
  let c1 := { c with e0 := 0, e1 := 0 }
  if scmp .ge .s c.xb (ixNblk c.l0 c.l1) then (.bar, c1) else (.xpre, c1)

/-- The main loop skipped (pcs 2406–2409): the ring at slot 0, parity 0. -/
@[expose, irreducible] def ixNoMain (c : IxCtl) : IxSite × IxCtl :=
  ixMainDone { c with slot := 0, par := false }

/-- After the lengths (pcs 2366–2398): the extra loop's counter starts as the main cache's block
count, the main loop's current pair is zero (pcs 2396-2397); the first index pair when the main
loop has a block. -/
@[expose, irreducible] def ixLens (c : IxCtl) : IxSite × IxCtl :=
  let c1 := { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 }
  if scmpi .lt .s (ixNmin c1.l0 c1.l1) 1 then ixNoMain c1 else (.pre, c1)

/-- After the first length (pcs 2361–2362): the second length's load if its pointer is set. -/
@[expose, irreducible] def ixAfterA (P : Params) (c : IxCtl) : IxSite × IxCtl :=
  if eqz64 (pw8 (P.extraTopkLenBase.getD 0)) then ixLens c else (.lenB, c)

/-- The control words at the first event: the lengths are the parameters. -/
abbrev ixCtl0 (P : Params) : IxCtl where
  l0 := pw P.topk
  l1 := pw P.extra_topk

/-- **The index warp's first event** (pcs 2332–2359): the return beyond the batch, else the
length loads the set pointers ask for; the lengths start as the parameters. -/
@[expose, irreducible] def ixFirst (P : Params) (L : Launch) (g : Nat) : IxSite × IxCtl :=
  let c : IxCtl := ixCtl0 P
  if scmp .ge .s (r2W L g) (pw P.b) then (.exit, c)
  else if eqz64 (pw8 (P.topkLenBase.getD 0)) then ixAfterA P c else (.lenA, c)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The index pair loads' address words as numbers

-- domain: valid-rows

For a thread of the CTA (`ctaidX L g = q`, `ctaidY L g = e`, lane `tidOf L g % 32`) the code's
address words of the two index arrays (`Lib/IndexVal.lean`) are the numbers

* main: `indicesBase + 4 ((e s_q + q) topk) + 8 lane` (`ixAddr0_val`, `ixApB_val`),
* extra: `extraIndicesBase + 4 ((e s_q + q) extra_topk) + 8 lane` (`ixAddr1_val`),
  and the loop word's next-pair address `ixXad_val`;

no step wraps (`Pre.topkRange`, `Pre.indicesRange`, `Pre.extraTopkRange` and
`Pre.extraIndexBatchOffsetLt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem ixA_pw {x : Nat} (h : x < 2 ^ 32) : pw x = W x := by
  simp only [pw, leNat_eq, pow_zero, Nat.div_one, W]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The lane word: `tid % 32`. -/
theorem ixA_lane (hp : Pre P L m) (g : Nat) : ixLane L g = W (tidOf L g % 32) := by
  have h := tidOf_lt hp g
  exact andi_W_31 h

theorem ixA_lane2 (hp : Pre P L m) (g : Nat) : ixLane2 L g = W (tidOf L g % 32 * 2) := by
  have h := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  rw [ixLane2, ixA_lane hp]
  exact shl1_W (by omega)

/-- The main index row (in words). -/
theorem ixRow0_val (hp : Pre P L m) (g : Nat) :
    ixRow0 P L g = W (ctaidX L g * P.topk + ctaidY L g * (P.s_q * P.topk)) := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  have h1 := hp.topkRange
  have h2 := hp.mainIndexBatchOffsetLt he
  have hq' : ctaidX L g * P.topk < 2 ^ 31 := by
    have := Nat.mul_le_mul_right P.topk (Nat.le_of_lt hq)
    omega
  have hc : ixCtaX L g = W (ctaidX L g) := rfl
  have hr : r2W L g = W (ctaidY L g) := rfl
  have hk := hp.topkAdd63Lt
  have hX := hp.sqLt
  have hY := hp.bLt
  have hm : mul32 (pw P.topk) (ixCtaX L g) = W (P.topk * ctaidX L g) := by
    rw [ixA_pw (by omega), hc]
    exact mul32_W (by omega) (by omega) (by rw [Nat.mul_comm]; omega)
  have hm2 : mul32 (pw (P.s_q * P.topk)) (r2W L g) = W (P.s_q * P.topk * ctaidY L g) := by
    rw [ixA_pw (by omega), hr]
    exact mul32_W (by omega) (by omega) (by rw [Nat.mul_comm]; omega)
  simp only [ixRow0, hm, hm2]
  rw [sext_W (by rw [Nat.mul_comm]; omega), sext_W (by rw [Nat.mul_comm]; omega), add64_W]
  congr 1
  rw [Nat.mul_comm P.topk, Nat.mul_comm (P.s_q * P.topk)]

/-- The extra index row's address word (in bytes). -/
theorem ixRow1_val (hp : Pre P L m) (g : Nat) (hx : 0 < P.extra_topk) :
    ixRow1 P L g = W (P.extraIndicesBase +
      4 * (ctaidX L g * P.extra_topk + ctaidY L g * (P.s_q * P.extra_topk))) := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  have h1 := hp.extraTopkRange
  have hb := hp.extraIndicesAddressable hx
  have hq' : ctaidX L g * P.extra_topk < 2 ^ 31 := by
    have := Nat.mul_le_mul_right P.extra_topk (Nat.le_of_lt hq)
    omega
  have hk := hp.extraTopkAdd63Lt
  have hX := hp.sqLt
  have hY := hp.bLt
  have hba : P.extraIndicesBase < 2 ^ 64 := by
    have : 0 < 4 * P.b * P.s_q * P.extra_topk := by
      have := hp.bPos; have := hp.sqPos
      positivity
    omega
  have hm : mul32 (pw P.extra_topk) (ixCtaX L g) = W (P.extra_topk * ctaidX L g) := by
    rw [ixA_pw (by omega)]
    exact mul32_W (by omega) (by omega) (by rw [Nat.mul_comm]; omega)
  have hm2 : mulWideR .s (pw (P.s_q * P.extra_topk)) (r2W L g) =
      W (P.s_q * P.extra_topk * ctaidY L g) := by
    rw [ixA_pw (by omega)]
    exact mulWideR_s_W (by omega) (by omega)
  simp only [ixRow1, hm, hm2]
  rw [sext_W (by rw [Nat.mul_comm]; omega), add64_W, shl64_2_W, pw8_eq _ hba, add64_W]
  congr 2
  rw [Nat.mul_comm P.extra_topk, Nat.mul_comm (P.s_q * P.extra_topk)]

private theorem pw8_idx (hp : Pre P L m) : pw8 P.indicesBase = W P.indicesBase := by
  have hb := hp.indicesAddressable
  have : 0 < 4 * P.b * P.s_q * P.topk := by
    have := hp.bPos; have := hp.sqPos; have := hp.topkPos
    positivity
  exact pw8_eq _ (by omega)

/-- **The first main pair's address**: `indicesBase + 4 row + 8 lane`. -/
theorem ixAddr0_val (hp : Pre P L m) (g : Nat) :
    ixAddr0 P L g = W (P.indicesBase + 4 * (ctaidX L g * P.topk +
      ctaidY L g * (P.s_q * P.topk)) + 8 * (tidOf L g % 32)) := by
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  simp only [ixAddr0, ixRow0_val hp, pw8_idx hp, ixA_lane2 hp, shl64_2_W]
  rw [mulWide_u_W (by omega) (by norm_num) (by norm_num), add64_W, add64_W]
  congr 1
  simp only [Int.reduceToNat]
  omega

/-- The main loop word's base: the same address. -/
theorem ixApB_val (hp : Pre P L m) (g : Nat) : ixApB P L g = ixAddr0 P L g := by
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  rw [ixAddr0_val hp]
  simp only [ixApB, ixRow0_val hp, pw8_idx hp, ixA_lane hp, shl64_2_W]
  rw [mulWide_u_W (by omega) (by norm_num) (by norm_num), add64_W, add64_W]
  congr 1
  simp only [Int.reduceToNat]
  omega

/-- **The first extra pair's address**. -/
theorem ixAddr1_val (hp : Pre P L m) (g : Nat) (hx : 0 < P.extra_topk) :
    ixAddr1 P L g = W (P.extraIndicesBase + 4 * (ctaidX L g * P.extra_topk +
      ctaidY L g * (P.s_q * P.extra_topk)) + 8 * (tidOf L g % 32)) := by
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  simp only [ixAddr1, ixRow1_val hp g hx, ixA_lane2 hp]
  rw [mulWide_u_W (by omega) (by norm_num) (by norm_num), add64_W]
  congr 1
  simp only [Int.reduceToNat]
  omega

/-- **A later extra pair's address**: the word `x` (below `2 ^ 32`). -/
theorem ixXad_val (hp : Pre P L m) (g : Nat) (hx : 0 < P.extra_topk) {x : Nat}
    (hxl : x < 2 ^ 32) :
    ixXad P L g (W x) = W (P.extraIndicesBase + 4 * (ctaidX L g * P.extra_topk +
      ctaidY L g * (P.s_q * P.extra_topk)) + 4 * x) := by
  simp only [ixXad, ixRow1_val hp g hx]
  rw [mulWide_u_W (by omega) (by norm_num) (by norm_num), add64_W]
  congr 1
  simp only [Int.reduceToNat]
  omega

/-- **The extra loop word's first value**: the lane's pair word plus one block. -/
theorem ixXa0_val (hp : Pre P L m) (g : Nat) :
    ixXa0 L g = W (tidOf L g % 32 * 2 + 64) := by
  have hl := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
  rw [ixXa0, ixA_lane2 hp, show i32 64 = W 64 by decide]
  exact or32_W_64 (by omega)

/-- **No main index address wraps**: the row's word `j` is inside the array. -/
theorem ixA_main_lt (hp : Pre P L m) (g : Nat) {j : Nat} (hj : j < P.topk) :
    P.indicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * P.topk + j) < 2 ^ 64 := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  have hb := hp.indicesAddressable
  have h1 : (ctaidY L g * P.s_q + ctaidX L g + 1) * P.topk ≤ P.b * P.s_q * P.topk := by
    apply Nat.mul_le_mul_right
    have : (ctaidY L g + 1) * P.s_q ≤ P.b * P.s_q := Nat.mul_le_mul_right _ he
    nlinarith
  have h2 : 4 * P.b * P.s_q * P.topk = 4 * (P.b * P.s_q * P.topk) := by ring
  have h3 : (ctaidY L g * P.s_q + ctaidX L g + 1) * P.topk =
      (ctaidY L g * P.s_q + ctaidX L g) * P.topk + P.topk := by ring
  omega

/-- The same for the extra array. -/
theorem ixA_extra_lt (hp : Pre P L m) (g : Nat) {j : Nat} (hx : 0 < P.extra_topk)
    (hj : j < P.extra_topk) :
    P.extraIndicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * P.extra_topk + j) <
      2 ^ 64 := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  have hb := hp.extraIndicesAddressable hx
  have h1 : (ctaidY L g * P.s_q + ctaidX L g + 1) * P.extra_topk ≤
      P.b * P.s_q * P.extra_topk := by
    apply Nat.mul_le_mul_right
    have : (ctaidY L g + 1) * P.s_q ≤ P.b * P.s_q := Nat.mul_le_mul_right _ he
    nlinarith
  have h2 : 4 * P.b * P.s_q * P.extra_topk = 4 * (P.b * P.s_q * P.extra_topk) := by ring
  have h3 : (ctaidY L g * P.s_q + ctaidX L g + 1) * P.extra_topk =
      (ctaidY L g * P.s_q + ctaidX L g) * P.extra_topk + P.extra_topk := by ring
  omega

/-- A word below `2 ^ 64` is its number as an address. -/
theorem ixA_addr {v : Nat} (h : v < 2 ^ 64) :
    (truncBits 64 (W v) + BitVec.ofInt 64 0).toNat = v := by
  simp only [truncBits, W, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The validity byte of a quad of lanes

The lanes `4 o + j` (`j < 4`) of the index warp each hold the validity bits of their two positions
shifted to `2 j` (`ixQuadW`). The lane `4 o` stores the `or` of its own bits, the first received
word (lane `4 o + 1`'s, the butterfly of distance 1) and the second (lane `4 o + 2`'s `or`ed with
its first received word, lane `4 o + 3`'s): bit `2 j + e` of the byte is the lane `4 o + j`'s
test of its position `e` (`byte_bits`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

theorem trunc32_and (x : BitVec 64) : truncBits 32 x = x &&& 0xFFFFFFFF := by
  unfold truncBits
  apply BitVec.eq_of_toNat_eq
  have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have h2 : x.toNat % 2 ^ 32 < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
    omega
  simp only [BitVec.toNat_ofNat, BitVec.toNat_and, Nat.reducePow, Nat.reduceSub] at h ⊢
  have h3 : x.toNat % 4294967296 < 18446744073709551616 := h2
  rw [Nat.mod_eq_of_lt h3]
  have h4 : BitVec.toNat (4294967295 : BitVec 64) = 4294967295 := rfl
  rw [h4]
  exact h.symm

theorem shift_core (t : BitVec 64) (j : Nat) (hj : j < 4) (h : t &&& 3 = BitVec.ofNat 64 j) :
    (((t &&& 0xFFFFFFFF) <<< 1 &&& 0xFFFFFFFF) &&& 0xFFFFFFFF) &&& 6#64 =
      BitVec.ofNat 64 (2 * j) := by
  have h0 := congrArg (·.getLsbD 0) h
  have h1 := congrArg (·.getLsbD 1) h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] at h0 h1 ⊢
  interval_cases j <;> interval_cases i <;> simp_all

theorem shift_lane (t : BitVec 64) (j : Nat) (hj : j < 4) (h : t &&& 3 = BitVec.ofNat 64 j) :
    andi (shl t 1) 6 = BitVec.ofNat 64 (2 * j) := by
  have e1 : i32 1 = 1#64 := rfl
  have e6 : i32 6 = 6#64 := rfl
  have hn : (1#64).toNat = 1 := rfl
  unfold andi shl
  rw [e1, e6, hn]
  simp only [r32, trunc32_and]
  have hnc : ¬ (1 ≥ 32) := by decide
  simp only [hnc, ↓reduceIte]
  exact shift_core t j hj h

noncomputable section

/-- A lane's shifted validity bits for the lane's place `j` in its quad. -/
abbrev quadW (a b : Bool) (j : Nat) : BitVec 64 :=
  shlr (or32 (sel b (i32 2) (i32 0)) (sel a (i32 1) (i32 0))) (BitVec.ofNat 64 (2 * j))

theorem tw_and3 (L : Launch) (g : Nat) : tw L g &&& 3 = BitVec.ofNat 64 (tidOf L g % 4) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.and_two_pow_sub_one_eq_mod (tidOf L g % 2 ^ 64) 2
  simp only [BitVec.toNat_and, tw, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceSub] at h ⊢
  have e : (3 : BitVec 64).toNat = 3 := rfl
  rw [e, h]
  omega

/-- **The quad word of a lane** in place `j` of its quad. -/
theorem ixQuadW_lane (L : Launch) (g : Nat) {j : Nat} (hj : j < 4) (h : tidOf L g % 4 = j)
    (a b : Bool) : ixQuadW L g a b = quadW a b j := by
  unfold ixQuadW quadW
  rw [shift_lane (tw L g) j hj (by rw [tw_and3, h])]

/-- **Bit `i` of the quad's byte**: the lane `4 o`'s `or` of its own word, the first receive
(lane 1's) and the second (lane 2's `or`ed with lane 3's). -/
theorem byte_bits (a0 b0 a1 b1 a2 b2 a3 b3 : Bool) :
    ∀ i < 8, (truncBits 8 (or32 (or32 (rvw (cvts8 (quadW a1 b1 1))) (quadW a0 b0 0))
      (rvw (cvts8 (or32 (rvw (cvts8 (quadW a3 b3 3))) (quadW a2 b2 2)))))).toNat.testBit i =
      [a0, b0, a1, b1, a2, b2, a3, b3].getD i false := by
  intro i hi
  interval_cases i <;> cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;>
    cases b2 <;> cases a3 <;> cases b3 <;> decide +kernel

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: valid-rows
public section

/-! # The index words and the coordinate words as numbers

`ixWdM P L g pos`, `ixWdX P L g pos`: the word the lane's pair load returns for position `pos`
of the main (extra) index row, the int32 of `P.idx e q pos` (`P.extraIdx e q pos`) with `e`, `q`
the CTA's batch row and query. The coordinate word the code stores for such a word
(`ixCoord`, `Lib/IndexVal.lean`) is the row `coordRow` of a valid word (`ixCoord_true`) or `-1`;
the validity test `ixOk` holds only for a word that is not `-1` at a position below the length
(`ixOk_true`). -/

/-! # The arithmetic of a coordinate word

The index warp turns an index word `w` (an int32, `i32Bits`) into the coordinate word
`(w / page) * s + (w - (w / page) * page)` (`div.u32`, `mul.lo.s32`, `sub.s32`, `mad.lo.s32` at
pcs 2432-2437, 2449-2463 and 2520-2552), with `s = blockStride / 528` the block's token rows, and
stores `-1` instead unless the index is not `-1` and its position is below the row's length.

This file is the pure arithmetic of that step, for either cache: for a selected slot
(`slotValid`) the index is a nonnegative int32 below the cache's tokens (`Pre.idxRange`), so the
code's word is `tokenRow` (`coordRow_eq`), which is below the cache's rows
(`coordRow_lt`) and so below `2 ^ 31`: the word is the row as a signed int32
(`coordInt_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- The coordinate row the code computes from the index word `w`, the page size `pg` and the
block's token rows `s`: `w / pg * s + (w - w / pg * pg)`. -/
@[expose]
def coordRow (w pg s : Nat) : Nat := w / pg * s + (w - w / pg * pg)

/-- The index word of a nonnegative index below `2 ^ 32` is its natural number. -/
theorem i32Bits_of_nonneg {z : Int} (h0 : 0 ≤ z) (h1 : z.toNat < 2 ^ 32) :
    i32Bits z = z.toNat := by
  unfold i32Bits
  have : z % 2 ^ 32 = z := Int.emod_eq_of_lt h0 (by omega)
  rw [this]

/-- **The code's word is the token row**: for a nonnegative index below `2 ^ 32`. -/
theorem coordRow_eq {idx : Int} {pg bs : Nat} (h0 : 0 ≤ idx) (h1 : idx.toNat < 2 ^ 32)
    (_hpg : 0 < pg) : coordRow (i32Bits idx) pg (bs / 528) = tokenRow pg bs idx := by
  rw [i32Bits_of_nonneg h0 h1]
  unfold coordRow tokenRow
  have : idx.toNat - idx.toNat / pg * pg = idx.toNat % pg := by
    have := Nat.div_add_mod idx.toNat pg
    have h2 : pg * (idx.toNat / pg) = idx.toNat / pg * pg := Nat.mul_comm _ _
    omega
  rw [this]

/-- A token row of an index below the cache's tokens is below the cache's rows. -/
theorem tokenRow_lt {idx : Int} {pg bs n : Nat} (hpg : 0 < pg)
    (hlt : idx.toNat < n * pg) (hfit : pg * 528 ≤ bs) : tokenRow pg bs idx < n * (bs / 528) := by
  unfold tokenRow
  have hq : idx.toNat / pg < n := (Nat.div_lt_iff_lt_mul hpg).2 hlt
  have hm : idx.toNat % pg < pg := Nat.mod_lt _ hpg
  have hs : pg ≤ bs / 528 := (Nat.le_div_iff_mul_le (by norm_num)).2 hfit
  have h1 : (idx.toNat / pg + 1) * (bs / 528) ≤ n * (bs / 528) :=
    Nat.mul_le_mul_right _ hq
  have h2 : (idx.toNat / pg + 1) * (bs / 528) = idx.toNat / pg * (bs / 528) + bs / 528 := by ring
  omega

/-- **A selected slot of the main cache**: the code's coordinate row is the slot's token row,
below the cache's rows. -/
theorem coordRow_main {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) {e q j : Nat}
    (he : e < P.b) (hq : q < P.s_q) (hv : slotValid P e q false j) :
    coordRow (i32Bits (P.idx e q j)) P.page (P.blockStride / 528) =
        tokenRow P.page P.blockStride (P.idx e q j) ∧
      tokenRow P.page P.blockStride (P.idx e q j) < 2 ^ 31 := by
  obtain ⟨h0, hlt⟩ := hp.idxRange e he q hq j hv
  have hr := hp.rowsRange
  have hfit := hp.pageFits
  have hpg := hp.pagePos
  have hn : P.numBlocks * P.page ≤ P.numBlocks * (P.blockStride / 528) :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).2 hfit)
  have h32 : (P.idx e q j).toNat < 2 ^ 32 := by omega
  exact ⟨coordRow_eq h0 h32 hpg, by
    have := tokenRow_lt (bs := P.blockStride) hpg hlt hfit
    omega⟩

/-- **A selected slot of the extra cache**: the same for the extra cache, which is on
(`extra_topk > 0`). -/
theorem coordRow_extra {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) {e q j : Nat}
    (hpos : 0 < P.extra_topk) (he : e < P.b) (hq : q < P.s_q) (hv : slotValid P e q true j) :
    coordRow (i32Bits (P.extraIdx e q j)) P.extraPage (P.extraBlockStride / 528) =
        tokenRow P.extraPage P.extraBlockStride (P.extraIdx e q j) ∧
      tokenRow P.extraPage P.extraBlockStride (P.extraIdx e q j) < 2 ^ 31 := by
  obtain ⟨h0, hlt⟩ := hp.extraIdxRange e he q hq j hv
  have hr := hp.extraRowsRange
  obtain ⟨hpg, -, -, hfit⟩ := hp.extraPos hpos
  have hn : P.extraNumBlocks * P.extraPage ≤ P.extraNumBlocks * (P.extraBlockStride / 528) :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).2 hfit)
  have h32 : (P.extraIdx e q j).toNat < 2 ^ 32 := by omega
  exact ⟨coordRow_eq h0 h32 hpg, by
    have := tokenRow_lt (bs := P.extraBlockStride) hpg hlt hfit
    omega⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The word a main pair load returns for position `pos` of the lane's row. -/
@[expose]
def ixWdM (P : Params) (L : Launch) (g pos : Nat) : BitVec 64 :=
  W (i32Bits (P.idx (ctaidY L g) (ctaidX L g) pos))

/-- The word an extra pair load returns for position `pos` of the lane's row. -/
@[expose]
def ixWdX (P : Params) (L : Launch) (g pos : Nat) : BitVec 64 :=
  W (i32Bits (P.extraIdx (ctaidY L g) (ctaidX L g) pos))

/-- `div.u32` of two words below `2 ^ 32` by a nonzero one. -/
theorem divu32_W {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h0 : 0 < y) :
    divu32 (W x) (W y) = W (x / y) := by
  have hq : x / y ≤ x := Nat.div_le_self _ _
  have h1 : intOf .u 32 (r32 (W x)) = x := by
    simp only [intOf, r32_W hx, W, BitVec.toNat_ofNat]
    simp only [reduceCtorEq, ↓reduceIte]
    omega
  have h2 : intOf .u 32 (r32 (W y)) = y := by
    simp only [intOf, r32_W hy, W, BitVec.toNat_ofNat]
    simp only [reduceCtorEq, ↓reduceIte]
    omega
  have h3 : (x : Int).tdiv y = ((x / y : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; norm_cast
  show intBits 32 ((intOf .u 32 (r32 (W x))).tdiv (intOf .u 32 (r32 (W y)))) = _
  rw [h1, h2, h3]
  simp only [intBits, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, W, BitVec.toNat_ofNat]
  generalize x / y = q at hq ⊢
  omega

/-- The code's division by 528 (a multiplication by the magic constant) on a word below
`2 ^ 31`. -/
theorem div528_W {x : Nat} (hx : x < 2 ^ 31) : ixDiv528 (W x) = W (x / 528) := by
  have h1 : mulhi (W x) 1041204193 = W (x * 1041204193 / 2 ^ 32) := by
    have hl : x * 1041204193 / 2 ^ 32 < 2 ^ 32 := by omega
    simp only [mulhi, r32_W (show x < 2 ^ 32 by omega), toSigned_W hx]
    have h2 : toSigned 32 (i32 1041204193) = 1041204193 := by
      rw [show i32 1041204193 = W 1041204193 by decide]
      exact toSigned_W (by norm_num)
    simp only [h2, beq_self_eq_true, ↓reduceIte]
    have : ((x : Int) * 1041204193 / 2 ^ 32) = ((x * 1041204193 / 2 ^ 32 : Nat) : Int) := by
      omega
    rw [this, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, W, BitVec.toNat_ofNat]
    generalize x * 1041204193 / 2 ^ 32 = q at hl ⊢
    omega
  have h2 : x * 1041204193 / 2 ^ 32 < 2 ^ 31 := by omega
  simp only [ixDiv528, h1]
  rw [shrs_int h2 (by decide) (by decide), shru_int (by omega) (by decide) (by decide)]
  have h3 : x * 1041204193 / 2 ^ 32 / 2 ^ (31 : Int).toNat = 0 := by
    simp only [Int.reduceToNat]; omega
  have h4 : x * 1041204193 / 2 ^ 32 / 2 ^ (7 : Int).toNat = x / 528 := by
    simp only [Int.reduceToNat]; omega
  rw [h3, h4]
  simpa using add32_W (a := x / 528) (b := 0) (by omega)

/-- **The code's coordinate word of a valid index**: the row `coordRow`. -/
theorem ixCoord_true {x pg s : Nat} (hx : x < 2 ^ 32) (hpg : 0 < pg) (hpg32 : pg < 2 ^ 32)
    (hs : s < 2 ^ 32) (hr : coordRow x pg s < 2 ^ 31) :
    ixCoord (W x) (W pg) (W s) true = W (coordRow x pg s) := by
  have hq : x / pg * pg ≤ x := Nat.div_mul_le_self x pg
  have hq32 : x / pg < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
  have hqs : x / pg * s + (x - x / pg * pg) < 2 ^ 32 := by
    unfold coordRow at hr; omega
  simp only [ixCoord, sel, ↓reduceIte, divu32_W hx hpg32 hpg, mul32_W hq32 hpg32 (by omega),
    sub32_W hq hx, mad32_W hq32 hs hqs]
  rfl

/-- **The code's coordinate word of an invalid slot**: `-1`. -/
theorem ixCoord_false (x pg s : BitVec 64) : ixCoord x pg s false = i32 (-1) := by
  simp only [ixCoord, sel, Bool.false_eq_true, ↓reduceIte]

/-- The validity test holds only for a word that is not `-1`, below the length. -/
theorem ixOk_true {a p len : Nat} (ha : a < 2 ^ 32) (hp : p < 2 ^ 31) (hl : len < 2 ^ 31)
    (h : ixOk (W a) (W p) (W len) = true) : a ≠ 2 ^ 32 - 1 ∧ p < len := by
  simp only [ixOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [scmp_lt_W hp hl] at h2
  refine ⟨?_, by simpa using h2⟩
  have : i32 (-1) = W (2 ^ 32 - 1) := by decide
  simp only [scmpi, PTX.compare, r32_W ha, this,
    toNat_W (show a < 2 ^ 64 by omega), toNat_W (show 2 ^ 32 - 1 < 2 ^ 64 by omega),
    decide_eq_true_eq] at h1
  exact_mod_cast h1

/-- A word below `2 ^ 31` is its number as the signed coordinate a gather records. -/
theorem wordInt_W {r : Nat} (h : r < 2 ^ 31) : wordInt (.bits 32 (W r)) = (r : Int) := by
  simp only [wordInt, truncBits, W, BitVec.toNat_ofNat]
  have e : r % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = r := by omega
  rw [e, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  split <;> omega

/-- The word `-1` is the coordinate `-1`. -/
theorem wordInt_neg : wordInt (.bits 32 (i32 (-1))) = -1 := by decide

/-- The int32 of an index is below `2 ^ 32`. -/
theorem i32Bits_lt (z : Int) : i32Bits z < 2 ^ 32 := by
  unfold i32Bits; omega

/-- **The code's coordinate word of a selected main slot** is its token row, below `2 ^ 31`. -/
theorem ixCoord_main (hp : Pre P L m) {e q j : Nat} (he : e < P.b) (hq : q < P.s_q)
    (hv : slotValid P e q false j) :
    ixCoord (W (i32Bits (P.idx e q j))) (pw P.page) (ixDiv528 (pw P.blockStride)) true =
        W (tokenRow P.page P.blockStride (P.idx e q j)) ∧
      tokenRow P.page P.blockStride (P.idx e q j) < 2 ^ 31 := by
  obtain ⟨hcr, hlt⟩ := coordRow_main hp he hq hv
  have h1 := hp.pageFits
  have h2 := hp.blockStrideRange
  have h3 := hp.pagePos
  refine ⟨?_, hlt⟩
  rw [ixA_pw (by omega : P.page < 2 ^ 32), ixA_pw (by omega : P.blockStride < 2 ^ 32),
    div528_W h2, ← hcr]
  exact ixCoord_true (i32Bits_lt _) h3 (by omega) (by omega) (by rw [hcr]; exact hlt)

/-- **The same for a selected extra slot** (the extra cache is on). -/
theorem ixCoord_extra (hp : Pre P L m) {e q j : Nat} (hpos : 0 < P.extra_topk) (he : e < P.b)
    (hq : q < P.s_q) (hv : slotValid P e q true j) :
    ixCoord (W (i32Bits (P.extraIdx e q j))) (pw P.extraPage) (ixDiv528 (pw P.extraBlockStride))
        true = W (tokenRow P.extraPage P.extraBlockStride (P.extraIdx e q j)) ∧
      tokenRow P.extraPage P.extraBlockStride (P.extraIdx e q j) < 2 ^ 31 := by
  obtain ⟨hcr, hlt⟩ := coordRow_extra hp hpos he hq hv
  obtain ⟨h3, -, -, h1⟩ := hp.extraPos hpos
  have h2 := hp.extraBlockStrideRange
  refine ⟨?_, hlt⟩
  rw [ixA_pw (by omega : P.extraPage < 2 ^ 32), ixA_pw (by omega : P.extraBlockStride < 2 ^ 32),
    div528_W h2, ← hcr]
  exact ixCoord_true (i32Bits_lt _) h3 (by omega) (by omega) (by rw [hcr]; exact hlt)

/-- A negative immediate subtracts within a small word. -/
theorem addi_negW {a k : Nat} (hk : k ≤ a) (ha : a < 2 ^ 31) :
    addi (W a) (-(k : Int)) = W (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addi, i32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  omega

/-- The validity test holds for a word that is not `-1`, below the length. -/
theorem ixOk_of {a p len : Nat} (ha : a < 2 ^ 32) (hp : p < 2 ^ 31) (hl : len < 2 ^ 31)
    (hne : a ≠ 2 ^ 32 - 1) (hlt : p < len) : ixOk (W a) (W p) (W len) = true := by
  simp only [ixOk, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have : i32 (-1) = W (2 ^ 32 - 1) := by decide
    simp only [scmpi, PTX.compare, r32_W ha, this,
      toNat_W (show a < 2 ^ 64 by omega), toNat_W (show 2 ^ 32 - 1 < 2 ^ 64 by omega),
      decide_eq_true_eq]
    exact_mod_cast hne
  · rw [scmp_lt_W hp hl]
    simpa using hlt

/-- The word of a selected main slot is not the pattern of `-1`. -/
theorem valid_ne_main (hp : Pre P L m) {e q j : Nat} (he : e < P.b) (hq : q < P.s_q)
    (hv : slotValid P e q false j) : i32Bits (P.idx e q j) ≠ 2 ^ 32 - 1 := by
  obtain ⟨h0, hlt⟩ := hp.idxRange e he q hq j hv
  have hr := hp.rowsRange
  have hfit := hp.pageFits
  have hn : P.numBlocks * P.page ≤ P.numBlocks * (P.blockStride / 528) :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).2 hfit)
  have h32 : (P.idx e q j).toNat < 2 ^ 32 := by omega
  rw [i32Bits_of_nonneg h0 h32]
  omega

/-- The word of a selected extra slot is not the pattern of `-1`. -/
theorem valid_ne_extra (hp : Pre P L m) {e q j : Nat} (hpos : 0 < P.extra_topk) (he : e < P.b)
    (hq : q < P.s_q) (hv : slotValid P e q true j) : i32Bits (P.extraIdx e q j) ≠ 2 ^ 32 - 1 := by
  obtain ⟨h0, hlt⟩ := hp.extraIdxRange e he q hq j hv
  have hr := hp.extraRowsRange
  obtain ⟨-, -, -, hfit⟩ := hp.extraPos hpos
  have hn : P.extraNumBlocks * P.extraPage ≤ P.extraNumBlocks * (P.extraBlockStride / 528) :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).2 hfit)
  have h32 : (P.extraIdx e q j).toNat < 2 ^ 32 := by omega
  rw [i32Bits_of_nonneg h0 h32]
  omega

/-- **A coordinate word the code stores for a main position** is `-1` or its slot's row, and a
selected slot's word is its row. -/
theorem stored_main (hp : Pre P L m) {g pos : Nat} {x p len : BitVec 64}
    (hx : x = ixWdM P L g pos) (hpos : p = W pos) (hlen : len = W (P.topkLen (ctaidY L g)))
    (hlt : pos < 2 ^ 31) :
    StoredWordFull P (ctaidY L g) (ctaidX L g) false pos
      (ixCoord x (pw P.page) (ixDiv528 (pw P.blockStride)) (ixOk x p len)) := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  obtain ⟨-, -, -, hle, -⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hle
  have hl31 : P.topkLen (ctaidY L g) < 2 ^ 31 := by have := hp.topkAdd63Lt; omega
  subst hx hpos hlen
  by_cases hok : ixOk (ixWdM P L g pos) (W pos) (W (P.topkLen (ctaidY L g))) = true
  · obtain ⟨hne, hpl⟩ := ixOk_true (i32Bits_lt _) hlt hl31 hok
    have hv : slotValid P (ctaidY L g) (ctaidX L g) false pos := by
      refine ⟨hpl, fun h => hne ?_⟩
      have h' := h
      simp only [Bool.false_eq_true, ↓reduceIte] at h'
      rw [h']
      decide
    obtain ⟨h1, h2⟩ := ixCoord_main hp he hq hv
    have hw : wordInt (.bits 32 (ixCoord (ixWdM P L g pos) (pw P.page)
        (ixDiv528 (pw P.blockStride)) (ixOk (ixWdM P L g pos) (W pos)
          (W (P.topkLen (ctaidY L g)))))) =
          (slotRow P (ctaidY L g) (ctaidX L g) false pos : Int) := by
      rw [hok]
      simp only [ixWdM]
      rw [h1, wordInt_W h2]
      rfl
    exact ⟨.inr ⟨hv, hw⟩, fun _ => hw⟩
  · rw [Bool.not_eq_true] at hok
    refine ⟨.inl (by rw [hok, ixCoord_false]; exact wordInt_neg), fun hv => ?_⟩
    exact absurd (ixOk_of (i32Bits_lt _) hlt hl31 (valid_ne_main hp he hq hv) hv.1)
      (by rw [← ixWdM]; simp [hok])

/-- **The same for an extra position.** -/
theorem stored_extra (hp : Pre P L m) {g pos : Nat} {x p len : BitVec 64}
    (hx : x = ixWdX P L g pos) (hpos : p = W pos) (hlen : len = W (P.extraTopkLen (ctaidY L g)))
    (hlt : pos < 2 ^ 31) :
    StoredWordFull P (ctaidY L g) (ctaidX L g) true pos
      (ixCoord x (pw P.extraPage) (ixDiv528 (pw P.extraBlockStride)) (ixOk x p len)) := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  obtain ⟨-, -, hr, -, hle⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hle hr
  have hl31 : P.extraTopkLen (ctaidY L g) < 2 ^ 31 := by
    have := hp.paddedRange (ctaidY L g) he
    simp only [FlashMlaSparseDecodeH64.origPadded, FlashMlaSparseDecodeH64.ceilToMultiple,
      FlashMlaSparseDecodeH64.topkBlock] at this
    omega
  subst hx hpos hlen
  by_cases hok : ixOk (ixWdX P L g pos) (W pos) (W (P.extraTopkLen (ctaidY L g))) = true
  · obtain ⟨hne, hpl⟩ := ixOk_true (i32Bits_lt _) hlt hl31 hok
    have hv : slotValid P (ctaidY L g) (ctaidX L g) true pos := by
      refine ⟨hpl, fun h => hne ?_⟩
      have h' := h
      simp only [↓reduceIte] at h'
      rw [h']
      decide
    obtain ⟨h1, h2⟩ := ixCoord_extra hp (by omega) he hq hv
    have hw : wordInt (.bits 32 (ixCoord (ixWdX P L g pos) (pw P.extraPage)
        (ixDiv528 (pw P.extraBlockStride)) (ixOk (ixWdX P L g pos) (W pos)
          (W (P.extraTopkLen (ctaidY L g)))))) =
          (slotRow P (ctaidY L g) (ctaidX L g) true pos : Int) := by
      rw [hok]
      simp only [ixWdX]
      rw [h1, wordInt_W h2]
      rfl
    exact ⟨.inr ⟨hv, hw⟩, fun _ => hw⟩
  · rw [Bool.not_eq_true] at hok
    refine ⟨.inl (by rw [hok, ixCoord_false]; exact wordInt_neg), fun hv => ?_⟩
    have hv1 : pos < P.extraTopkLen (ctaidY L g) := by simpa using hv.1
    exact absurd (ixOk_of (i32Bits_lt _) hlt hl31 (valid_ne_extra hp (by omega) he hq hv) hv1)
      (by rw [← ixWdX]; simp [hok])

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: valid-rows
public section

/-! # The index warp's validity test is the slot's validity

The test `ixOk` of an index word at a position below the length (`ixOk_true` gives only the forward
direction) holds exactly for a valid slot (`ixOk_main_iff`, `ixOk_extra_iff`): the word is the
int32 of the slot's index (`ixWdM`, `ixWdX`), which for a valid slot is a nonnegative number below
the cache's tokens, so not the `-1` word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The validity test of numbers: not the word `-1`, below the length. -/
theorem ixOk_iff {a p len : Nat} (ha : a < 2 ^ 32) (hp : p < 2 ^ 31) (hl : len < 2 ^ 31) :
    ixOk (W a) (W p) (W len) = true ↔ a ≠ 2 ^ 32 - 1 ∧ p < len := by
  constructor
  · exact ixOk_true ha hp hl
  · rintro ⟨h1, h2⟩
    simp only [ixOk, Bool.and_eq_true]
    refine ⟨?_, by rw [scmp_lt_W hp hl]; simpa using h2⟩
    have : i32 (-1) = W (2 ^ 32 - 1) := by decide
    simp only [scmpi, PTX.compare, r32_W ha, this,
      toNat_W (show a < 2 ^ 64 by omega), toNat_W (show 2 ^ 32 - 1 < 2 ^ 64 by omega),
      decide_eq_true_eq]
    exact_mod_cast h1

/-- **The test of a main position is the slot's validity.** -/
theorem ixOk_main_iff (hp : Pre P L m) {pos : Nat} {x p len : BitVec 64}
    (hx : x = ixWdM P L g pos) (hpos : p = W pos) (hlen : len = W (P.topkLen (ctaidY L g)))
    (hlt : pos < 2 ^ 31) :
    ixOk x p len = true ↔ slotValid P (ctaidY L g) (ctaidX L g) false pos := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  obtain ⟨-, -, -, hle, -⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hle
  have hl31 : P.topkLen (ctaidY L g) < 2 ^ 31 := by have := hp.topkAdd63Lt; omega
  subst hx hpos hlen
  rw [show ixWdM P L g pos = W (i32Bits (P.idx (ctaidY L g) (ctaidX L g) pos)) from rfl,
    ixOk_iff (i32Bits_lt _) hlt hl31]
  constructor
  · rintro ⟨hne, hpl⟩
    refine ⟨hpl, fun h => hne ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]
    decide
  · intro hv
    refine ⟨?_, hv.1⟩
    obtain ⟨h0, hlt'⟩ := hp.idxRange _ he _ hq _ hv
    have hr := hp.rowsRange
    have hfit := hp.pageFits
    have hn : P.numBlocks * P.page ≤ P.numBlocks * (P.blockStride / 528) :=
      Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).2 hfit)
    rw [i32Bits_of_nonneg h0 (by omega)]
    omega

/-- **The test of an extra position is the slot's validity** . -/
theorem ixOk_extra_iff (hp : Pre P L m) {pos : Nat} {x p len : BitVec 64}
    (hx : x = ixWdX P L g pos) (hpos : p = W pos) (hlen : len = W (P.extraTopkLen (ctaidY L g)))
    (hlt : pos < 2 ^ 31) :
    ixOk x p len = true ↔ slotValid P (ctaidY L g) (ctaidX L g) true pos := by
  obtain ⟨hq, he⟩ := ctaid_lt hp g
  obtain ⟨-, -, hr, -, hle⟩ := len_words hp (g / L.block)
  rw [rowOf_cta] at hle hr
  have hl31 : P.extraTopkLen (ctaidY L g) < 2 ^ 31 := by
    have := hp.paddedRange (ctaidY L g) he
    simp only [FlashMlaSparseDecodeH64.origPadded, FlashMlaSparseDecodeH64.ceilToMultiple,
      FlashMlaSparseDecodeH64.topkBlock] at this
    omega
  subst hx hpos hlen
  rw [show ixWdX P L g pos = W (i32Bits (P.extraIdx (ctaidY L g) (ctaidX L g) pos)) from rfl,
    ixOk_iff (i32Bits_lt _) hlt hl31]
  constructor
  · rintro ⟨hne, hpl⟩
    refine ⟨hpl, fun h => hne ?_⟩
    simp only [↓reduceIte] at h
    rw [h]
    decide
  · intro hv
    have hon : 0 < P.extra_topk := by
      have := hv.1
      simp only [↓reduceIte] at this
      omega
    refine ⟨?_, hv.1⟩
    obtain ⟨h0, hlt'⟩ := hp.extraIdxRange _ he _ hq _ hv
    have hr := hp.extraRowsRange
    obtain ⟨hpg, -, -, hfit⟩ := hp.extraPos hon
    have hn : P.extraNumBlocks * P.extraPage ≤ P.extraNumBlocks * (P.extraBlockStride / 528) :=
      Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).2 hfit)
    rw [i32Bits_of_nonneg h0 (by omega)]
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The index warp's walks after its lengths

`ixw_lens`: from pc 2366 (the lengths in `%r2968`, `%r2969`) the code's tests on the block counts
lead to the event `ixLens` names; `ixw_done`: from pc 2495 (past the main cache's blocks) to the
event `ixMainDone` names. Both are control segments (`ctl_seg`) cut at the branches, whose
predicates the table states. The index warp's length loads (`Index/`) and warpgroup 1's head
(`Wg1/`, for null length pointers) end with them. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

set_option hygiene false in
/-- A control segment of the index warp between two tables' facts. -/
macro "ix_seg" : tactic => `(tactic| (
  try dsimp only [ixFacts, IxSite.pc, Bool.false_eq_true, ↓reduceIte]
  ctl_seg))

set_option hygiene false in
/-- Cut the segment at the branch at `pc` (code lemma `cb`) on predicate `p` of value `x`, the
facts there the table's for the words `c`. -/
macro "ix_br " pc:term:max p:term:max x:term:max c:term:max cb:term:max : tactic => `(tactic| (
  refine SegU.comp (b := $pc) (G := factsFrom (ixLive $pc) (ixVal P L g $c)) (by ix_seg) ?_
  refine segmentPick (r := $p) (x := .pred $x)
    (mem_factsFrom_eq (show $p ∈ ixLive $pc by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ $cb bra_rule noSegments.segFreePc) ?_))

/-- Past the main cache's blocks to the extra cache's first pair (pcs 2495–2500). -/
theorem ixw_doneX (c : IxCtl) (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false) :
    SegU kernel Assumptions.all L g 2495 (factsFrom (ixLive 2495) (ixVal P L g c)) 2501
      (ixFacts P L g { c with e0 := 0, e1 := 0 } .xpre) := by
  ix_br 2498 32 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := 0, e1 := 0 }
    (mla_code% 2498)
  rw [h]; ix_seg

/-- Past the main cache's blocks to named barrier 12 (pcs 2495–2503, 2583–2584). -/
theorem ixw_doneB (c : IxCtl) (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = true) :
    SegU kernel Assumptions.all L g 2495 (factsFrom (ixLive 2495) (ixVal P L g c)) 2585
      (ixFacts P L g { c with e0 := 0, e1 := 0 } .bar) := by
  ix_br 2498 32 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := 0, e1 := 0 }
    (mla_code% 2498)
  rw [h]
  ix_br 2503 33 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := 0, e1 := 0 }
    (mla_code% 2503)
  rw [h]; ix_seg

/-- **Past the main cache's blocks** (pcs 2495–2503, 2583–2584). -/
theorem ixw_done (c : IxCtl) :
    SegU kernel Assumptions.all L g 2495 (factsFrom (ixLive 2495) (ixVal P L g c))
      (ixMainDone c).1.pc (ixFacts P L g (ixMainDone c).2 (ixMainDone c).1) := by
  cases h : scmp .ge .s c.xb (ixNblk c.l0 c.l1)
  · rw [show ixMainDone c = (.xpre, { c with e0 := 0, e1 := 0 }) by
      unfold ixMainDone; rw [h]; rfl]
    exact ixw_doneX c h
  · rw [show ixMainDone c = (.bar, { c with e0 := 0, e1 := 0 }) by
      unfold ixMainDone; rw [h]; rfl]
    exact ixw_doneB c h

/-- The block counts (pcs 2366–2384). -/
theorem ixw_counts0 (c : IxCtl) :
    SegU kernel Assumptions.all L g 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2385
      (factsFrom (ixLive 2385) (ixVal P L g { c with xb := ixNmain c.l0 })) := by
  ix_seg

/-- The index rows' offsets and the tests (pcs 2385–2397). -/
theorem ixw_counts1 (c : IxCtl) :
    SegU kernel Assumptions.all L g 2385
      (factsFrom (ixLive 2385) (ixVal P L g { c with xb := ixNmain c.l0 })) 2398
      (factsFrom (ixLive 2398) (ixVal P L g { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 })) := by
  ix_seg

/-- The block counts' tests (pcs 2366–2398), up to the branch over the first pair. -/
theorem ixw_counts (c : IxCtl) :
    SegU kernel Assumptions.all L g 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2398
      (factsFrom (ixLive 2398) (ixVal P L g { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 })) :=
  SegU.comp (ixw_counts0 c) (ixw_counts1 c)

/-- The lengths with a main block: on to the first pair. -/
theorem ixw_pre (c : IxCtl) (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = false) :
    SegU kernel Assumptions.all L g 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2403
      (ixFacts P L g { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 } .pre) := by
  refine SegU.comp (ixw_counts c) ?_
  refine segmentPick (r := 17) (x := .pred (scmpi .lt .s (ixNmin c.l0 c.l1) 1))
    (mem_factsFrom_eq (show 17 ∈ ixLive 2398 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ (mla_code% 2398) bra_rule noSegments.segFreePc) ?_
  rw [h]; ix_seg

/-- The lengths without a main block: past the main loop (pcs 2398–2409), slot and parity 0. -/
theorem ixw_noMain (c : IxCtl) (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = true) :
    SegU kernel Assumptions.all L g 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2495
      (factsFrom (ixLive 2495)
        (ixVal P L g
          { c with xb := ixNmain c.l0, m0 := 0, m1 := 0, slot := 0, par := false })) := by
  refine SegU.comp (ixw_counts c) ?_
  refine segmentPick (r := 17) (x := .pred (scmpi .lt .s (ixNmin c.l0 c.l1) 1))
    (mem_factsFrom_eq (show 17 ∈ ixLive 2398 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ (mla_code% 2398) bra_rule noSegments.segFreePc) ?_
  rw [h]
  ix_br 2409 18 (scmpi .lt .s (ixNmin c.l0 c.l1) 1)
    { c with xb := ixNmain c.l0, m0 := 0, m1 := 0, slot := 0, par := false } (mla_code% 2409)
  rw [h]; ix_seg

/-- **After the lengths** (pcs 2366–2409): the first index pair, or past the main loop. -/
theorem ixw_lens (c : IxCtl) :
    SegU kernel Assumptions.all L g 2366 (factsFrom (ixLive 2366) (ixVal P L g c))
      (ixLens c).1.pc (ixFacts P L g (ixLens c).2 (ixLens c).1) := by
  cases h : scmpi .lt .s (ixNmin c.l0 c.l1) 1
  · rw [show ixLens c = (.pre, { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 }) by
      unfold ixLens; dsimp only; rw [h]; rfl]
    exact ixw_pre c h
  · rw [show ixLens c = ixMainDone
        { c with xb := ixNmain c.l0, m0 := 0, m1 := 0, slot := 0, par := false } by
      unfold ixLens ixNoMain; dsimp only; rw [h]; rfl]
    exact SegU.comp (ixw_noMain c h) (ixw_done _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The index warp's parameter prefix

`ixw_entry`: from pc 2332 with the entry registers (`entryVal`), the index warp's parameter
prefix (pcs 2332–2359: the batch, the two length pointers and budgets by `ld.param` under `Pre`,
the other parameters havocked) leads to its first event `ixFirst`. Warpgroup 1's head composes it
with its dispatch on the word `7`. -/

/-! # A two-word `ld.param.v2.b32` through the parameter pointer, as one step

The index warp reads the extra index array's two row strides with one `ld.param.v2.b32` from
`[%rd2+208]` (pc 2346). `seg_ldp2` states that step as `seg_ldp` states a scalar one: the two
consecutive 4-byte fields `(off, x, 4)` and `(off + 4, y, 4)` of `p0fields` load as `pw x` and
`pw y` into the two destinations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The shape of a two-word `ld.param.v2.b32` of `param_0` through register 2991. -/
abbrev ldp2Ins (off : Int) (d1 d2 : Nat) : Instr :=
  { guard := none,
    op := Op.mem
      { kind := MemKind.load, space := some StateSpace.param, sem := Sem.weak, scope := none,
        elem := .int .b 32, vec := 2, ext := MemExt.same, nc := false, noftz := false,
        hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
        addr := { base := AddrBase.reg 2991 64, off := off }, dsts := [some d1, some d2],
        srcs := [], mmio := false } }

/-- **A two-word `ld.param.v2.b32` of two fields of `param_0`, as one step.** -/
theorem seg_ldp2 (hp : Pre P L m) {pc d1 d2 off x y : Nat} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldp2Ins off d1 d2)) (hal : off % 8 = 0)
    (hoff : off + 8 ≤ 304) (hx : (off, x, 4) ∈ p0fields P L) (hy : (off + 4, y, 4) ∈ p0fields P L)
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F)
    (hd : d1 ∉ F.map Prod.fst ∧ d2 ∉ F.map Prod.fst ∧ d1 ≠ d2) :
    Seg kernel Assumptions.all L g 1 pc F (pc + 1)
      ((d2, .bits 32 (BitVec.ofNat 64 (leNat y 0 4))) ::
        (d1, .bits 32 (BitVec.ofNat 64 (leNat x 0 4))) :: F) := by
  intro t h
  have hr0 : t.regs 2991 = some (.ptr 64 false (.param (param "0")) 0) :=
    holds_mem (atHolds h) h2991
  have hbx := p0_bitsFrom hp hx 4 0 (by omega)
  have hby := p0_bitsFrom hp hy 4 0 (by omega)
  simp only [Nat.add_zero] at hbx hby
  refine ⟨_, runOneLocal hc rfl h ?_, (certWritePair h hd)⟩
  rw [execLocalA_noSegment (asms_segment_free L g t)]
  rw [execLocalRule_of_none (fun a ha => ?_)]
  · rw [execLocal_mem rfl]
    have hal4 : (off + 4) % 4 = 0 := by omega
    simp [execMove, MemAccess.regs, paramObjectOf, readReg, hr0, hp.param0Object, scalarsParam,
      loadParamObject, hbx, hby, bind, Except.bind, pure, Except.pure, hal, paramElem,
      Functor.map, Except.map, hoff, DType.width, ParamObjectDecl.bytes]
  · simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Assumptions.paramPointers, Assumptions.sharedBits, Assumptions.deadPackRule,
        h.1] <;> rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A scalar `ld.param` of `param_0` at `pc`, then the rest of the segment. -/
theorem ix_ldp (hp : Pre P L m) {pc d off x n b : Nat} {ty : DType} {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? = some (ldpIns ty off d))
    (hty : (ty = .int .b 32 ∧ n = 4) ∨ (ty = .int .b 64 ∧ n = 8)) (hal : off % n = 0)
    (hoff : off + n ≤ 304) (hf : (off, x, n) ∈ p0fields P L)
    (h2991 : (Regs.param0Base, .ptr 64 false (.param (param "0")) 0) ∈ F) (hd : d ∉ F.map Prod.fst)
    (rest : SegU kernel Assumptions.all L g (pc + 1)
      ((d, .bits (8 * n) (BitVec.ofNat 64 (leNat x 0 n))) :: F) b G) :
    SegU kernel Assumptions.all L g pc F b G :=
  SegU.comp (SegU.of_seg (seg_ldp hp hc hty hal hoff hf h2991
    fun _ hq he => hd (by rw [← he]; exact List.mem_map_of_mem hq))) rest

set_option hygiene false in
/-- An `ld.param` at code lemma `c` (field at `off` of `n` bytes into `d`), the facts before it
the table's at `pc`. -/
local macro "ldp_at " pc:term:max c:term:max ty:term:max off:term:max d:term:max n:term:max
    x:term:max : tactic => `(tactic| (
  refine SegU.comp (b := $pc) (G := factsFrom (ixLive $pc) (ixVal P L g (ixCtl0 P)))
    (by ix_seg) ?_
  refine ix_ldp (ty := $ty) (off := $off) (d := $d) (n := $n) (x := $x) hp $c (by decide)
    (by decide) (by decide) (by simp [p0fields])
    (mem_factsFrom_eq (show 2991 ∈ ixLive $pc by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel) ?_))

/-- The prefix from the extra array's strides to the first length pointer's test
(pcs 2345–2356). -/
theorem ixw_params1 (hp : Pre P L m) :
    SegU kernel Assumptions.all L g 2345 (factsFrom (ixLive 2345) (ixVal P L g (ixCtl0 P)))
      2357 (factsFrom (ixLive 2357) (ixVal P L g (ixCtl0 P))) := by
  refine ix_ldp (ty := .int .b 64) (off := 136) (d := 3012) (n := 8) (x := P.extraIndicesBase)
    hp (mla_code% 2345) (by decide) (by decide) (by decide) (by simp [p0fields])
    (mem_factsFrom_eq (show 2991 ∈ ixLive 2345 by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel) ?_
  refine SegU.comp (b := 2346) (G := factsFrom (ixLive 2346) (ixVal P L g (ixCtl0 P)))
    (by ix_seg) ?_
  refine SegU.comp (SegU.of_seg (seg_ldp2 (d1 := 494) (d2 := 561) (x := P.s_q * P.extra_topk)
    (y := P.extra_topk) hp (mla_code% 2346) (by decide) (by decide) (by simp [p0fields])
    (by simp [p0fields]) (mem_factsFrom_eq (show 2991 ∈ ixLive 2346 by decide +kernel) rfl)
    (by rw [factsFrom_keys]; decide +kernel))) ?_
  ldp_at 2349 (mla_code% 2349) (.int .b 32) 36 497 4 P.page
  ldp_at 2355 (mla_code% 2355) (.int .b 32) 116 502 4 P.extraPage
  ix_seg

/-- The prefix inside the batch up to the first length pointer's test (pcs 2335–2356). -/
theorem ixw_params (hp : Pre P L m) :
    SegU kernel Assumptions.all L g 2335 (factsFrom (ixLive 2335) (ixVal P L g (ixCtl0 P)))
      2357 (factsFrom (ixLive 2357) (ixVal P L g (ixCtl0 P))) := by
  ldp_at 2335 (mla_code% 2335) (.int .b 32) 164 490 4 P.blockStride
  ldp_at 2336 (mla_code% 2336) (.int .b 32) 200 491 4 P.extraBlockStride
  ldp_at 2337 (mla_code% 2337) (.int .b 64) 80 3009 8 (P.topkLenBase.getD 0)
  ldp_at 2338 (mla_code% 2338) (.int .b 32) 40 2968 4 P.topk
  ldp_at 2339 (mla_code% 2339) (.int .b 64) 144 3010 8 (P.extraTopkLenBase.getD 0)
  ldp_at 2340 (mla_code% 2340) (.int .b 32) 120 2969 4 P.extra_topk
  ldp_at 2341 (mla_code% 2341) (.int .b 64) 72 3011 8 P.indicesBase
  ldp_at 2342 (mla_code% 2342) (.int .b 32) 172 492 4 (P.s_q * P.topk)
  ldp_at 2343 (mla_code% 2343) (.int .b 32) 176 560 4 P.topk
  refine SegU.comp (b := 2345) (G := factsFrom (ixLive 2345) (ixVal P L g (ixCtl0 P)))
    (by ix_seg) (ixw_params1 hp)

/-- The first length pointer null, the second's test (pcs 2357–2366). -/
theorem ixw_nullA (hA : eqz64 (pw8 (P.topkLenBase.getD 0)) = true) :
    SegU kernel Assumptions.all L g 2357 (factsFrom (ixLive 2357) (ixVal P L g (ixCtl0 P)))
      (ixAfterA P (ixCtl0 P)).1.pc
      (ixFacts P L g (ixAfterA P (ixCtl0 P)).2 (ixAfterA P (ixCtl0 P)).1) := by
  refine segmentPick (r := 15) (x := .pred (eqz64 (pw8 (P.topkLenBase.getD 0))))
    (mem_factsFrom_eq (show 15 ∈ ixLive 2357 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ (mla_code% 2357) bra_rule noSegments.segFreePc) ?_
  rw [hA]
  cases hB : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · rw [show ixAfterA P (ixCtl0 P) = (.lenB, ixCtl0 P) by unfold ixAfterA; rw [hB]; rfl]
    ix_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (ixCtl0 P) (mla_code% 2362)
    rw [hB]; ix_seg
  · rw [show ixAfterA P (ixCtl0 P) = ixLens (ixCtl0 P) by unfold ixAfterA; rw [hB]; rfl]
    ix_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) (ixCtl0 P) (mla_code% 2362)
    rw [hB]
    exact SegU.comp (b := 2366) (G := factsFrom (ixLive 2366) (ixVal P L g (ixCtl0 P)))
      (by ix_seg) (ixw_lens _)

/-- Inside the batch (pcs 2335–2360). -/
theorem ixw_batch (hp : Pre P L m) (hb : scmp .ge .s (r2W L g) (pw P.b) = false) :
    SegU kernel Assumptions.all L g 2335 (factsFrom (ixLive 2335) (ixVal P L g (ixCtl0 P)))
      (ixFirst P L g).1.pc (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) := by
  refine SegU.comp (ixw_params hp) ?_
  cases hA : eqz64 (pw8 (P.topkLenBase.getD 0))
  · rw [show ixFirst P L g = (.lenA, ixCtl0 P) by unfold ixFirst; dsimp only; rw [hb, hA]; rfl]
    refine segmentPick (r := 15) (x := .pred (eqz64 (pw8 (P.topkLenBase.getD 0))))
      (mem_factsFrom_eq (show 15 ∈ ixLive 2357 by decide +kernel) rfl) ?_
    refine SegU.comp (branchLocal _ (mla_code% 2357) bra_rule noSegments.segFreePc) ?_
    rw [hA]; ix_seg
  · rw [show ixFirst P L g = ixAfterA P (ixCtl0 P) by
      unfold ixFirst; dsimp only; rw [hb, hA]; rfl]
    exact ixw_nullA hA

/-- The prefix from the batch's load (pcs 2332–2334). -/
theorem ixw_entry0 (hp : Pre P L m) :
    SegU kernel Assumptions.all L g 2332 (factsFrom (ixLive 2332) (ixVal P L g (ixCtl0 P)))
      (ixFirst P L g).1.pc (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) := by
  ldp_at 2332 (PTX.V5.Cert.codeTable_at Paths4.path_entry_267_ok (i := 0) rfl)
    (.int .b 32) 0 Regs.reg_param_22 4 P.b
  cases hb : scmp .ge .s (r2W L g) (pw P.b)
  · ix_br 2334 14 (scmp .ge .s (r2W L g) (pw P.b)) (ixCtl0 P)
      (PTX.V5.Cert.codeTable_at Paths4.path_entry_267_ok (i := 2) rfl)
    rw [hb]
    exact SegU.comp (b := 2335) (G := factsFrom (ixLive 2335) (ixVal P L g (ixCtl0 P)))
      (by ix_seg) (ixw_batch hp hb)
  · rw [show ixFirst P L g = (.exit, ixCtl0 P) by unfold ixFirst; dsimp only; rw [hb]; rfl]
    ix_br 2334 14 (scmp .ge .s (r2W L g) (pw P.b)) (ixCtl0 P)
      (PTX.V5.Cert.codeTable_at Paths4.path_entry_267_ok (i := 2) rfl)
    rw [hb]; ix_seg

/-- Launch registers handed from the warpgroup dispatch to the index warp's parameter prefix. -/
abbrev ixEntryRegs : List Nat := [459, 460, 461, 466, 2991]

/-- The entry registers are the table's at pc 2332. -/
theorem ix_entry_facts (R : Nat → Option Value)
    (hR : Holds R (factsFrom ixEntryRegs (entryVal L g))) :
    Holds R (factsFrom (ixLive 2332) (ixVal P L g (ixCtl0 P))) := by
  refine holds_of_pointwise fun r hr => ?_
  rw [show ixLive 2332 = ixEntryRegs by decide +kernel] at hr
  rw [holds_mem hR (mem_factsFrom hr)]
  change r ∈ [459, 460, 461, 466, 2991] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [entryVal, entryVals, ixVal, ixVals, ixLoop, ixSetup, List.lookup,
      List.cons_append, List.nil_append]
     try rfl)

/-- **The index warp's parameter prefix**: from pc 2332 with the entry registers to its first
event. -/
theorem ixw_entry (hp : Pre P L m) :
    SegU kernel Assumptions.all L g 2332 (factsFrom ixEntryRegs (entryVal L g))
      (ixFirst P L g).1.pc (ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1) :=
  SegU.comp (SegU.of_seg (Seg.weaken_end (Seg.refl 2332 _) ix_entry_facts)) (ixw_entry0 hp)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
public section

/-! # The index warp's shared writes

`idxWr e`: `e` is a write at a pc of the index warp's code (pcs 2332 to 2586). Per block a lane
makes two such writes (the coordinate pair) and, on lanes `0 mod 4`, a third (the validity byte);
a prefix's count of them is read off the reference invariant (`Index/Export/Store.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- An event is a write at a pc of the index warp's code. -/
@[expose]
def idxWr (e : Event) : Bool :=
  decide (2332 ≤ e.pc ∧ e.pc ≤ 2586) && match e.kind with | .wr .. => true | _ => false

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

end

section

section

public section
-- Merged from AccessRef.lean
/-! # The two kinds of access reference

A reference to an access of the trace: a thread's own access, or the part of an asynchronous
operation (`AsyncCopy.Ref`). Named once here for the statements above the roles. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- An access of a thread, or a part of an asynchronous operation of one. -/
abbrev AccessRef : Type := PTX.AsyncCopy.Ref

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from BlocksOf.lean
/-! # The block count of a CTA is the reference's

The code's 32-bit block count of a CTA (`blocksOf`, `roundsOf` of the two length words) is the
reference's `Result.blocks` of the CTA's row (`rowOf`): the row's two lengths are inside the padded
range (`len_words`), where the bitvector arithmetic is the data's (`rounds_val`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The block count of CTA `c` is `Result.blocks` of its row.** -/
theorem blocksOf_eq (hp : Pre P L m) (c : Nat) :
    blocksOf P L c = Result.blocks P (rowOf L c) := by
  obtain ⟨hwa, hwb, hr, -, -⟩ := len_words hp c
  rw [blocksOf, hwa, hwb]
  exact rounds_val hr

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from IdleEvent.lean
/-! # The idle code's events are unguarded event instructions

A role that hands a lane back to warpgroup 1 stops at an event of the idle code
(`IdleSite`); `idle_event` gives the site obligation there. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **An event of the idle code** is an unguarded event instruction. -/
theorem idle_event (s : IdleSite) : ∃ ins, kernel.code[s.pc]? = some ins ∧
    ins.op.isLocal = false ∧ ∀ F, V5.Cert.SiteGuardTrue F ins.guard := by
  have hsite : ∃ ins, kernel.code[s.pc]? = some ins ∧
      ins.op.isLocal = false ∧ ins.guard = none := by
    cases s
    · exact Wg1V5.topkLengthSite
    · exact Wg1V5.extraLengthSite
    · exact Wg1V5.idleBarSite
    · exact ⟨_, ReturnV5.code rfl, rfl, rfl⟩
  obtain ⟨ins, hc, hl, hg⟩ := hsite
  exact ⟨ins, hc, hl, fun _ => hg ▸ trivial⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from IdxEvent.lean
/-! # The index lane's stores by their count

The `m`-th store (counting from 0) of an index lane before its event `ia` is an event of the
lane before `ia`, a write at a pc of the index code, with `m` stores before it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Kit

variable {X : Execution}

/-- **The `m`-th store before an event.** -/
theorem idxWr_event_before {gl ia m : Nat} (h : m < ((X.tr gl).take ia).countP idxWr) :
    ∃ kw pcw aw bsw, kw < ia ∧ X.get (gl, kw) = some ⟨pcw, .wr aw bsw⟩ ∧
      (2332 ≤ pcw ∧ pcw ≤ 2586) ∧ ((X.tr gl).take kw).countP idxWr = m := by
  obtain ⟨kw, ev, hev, hev', hcnt⟩ := exists_countP_eq idxWr ((X.tr gl).take ia) m h
  have hlt : kw < ia := by
    rcases Nat.lt_or_ge kw ia with hk | hk
    · exact hk
    · simp [Nat.not_lt.mpr hk] at hev
  have hx : (X.tr gl)[kw]? = some ev := by
    simpa [List.getElem?_take, hlt] using hev
  obtain ⟨pcw, kd⟩ := ev
  obtain ⟨aw, bsw, rfl⟩ : ∃ aw bsw, kd = .wr aw bsw := by
    cases kd <;> first | (simp [idxWr] at hev'; done) | exact ⟨_, _, rfl⟩
  refine ⟨kw, pcw, aw, bsw, hlt, hx, by simpa [idxWr] using hev', ?_⟩
  rw [List.take_take, Nat.min_eq_left hlt.le] at hcnt
  exact hcnt

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from LastAt.lean
/-! # A thread's last events at a pc, one event on

`lastAt_succ_eq`, `lastAt_succ_ne`: appending event `f` to the prefix adds it to the last events at
its own pc and leaves the others'. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {X : Execution} {g i p : Nat} {f : Event}

private theorem filter_succ (hg : (X.tr g)[i]? = some f) :
    ((X.tr g).take (i + 1)).filter (fun e => decide (e.pc = p)) =
      ((X.tr g).take i).filter (fun e => decide (e.pc = p)) ++
        (if f.pc = p then [f] else []) := by
  rw [List.take_add_one, hg, List.filter_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

/-- **An event at `p` joins the last events at `p`.** -/
theorem lastAt_succ_eq (hg : (X.tr g)[i]? = some f) (h : f.pc = p) (n : Nat) :
    lastAt X g (i + 1) p (n + 1) = lastAt X g i p n ++ [f] := by
  unfold lastAt lastN
  rw [filter_succ hg]
  simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
  rw [List.drop_append_of_le_length (by omega)]
  congr 2
  omega

/-- **An event at another pc leaves the last events at `p`.** -/
theorem lastAt_succ_ne (hg : (X.tr g)[i]? = some f) (h : f.pc ≠ p) (n : Nat) :
    lastAt X g (i + 1) p n = lastAt X g i p n := by
  unfold lastAt
  rw [filter_succ hg]
  simp [h]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from WfAppend.lean
/-! # The assumptions' constraints survive a collective's events on several lanes

The library's warp-collective step appends one event to every lane of a warp (`appendLanes`) and
asks the constraints of the result for events that read no memory, an exit included. Every lane of
a maximal execution has drained its selected stores (`Prog.drained`), so an appended exit is
harmless (`wf_appendLanes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Appending events that read no memory to several lanes keeps the constraints** when every
lane has drained its selected stores. -/
theorem wf_appendLanes (hX : Consistent L kernel Assumptions.all mem0 X)
    (hd : ∀ g, TensorStore.Drained drainSel X g) (ds : List Nat) (ev : Nat → Event)
    (hev : ∀ x, (ev x).kind.readsMem = false) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.appendLanes ds ev) := by
  intro a ha
  have hold := hX.asm a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hold
    | exact hold.appendLanes fun g _ _ => hd g
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hold hX.tcCommit
        le_appendLanes (Execution.notifiedInOrder_of_eq (sel := fun _ => true) rfl)
    | (intro f pc' acc bs he hs
       rcases appendLanes_get_cases he with ⟨-, he'⟩ | ⟨-, -, hq⟩
       · exact hold f pc' acc bs he' hs
       · exfalso
         have := hev f.1
         rw [← hq] at this
         simp [Kind.readsMem] at this)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

public section

/-! # The last four events at a pc are four consecutive counted events

If a thread's events at the pc `p` before its event `k` are all of a counted class `isR`, four of
them have the counts `c0, c0 + 1, c0 + 2, c0 + 3` of the class's prefix counts, and no event at `p`
has a count `c0 + 4` or more, then the thread's last four events at `p` are those four
(`lastAt_run`). It is the way a load of a vector of four words at one pc is read back. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.ClusterTrace PTX.Kit

variable {X : Execution} {g : Nat}

theorem lastAt_zero' (X : Execution) (g i p : Nat) : lastAt X g i p 0 = [] := by
  simp [lastAt, lastN]

/-- Events that are not at `p` leave the last events at `p` as they were. -/
theorem lastAt_const {k p n : Nat} (hk : k ≤ (X.tr g).length) {a : Nat}
    (hno : ∀ i f, a ≤ i → i < k → (X.tr g)[i]? = some f → f.pc ≠ p) (hak : a ≤ k) :
    lastAt X g k p n = lastAt X g a p n := by
  induction k, hak using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    obtain ⟨f, hf⟩ : ∃ f, (X.tr g)[b]? = some f :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [lastAt_succ_ne hf (hno b f hab (by omega) hf)]
    exact ih (by omega) (fun i f' h1 h2 h3 => hno i f' h1 (by omega) h3)

/-- **Four consecutive counted events at a pc are the last four there.** -/
theorem lastAt_run {k p c0 : Nat} {isR : Event → Bool} (hk : k ≤ (X.tr g).length)
    (hP : ∀ i f, i < k → (X.tr g)[i]? = some f → f.pc = p → isR f = true)
    (hex : ∀ j, j < 4 → ∃ kr f, kr < k ∧ (X.tr g)[kr]? = some f ∧ f.pc = p ∧ isR f = true ∧
      ((X.tr g).take kr).countP isR = c0 + j)
    (hend : ∀ i f, i < k → (X.tr g)[i]? = some f → f.pc = p →
      ((X.tr g).take i).countP isR < c0 + 4) :
    ∀ j, j < 4 → ∃ kr f, kr < k ∧ (X.tr g)[kr]? = some f ∧ f.pc = p ∧ isR f = true ∧
      ((X.tr g).take kr).countP isR = c0 + j ∧ (lastAt X g k p 4)[j]? = some f := by
  obtain ⟨k0, f0, hk0, hf0, hp0, hr0, hc0⟩ := hex 0 (by omega)
  obtain ⟨k1, f1, hk1, hf1, hp1, hr1, hc1⟩ := hex 1 (by omega)
  obtain ⟨k2, f2, hk2, hf2, hp2, hr2, hc2⟩ := hex 2 (by omega)
  obtain ⟨k3, f3, hk3, hf3, hp3, hr3, hc3⟩ := hex 3 (by omega)
  -- the positions are in order
  have o01 : k0 < k1 := lt_of_countP_take_lt (xs := X.tr g) (p := isR) (by omega)
  have o12 : k1 < k2 := lt_of_countP_take_lt (xs := X.tr g) (p := isR) (by omega)
  have o23 : k2 < k3 := lt_of_countP_take_lt (xs := X.tr g) (p := isR) (by omega)
  -- no event at `p` in the gaps
  have gap : ∀ (a b : Nat) (fa : Event), a < b → b < k → (X.tr g)[a]? = some fa → isR fa = true →
      ((X.tr g).take b).countP isR = ((X.tr g).take a).countP isR + 1 →
      ∀ i f, a + 1 ≤ i → i < b → (X.tr g)[i]? = some f → f.pc ≠ p := by
    intro a b fa hab hbk hfa hra hcb i f hi1 hi2 hf hpc
    have h1 := countP_take_succ_of hfa hra
    have h2 := countP_take_mono (xs := X.tr g) (p := isR) hi1
    have h3 := countP_take_succ_of hf (hP i f (by omega) hf hpc)
    have h4 := countP_take_mono (xs := X.tr g) (p := isR) (show i + 1 ≤ b by omega)
    omega
  have g01 := gap k0 k1 f0 o01 hk1 hf0 hr0 (by omega)
  have g12 := gap k1 k2 f1 o12 hk2 hf1 hr1 (by omega)
  have g23 := gap k2 k3 f2 o23 hk3 hf2 hr2 (by omega)
  have g3 : ∀ i f, k3 + 1 ≤ i → i < k → (X.tr g)[i]? = some f → f.pc ≠ p := by
    intro i f hi1 hi2 hf hpc
    have h1 := countP_take_succ_of hf3 hr3
    have h2 := countP_take_mono (xs := X.tr g) (p := isR) hi1
    have := hend i f hi2 hf hpc
    omega
  -- the last events at `p`, one more at each position
  have s0 : lastAt X g (k0 + 1) p 1 = [f0] := by
    rw [lastAt_succ_eq hf0 hp0, lastAt_zero']; rfl
  have s1 : lastAt X g (k1 + 1) p 2 = [f0, f1] := by
    rw [lastAt_succ_eq hf1 hp1, lastAt_const (by omega) (a := k0 + 1) (fun i f h1 h2 h3 =>
      g01 i f h1 h2 h3) (by omega), s0]; rfl
  have s2 : lastAt X g (k2 + 1) p 3 = [f0, f1, f2] := by
    rw [lastAt_succ_eq hf2 hp2, lastAt_const (by omega) (a := k1 + 1) (fun i f h1 h2 h3 =>
      g12 i f h1 h2 h3) (by omega), s1]; rfl
  have s3 : lastAt X g (k3 + 1) p 4 = [f0, f1, f2, f3] := by
    rw [lastAt_succ_eq hf3 hp3, lastAt_const (by omega) (a := k2 + 1) (fun i f h1 h2 h3 =>
      g23 i f h1 h2 h3) (by omega), s2]; rfl
  have sk : lastAt X g k p 4 = [f0, f1, f2, f3] := by
    rw [lastAt_const hk (a := k3 + 1) (fun i f h1 h2 h3 => g3 i f h1 h2 h3) (by omega), s3]
  intro j hj
  rw [sk]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨k0, f0, hk0, hf0, hp0, hr0, hc0, rfl⟩
  · exact ⟨k1, f1, hk1, hf1, hp1, hr1, hc1, rfl⟩
  · exact ⟨k2, f2, hk2, hf2, hp2, hr2, hc2, rfl⟩
  · exact ⟨k3, f3, hk3, hf3, hp3, hr3, hc3, rfl⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

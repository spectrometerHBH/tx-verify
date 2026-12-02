-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Mma
public import Kernels.TmlFa4Fwd.Proof.Iface.Thread
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
import Kernels.TmlFa4Fwd.Proof.Cert.Shard2
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.Step.Combinators
import Lemmas.Hw.Tcgen05.MemFloat
import Lemmas.Exec.Execution.EventFrameBase
import Tactics.KernelRfl
import Mathlib.Tactic.FinCases

public section

/-! # The exact events of the MMA warp's Tensor Core and allocation sites
(`Ref/TraceMmaIssue.lean`)

Role-level facts about `Mma.code` / `Mma.S` (`Ref/Mma.lean`): at a state satisfying the site's
`AtD`, the event that the site instruction fires, in closed form.

* `qk_event`, `pv_event`: a QK or PV `tcgen05.mma` issue, given the words its registers hold
  (the accumulator column, the descriptors' broadcast words, the Q descriptors): its destination,
  its operand specification (`Tm.qkA`, `Tm.qkB`, `Tm.pvB`, the A column in Tensor Memory) and its
  accumulate flag;
* `cm_event`: a commit notifies exactly the object it names, in the issuer's CTA;
* `relinq_event`, `dealloc_event`, `ldAlloc_event`, `rebuild_colBytes`: the teardown and the
  allocation word;
* `set_event`, `alloc_event`, `wr_event`, `start_event`: the startup machine `Mma.S`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Mma
open Cert

noncomputable section
set_option maxRecDepth 65536

/-! ## Words -/

/-- The Q descriptors' base word: the operand of the broadcast before the scan (`Mma.Ev .bcast`). -/
@[expose] def qx (L : Launch) : BitVec 64 := ori (andi (shru (addi (sbW L) 35840) 4) 16320) 65536

/-- The Q descriptor `i` at a QK block of stage `st` (stage 0 is the base moved by `-2048`). -/
@[expose] def qdOf (L : Launch) (st : Nat) (i : Fin 8) : BitVec 64 :=
  if st = 0 then qstep (qinit (qx L) i) (-2048) else qinit (qx L) i

/-! ## Word arithmetic -/

private theorem and_16320 (w : Nat) (h1 : w % 64 = 0) (h2 : w < 16384) : w &&& 16320 = w := by
  have e1 : w &&& 16383 = w := by
    rw [show (16383 : Nat) = 2 ^ 14 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e2 : w &&& 63 = 0 := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e3 : (16383 : Nat) = 16320 ||| 63 := by decide
  rw [e3, Nat.and_or_distrib_left, e2, Nat.or_zero] at e1
  exact e1

private theorem shru4_toNat (y : BitVec 64) : (shru y 4).toNat = y.toNat % 2 ^ 32 / 16 := by
  simp [shru, r32, i32, truncBits, Nat.shiftRight_eq_div_pow]; omega

private theorem andi_toNat (z : BitVec 64) :
    (andi z 16320).toNat = z.toNat % 2 ^ 32 &&& 16320 := by
  simp [andi, r32, i32, truncBits]
  rw [Nat.mod_eq_of_lt (a := z.toNat % 4294967296) (by omega)]

private theorem ori_toNat (w : BitVec 64) {n : Nat} (hn : n < 2 ^ 31) :
    (ori w (n : Nat)).toNat = w.toNat % 2 ^ 32 ||| n := by
  simp [ori, r32, i32, truncBits]
  rw [Nat.mod_eq_of_lt (a := w.toNat % 4294967296) (by omega)]
  congr 1
  omega

private theorem addi_toNat {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 31)
    (h : x.toNat + n < 2 ^ 32) : (addi x (n : Int)).toNat = x.toNat + n := by
  simp [addi, r32, i32, truncBits, BitVec.toNat_add]; omega

private theorem addi_neg_toNat {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 31)
    (h : n ≤ x.toNat) (h2 : x.toNat < 2 ^ 32) :
    (addi x (-(n : Int))).toNat = x.toNat - n := by
  simp [addi, r32, i32, truncBits, BitVec.toNat_add]; omega

/-- The descriptor word pattern `((y / 16) & 16320) | n` for a 1024-aligned small `y`. -/
private theorem descWord_toNat {y : BitVec 64} {n : Nat} (hn : n = 65536 ∨ n = 67108864)
    (hy : y.toNat % 1024 = 0) (hy2 : y.toNat < 2 ^ 18) :
    (ori (andi (shru y 4) 16320) (n : Nat)).toNat = n + y.toNat / 16 := by
  have hw := and_16320 (y.toNat / 16) (by omega) (by omega)
  have hlt : y.toNat / 16 < n := by omega
  rw [ori_toNat _ (by omega), andi_toNat, shru4_toNat,
    show y.toNat % 2 ^ 32 / 16 % 2 ^ 32 = y.toNat / 16 by omega, hw,
    Nat.mod_eq_of_lt (by omega)]
  rcases hn with rfl | rfl
  · rw [show (65536 : Nat) = 2 ^ 16 from rfl] at hlt ⊢
    rw [Nat.or_two_pow_eq_add_of_lt hlt, Nat.add_comm]
  · rw [show (67108864 : Nat) = 2 ^ 26 from rfl] at hlt ⊢
    rw [Nat.or_two_pow_eq_add_of_lt hlt, Nat.add_comm]

/-- The Q descriptors' base word. -/
theorem qx_toNat {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    (qx L).toNat = 65536 + (L.sharedBase + 35840) / 16 := by
  have hs := hp.shared
  have h1 : (addi (sbW L) ((35840 : Nat) : Int)).toNat = L.sharedBase + 35840 := by
    rw [addi_toNat (by decide) (by simp [sbW]; omega)]; simp [sbW]; omega
  have := descWord_toNat (n := 65536) (.inl rfl) (y := addi (sbW L) ((35840 : Nat) : Int))
    (by rw [h1]; omega) (by rw [h1]; omega)
  rw [h1] at this
  exact this

/-- The K/V slot descriptor words. -/
theorem slotDesc_toNat {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {n c : Nat}
    (hn : n < 3) (hc : c = 65536 ∨ c = 67108864) :
    (slotDesc L (iw n) (c : Int)).toNat = c + (L.sharedBase + 68608 + 32768 * n) / 16 := by
  have hs := hp.shared
  have hsh : (shl (iw n) 15).toNat = 32768 * n := by
    simp [shl, iw, r32, i32, truncBits, Nat.shiftLeft_eq]; omega
  have hadd : (add32 (sbW L) (shl (iw n) 15)).toNat = L.sharedBase + 32768 * n := by
    have e : ∀ x y : BitVec 64, (add32 x y).toNat = (x.toNat % 2 ^ 32 + y.toNat % 2 ^ 32) %
        2 ^ 32 := by intro x y; simp [add32, r32, truncBits, BitVec.toNat_add]; omega
    rw [e, hsh]; simp [sbW]; omega
  have h1 : (addi (add32 (sbW L) (shl (iw n) 15)) ((68608 : Nat) : Int)).toNat =
      L.sharedBase + 68608 + 32768 * n := by
    rw [addi_toNat (by decide) (by rw [hadd]; omega), hadd]; omega
  have := descWord_toNat hc (y := addi (add32 (sbW L) (shl (iw n) 15)) ((68608 : Nat) : Int))
    (by rw [h1]; omega) (by rw [h1]; omega)
  rw [h1] at this
  exact this

/-! ## Shared matrix descriptors -/

private theorem dhi_val : dhi.toNat = 1073758272 := by
  simp [dhi, i32, truncBits]

private theorem toNat_join {lo : BitVec 64} (hlo : lo.toNat < 2 ^ 32) :
    (lo ||| dhi <<< 32).toNat = lo.toNat + 1073758272 * 2 ^ 32 := by
  have hd := dhi_val
  have h64 : dhi.toNat * 2 ^ 32 < 2 ^ 64 := by rw [hd]; decide
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h64, ← Nat.shiftLeft_eq,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, hd]
  omega

/-- A move of a joined descriptor moves its low word. -/
private theorem qstep_join {lo : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (off : Int) :
    qstep (lo ||| dhi <<< 32) off = addi lo off ||| dhi <<< 32 := by
  have hj := toNat_join hlo
  have hd := dhi_val
  have tb : ∀ y : BitVec 64, (truncBits 32 y).toNat = y.toNat % 2 ^ 32 := fun y => by
    simp [truncBits]; omega
  have h1 : truncBits 32 (lo ||| dhi <<< 32) = lo := by
    apply BitVec.eq_of_toNat_eq
    rw [tb, hj]
    omega
  have h2 : truncBits 32 (BitVec.ofNat 64 ((lo ||| dhi <<< 32).toNat / 2 ^ 32)) = dhi := by
    apply BitVec.eq_of_toNat_eq
    rw [tb, BitVec.toNat_ofNat, hj, hd]
    omega
  unfold qstep
  rw [h1, h2]

private theorem w1 (r : Nat) (hr : r < 2 ^ 31) : (r + 1073758272 * 2 ^ 32) / 2 ^ 61 % 8 = 2 := by
  omega
private theorem w2 (r : Nat) (hr : r < 2 ^ 31) (hb : r / 2 ^ 15 % 2 = 0) :
    r + 1073758272 * 2 ^ 32 < 2 ^ 64 ∧ (r + 1073758272 * 2 ^ 32) / 2 ^ 15 % 2 = 0 ∧
      (r + 1073758272 * 2 ^ 32) / 2 ^ 31 % 2 = 0 ∧ (r + 1073758272 * 2 ^ 32) / 2 ^ 46 % 8 = 1 ∧
      (r + 1073758272 * 2 ^ 32) / 2 ^ 54 % 128 = 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩
private theorem w3 (r : Nat) : (r + 1073758272 * 2 ^ 32) % 2 ^ 15 = r % 2 ^ 15 := by omega
private theorem w4 (r : Nat) (hr : r < 2 ^ 31) :
    (r + 1073758272 * 2 ^ 32) / 2 ^ 16 % 2 ^ 15 = r / 2 ^ 16 := by omega
private theorem w5 (r : Nat) (hr : r < 2 ^ 31) :
    (r + 1073758272 * 2 ^ 32) / 2 ^ 32 % 2 ^ 14 * 16 = 1024 := by omega
private theorem w6 (r : Nat) (hr : r < 2 ^ 31) :
    (r + 1073758272 * 2 ^ 32) / 2 ^ 49 % 8 = 0 := by omega
private theorem w7 (r : Nat) (hr : r < 2 ^ 31) :
    ¬ (r + 1073758272 * 2 ^ 32) / 2 ^ 52 % 2 = 1 := by omega
private theorem w8 (r : Nat) (hr : r < 2 ^ 31) :
    ¬ (r + 1073758272 * 2 ^ 32) / 2 ^ 53 % 2 = 1 := by omega

/-- The decoded fields of a word with the fixed high word (the word kept abstract: unfolding
`decode` at a literal sum is slow). -/
private theorem decode_word {x r : Nat} (hx : r + 1073758272 * 2 ^ 32 = x) (hr : r < 2 ^ 31)
    (hb : r / 2 ^ 15 % 2 = 0) :
    TcShared.decode x = some ⟨r % 2 ^ 15 * 16, r / 2 ^ 16 * 16, 1024, 0, false, false, .b128⟩ := by
  have h1 := w1 r hr; have h2 := w2 r hr hb; have h3 := w3 r; have h4 := w4 r hr
  have h5 := w5 r hr; have h6 := w6 r hr; have h7 := w7 r hr; have h8 := w8 r hr
  rw [hx] at h1 h2 h3 h4 h5 h6 h7 h8
  unfold TcShared.decode
  rw [h1]
  simp only [TcShared.decodeSwizzle]
  simp only [h2, and_self, ↓reduceIte, h3, h4, h5, h6, h7, h8, decide_false]

/-- **A joined descriptor word decodes** to the 128-byte-swizzled descriptor at its start
address, with its leading byte offset and the stride 1024. -/
theorem decode_join {lo : BitVec 64} {a lead : Nat} (hlo : lo.toNat = lead * 65536 + a / 16)
    (hl : lead < 2 ^ 15) (ha : a % 16 = 0) (ha2 : a < 2 ^ 18) :
    TcShared.decode (lo ||| dhi <<< 32).toNat =
      some ⟨a, 16 * lead, 1024, 0, false, false, .b128⟩ := by
  have hr : lo.toNat < 2 ^ 31 := by omega
  have hb : lo.toNat / 2 ^ 15 % 2 = 0 := by omega
  have e1 : lo.toNat % 2 ^ 15 * 16 = a := by omega
  have e2 : lo.toNat / 2 ^ 16 * 16 = 16 * lead := by omega
  rw [decode_word (toNat_join (by omega)).symm hr hb, e1, e2]

private theorem addi_int {x : BitVec 64} {n : Int} (hn : -2 ^ 31 ≤ n ∧ n < 2 ^ 31)
    (h0 : 0 ≤ (x.toNat : Int) + n) (h1 : (x.toNat : Int) + n < 2 ^ 32) :
    ((addi x n).toNat : Int) = x.toNat + n := by
  simp [addi, r32, i32, truncBits, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- The offset (in 16-byte units) of Q step `k` (`qoff`). -/
private theorem qlo_toNat {x : BitVec 64} (hx : x.toNat + 1030 < 2 ^ 32) (k : Fin 8) :
    (qlo x k).toNat = x.toNat + (2 * (k.val % 4) + 1024 * (k.val / 4)) := by
  by_cases hk : k = 0
  · subst hk; simp [qlo]
  · have hq : qoff k = ((2 * (k.val % 4) + 1024 * (k.val / 4) : Nat) : Int) := by
      fin_cases k <;> first | exact absurd rfl hk | rfl
    have hb : 2 * (k.val % 4) + 1024 * (k.val / 4) ≤ 1030 := by omega
    simp only [qlo, hk, ↓reduceIte, hq]
    have := addi_int (x := x) (n := ((2 * (k.val % 4) + 1024 * (k.val / 4) : Nat) : Int))
      (by omega) (by omega) (by omega)
    omega

/-- **The Q descriptors** of stage `st` decode to the A operands `Tm.qkA`. -/
theorem qdOf_decode {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {st : Nat}
    (hst : st < 2) (j : Fin 8) : TcShared.decode (qdOf L st j).toNat = some (Tm.qkA L st j) := by
  have hx := qx_toNat hp
  have hs := hp.shared
  have hl := qlo_toNat (x := qx L) (by omega) j
  have hj : j.val < 8 := j.isLt
  unfold qdOf qinit
  by_cases h0 : st = 0
  · subst h0
    simp only [↓reduceIte]
    rw [qstep_join (by omega)]
    have ha := addi_int (x := qlo (qx L) j) (n := -2048) (by decide) (by omega) (by omega)
    rw [decode_join (lead := 1) (a := L.sharedBase + 3072 + 16384 * (j.val / 4) +
      32 * (j.val % 4)) (by omega) (by decide) (by omega) (by omega)]
    simp only [Tm.qkA, Tm.kDesc]
  · obtain rfl : st = 1 := by omega
    simp only [one_ne_zero, ↓reduceIte]
    rw [decode_join (lead := 1) (a := L.sharedBase + 35840 + 16384 * (j.val / 4) +
      32 * (j.val % 4)) (by omega) (by decide) (by omega) (by omega)]
    simp only [Tm.qkA, Tm.kDesc]

/-- **The QK B descriptors** of the K slot `n` decode to `Tm.qkB`. -/
theorem qkB_decode {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {n : Nat} (hn : n < 3)
    (j : Fin 8) :
    TcShared.decode (qlo (slotDesc L (iw n) 65536) j ||| dhi <<< 32).toNat =
      some (Tm.qkB L n j) := by
  have hx := slotDesc_toNat hp hn (c := 65536) (.inl rfl)
  have hs := hp.shared
  have hl := qlo_toNat (x := slotDesc L (iw n) 65536) (by push_cast at hx; omega) j
  have hj : j.val < 8 := j.isLt
  push_cast at hx
  rw [decode_join (lead := 1) (a := L.sharedBase + 68608 + 32768 * n + 16384 * (j.val / 4) +
    32 * (j.val % 4)) (by omega) (by decide) (by omega) (by omega)]
  simp only [Tm.qkB, Tm.kDesc]

/-- **The PV B descriptors** of the V slot `n` decode to `Tm.pvB`. -/
theorem pvB_decode {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {n : Nat} (hn : n < 3)
    (j : Fin 8) :
    TcShared.decode (pvlo (slotDesc L (iw n) 67108864) j.val ||| dhi <<< 32).toNat =
      some (Tm.pvB L n j) := by
  have hx := slotDesc_toNat hp hn (c := 67108864) (.inr rfl)
  have hs := hp.shared
  push_cast at hx
  generalize slotDesc L (iw n) 67108864 = x at hx
  have hl : (pvlo x j.val).toNat = x.toNat + 128 * j.val := by
    have a1 := fun (k : Int) (h : 0 ≤ k ∧ k ≤ 1030) =>
      addi_int (x := x) (n := k) (by omega) (by omega) (by omega)
    fin_cases j
    · simp [pvlo]
    all_goals simp only [pvlo]
    · have := a1 (128 * ((1 : Nat) : Int)) (by decide); omega
    · have := a1 (128 * ((2 : Nat) : Int)) (by decide); omega
    · have := a1 (128 * ((3 : Nat) : Int)) (by decide); omega
    · have := a1 (128 * ((4 : Nat) : Int)) (by decide); omega
    · have := a1 (128 * ((5 : Nat) : Int)) (by decide); omega
    · have h1 := a1 640 (by decide)
      have h2 := addi_int (x := addi x 640) (n := 128) (by decide) (by omega) (by omega)
      omega
    · have h1 := a1 640 (by decide)
      have h2 := addi_int (x := addi x 640) (n := 128) (by decide) (by omega) (by omega)
      have h3 := addi_int (x := addi (addi x 640) 128) (n := 128) (by decide) (by omega)
        (by omega)
      omega
  have hj : j.val < 8 := j.isLt
  rw [decode_join (lead := 1024) (a := L.sharedBase + 68608 + 32768 * n + 2048 * j.val)
    (by omega) (by decide) (by omega) (by omega)]
  rfl

/-! ## Code tables -/

private def opDst0 : Op → Nat
  | .move m => match m.dsts with | some r :: _ => r | _ => 0
  | .int i => match i.dsts with | some r :: _ => r | _ => 0
  | .warp w => match w.dsts with | some r :: _ => r | _ => 0
  | .mem m => match m.dsts with | some r :: _ => r | _ => 0
  | _ => 0

private theorem dstRegAt_of_slice {base : Nat} {code : List Instr}
    (hslice : checkCodeSlice kernel base code) {pairs : List (Nat × Nat)}
    (hchk : pairs.all (fun p =>
      decide (base ≤ p.1) &&
      match code[p.1 - base]? with
      | some ins => opDst0 ins.op == p.2
      | none => false) = true) :
    ∀ p ∈ pairs, dstRegAt p.1 = p.2 := by
  intro ⟨pc, r⟩ hmem
  have h := List.all_eq_true.mp hchk (pc, r) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hm⟩ := h
  cases hget : code[pc - base]? with
  | none => rw [hget] at hm; cases hm
  | some ins =>
    rw [hget, beq_iff_eq] at hm
    have hc : kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hget])
    simp only [dstRegAt, hc]
    exact hm

private def s0Regs : List (Nat × Nat) := [(25, 2535)]
private def s1Regs : List (Nat × Nat) := [(1908, 2451), (1911, 1179), (1917, 9624), (1919, 9625)]
private def s2Regs : List (Nat × Nat) :=
  [(1921, 9626), (1923, 9627), (1925, 9628), (1927, 9629), (1929, 9630), (1931, 9631),
   (1932, 9632), (2765, 2682)]

private theorem s0Regs_ok : ∀ p ∈ s0Regs, dstRegAt p.1 = p.2 :=
  dstRegAt_of_slice Shard0.shardCode_ok (by kernel_rfl)
private theorem s1Regs_ok : ∀ p ∈ s1Regs, dstRegAt p.1 = p.2 :=
  dstRegAt_of_slice Shard1.shardCode_ok (by kernel_rfl)
private theorem s2Regs_ok : ∀ p ∈ s2Regs, dstRegAt p.1 = p.2 :=
  dstRegAt_of_slice Shard2.shardCode_ok (by kernel_rfl)

private theorem dstReg_s0 {pc r : Nat} (h : (pc, r) ∈ s0Regs := by decide) : dstRegAt pc = r :=
  s0Regs_ok (pc, r) h
private theorem dstReg_s1 {pc r : Nat} (h : (pc, r) ∈ s1Regs := by decide) : dstRegAt pc = r :=
  s1Regs_ok (pc, r) h
private theorem dstReg_s2 {pc r : Nat} (h : (pc, r) ∈ s2Regs := by decide) : dstRegAt pc = r :=
  s2Regs_ok (pc, r) h

/-- The Q descriptor registers. -/
private theorem dstReg_qd (i : Fin 8) : dstRegAt (1917 + 2 * i.val) = 9624 + i.val := by
  fin_cases i
  · exact dstReg_s1
  · exact dstReg_s1
  all_goals exact dstReg_s2

private theorem chkS2 {α : Type} {sp : UnrollSpec α}
    (h : extractAt Shard2.basePc Shard2.shardCode (sp.allEntries.map Prod.fst) = sp.allEntries) :
    checkUnrollCode kernel sp :=
  checkCodeTable_of_slice_extractAt Shard2.shardCode_ok (pcs := sp.allEntries.map Prod.fst) h

private def qkBase : Fin 4 → Nat
  | 0 => 9636 | 1 => 9653 | 2 => 9682 | 3 => 9709

private def pvBase : Fin 4 → Nat
  | 0 => 9671 | 1 => 9699 | 2 => 9727 | 3 => 9738

private def qkPairs : List (Fin 4 × Fin 8) :=
  (List.finRange 4).flatMap fun b => (List.finRange 8).map fun j => (b, j)

private def qkSiteSpec : UnrollSpec (Fin 4 × Fin 8) :=
  ⟨fun p => let r := qkBase p.1
    [(Site.pc (.qk p.1 p.2), ⟨some (r, false), .tcMma (.dense .one false .f16 (r + 2)
      (.smem (.reg (9624 + p.2.val))) (.reg (r + 8 + p.2.val)) (.reg 9632)
      (List.replicate 4 (.imm 0)) (.imm (if p.2.val = 0 then 0 else 1)))⟩)], qkPairs⟩

private theorem qkSiteSpec_ok : checkUnrollCode kernel qkSiteSpec := chkS2 (by kernel_rfl)

private def pvSiteSpec : UnrollSpec (Fin 4 × Fin 8) :=
  ⟨fun p => let r := pvBase p.1
    [(Site.pc (.pv p.1 p.2), ⟨some (r, false), .tcMma (.dense .one false .f16 (r + 3)
      (.tmem (r + 4) (8 * p.2.val)) (.reg (r + 8)) (.reg (r + 2))
      (List.replicate 4 (.imm 0))
      (if p.2.val = 0 then .reg (r + 1) else .imm 1))⟩)], qkPairs⟩

private theorem pvSiteSpec_ok : checkUnrollCode kernel pvSiteSpec := chkS2 (by kernel_rfl)

private def cmAddr : Fin 12 → Nat
  | 0 => 1188 | 1 => 2535 | 2 => 2535 | 3 => 1188 | 4 => 1191 | 5 => 1190
  | 6 => 1193 | 7 => 2535 | 8 => 2535 | 9 => 1194 | 10 => 6495 | 11 => 2535

private def cmOff : Fin 12 → Int
  | 0 => 0 | 1 => 88 | 2 => 56 | 3 => 0 | 4 => 56 | 5 => 0
  | 6 => 56 | 7 => 16 | 8 => 24 | 9 => 56 | 10 => 0 | 11 => 152

private def cmSiteSpec : UnrollSpec (Fin 12) :=
  ⟨fun c => [(Site.pc (.cm c), ⟨none, .tcCommit .one (cmAddr c) (cmOff c) none⟩)],
   List.finRange 12⟩

private theorem cmSiteSpec_ok : checkUnrollCode kernel cmSiteSpec := chkS2 (by kernel_rfl)

private theorem code_qk_site (b : Fin 4) (j : Fin 8) :
    kernel.code[Site.pc (.qk b j)]? = some ⟨some (qkBase b, false), .tcMma (.dense .one false .f16
      (qkBase b + 2) (.smem (.reg (9624 + j.val))) (.reg (qkBase b + 8 + j.val)) (.reg 9632)
      (List.replicate 4 (.imm 0)) (.imm (if j.val = 0 then 0 else 1)))⟩ :=
  unroll_code qkSiteSpec_ok (r := (b, j)) (List.mem_flatMap.mpr
    ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    (List.mem_singleton.mpr rfl)

private theorem code_pv_site (b : Fin 4) (j : Fin 8) :
    kernel.code[Site.pc (.pv b j)]? = some ⟨some (pvBase b, false), .tcMma (.dense .one false .f16
      (pvBase b + 3) (.tmem (pvBase b + 4) (8 * j.val)) (.reg (pvBase b + 8)) (.reg (pvBase b + 2))
      (List.replicate 4 (.imm 0)) (if j.val = 0 then .reg (pvBase b + 1) else .imm 1))⟩ :=
  unroll_code pvSiteSpec_ok (r := (b, j)) (List.mem_flatMap.mpr
    ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    (List.mem_singleton.mpr rfl)

private theorem code_cm_site (c : Fin 12) :
    kernel.code[Site.pc (.cm c)]? = some ⟨none, .tcCommit .one (cmAddr c) (cmOff c) none⟩ :=
  unroll_code cmSiteSpec_ok (List.mem_finRange c) (List.mem_singleton.mpr rfl)

/-- A CTA's group of qualifier `one` is the CTA. -/
private theorem singleCtaGroup {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    {g : Nat} (hg : g < L.threads) : L.ctaGroup (g / L.block) .one = some [g / L.block] := by
  have hBlock : 0 < L.block := by rw [hp.block]; decide
  have hCta := (Nat.div_lt_iff_lt_mul hBlock).2 (show g < L.grid * L.block from hg)
  have hOne := hp.cluster.2.2
  have hSize := hp.cluster.1
  rw [Launch.ctaGroup_one]
  simp [Launch.peerCta, Launch.oneDim_rankOfCta hOne, Launch.oneDim_clusterOfCta hOne,
    Launch.oneDim_clusterSizeOf hOne, Launch.oneDim_clusterStart hOne, hSize, Nat.mod_one, hCta]

/-! ## The MMA issues -/

private theorem bits32_b32 (x : BitVec 64) : Value.bits 32 x = b32 x.toNat := by
  simp [b32]

private theorem bits64_b64 (x : BitVec 64) : Value.bits 64 x = b64 x.toNat := by
  simp [b64]

private theorem iw_toNat {n : Nat} (h : n < 2 ^ 31) : (iw n).toNat = n := by
  simp [iw, i32, truncBits]; omega

private theorem desc_bits (lo : BitVec 64) : desc lo = .bits 64 (lo ||| dhi <<< 32) := by
  simp [desc, joinValue]

/-- The registers of QK block `b` at a state of the block. -/
private theorem qkRegs_of {p : Params} {L : Launch} {g : Nat} {d : Mma.D} {t : TState}
    {b : Fin 4} {j : Fin 8} (hs : d.site = .qk b j) (hat : Mma.AtD p L g d t) :
    PostBcastRegs L g d.v t ∧ QkRegs d.v b t := by
  obtain ⟨-, -, -, -, -, hreg⟩ := hat
  obtain ⟨site, v⟩ := d
  simp only at hs
  subst hs
  simp only [SiteRegs] at hreg
  refine ⟨hreg.1, ?_⟩
  have h := hreg.2
  fin_cases b <;> simp only [PipeRegs] at h
  · exact h.2.2.2
  · exact h.2.2.2
  · exact h.2.2.2.2.2.2
  · exact h.2.2.2.2

/-- **The QK MMA issue** of block `b`, step `j`: its destination is stage `b % 2`'s score
columns, A the Q stage, B the K slot `n`. -/
theorem qk_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : Mma.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Mma.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    {b : Fin 4} {j : Fin 8} (hs : d.site = .qk b j) {n : Nat} (hn : n < 3)
    (hacc : qkAcc d.v b = iw (128 * (b.val % 2)))
    (hst : qkStart d.v b = slotDesc L (iw n) 65536)
    (hq : ∀ i, d.v.qd i = qdOf L (b.val % 2) i) :
    ∃ pc, e = ⟨pc, .tc (.mma (128 * (b.val % 2)) ⟨Tm.qkDsc, Tm.qkA L (b.val % 2) j,
      Tm.qkB L n j, g / L.block, g / L.block, none, {}⟩ (j.val != 0) [0, 0, 0, 0])⟩ := by
  obtain ⟨hpb, hQ⟩ := qkRegs_of hs hat
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans (code_qk_site b j))
  obtain ⟨hgd, hD, hB⟩ := hQ
  have hD' : t.regs (qkBase b + 2) = some (b32 (128 * (b.val % 2))) := by
    have e1 : mmaDAt (Site.pc (.qk b 0)) = qkBase b + 2 := by
      unfold mmaDAt; rw [show Decoded.kernel = kernel from rfl, code_qk_site]; rfl
    rw [e1, hacc, w32, bits32_b32, iw_toNat (by omega)] at hD
    exact hD
  have hB' : t.regs (qkBase b + 8 + j.val) =
      some (b64 (qlo (slotDesc L (iw n) 65536) j ||| dhi <<< 32).toNat) := by
    have e1 : mmaBAt (Site.pc (.qk b j)) = qkBase b + 8 + j.val := by
      unfold mmaBAt; rw [show Decoded.kernel = kernel from rfl, code_qk_site]; rfl
    have := hB j
    rw [e1, hst, desc_bits, bits64_b64] at this
    exact this
  have hA' : t.regs (9624 + j.val) = some (b64 (qdOf L (b.val % 2) j).toNat) := by
    have := hpb.2.2.2 j
    rw [dstReg_qd, hq, bits64_b64] at this
    exact this
  have hI : t.regs 9632 = some (b32 136316048) := by
    have := hpb.2.2.1
    rw [dstReg_s2 (pc := 1932) (r := 9632), w32, bits32_b32,
      show (i32 136316048).toNat = 136316048 by simp [i32, truncBits]] at this
    exact this
  have hdi : TcMma.decode .one false .f16 136316048 = some Tm.qkDsc := by decide
  have hm : (List.replicate 4 (Opnd.imm 0)).mapM (readBits L g t 32) =
      .ok (List.replicate 4 (0 : BitVec 64)) := rfl
  have he : mmaEnable t (.imm (if j.val = 0 then 0 else 1)) = .ok (j.val != 0) := by
    by_cases h0 : j.val = 0 <;> simp [h0]
  have hsp : TcMma.makeOperands L (g / L.block) Tm.qkDsc (Tm.qkA L (b.val % 2) j) (Tm.qkB L n j) =
      some ⟨Tm.qkDsc, Tm.qkA L (b.val % 2) j, Tm.qkB L n j, g / L.block, g / L.block, none,
        {}⟩ := by
    simp [TcMma.makeOperands, Tm.qkDsc, singleCtaGroup hp hg]
  simp only [eventTmpl] at hf
  rw [tc_mma_en hg hD' (by omega) hA' (BitVec.isLt _) hB' (BitVec.isLt _) hI (by decide) hm rfl he
    (qdOf_decode hp (by omega) j) (qkB_decode hp hn j) hdi hsp] at hf
  exact ⟨_, hf.1⟩

/-- The registers of PV block `b` at a state of the block. -/
private theorem pvRegs_of {p : Params} {L : Launch} {g : Nat} {d : Mma.D} {t : TState}
    {b : Fin 4} {j : Fin 8} (hs : d.site = .pv b j) (hat : Mma.AtD p L g d t) :
    PvRegs d.v b j.val true t := by
  obtain ⟨-, -, -, -, -, hreg⟩ := hat
  obtain ⟨site, v⟩ := d
  simp only at hs
  subst hs
  simp only [SiteRegs] at hreg
  have h := hreg.2
  fin_cases b <;> simp only [PipeRegs] at h
  · exact h.2.2
  · exact h.2.2.2.2.2
  · exact h.2.2.2
  · exact h.2.2

/-- **The PV MMA issue** of block `b`, step `j`: its destination is stage `b % 2`'s output
accumulator, A the stage's probabilities in Tensor Memory, B the V slot `n`. -/
theorem pv_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d : Mma.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Mma.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    {b : Fin 4} {j : Fin 8} (hs : d.site = .pv b j) {n : Nat} (hn : n < 3)
    (hacc : pvAcc d.v b = iw (256 + 128 * (b.val % 2)))
    (ha : pvA d.v b = iw (128 * (b.val % 2) + 64))
    (hb : pvB d.v b = slotDesc L (iw n) 67108864) :
    ∃ pc, e = ⟨pc, .tc (.mma (256 + 128 * (b.val % 2)) ⟨Tm.pvDsc, Tm.pvB L n j, Tm.pvB L n j,
      g / L.block, g / L.block, some (128 * (b.val % 2) + 64 + 8 * j.val), {}⟩
      (if j.val = 0 then scmpi .ne .b d.v.accum 0 else true) [0, 0, 0, 0])⟩ := by
  have hP := pvRegs_of hs hat
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans (code_pv_site b j))
  obtain ⟨-, hEn, hId, hD, hA, -, -, -, hB⟩ := hP
  have hD' : t.regs (pvBase b + 3) = some (b32 (256 + 128 * (b.val % 2))) := by
    have e1 : mmaDAt (Site.pc (.pv b 0)) = pvBase b + 3 := by
      unfold mmaDAt; rw [show Decoded.kernel = kernel from rfl, code_pv_site]; rfl
    rw [e1, hacc, w32, bits32_b32, iw_toNat (by omega)] at hD
    exact hD
  have hA' : t.regs (pvBase b + 4) = some (b32 (128 * (b.val % 2) + 64)) := by
    have e1 : mmaATmemAt (Site.pc (.pv b 0)) = pvBase b + 4 := by
      unfold mmaATmemAt; rw [show Decoded.kernel = kernel from rfl, code_pv_site]; rfl
    rw [e1, ha, w32, bits32_b32, iw_toNat (by omega)] at hA
    exact hA
  have hB' : t.regs (pvBase b + 8) =
      some (b64 (pvlo (slotDesc L (iw n) 67108864) j.val ||| dhi <<< 32).toNat) := by
    have e1 : mmaBAt (Site.pc (.pv b 0)) = pvBase b + 8 := by
      unfold mmaBAt; rw [show Decoded.kernel = kernel from rfl, code_pv_site]; rfl
    rw [e1, hb, desc_bits, bits64_b64] at hB
    exact hB
  have hI : t.regs (pvBase b + 2) = some (b32 136381584) := by
    have e1 : mmaIdescAt (Site.pc (.pv b 0)) = pvBase b + 2 := by
      unfold mmaIdescAt; rw [show Decoded.kernel = kernel from rfl, code_pv_site]; rfl
    rw [e1, w32, bits32_b32,
      show (i32 136381584).toNat = 136381584 by simp [i32, truncBits]] at hId
    exact hId
  have hE : t.regs (pvBase b + 1) = some (.pred (scmpi .ne .b d.v.accum 0)) := by
    have e1 : mmaEnAt (Site.pc (.pv b 0)) = pvBase b + 1 := by
      unfold mmaEnAt; rw [show Decoded.kernel = kernel from rfl, code_pv_site]; rfl
    rw [e1] at hEn
    exact hEn
  have hdi : TcMma.decode .one false .f16 136381584 = some Tm.pvDsc := by decide
  have hm : (List.replicate 4 (Opnd.imm 0)).mapM (readBits L g t 32) =
      .ok (List.replicate 4 (0 : BitVec 64)) := rfl
  have he : mmaEnable t (if j.val = 0 then .reg (pvBase b + 1) else .imm 1) =
      .ok (if j.val = 0 then scmpi .ne .b d.v.accum 0 else true) := by
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact mmaEnable_reg hE
    · simp [h0]
  have hsp : TcMma.makeOperands L (g / L.block) Tm.pvDsc (Tm.pvB L n j) (Tm.pvB L n j) =
      some ⟨Tm.pvDsc, Tm.pvB L n j, Tm.pvB L n j, g / L.block, g / L.block, none, {}⟩ := by
    simp [TcMma.makeOperands, Tm.pvDsc, singleCtaGroup hp hg]
  have hj := j.isLt
  have ho : tmemOffset (128 * (b.val % 2) + 64) (8 * (j.val : Int)) =
      .ok (128 * (b.val % 2) + 64 + 8 * j.val) := by
    have := tmemOffset_of (a := 128 * (b.val % 2) + 64) (off := 8 * j.val) (by omega)
    push_cast at this; exact this
  simp only [eventTmpl] at hf
  rw [tc_mma_tmem hg hD' (by omega) hA' (by omega) ho hB' (BitVec.isLt _) hI (by decide) hm rfl
    he (pvB_decode hp hn j) hdi rfl hsp] at hf
  exact ⟨_, hf.1⟩

/-! ## Commits -/

/-- The resolved commit of a single-CTA `tcgen05.commit` without a mask operand. -/
private def CommitShape (L : Launch) (g : Nat) : Tmpl → Prop
  | .tc (.commit s) _ => s.mask = BitVec.ofNat 16 (2 ^ L.rankOfCta s.mbar.cta) ∧
      s.clusterBase = L.clusterStart (L.clusterOfCta (g / L.block)) ∧
      s.clusterSize = L.clusterSizeOf (g / L.block) ∧ s.mbar.space = .shared
  | _ => True

private theorem commit_shape {L : Launch} {g pc base : Nat} {off : Int} {t : TState} {e : Event}
    {o : Option TState} {s : TcCommit.Spec}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcCommit .one base off none)) e o)
    (hk : e.kind = .tc (.commit s)) :
    s.group = .one ∧ s.mask = BitVec.ofNat 16 (2 ^ L.rankOfCta s.mbar.cta) ∧
      s.clusterBase = L.clusterStart (L.clusterOfCta (g / L.block)) ∧
      s.clusterSize = L.clusterSizeOf (g / L.block) ∧ s.mbar.space = .shared := by
  simp only [eventTmpl, tcCommitTmpl, ofExec, bind, Except.bind, pure, Except.pure] at hf
  by_cases hg : g < L.threads
  · simp only [hg, ↓reduceIte] at hf
    cases hm : mbarClusterLoc L g t base off with
    | error f => simp only [hm, Fires] at hf; rw [hf.1] at hk; cases hk
    | ok m =>
      simp only [hm] at hf
      cases hr : TcCommit.resolve L .one (g / L.block) m
          (BitVec.ofNat 16 (2 ^ L.rankOfCta m.cta)) with
      | none =>
        simp only [hr, throw, throwThe, MonadExceptOf.throw, Fires] at hf
        rw [hf.1] at hk; cases hk
      | some s' =>
        simp only [hr, Fires] at hf
        rw [hf.1] at hk
        simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk
        subst hk
        unfold TcCommit.resolve at hr
        split_ifs at hr with hc
        simp only [Option.some.injEq] at hr
        subst hr
        exact ⟨rfl, rfl, rfl, rfl, hc.2.2.1⟩
  · simp only [hg, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    rw [hf.1] at hk; cases hk

/-- **A commit of the MMA warp** names the object of its site and notifies exactly it: the
commit is single-CTA, with the issuer's own rank in its mask. -/
theorem cm_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : Mma.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Mma.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {c : Fin 12} (hs : d.site = .cm c) :
    ∃ sp, e.kind = .tc (.commit sp) ∧ sp.group = .one ∧
      sp.mbar = smLoc L g (cmOp L d.v c).1 (cmOp L d.v c).2 ∧
      (∀ r ml, TcCommit.target sp r = some ml → ml = sp.mbar) ∧
      ∃ r, TcCommit.target sp r = some sp.mbar := by
  have hE := shape hp hat hc hf
  obtain ⟨site, v⟩ := d
  simp only at hs
  subst hs
  simp only [Ev] at hE
  rcases hE with ⟨sp, hk, hmb, hgr⟩ | ⟨f, hf'⟩
  swap
  · exact absurd hf' (hub f)
  obtain rfl := Option.some.inj (hc.symm.trans (code_cm_site c))
  obtain ⟨-, hmask, hbase, hsize, -⟩ := commit_shape hf hk
  have hOne := hp.cluster.2.2
  have hSize := hp.cluster.1
  have hcta : sp.mbar.cta = g / L.block := by rw [hmb]; rfl
  have hsp : sp.mbar.space = .shared := by rw [hmb]; rfl
  rw [hcta, Launch.oneDim_rankOfCta hOne, hSize, Nat.mod_one] at hmask
  rw [Launch.oneDim_clusterStart hOne, Launch.oneDim_clusterOfCta hOne, hSize] at hbase
  rw [Launch.oneDim_clusterSizeOf hOne, hSize] at hsize
  have hloc : (⟨.shared, sp.clusterBase + 0, sp.mbar.addr⟩ : Loc) = sp.mbar := by
    rw [hbase, Nat.div_one, Nat.mul_one, Nat.add_zero, ← hcta, ← hsp]
  have ht : ∀ r : Fin 16, TcCommit.target sp r = if r.val = 0 then some sp.mbar else none := by
    intro r
    unfold TcCommit.target
    rw [hsize, hmask]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte, Nat.lt_one_iff, Nat.pow_zero, true_and]
      rw [ite_eq_left_iff.mpr (fun h => absurd (by decide) h), ← hloc]
    · simp only [h0, ↓reduceIte, Nat.lt_one_iff, false_and]
  refine ⟨sp, hk, hgr, hmb, fun r ml h => ?_, ⟨0, by rw [ht]; rfl⟩⟩
  rw [ht] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-! ## Teardown and the allocation word -/

private theorem startSb {p : Params} {L : Launch} {g : Nat} {t : TState}
    (h : StartRegs p L g t) : t.regs 2535 = some (b32 L.sharedBase) := by
  have h4 := h.2.2.2.1
  rw [dstReg_s0 (pc := 25) (r := 2535)] at h4
  exact h4

/-- **The relinquish** of the allocation permit. -/
theorem relinq_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : Mma.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {l : Bool}
    (hs : d.site = .relinq l) : e.kind = .tc (.resource .one none .relinquish) := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_tc_13)
  obtain ⟨he, -⟩ := site_tc_relinquish hc Shard2.code_tc_13 hblk32 hf
  rw [he]

/-- **The deallocation** of 512 columns at the column the lane read from the allocation word. -/
theorem dealloc_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : Mma.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Mma.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) {l : Bool} (hs : d.site = .dealloc l) :
    ∃ a, e.kind = .tc (.resource .one none (.dealloc a 512)) ∧
      ∀ col, d.v.ta = .bits 32 (BitVec.ofNat 64 col) → a = col % 2 ^ 32 := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨-, -, -, -, -, hreg⟩ := hat
  obtain ⟨site, v⟩ := d
  simp only at hs
  subst hs
  simp only [SiteRegs] at hreg
  obtain ⟨hta, h512⟩ := hreg
  rw [dstReg_s1 (pc := 1911) (r := 1179)] at hta
  rw [dstReg_s2 (pc := 2765) (r := 2682)] at h512
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_tc_14)
  have hn : readBits L g t 32 (.reg 2682) = .ok (i32 512) := by
    simp [readBits, readReg, h512, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]
  cases ha : readBits L g t 32 (.reg 1179) with
  | error f =>
    simp only [Shard2.instr_tc_14, eventTmpl, tcTmpl, hblk32, ha, ↓reduceIte, ofExec, bind,
      Except.bind, Fires] at hf
    exact absurd (congrArg Event.kind hf.1) (hub f)
  | ok a =>
    obtain ⟨he, -⟩ := site_tc_dealloc hc Shard2.code_tc_14 hblk32 ha hn (by decide) hf
    refine ⟨a.toNat, ?_, fun col hcol => ?_⟩
    · rw [he, show (i32 512).toNat = 512 by simp [i32, truncBits]]
    · rw [hcol] at hta
      simp [readBits, readReg, hta, truncBits, bind, Except.bind, pure, Except.pure] at ha
      rw [← ha]
      simp; omega

/-- **The allocation word's read** after the barrier: four bytes at offset 312. -/
theorem ldAlloc_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {d : Mma.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Mma.AtD p L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : d.site = .ldAlloc) :
    ∃ ra bs, e.kind = .rd ra bs ∧ ra.loc = ⟨.shared, g / L.block, L.sharedBase + 312⟩ ∧
      ra.size = 4 := by
  have hsh := hp.shared
  obtain ⟨-, -, hsub, -, hst, -⟩ := hat
  rw [hs] at hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_load_34)
  obtain ⟨bs, -, he, -⟩ := site_load_shared_vec (off := 312) (ds := [1179]) hc
    Shard1.code_load_34 rfl rfl rfl rfl rfl rfl rfl rfl (startSb hst) (by omega) (by decide)
    (by simp [DType.width]; omega) hf
  rw [hsub] at he
  exact ⟨_, bs, by rw [he], rfl, rfl⟩

/-- The bytes of a stored column address read back as that word. -/
theorem rebuild_colBytes (col : Nat) :
    rebuild 3 ((Iface.colBytes col).map some) = .ok (.bits 32 (BitVec.ofNat 64 col)) := by
  have h := rebuild_scalar (v := .bits 32 (BitVec.ofNat 64 col)) (fun k => rfl)
    (by simp [Value.bytes])
  rw [← h]
  simp [Iface.colBytes, Value.toBytes, List.map_map, Function.comp_def, Value.byteAt]

/-! ## The startup machine `Mma.S` -/

private theorem start_alloc_regs {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {s : Start} {t : TState} (hat : Start.AtD p L g s t) (hs : s = .alloc ∨ s = .wr) :
    effAddr L g t .shared 2535 312 = .ok ⟨.shared, g / L.block, L.sharedBase + 312⟩ ∧
      readBits L g t 32 (.reg 2451) = .ok (i32 512) := by
  have hsh := hp.shared
  obtain ⟨-, -, -, -, hst, -, h512⟩ := hat
  have hb := startSb hst
  refine ⟨?_, ?_⟩
  · simp only [effAddr, sharedEffAddr, readBits, readReg, hb, b32, bind, Except.bind,
      pure, Except.pure, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    congr 2; omega
  · have h2 := h512 hs
    rw [dstReg_s1 (pc := 1908) (r := 2451)] at h2
    simp [readBits, readReg, h2, w32, i32, truncBits, bind, Except.bind, pure, Except.pure]

/-- **The `setmaxnreg`** of the MMA warp: a decrease to 80 registers. -/
theorem set_event {L : Launch} {g : Nat} {s : Start} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hs : s = .set) :
    ∃ inst, e = ⟨Start.pc .set, .setMaxReg false 80 inst⟩ := by
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Shard1.code_setMaxReg_1)
  simp only [Shard1.instr_setMaxReg_1, eventTmpl, SetMaxNReg.tmpl,
    show SetMaxNReg.validCount 80 = true by decide, ↓reduceIte, Fires] at hf
  obtain ⟨inst, he, -⟩ := hf
  exact ⟨inst, he⟩

/-- **The allocation request** of 512 columns, with the allocation word as its destination. -/
theorem alloc_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {s : Start} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Start.AtD p L g s t) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hs : s = .alloc) :
    e = ⟨Start.pc .alloc, .tc (.resource .one (some ⟨.shared, g / L.block, L.sharedBase + 312⟩)
      (.alloc 512))⟩ := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  have hsh := hp.shared
  obtain ⟨hd, hn⟩ := start_alloc_regs hp hat (.inl hs)
  have hsub : t.sub = 0 := by have := hat.2.2.1; rw [hs] at this; simpa using this
  subst hs
  obtain ⟨he, -⟩ := site_tc_alloc hc Shard1.code_tc_0 hblk32 hd hn (by dsimp; omega) (by decide)
    hsub hf
  rw [he]; rfl

/-- **The allocation's result store** (lane 0, the allocation's second sub-step, same pc). -/
theorem wr_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {s : Start} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Start.AtD p L g s t) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hs : s = .wr) :
    ∃ bs, e = ⟨Start.pc .wr, .wr { loc := ⟨.shared, g / L.block, L.sharedBase + 312⟩, size := 4 }
      bs⟩ := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  have hsh := hp.shared
  obtain ⟨hd, hn⟩ := start_alloc_regs hp hat (.inr hs)
  have hsub : t.sub ≠ 0 := by have := hat.2.2.1; rw [hs] at this; simp [this]
  subst hs
  obtain ⟨col, -, he, -⟩ := site_tc_alloc_store hc Shard1.code_tc_0 hblk32 hd hn
    (by dsimp; omega) (by decide) hsub hf
  exact ⟨_, he⟩

/-- `Start.pc .alloc = Start.pc .wr`: the store is the allocation's second sub-step. -/
theorem alloc_pc_wr : Start.pc .alloc = Start.pc .wr := rfl

/-- **The events of the startup machine**: its `setmaxnreg`, its allocation request and lane 0's
store of the allocated column. -/
theorem start_event {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {s : Start} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Start.AtD p L g s t) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o) (hx : s.exit = none) :
    (s = .set ∧ ∃ inst, e = ⟨Start.pc .set, .setMaxReg false 80 inst⟩) ∨
      (s = .alloc ∧ e = ⟨Start.pc .alloc, .tc (.resource .one
        (some ⟨.shared, g / L.block, L.sharedBase + 312⟩) (.alloc 512))⟩) ∨
      (s = .wr ∧ ∃ bs, e = ⟨Start.pc .wr,
        .wr { loc := ⟨.shared, g / L.block, L.sharedBase + 312⟩, size := 4 } bs⟩) := by
  cases s with
  | set => exact .inl ⟨rfl, set_event hc hf rfl⟩
  | alloc => exact .inr (.inl ⟨rfl, alloc_event hp hat hc hf rfl⟩)
  | wr => exact .inr (.inr ⟨rfl, wr_event hp hat hc hf rfl⟩)
  | enter => cases hx

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceMma

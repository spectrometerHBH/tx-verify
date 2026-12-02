-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Math.Mask
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Lemmas.V5.SiteStep.Mem
import Tactics.KernelRfl
import Lemmas.V5.ThreadKit
public import Lemmas.V5.Frame
import Tactics.PccClose
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Sync
import Mathlib.Tactic.IntervalCases
import Lemmas.V5.SiteStep.Tc
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Step.Combinators
import Mathlib.Tactic.NormNum
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
noncomputable section
theorem ceil128_W {a : Nat} (ha : a < 2 ^ 31) : Softmax.ceil128 (W a) = W ((a + 127) / 128) := by
  have h0 : shrs (W a) 31 = W 0 := by
    rw [show ((31 : Int)) = ((31 : Nat) : Int) from rfl, toNat_shrs_W ha (by omega)]
    congr 1; omega
  have h1 : shru (W 0) 25 = W 0 := by decide
  have hs : add32 (W a) (shru (shrs (W a) 31) 25) = W a := by
    rw [h0, h1, add32_W (by omega)]; rfl
  unfold Softmax.ceil128
  simp only [hs]
  rw [show ((7 : Int)) = ((7 : Nat) : Int) from rfl, toNat_shrs_W ha (by omega),
    scmpi_gt_neg1_W ha]
  rw [show (-128 : Int) = -((2 : Int) ^ 7) by norm_num, andi_W_neg (by omega) (by omega),
    scmp_ne_b_W (by omega) (by omega)]
  by_cases hm : a % 128 = 0
  · simp only [show a ≠ a - a % 2 ^ 7 ↔ False by
        constructor <;> intro h <;> [exact h (by omega); exact h.elim],
      decide_false, Bool.true_and, sel, Bool.false_eq_true, ↓reduceIte, i32_zero]
    rw [add32_W (by omega)]; congr 1; omega
  · have : decide (a ≠ a - a % 2 ^ 7) = true := by simp; omega
    simp only [this, Bool.true_and, sel, ↓reduceIte]
    rw [show i32 1 = W 1 from rfl, add32_W (by omega)]; congr 1; omega
theorem tr32_toNat (y : BitVec 64) : (truncBits 32 y).toNat = y.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega
theorem t_add32 (a b : BitVec 64) : (add32 a b).toNat = (a.toNat + b.toNat) % 2 ^ 32 := by
  simp only [add32, r32, tr32_toNat, BitVec.toNat_add]; omega
theorem t_sub32 (a b : BitVec 64) :
    (sub32 a b).toNat = (a.toNat % 2 ^ 32 + (2 ^ 32 - b.toNat % 2 ^ 32)) % 2 ^ 32 := by
  simp only [sub32, r32, tr32_toNat, BitVec.toNat_sub]; omega
theorem t_not32 (a : BitVec 64) : (not32 a).toNat = 2 ^ 32 - 1 - a.toNat % 2 ^ 32 := by
  simp only [not32, r32, tr32_toNat, BitVec.toNat_not]; omega
theorem t_addi (a : BitVec 64) (n : Int) :
    (addi a n).toNat = (a.toNat + (i32 n).toNat) % 2 ^ 32 := by
  simp only [addi, r32, tr32_toNat, BitVec.toNat_add]; omega
/-- The softmax's row offset is the output warp's (floor) row word. -/
theorem rowOff_fdiv (nt x y : BitVec 64) :
    add32 (sub32 nt (sdiv x y))
      (sel (scmp .eq .b x (mul32 y (sdiv x y)) || scmpi .gt .s (xor32 y x) (-1))
        (i32 (-1)) (i32 0)) = add32 nt (not32 (fdiv x y)) := by
  have hneg : scmpi .gt .s (xor32 y x) (-1) = !scmpi .lt .s (xor32 y x) 0 := by
    simp only [scmpi, PTX.compare]
    have h1 : toSigned 32 (i32 (-1)) = -1 := by decide
    have h0 : toSigned 32 (i32 0) = 0 := by decide
    rw [h1, h0]
    by_cases h : toSigned 32 (r32 (xor32 y x)) < 0 <;> simp [h] <;> omega
  have hne : scmp .ne .b x (mul32 y (sdiv x y)) = !scmp .eq .b x (mul32 y (sdiv x y)) := by
    simp only [scmp, PTX.compare]; simp
  simp only [fdiv, hneg, hne]
  generalize scmp .eq .b x (mul32 y (sdiv x y)) = A
  generalize scmpi .lt .s (xor32 y x) 0 = B
  generalize sdiv x y = q
  apply BitVec.eq_of_toNat_eq
  have hm1 : (i32 (-1)).toNat = 2 ^ 32 - 1 := by decide
  have hm0 : (i32 0).toNat = 0 := by decide
  rw [t_add32, t_add32, t_not32, t_sub32]
  cases A <;> cases B <;> simp only [sel, Bool.or_true, Bool.or_false, Bool.not_true,
    Bool.not_false, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, hm1, hm0,
    t_add32] <;> omega
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}
theorem row_lt (hp : Pre p L m) {c b : Nat} (hW : Thread.Work p c b) :
    256 * (Epilogue.assignedCoordinates p b c).1 + 256 ≤ p.qLength b + 255 ∧
      (Epilogue.assignedCoordinates p b c).1 < requestTiles p b := by
  obtain ⟨hb, hlo, hhi⟩ := hW
  obtain ⟨hv1, -⟩ := Epilogue.assignedCoordinates_valid hp hlo hhi
  have := requestTiles_mul_le p b
  simp only [requestTiles] at hv1 this ⊢
  constructor <;> omega
/-- **The tile's words in a post-scan softmax state**: the cu_q words, the row word and the
chosen request (from the scan's reference values, `Fits`). -/
theorem chosen_words (hp : Pre p L m) {c R ns nv : Nat} {bal : BitVec 64}
    {d : Softmax.Control.D} (hc : c < L.grid) (hgc : g / L.block = c)
    (hC : ChosenVals p c R bal (toE d) ns nv)
    (h0 : (toE d).c0 = qv p (Epilogue.chosen (toE d)))
    (h1 : (toE d).c1 = qv p (addi (Epilogue.chosen (toE d)) 1))
    {t : Iface.Tile} (hT : Thread.tileMap p L c = some t) :
    d.v.sc.c0 = W (p.qOffset t.batch) ∧ d.v.sc.c1 = W (p.qOffset (t.batch + 1)) ∧
      shl (Softmax.rowOff p L g d.v.sc) 8 = W t.row ∧ Softmax.chosen d.v.sc = W t.batch := by
  obtain ⟨⟨hP, htot, hgx, hcur, hbal, hpv, hnt⟩, -⟩ := hC
  obtain ⟨b, hW, hch, hntv, hitem, -⟩ := pick_vals hp hc hP.pre
  obtain rfl := Option.some.inj ((Thread.tileMap_eq hc hW).symm.trans hT)
  have hr : sub32 (Epilogue.ctaW L g) (add32 (sub32 (toE d).cur (mul32 (toE d).tot
      (Epilogue.headsW p))) (toE d).pv) = W (c - tilePrefix p b * p.heads) := by
    rw [← hitem, itemV, baseV, htot, hcur, hpv, show Epilogue.ctaW L g = kw c by rw [← hgc]]
  obtain ⟨hco, -, -⟩ := coords_W hp (coord_of_work hp hW) hr (hnt.trans hntv)
  have hbl := batch_lt hp
  have hb := hW.1
  have hch' : Epilogue.chosen (toE d) = W b := by rw [← hch, Epilogue.chosen, chosenV, hbal, hgx]
  have hq := hp.shape.2.1
  refine ⟨?_, ?_, ?_, hch'⟩
  · change (toE d).c0 = _
    rw [h0, hch', qv, r32_W (by omega), toNat_W (by omega)]; rfl
  · change (toE d).c1 = _
    rw [h1, hch', addi1_W (by omega), qv, r32_W (by omega), toNat_W (by omega)]; rfl
  · have e1 : Softmax.rowOff p L g d.v.sc = add32 (toE d).nt (not32 (fdiv
        (Epilogue.coords p L g (toE d)).n2 (Epilogue.coords p L g (toE d)).d2)) :=
      rowOff_fdiv _ _ _
    have e2 : (Epilogue.coords p L g (toE d)).row =
        addi (shl (Softmax.rowOff p L g d.v.sc) 8) 1073741824 := by rw [e1]; rfl
    rw [hco] at e2
    obtain ⟨hl, -⟩ := row_lt hp hW
    have hQ := hp.qLength_fits hb
    show _ = W (256 * (Epilogue.assignedCoordinates p b c).1)
    exact row_unbias (shl8_lt _) (by omega) e2.symm
theorem t_shl (x : BitVec 64) {k : Nat} (hk : k < 32) :
    (shl x (k : Int)).toNat = x.toNat % 2 ^ 32 * 2 ^ k % 2 ^ 32 := by
  have h : (i32 (k : Int)).toNat = k := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [shl, h, show ¬ k ≥ 32 by omega, ↓reduceIte, tr32_toNat, BitVec.toNat_shiftLeft,
    r32, Nat.shiftLeft_eq]
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 64)]
theorem t_W {n : Nat} (h : n < 2 ^ 64) : (W n).toNat = n := toNat_W h
theorem or_low {n s : Nat} (hn : n % 2 = 0) (hs : s < 2) : n ||| s = n + s := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := s) (by omega) (n / 2)
  rw [pow_one, show 2 * (n / 2) = n by omega] at this
  exact this.symm
/-- The stage's row word `%r1808`: `256 a + 128 st`. -/
theorem r1808_W {x : BitVec 64} {a : Nat} (hx : shl x 8 = W (256 * a)) (ha : 256 * a < 2 ^ 31)
    (s : Bool) : shl (or32 (shl x 1) (sel s (i32 1) (i32 0))) 7 =
      W (256 * a + 128 * (if s then 1 else 0)) := by
  have h8 := congrArg BitVec.toNat hx
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, t_shl x (by omega), t_W (by omega)] at h8
  apply BitVec.eq_of_toNat_eq
  rw [show ((7 : Int)) = ((7 : Nat) : Int) from rfl, t_shl _ (by omega), t_W (by split <;> omega)]
  simp only [or32, r32, tr32_toNat, BitVec.toNat_or]
  rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, t_shl x (by omega)]
  have hs : (sel s (i32 ((1 : Nat) : Int)) (i32 0)).toNat % 2 ^ 32 = if s then 1 else 0 := by
    cases s <;> decide
  rw [hs]
  rw [or_low (by omega) (by split <;> omega)]
  generalize x.toNat % 2 ^ 32 = y at h8 ⊢
  split <;> omega
/-- The stage's key blocks (the code's `ceil128` of the stage's causal key end). -/
@[expose] def stageBlocks (K Q row st : Nat) : Nat :=
  min ((K + 127) / 128) ((row + 128 * st + K - Q + 255) / 128)
/-- The `%r299` word: the rounds without Bias after the first (when there are Bias rounds). -/
@[expose] def plainW (n sb : Nat) : Nat := n - min (n - sb + 10) n
/-- **The softmax round words** of a lane whose scan words hold request `b`, tile row `256 a`
and used-K length `K = p.kLength b`: `%r166` is the tile's block count `n`, `%r169 = n - 1`,
`%r299 = plainW n sb`, `%r431 = min (n - 1) (plainW n sb)`. -/
theorem round_consts (hp : Pre p L m) {b a : Nat} {v : Softmax.Control.V} (hb : b < p.batch)
    (hrow : shl (Softmax.rowOff p L g v.sc) 8 = W (256 * a))
    (ha : 256 * a + 256 ≤ p.qLength b + 255) (hc0 : v.sc.c0 = W (p.qOffset b))
    (hc1 : v.sc.c1 = W (p.qOffset (b + 1))) (hu : v.ukw = W (p.kLength b))
    {n sb : Nat} (hnd : n = Thread.tileBlocks p b a) (hn : 0 < n)
    (hsb : sb = stageBlocks (p.kLength b) (p.qLength b) (256 * a)
      (if Softmax.stg L g then 1 else 0)) :
    Softmax.Control.r166 p L g v = W n ∧ Softmax.Control.r169 p L g v = W (n - 1) ∧
      Softmax.Control.r299 p L g v = W (plainW n sb) ∧
      Softmax.Control.r431 p L g v = W (min (n - 1) (plainW n sb)) := by
  obtain ⟨hqm, hqk, hk⟩ := hp.lengths b hb
  have hQ := hp.qLength_fits hb
  have hqo := hp.qOffset_le_total (b := b + 1) (by omega)
  have hTQ := hp.shape.2.2.2.2
  clear hp
  simp only [Params.qLength] at ha hQ hqk hsb
  have h256 : (i32 256).toNat = 256 := by decide
  have h128 : (i32 128).toNat = 128 := by decide
  have h10 : (i32 10).toNat = 10 := by decide
  have h165 : Softmax.Control.r165 p L g v =
      W (256 * a + p.kLength b + 256 - (p.qOffset (b + 1) - p.qOffset b)) := by
    show addi (add32 (add32 (shl (Softmax.rowOff p L g v.sc) 8) v.ukw)
      (sub32 v.sc.c0 v.sc.c1)) 256 = _
    rw [hrow, hu, hc0, hc1]
    clear hnd hrow hc0 hc1 hu hsb hn hb
    apply BitVec.eq_of_toNat_eq
    rw [t_addi, t_add32, t_add32, t_sub32, h256, t_W (by omega), t_W (by omega),
      t_W (by omega), t_W (by omega), t_W (by omega)]
    clear h10 h128 h256 hTQ
    omega
  have hab : 256 * a < 2 ^ 31 := by clear hsb; omega
  have h1808 := r1808_W hrow hab (Softmax.stg L g)
  have hst : (if Softmax.stg L g = true then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if Softmax.stg L g = true then 1 else 0) = st at hsb h1808 hst
  have hTQ' := hTQ.2
  clear hTQ
  simp only [Thread.tileBlocks, Params.qLength] at hnd
  simp only [stageBlocks] at hsb
  generalize p.kLength b = K at *
  generalize p.qOffset b = q0 at *
  generalize p.qOffset (b + 1) = q1 at *
  have h166 : Softmax.Control.r166 p L g v = W n := by
    show min32 (Softmax.ceil128 v.ukw) (Softmax.ceil128 (Softmax.Control.r165 p L g v)) = _
    rw [hu, h165, ceil128_W (by omega), ceil128_W (by omega), min32_W (by omega) (by omega), hnd]
    congr 1
    clear hsb h1808 h165 hrow hc0 hc1 hu h10 h128 h256
    omega
  have hM : addi (add32 (add32 (Softmax.Control.r1808 p L g v) v.ukw) (sub32 v.sc.c0 v.sc.c1))
      128 = W (256 * a + 128 * st + K + 128 - (q1 - q0)) := by
    rw [show Softmax.Control.r1808 p L g v = W (256 * a + 128 * st) from h1808, hu, hc0, hc1]
    clear hsb h1808 h165 hrow hc0 hc1 hu h10 h256 h166 hnd
    apply BitVec.eq_of_toNat_eq
    rw [t_addi, t_add32, t_add32, t_sub32, h128, t_W (by omega), t_W (by omega),
      t_W (by omega), t_W (by omega), t_W (by omega)]
    clear h128
    omega
  have hsbn : sb ≤ n := by
    clear h1808 h165 hrow hc0 hc1 hu h10 h256 h166 hM h128; omega
  have h168 : Softmax.Control.r168 p L g v = W (n - sb + 10) := by
    show addi (sub32 (Softmax.Control.r166 p L g v) (min32 (Softmax.ceil128 v.ukw)
      (Softmax.ceil128 (addi (add32 (add32 (Softmax.Control.r1808 p L g v) v.ukw)
        (sub32 v.sc.c0 v.sc.c1)) 128)))) 10 = _
    rw [hM, h166, hu, ceil128_W (by omega), ceil128_W (by omega), min32_W (by omega) (by omega)]
    rw [show min ((K + 127) / 128) ((256 * a + 128 * st + K + 128 - (q1 - q0) + 127) / 128) = sb by
      clear h1808 h165 hrow hc0 hc1 hu h10 h256 h166 hM h128; omega]
    rw [sub32_W hsbn (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [t_addi, h10, t_W (by omega), t_W (by omega)]
    omega
  have h299 : Softmax.Control.r299 p L g v = W (plainW n sb) := by
    show Softmax.maxi (sub32 (Softmax.Control.r166 p L g v) (min32 (Softmax.Control.r168 p L g v)
      (Softmax.Control.r166 p L g v))) 0 = _
    rw [h166, h168, min32_W (by omega) (by omega), sub32_W (by omega) (by omega)]
    show max32 _ (i32 0) = _
    rw [i32_zero, max32_W (by omega) (by omega)]
    exact congrArg W (by simp only [plainW]; omega)
  have h169 : Softmax.Control.r169 p L g v = W (n - 1) := by
    show addi (Softmax.Control.r166 p L g v) (-1) = _
    rw [h166]
    apply BitVec.eq_of_toNat_eq
    have hm1 : (i32 (-1)).toNat = 2 ^ 32 - 1 := by decide
    rw [t_addi, hm1, t_W (by omega), t_W (by omega)]
    clear h10 h128 h256 hm1
    omega
  refine ⟨h166, h169, h299, ?_⟩
  show min32 (Softmax.Control.r169 p L g v) (Softmax.Control.r299 p L g v) = _
  rw [h169, h299, min32_W (by omega) (by simp only [plainW]; omega)]
/-- The softmax sites after the scheduler scan, before the second pass. -/
@[expose] def Post : Softmax.Site → Prop
  | .wq | .ws _ | .sld _ _ | .sldw _ | .wb _ | .bld _ _ | .fence _ | .bsync _ | .barr _
  | .stat _ | .narr _ | .pst _ _ | .pwst _ _ | .parr _ | .pws _ | .pel _ | .parr2 _ | .pwend _
  | .fin _ | .finarr => True
  | _ => False
theorem post_step {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : Post d.site)
    (h' : Post d'.site) : d'.v.ukw = d.v.ukw ∧ d'.v.sc = d.v.sc := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Post] at h <;>
    simp only [Softmax.Control.succ, Softmax.Control.afterRound, Softmax.Control.afterFirst,
      Softmax.Control.afterBias, Softmax.Control.afterPlain, Softmax.Control.plainEntry,
      Softmax.Control.D.ite, Softmax.Control.passStart, Softmax.Control.scAt] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hn) <;>
    (try subst hn) <;> (try exact ⟨rfl, rfl⟩) <;> (try simp_all [Post])
theorem post_entry {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : ¬ Post d.site)
    (h' : Post d'.site) : d.site = .uk := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Post, not_true_eq_false] at h <;> try rfl
  all_goals
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles] at hn
  all_goals (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
    Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;> simp_all [Post]
/-- The used-K word of the step from `uk`. -/
theorem uk_step {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (hs : d.site = .uk) :
    d'.v.sc = d.v.sc ∧
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.bits 32 d'.v.ukw) := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [Softmax.Control.succ] at hn <;> try cases hn
  rename_i a bs
  cases hr : rebuild 3 bs with
  | error f => simp [hr] at hn
  | ok w =>
    simp only [hr, Softmax.Control.word32] at hn
    split at hn
    · simp only [Option.some.injEq] at hn; subst hn
      exact ⟨rfl, a, bs, rfl, hr⟩
    · simp at hn
variable {X : Execution}
/-- **The used-K word after the scan**: a post-scan state of a softmax lane holds the used-K
length of its chosen request. -/
theorem ukw_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hU : UsedKWords p X) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      Post d.site → ∀ b, Softmax.chosen d.v.sc = W b → b < p.batch →
        d.v.ukw = W (p.kLength b) := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d _ => Post d.site → ∀ b, Softmax.chosen d.v.sc = W b → b < p.batch →
      d.v.ukw = W (p.kLength b)) ?_ ?_
  · intro _ _ _ _ _ _ hP
    exact absurd hP (by simp [Post])
  · intro k d e d' hσ hP he hn hP' b hb hbb
    change Softmax.Control.succ p L g d e = some (some d') at hn
    by_cases hpost : Post d.site
    · obtain ⟨hu, hs⟩ := post_step hn hpost hP'
      rw [hu]; exact hP hpost b (by rw [← hs]; exact hb) hbb
    · have hsu := post_entry hn hpost hP'
      obtain ⟨hs, a, bs, hk, hr⟩ := uk_step hn hsu
      have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
      obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
      rcases (rd_ev hat hin.1 hc hf).2 hsu with ⟨bs', hk'⟩ | ⟨f, hk'⟩
      · rw [hk] at hk'
        simp only [Kind.rd.injEq] at hk'
        obtain ⟨ha, rfl⟩ := hk'
        have hidx : (ukAddr p d).toNat = p.usedKBase + 4 * b :=
          ukAddr_toNat hp hbb (by rw [← hs]; exact hb)
        obtain ⟨pc, kd⟩ := e
        simp only at hk; subst hk
        rw [ha, hidx] at he
        have := hU g k pc b bs hbb he
        rw [hr] at this
        simp only [Except.ok.injEq, Value.bits.injEq, true_and] at this
        exact this
      · rw [hk] at hk'; cases hk'
/-- The stage's key blocks of lane `g` in tile `t`. -/
@[expose] def sbOf (p : Params) (L : Launch) (g : Nat) (t : Iface.Tile) : Nat :=
  stageBlocks (p.kLength t.batch) (p.qLength t.batch) t.row (if Softmax.stg L g then 1 else 0)
/-- **The tile's words at a post-scan softmax state.** -/
structure PostWords (p : Params) (L : Launch) (g : Nat) (t : Iface.Tile)
    (v : Softmax.Control.V) : Prop where
  c0 : v.sc.c0 = W (p.qOffset t.batch)
  c1 : v.sc.c1 = W (p.qOffset (t.batch + 1))
  row : shl (Softmax.rowOff p L g v.sc) 8 = W t.row
  chosen : Softmax.chosen v.sc = W t.batch
  ukw : v.ukw = W (p.kLength t.batch)
  r166 : Softmax.Control.r166 p L g v = W t.n
  r169 : Softmax.Control.r169 p L g v = W (t.n - 1)
  r299 : Softmax.Control.r299 p L g v = W (plainW t.n (sbOf p L g t))
  r431 : Softmax.Control.r431 p L g v = W (min (t.n - 1) (plainW t.n (sbOf p L g t)))
theorem fits_post {d : Softmax.Control.D} {ns nv : Nat} (hF : Fits p L g (toE d) ns nv)
    (hpost : Post d.site) : ∃ R bal, ChosenVals p (g / L.block) R bal (toE d) ns nv ∧
      (toE d).c0 = qv p (Epilogue.chosen (toE d)) ∧
      (toE d).c1 = qv p (addi (Epilogue.chosen (toE d)) 1) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Post] at hpost <;> exact hF
theorem post_words (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {k : Nat} {d : Softmax.Control.D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hpost : Post d.site) {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L g) = some t) :
    PostWords p L g t d.v := by
  have hr : Role.ofWarp (Thread.warp L g) = .softmax := by
    have hw' : Thread.warp L g < 8 := hw
    unfold Role.ofWarp; simp [hw']
  have hF := (sinv hp hX hI hS hg hr k d hk.le hσ).2 hk (hrb k)
  obtain ⟨R, bal, hC, h0, h1⟩ := fits_post hF hpost
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨hc0, hc1, hrow, hch⟩ := chosen_words hp hc rfl hC h0 h1 hT
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some hT
  have hbb := hW.1
  have hu := ukw_inv hp hX hU k d hk.le hσ hpost b hch hbb
  obtain ⟨hl, -⟩ := row_lt hp hW
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  obtain ⟨e1, e2, e3, e4⟩ := round_consts (g := g) hp hbb hrow hl hc0 hc1 hu rfl hok.blocks rfl
  exact ⟨hc0, hc1, hrow, hch, hu, e1, e2, e3, e4⟩
/-- The round kind of a softmax round site. -/
@[expose] def rk : Softmax.Site → Option Softmax.Rd
  | .ws r | .sld r _ | .narr r | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r
  | .pwend r => some r
  | .sldw _ => some .plain
  | .wb b | .bld b _ | .fence b | .bsync b | .barr b => some (Softmax.rdOf b)
  | .stat pl => some (if pl then .plain else .bias)
  | _ => none
/-- The final statistics sites. -/
@[expose] def FinS : Softmax.Site → Prop
  | .fin _ | .finarr => True
  | _ => False
/-- A step inside a round (not its closing poll) keeps the round kind and the values. -/
theorem inround_step {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (hpw : ∀ r, d.site ≠ .pwend r)
    (hq : d.site ≠ .wq) (h' : (rk d'.site).isSome ∨ FinS d'.site) :
    rk d'.site = rk d.site ∧ d'.v = d.v ∧ (FinS d'.site → FinS d.site) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [ne_eq, Softmax.Site.pwend.injEq, forall_eq', not_true_eq_false,
    not_false_eq_true, reduceCtorEq] at hpw hq <;>
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [rk, FinS, Softmax.rdOf]
/-- A round or final site other than the closing poll makes no credit poll. -/
theorem credit_free {d : Softmax.Control.D} {e : Event} (hev : Softmax.Control.Ev p L g d e)
    (h : (rk d.site).isSome ∨ FinS d.site) (hpw : ∀ r, d.site ≠ .pwend r) :
    okPoll (Softmax.bl L g 192) e = false := by
  obtain ⟨pc, kd⟩ := e
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have hw : ∃ par acq sc, kd = .wait (Softmax.bl L g 192) par true acq sc := by
    simp only [okPoll, sourceWaitSuccess] at hc
    split at hc
    · simp only [decide_eq_true_eq] at hc
      subst hc; exact ⟨_, _, _, rfl⟩
    · cases hc
  obtain ⟨par, acq, sc, rfl⟩ := hw
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [rk, FinS, Option.isSome_some, Option.isSome_none, or_false,
    or_true, Bool.false_eq_true] at h <;>
    simp only [ne_eq, Softmax.Site.pwend.injEq, forall_eq'] at hpw <;>
    simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    (try split at hev) <;> simp_all [bl_eq]
theorem ts_i32 {z : Int} (h0 : -2 ^ 31 ≤ z) (h1 : z < 2 ^ 31) : toSigned 32 (i32 z) = z := by
  simp only [toSigned, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split <;> omega
theorem scmpi_lt_s (x : BitVec 64) {z : Int} (h0 : -2 ^ 31 ≤ z) (h1 : z < 2 ^ 31) :
    scmpi .lt .s x z = decide (toSigned 32 x < z) := by
  simp only [scmpi, PTX.compare, Math.toSigned_r32, ts_i32 h0 h1]
theorem scmpi_ne_b (x : BitVec 64) {z : Int} (h0 : -2 ^ 31 ≤ z) (h1 : z < 2 ^ 31) :
    scmpi .ne .b x z = decide (toSigned 32 x ≠ z) := by
  have hx := Math.toSigned32_spec x
  have hz := Math.toSigned32_spec (i32 z)
  rw [ts_i32 h0 h1] at hz
  simp only [scmpi, PTX.compare, i32, truncBits, BitVec.toNat_ofNat]
  have hz' : (((BitVec.ofInt 64 z).toNat % 2 ^ 32 % 2 ^ 64 : Nat) : Int) = z % 2 ^ 32 := by
    rw [BitVec.toNat_ofInt]; omega
  rw [hz']
  simp only [decide_eq_decide]
  omega
theorem ts_W {a : Nat} (h : a < 2 ^ 31) : toSigned 32 (W a) = a := toSigned_W h
theorem ts_sub32 {x y : BitVec 64} {a b : Int} (hx : toSigned 32 x = a) (hy : toSigned 32 y = b)
    (h0 : -2 ^ 31 ≤ a - b) (h1 : a - b < 2 ^ 31) : toSigned 32 (sub32 x y) = a - b := by
  rw [Math.toSigned_sub32 _ _ (by omega) (by omega), hx, hy]
theorem ts_addi {x : BitVec 64} {a : Int} (n : Int) (hx : toSigned 32 x = a)
    (h0 : -2 ^ 31 ≤ a + n) (h1 : a + n < 2 ^ 31) : toSigned 32 (addi x n) = a + n := by
  rw [Math.toSigned_addi _ _ (by omega) (by omega), hx]
theorem ts_neg32z {a : Nat} (h : a < 2 ^ 31) : toSigned 32 (Softmax.neg32z (W a)) = -a := by
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  simp only [Softmax.neg32z, toSigned, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_sub,
    h0]
  split <;> omega
/-- **The rounds' control words against the credit polls `C`** (`C - 1` the round): the first
round is round 0; the Bias rounds are `1 … n - 1 - P` (the Bias counter `nb` and the Bias tile
`bt` count them), the plain rounds `n - min (n - 1) P … n - 1` (the counter `pl` counts up to 0);
the final statistics follow `n + 1` credit polls. -/
@[expose, irreducible] def RV (n P : Nat) (d : Softmax.Control.D) (C : Nat) : Prop :=
  match rk d.site with
  | some .first => C = 1
  | some .bias => 2 ≤ C ∧ C + P ≤ n ∧ toSigned 32 d.v.nb = (P : Int) - n + C - 2 ∧
      toSigned 32 d.v.bt = (n : Int) - C
  | some .plain =>
      n + 1 ≤ C + min (n - 1) P ∧ C ≤ n ∧ toSigned 32 d.v.pl = (C : Int) - 1 - n
  | none => FinS d.site → C = n + 1
theorem r431_of {v v' : Softmax.Control.V} (h1 : v'.sc = v.sc) (h2 : v'.ukw = v.ukw) :
    Softmax.Control.r431 p L g v' = Softmax.Control.r431 p L g v := by
  simp only [Softmax.Control.r431, Softmax.Control.r169, Softmax.Control.r299,
    Softmax.Control.r166, Softmax.Control.r168, Softmax.Control.r165, Softmax.Control.r1808, h1, h2]
theorem plainEntry_rv {n P C : Nat} {v : Softmax.Control.V} (hC : C + min (n - 1) P = n + 1)
    (hn : n < 2 ^ 30) (h431 : Softmax.Control.r431 p L g v = W (min (n - 1) P)) :
    RV n P (Softmax.Control.plainEntry p L g v) C := by
  unfold Softmax.Control.plainEntry
  rw [h431, scmpi_lt_s _ (by norm_num) (by norm_num), ts_W (by omega)]
  by_cases h : ((min (n - 1) P : Nat) : Int) < 1
  · simp only [h, decide_true, Softmax.Control.D.ite, ↓reduceIte, RV, rk, FinS]
    intro; omega
  · simp only [h, decide_false, Softmax.Control.D.ite, Bool.false_eq_true, ↓reduceIte, RV, rk]
    refine ⟨by omega, by omega, ?_⟩
    rw [ts_neg32z (by omega)]
    omega
section Rounds
variable {n P : Nat} {d : Softmax.Control.D} {t : Iface.Tile}
theorem afterFirst_rv (hw : PostWords p L g t d.v) (hn : t.n = n) (hP : plainW n (sbOf p L g t) = P)
    (hn1 : 1 ≤ n) (hnb : n < 2 ^ 30) : RV n P (Softmax.Control.afterFirst p L g d) 2 := by
  have hPn : P ≤ n := by rw [← hP, plainW]; omega
  unfold Softmax.Control.afterFirst
  rw [hw.r169, hw.r299, hn, hP]
  rw [scmpi_lt_s _ (by norm_num) (by norm_num),
    ts_sub32 (ts_W (by omega)) (ts_W (by omega)) (by omega) (by omega)]
  by_cases h : ((n - 1 : Nat) : Int) - P < 1
  · have hd : decide (((n - 1 : Nat) : Int) - P < 1) = true := decide_eq_true h
    simp only [hd, Softmax.Control.D.ite, ↓reduceIte]
    have hc : 2 + min (n - 1) P = n + 1 := by clear hw; omega
    have hnb' : n < 2 ^ 30 := by clear hw; omega
    refine plainEntry_rv hc hnb' ?_
    refine (r431_of (v := d.v) rfl rfl).trans ?_
    rw [hw.r431, hn, hP]
  · simp only [h, decide_false, Softmax.Control.D.ite, Bool.false_eq_true, ↓reduceIte, RV, rk]
    rw [hw.r166, hn]
    refine ⟨le_rfl, by omega, ?_, ?_⟩
    · rw [ts_sub32 (ts_W (by omega)) (ts_W (by omega)) (by omega) (by omega)]; omega
    · rw [ts_addi (-1) (ts_W (by omega)) (by omega) (by omega)]; omega
theorem afterBias_rv {C : Nat} (hw : PostWords p L g t d.v) (hn : t.n = n)
    (hP : plainW n (sbOf p L g t) = P) (hnb : n < 2 ^ 30) (hR : RV n P d C)
    (hrk : rk d.site = some .bias) : RV n P (Softmax.Control.afterBias p L g d) (C + 1) := by
  simp only [RV, hrk] at hR
  obtain ⟨h2, hCP, hnb0, hbt⟩ := hR
  unfold Softmax.Control.afterBias
  rw [scmpi_ne_b _ (by norm_num) (by norm_num), ts_addi 1 hnb0 (by omega) (by omega)]
  by_cases h : C + P = n
  · have hd : decide ((P : Int) - n + C - 2 + 1 ≠ -1) = false := by simp; omega
    simp only [hd, Softmax.Control.D.ite, Bool.false_eq_true, ↓reduceIte]
    have hc : C + 1 + min (n - 1) P = n + 1 := by clear hw; omega
    have hnb' : n < 2 ^ 30 := by clear hw; omega
    refine plainEntry_rv hc hnb' ?_
    refine (r431_of (v := d.v) rfl rfl).trans ?_
    rw [hw.r431, hn, hP]
  · have hd : decide ((P : Int) - n + C - 2 + 1 ≠ -1) = true := by simp; omega
    simp only [hd, Softmax.Control.D.ite, ↓reduceIte, RV, rk]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [ts_addi 1 hnb0 (by omega) (by omega)]; push_cast; ring
    · rw [ts_addi (-1) hbt (by omega) (by omega)]; push_cast; ring
theorem afterPlain_rv {C : Nat} (hR : RV n P d C) (hrk : rk d.site = some .plain)
    (hnb : n < 2 ^ 30) : RV n P (Softmax.Control.afterPlain d) (C + 1) := by
  simp only [RV, hrk] at hR
  obtain ⟨h1, hCn, hpl⟩ := hR
  unfold Softmax.Control.afterPlain
  rw [scmpi_ne_b _ (by norm_num) (by norm_num), ts_addi 1 hpl (by omega) (by omega)]
  by_cases h : C = n
  · have hd : decide ((C : Int) - 1 - n + 1 ≠ 0) = false := by simp; omega
    simp only [hd, Softmax.Control.D.ite, Bool.false_eq_true, ↓reduceIte, RV, rk, FinS]
    intro; omega
  · have hd : decide ((C : Int) - 1 - n + 1 ≠ 0) = true := by simp; omega
    simp only [hd, Softmax.Control.D.ite, ↓reduceIte, RV, rk]
    refine ⟨by omega, by omega, ?_⟩
    rw [ts_addi 1 hpl (by omega) (by omega)]; push_cast; ring
end Rounds
theorem kd_fact {r : Softmax.Rd} {u : Nat} {v : Softmax.Control.V} {c : Ct} {j : Nat}
    (h : Kd r u v c j) : (r = .first → u = 0) ∧ (r ≠ .first → 1 ≤ u) := by
  cases r <;> simp only [Kd] at h <;> simp [h.1]
/-- The ledger's round of a round state is its credit polls less one; the first round is 0. -/
theorem led_round {z ldr : Bool} {d : Softmax.Control.D} {c : Ct} (hl : Led z ldr d c)
    {r : Softmax.Rd} (hr : rk d.site = some r) :
    ∃ u, c.C = u + 1 ∧ c.S ≤ u + 1 ∧ (r = .first → u = 0) ∧
      (r ≠ .first → 1 ≤ u) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [rk, reduceCtorEq, Option.some.injEq] at hr <;>
    simp only [Led] at hl <;> subst hr <;>
    first
    | (obtain ⟨u, hR, hK⟩ := hl
       exact ⟨u, hR.2.1, by have := hR.1; omega, (kd_fact hK).1, (kd_fact hK).2⟩)
    | (obtain ⟨-, u, hR, hK⟩ := hl
       exact ⟨u, hR.2.1, by have := hR.1; omega, (kd_fact hK).1, (kd_fact hK).2⟩)
/-- At the final statistics the credit polls are the ledger's rounds plus one. -/
theorem led_fin {z ldr : Bool} {d : Softmax.Control.D} {c : Ct} (hl : Led z ldr d c)
    (hf : FinS d.site) : ∃ n, c.C = n + 1 ∧ Fin' n d.v c 0 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [FinS] at hf <;> simp only [Led] at hl <;> obtain ⟨n, hn⟩ := hl <;>
    exact ⟨n, hn.2.2.1, hn⟩
theorem wq_step {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (hs : d.site = .wq) :
    d'.site = .ws .first ∨ d' = d := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  simp only [Softmax.Control.succ] at hn
  split at hn
  · simp only [Option.some.injEq] at hn; subst hn
    split
    · exact .inl rfl
    · exact .inr rfl
  · cases hn
theorem pwend_step {d d' : Softmax.Control.D} {e : Event} {r : Softmax.Rd}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (hs : d.site = .pwend r) :
    ∃ pc m par ok acq sc, e = ⟨pc, .wait m par ok acq sc⟩ ∧
      d' = if ok then Softmax.Control.afterRound p L g d r else d := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hs; subst hs
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [Softmax.Control.succ] at hn <;> try cases hn
  exact ⟨_, _, _, _, _, _, rfl, rfl⟩
section Trace
variable {S : CollSched L}
/-- **The round ledger along the trace** of a softmax lane of a CTA with a tile. -/
theorem rv_inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L g) = some t) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      NoUb X g k → RV t.n (plainW t.n (sbOf p L g t)) d (ctOf L X g k).C := by
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  have hn1 := hok.blocks
  have hnb : t.n < 2 ^ 30 := by
    obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some hT
    have := (hp.lengths b hW.1).2.2
    simp only [Thread.workTile, Thread.tileBlocks]
    clear hp hok hn1 hT hrb hS hI hU hX
    omega
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d k => NoUb X g k → RV t.n (plainW t.n (sbOf p L g t)) d (ctOf L X g k).C) ?_ ?_
  · intro _ _ _ _ _ _ _
    simp [RV, rk, FinS]
  · intro k d e d' hσ hP he hn hno
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hno' : NoUb X g k := fun j hj => hno j (by omega)
    have hR := hP hno'
    have hub : ∀ f, e.kind ≠ .ub f := hno k (by omega) e he
    have hσ' : Frame.stateAt (Thread.ctl p L) X g (k + 1) =
        some (some (.inr ⟨.softmax, d'⟩)) := by
      rw [Thread.step_role (R := Thread.roleCtl p L) hσ he]
      change (Softmax.Control.succ p L g d e).map _ = _
      rw [hn]; rfl
    have hC : (ctOf L X g (k + 1)).C = (ctOf L X g k).C + b2n (okPoll (Softmax.bl L g 192) e) := by
      rw [ctOf_succ he]; rfl
    obtain ⟨t0, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Softmax.Control.shape hp hg hat hinv.1 hc hf
    by_cases hd' : (rk d'.site).isSome ∨ FinS d'.site
    swap
    · have h1 : rk d'.site = none := by
        cases h : rk d'.site <;> simp_all
      simp only [RV, h1]
      exact fun hf => absurd (.inr hf) hd'
    by_cases hfirst : rk d'.site = some .first
    · have hl := led hp hX hg hw (by omega) hσ' hno
      obtain ⟨u, hCu, -, hu0, -⟩ := led_round hl hfirst
      simp only [RV, hfirst]
      rw [hCu, hu0 rfl]
    by_cases hpw : ∃ r, d.site = .pwend r
    · obtain ⟨r, hs⟩ := hpw
      obtain ⟨pc, mm, par, ok, acq, sc, rfl, hd'eq⟩ := pwend_step hn hs
      have hmm : mm = Softmax.bl L g 192 := by
        rcases d with ⟨site, v, kk, acc⟩
        simp only at hs; subst hs
        simp only [Softmax.Control.Ev, Softmax.pollOff] at hev
        obtain ⟨ok', h'⟩ := hev
        simp only [Kind.wait.injEq] at h'
        exact h'.1
      subst hmm
      have hok' : okPoll (Softmax.bl L g 192) ⟨pc, .wait (Softmax.bl L g 192) par ok acq sc⟩ =
          ok := by cases ok <;> simp [sourceWaitSuccess]
      rw [hC, hok']
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd'eq
        subst hd'eq; simpa [b2n] using hR
      · simp only [↓reduceIte] at hd'eq
        subst hd'eq
        have hk' : k < (X.tr g).length := hlen
        have hpost : Post d.site := by rw [hs]; trivial
        have hwd := post_words hp hX hI hU hS hrb hg hw hk' hσ hpost hT
        have hrk : rk d.site = some r := by rw [hs]; rfl
        cases r
        · simp only [RV, hrk] at hR
          rw [hR]
          exact afterFirst_rv hwd rfl rfl hn1 hnb
        · exact afterBias_rv hwd rfl rfl hnb hR hrk
        · exact afterPlain_rv hR hrk hnb
    · push Not at hpw
      by_cases hq : d.site = .wq
      · rcases wq_step hn hq with h | h
        · exact absurd (by rw [h]; rfl) hfirst
        · subst h; rw [hq] at hd'; simp [rk, FinS] at hd'
      · obtain ⟨hrk, hv, hfin⟩ := inround_step hn hpw hq hd'
        have hdd : (rk d.site).isSome ∨ FinS d.site := by
          rcases hd' with h | h
          · exact .inl (by rw [← hrk]; exact h)
          · exact .inr (hfin h)
        rw [hC, credit_free hev hdd hpw]
        simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        simp only [RV] at hR ⊢
        rw [hrk, hv]
        cases h : rk d.site with
        | none =>
          simp only [h] at hR ⊢
          exact fun hf => hR (hfin hf)
        | some r => cases r <;> simp only [h] at hR ⊢ <;> exact hR
end Trace
/-- The Bias rounds after the first of lane `g` in tile `t` (rounds `1 … biasRounds`). -/
@[expose] def biasRounds (p : Params) (L : Launch) (g : Nat) (t : Iface.Tile) : Nat :=
  t.n - 1 - plainW t.n (sbOf p L g t)
theorem noUb_of {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : NoUb X g k :=
  fun _ hj _ he' => Thread.not_last hX he' (by
    have : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    omega)
section Trace
variable {S : CollSched L}
/-- **The round of a softmax round state** (R1): `u + 1` credit polls, `u < t.n`; round 0 is the
first, rounds `1 … biasRounds` the Bias rounds, the rest plain. -/
theorem round_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L g) = some t) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hno : NoUb X g k) {r : Softmax.Rd} (hr : rk d.site = some r) :
    ∃ u, (ctOf L X g k).C = u + 1 ∧ u < t.n ∧ (r = .first ↔ u = 0) ∧
      (r = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t) ∧
      (r = .plain ↔ biasRounds p L g t < u) := by
  have hR := rv_inv hp hX hI hU hS hrb hg hw hT k d hk hσ hno
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  have hn1 := hok.blocks
  simp only [RV, hr] at hR
  unfold biasRounds
  generalize plainW t.n (sbOf p L g t) = P at hR ⊢
  generalize (ctOf L X g k).C = C at hR ⊢
  clear hp hX hI hU hS hrb hσ hT
  cases r
  · exact ⟨0, hR, by omega, by simp, by simp, by simp⟩
  · obtain ⟨h1, h2, -, -⟩ := hR
    exact ⟨C - 1, by omega, by omega, by simp; try omega, by simp; try omega,
      by simp; try omega⟩
  · obtain ⟨h1, h2, -⟩ := hR
    exact ⟨C - 1, by omega, by omega, by simp; try omega, by simp; try omega,
      by simp; try omega⟩
/-- **The final statistics follow `t.n` rounds** (R1). -/
theorem fin_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S)
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L g) = some t) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hno : NoUb X g k) (hf : FinS d.site) : Fin' t.n d.v (ctOf L X g k) 0 := by
  have hR := rv_inv hp hX hI hU hS hrb hg hw hT k d hk hσ hno
  have hl := led hp hX hg hw hk hσ hno
  obtain ⟨n, hC, hF⟩ := led_fin hl hf
  have hr : rk d.site = none := by
    rcases d with ⟨site, v, kk, acc⟩
    cases site <;> simp only [FinS] at hf <;> rfl
  simp only [RV, hr] at hR
  have := hR hf
  rw [show t.n = n by omega]
  exact hF
end Trace
section Follow
open Thread
variable {m : Mem0} {X : Execution}
/-- **The softmax lanes' Bias words are accepted** (`Softmax.biasOk`: BF16 payloads or the masked
pattern) at their Bias reads. -/
@[expose] def BiasWords (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, Iface.IsSoft L h → ∀ k (c : Softmax.Control.D) b cc pc a bs x,
    Frame.stateAt (Thread.ctl p L) X h k = some (some (.inr ⟨.softmax, c⟩)) →
    c.site = .bld b cc → X.get (h, k) = some ⟨pc, .rd a bs⟩ → rebuild 3 bs = .ok x →
    Softmax.biasOk x = true
end Follow
end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

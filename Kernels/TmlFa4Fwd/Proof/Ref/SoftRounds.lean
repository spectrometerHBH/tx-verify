-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
public import Kernels.TmlFa4Fwd.Proof.Math.Mask
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Lemmas.V5.SiteStep.Mem
import Tactics.KernelRfl
import Lemmas.V5.ThreadKit
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
public import Lemmas.V5.Frame
import Tactics.PccClose
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Sync
import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionDataV5
import Lemmas.V5.SiteStep.Tc
import Mathlib.Tactic.FinCases
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOpsRun
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Step.Combinators
import Mathlib.Tactic.NormNum
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup

public section

/-! # The softmax rounds against the tile (`Ref/SoftRounds.lean`, WP4b fork F2)

The control-level link of a softmax lane `g` of a CTA with tile `t` (`Thread.tileMap`), under
the scheduler hypotheses of `SoftLane` (`InputWords`, `UsedKWords`, the collective schedule):

* the scan's words after the scan (`post_words`: cu_q words, row word, chosen request, used-K
  length) and the round words `%r166 = t.n`, `%r169`, `%r299`, `%r431` (`round_consts`);
* the round ledger `RV` along the trace (`rv_inv`): round `u` is the state's credit polls less
  one; `round_of`: `u < t.n`, round 0 first, rounds `1 … biasRounds` Bias, the rest plain;
  `fin_of`: the final statistics follow `t.n` rounds; `SoftLane.words`: `nb`/`bt`/`pl`;
* the statistics stores (`stat_word0`, `stat_word1`, `max_stored`) and the round of a score load
  or P store (`ld_at_round`, `st_at_round`);
* the first round's causal mask (`mcnt_signed`, `first_mask`). -/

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

theorem t_lt (a : BitVec 64) : (add32 a a).toNat < 2 ^ 32 := by
  rw [t_add32]; omega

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

/-! ## Rounds -/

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

/-! ### Signed words -/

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

/-! ### The round ledger -/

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

/-- The hypotheses on a softmax lane `g` of a CTA with tile `t` (schedule `S`). -/
structure SoftLane (p : Params) (L : Launch) (m : Mem0) (X : Execution) (S : CollSched L)
    (g : Nat) (t : Iface.Tile) : Prop where
  hp : Pre p L m
  hX : Consistent L kernel Assumptions.all m X
  ht : Frame.Tracked (Thread.ctl p L) X
  hI : InputWords p X
  hU : UsedKWords p X
  hS : SoftSched p L S
  hrb : ∀ k, RecvBefore L X S g k
  hg : g < L.threads
  hw : Iface.warp L g < 8
  hT : Thread.tileMap p L (Iface.cta L g) = some t

section Lane
variable {S : CollSched L} {t : Iface.Tile}

theorem SoftLane.round (c : SoftLane p L m X S g t) {k : Nat} {d : Softmax.Control.D}
    {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {r : Softmax.Rd} (hr : rk d.site = some r) :
    ∃ u, (ctOf L X g k).C = u + 1 ∧ u < t.n ∧ (r = .first ↔ u = 0) ∧
      (r = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t) ∧
      (r = .plain ↔ biasRounds p L g t < u) :=
  round_of c.hp c.hX c.hI c.hU c.hS c.hrb c.hg c.hw c.hT
    (List.getElem?_eq_some_iff.mp he).1.le hσ (noUb_of c.hX he) hr

theorem SoftLane.led (c : SoftLane p L m X S g t) {k : Nat} {d : Softmax.Control.D}
    {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    Led (zOf L g) (ldrOf L X g) d (ctOf L X g k) :=
  TraceSoft.led c.hp c.hX c.hg c.hw (List.getElem?_eq_some_iff.mp he).1.le hσ (noUb_of c.hX he)

theorem SoftLane.fin (c : SoftLane p L m X S g t) {k : Nat} {d : Softmax.Control.D}
    {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hf : FinS d.site) : Fin' t.n d.v (ctOf L X g k) 0 :=
  fin_of c.hp c.hX c.hI c.hU c.hS c.hrb c.hg c.hw c.hT
    (List.getElem?_eq_some_iff.mp he).1.le hσ (noUb_of c.hX he) hf

/-- The statistics-barrier count of lane `g`. -/
abbrev nBars (X : Execution) (L : Launch) (g k : Nat) : Nat :=
  Iface.bars X g k (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))

/-- **A statistics store of word 0** (R2): in round `u` (`1 ≤ u < t.n`, a Bias round iff
`u ≤ biasRounds`) at `stat`, or the row sum at `fin 0` after `t.n` arrivals. -/
theorem stat_word0 (c : SoftLane p L m X S g t) {k : Nat} {e : Event} {a : Acc}
    {bs : List Byte} (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs)
    (hloc : a.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 0) :
    ∃ d, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) ∧
      ((∃ pl, d.site = .stat pl ∧ 1 ≤ nBars X L g k ∧ nBars X L g k < t.n ∧
          (pl = false ↔ nBars X L g k ≤ biasRounds p L g t)) ∨
        (d.site = .fin 0 ∧ nBars X L g k = t.n)) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state c.hp c.hX c.ht c.hw he hub (by rw [hk]; simp)
  obtain ⟨hE, -⟩ := ev_at c.hp c.hX c.hg he hub hσ
  refine ⟨d, hσ, ?_⟩
  have hN := ct_N (X := X) c.hw k
  rcases wr_site hE hk with ⟨pl, hs⟩ | ⟨j, hs⟩
  · have hr : rk d.site = some (if pl then .plain else .bias) := by rw [hs]; rfl
    obtain ⟨u, hC, hu, h1, h2, h3⟩ := c.round he hσ hr
    have hl := c.led he hσ
    simp only [Led, hs] at hl
    obtain ⟨u', hR, -⟩ := hl
    simp only [Rnd] at hR
    have : u' = u := by omega
    subst this
    have hb : nBars X L g k = u' := by simp only [nBars]; omega
    rw [hb]
    cases pl <;> simp at h1 h2 h3 <;>
      exact .inl ⟨_, hs, by omega, hu, by simp; omega⟩
  · have hx := evX_at c.hp c.hX c.hg c.hw he hub hσ
    simp only [EvX, hs] at hx
    obtain ⟨a', bs', hk', hl', -⟩ := hx
    rw [hk] at hk'
    simp only [Kind.wr.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    rw [hloc] at hl'
    simp only [Iface.statLoc, Iface.softStage, Loc.mk.injEq, true_and] at hl'
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    have hF := c.fin he hσ (by rw [hs]; trivial)
    simp only [Fin'] at hF
    exact .inr ⟨hs, by simp only [nBars]; omega⟩

/-- **A statistics store of word 1** (R2): the row maximum at `fin 1` after `t.n` arrivals. -/
theorem stat_word1 (c : SoftLane p L m X S g t) {k : Nat} {e : Event} {a : Acc}
    {bs : List Byte} (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs)
    (hloc : a.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 1) :
    ∃ d, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) ∧
      d.site = .fin 1 ∧ nBars X L g k = t.n := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state c.hp c.hX c.ht c.hw he hub (by rw [hk]; simp)
  obtain ⟨hE, -⟩ := ev_at c.hp c.hX c.hg he hub hσ
  have hN := ct_N (X := X) c.hw k
  have hx := evX_at c.hp c.hX c.hg c.hw he hub hσ
  rcases wr_site hE hk with ⟨pl, hs⟩ | ⟨j, hs⟩ <;> simp only [EvX, hs] at hx <;>
    obtain ⟨a', bs', hk', hl', -⟩ := hx <;> rw [hk] at hk' <;>
    simp only [Kind.wr.injEq] at hk' <;> obtain ⟨rfl, rfl⟩ := hk' <;> rw [hloc] at hl' <;>
    simp only [Iface.statLoc, Iface.softStage, Loc.mk.injEq, true_and] at hl'
  · omega
  · have hj : j = 1 := Fin.ext (by have := j.isLt; omega)
    subst hj
    have hF := c.fin he hσ (by rw [hs]; trivial)
    simp only [Fin'] at hF
    exact ⟨d, hσ, hs, by simp only [nBars]; omega⟩

/-- **A score load** (R3): at `sld r c` of round `u < t.n`, after `u + 1` S-full polls. -/
theorem ld_at_round (c : SoftLane p L m X S g t) {k : Nat} {e : Event} {a : Nat}
    {vals : List Value} {sh : TcShape} (he : X.get (g, k) = some e)
    (hk : e.kind = .tc (.ld a vals sh)) :
    ∃ d r cc u, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) ∧
      d.site = .sld r cc ∧ Iface.polls L X g k (.sFull (sfOf L g)) = u + 1 ∧ u < t.n ∧
      (r = .first ↔ u = 0) ∧ (r = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t) ∧
      (r = .plain ↔ biasRounds p L g t < u) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state c.hp c.hX c.ht c.hw he hub (by rw [hk]; simp)
  obtain ⟨hE, hi⟩ := ev_at c.hp c.hX c.hg he hub hσ
  obtain ⟨r, cc, hs⟩ := ld_site hE hi hk
  obtain ⟨u, hC, hu, h1, h2, h3⟩ := c.round he hσ (r := r) (by rw [hs]; rfl)
  have hl := c.led he hσ
  simp only [Led, hs] at hl
  obtain ⟨u', hR, -⟩ := hl
  simp only [Rnd] at hR
  rw [← ct_S c.hw]
  exact ⟨d, r, cc, u, hσ, hs, by omega, hu, h1, h2, h3⟩

/-- **A P store** (R3): at `pst r q` of round `u < t.n`, after `u + 1` S-full polls. -/
theorem st_at_round (c : SoftLane p L m X S g t) {k : Nat} {e : Event} {a : Nat}
    {vals : List Value} {sh : TcShape} (he : X.get (g, k) = some e)
    (hk : e.kind = .tc (.st a vals sh)) :
    ∃ d r q u, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) ∧
      d.site = .pst r q ∧ Iface.polls L X g k (.sFull (sfOf L g)) = u + 1 ∧ u < t.n ∧
      (r = .first ↔ u = 0) ∧ (r = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t) ∧
      (r = .plain ↔ biasRounds p L g t < u) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state c.hp c.hX c.ht c.hw he hub (by rw [hk]; simp)
  obtain ⟨hE, hi⟩ := ev_at c.hp c.hX c.hg he hub hσ
  obtain ⟨r, q, hs, -⟩ := st_site hE hi hk
  obtain ⟨u, hC, hu, h1, h2, h3⟩ := c.round he hσ (r := r) (by rw [hs]; rfl)
  have hl := c.led he hσ
  simp only [Led, hs] at hl
  obtain ⟨u', hR, -⟩ := hl
  simp only [Rnd] at hR
  rw [← ct_S c.hw]
  exact ⟨d, r, q, u, hσ, hs, by omega, hu, h1, h2, h3⟩

/-- **The final statistics arrival follows the row-maximum store** (`SoftStats.max_stored`). -/
theorem max_stored (c : SoftLane p L m X S g t) {i pc cnt : Nat} {md : BarMode}
    (he : X.get (g, i) = some ⟨pc, .bar (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
      cnt md⟩) (hb : nBars X L g i = t.n) :
    ∃ k < i, ∃ pc' a bs, Iface.At X g k ⟨pc', .wr a bs⟩ ∧
      a.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 1 := by
  have hub : ∀ f, Kind.bar (Iface.statId (Iface.softStage L g) (Iface.warp L g % 4)) cnt md ≠
      .ub f := fun f h => by cases h
  obtain ⟨d, hσ⟩ := soft_state c.hp c.hX c.ht c.hw he hub (by simp [Iface.statId])
  obtain ⟨hE, -⟩ := ev_at c.hp c.hX c.hg he hub hσ
  have hN := ct_N (X := X) c.hw i
  have hS' := ct_S (X := X) c.hw i
  simp only [nBars] at hb
  rcases stat_arrive p c.hp c.hX c.ht c.hg c.hw he rfl with h | h
  · have h' : (ctOf L X g i).S = (ctOf L X g i).N + 1 := by rw [ct_S c.hw, ct_N c.hw]; exact h
    exfalso
    rcases narr_site c.hw hE rfl with ⟨r, hs⟩ | hs
    · obtain ⟨u, hC, hu, -⟩ := c.round he hσ (r := r) (by rw [hs]; rfl)
      have hl := c.led he hσ
      simp only [Led, hs] at hl
      obtain ⟨u', hR, -⟩ := hl
      simp only [Rnd] at hR
      omega
    · have hF := c.fin he hσ (by rw [hs]; trivial)
      simp only [Fin'] at hF
      omega
  · exact h.2

/-- **The round counters of a round state** (round `u`): a Bias round's `nb` and `bt`, a plain
round's `pl`, as functions of `u` (`P` = `plainW t.n (sbOf p L g t)`). -/
theorem SoftLane.words (c : SoftLane p L m X S g t) {k : Nat} {d : Softmax.Control.D}
    {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {r : Softmax.Rd} (hr : rk d.site = some r) :
    ∃ u, (ctOf L X g k).C = u + 1 ∧
      (r = .bias → toSigned 32 d.v.nb = (plainW t.n (sbOf p L g t) : Int) - t.n + u - 1 ∧
        toSigned 32 d.v.bt = (t.n : Int) - u - 1) ∧
      (r = .plain → toSigned 32 d.v.pl = (u : Int) - t.n) := by
  have hR := rv_inv c.hp c.hX c.hI c.hU c.hS c.hrb c.hg c.hw c.hT k d
    (List.getElem?_eq_some_iff.mp he).1.le hσ (noUb_of c.hX he)
  simp only [RV, hr] at hR
  cases r
  · exact ⟨0, hR, by simp, by simp⟩
  · obtain ⟨h2, -, h3, h4⟩ := hR
    exact ⟨(ctOf L X g k).C - 1, by omega, fun _ => ⟨by rw [h3]; omega,
      by rw [h4]; omega⟩, by simp⟩
  · obtain ⟨h1, -, h3⟩ := hR
    exact ⟨(ctOf L X g k).C - 1, by omega, by simp, fun _ => by rw [h3]; omega⟩

end Lane

/-! ## The first round's causal mask -/

theorem mre_keep (k : Nat) (m : BitVec 64) (i : Nat) (x : EReal) :
    Softmax.mre k m i x = if Math.maskKeep k m i then x else ⊥ := by
  have hw : Softmax.mword k m = Math.maskWord k m := rfl
  unfold Softmax.mre Softmax.mkeep0 Softmax.mdrop Softmax.mdrop31 Math.maskKeep Math.keepBit
  rw [hw]
  split_ifs <;> simp_all

/-- The lane's row: the tid's low seven bits. -/
theorem andi_tid (hp : Pre p L m) : andi (Softmax.tidW L g) 127 = W (Iface.row L g) := by
  have hb := hp.block
  apply BitVec.eq_of_toNat_eq
  have ht : (Softmax.tidW L g).toNat = g % L.block := by
    simp only [Softmax.tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, tr32_toNat,
      BitVec.toNat_ofNat]
    have : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    omega
  have h127 : (i32 127).toNat = 2 ^ 7 - 1 := by decide
  simp only [andi, BitVec.toNat_and, r32, tr32_toNat, ht, h127, Nat.and_two_pow_sub_one_eq_mod]
  rw [t_W (by unfold Iface.row; omega)]
  unfold Iface.row
  omega

/-- **The first round's mask count** of a valid row: the key count past the tile's last block. -/
theorem mcnt_signed (hp : Pre p L m) {t : Iface.Tile} {v : Softmax.V}
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) (hw : Iface.warp L g < 8)
    (hv : PostWords p L g t v.ctl) (hval : t.Valid p (Iface.softStage L g) (Iface.row L g)) :
    toSigned 32 (Softmax.mcnt p L g v) =
      (p.keyCount t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)) : Int) -
        128 * (t.n - 1 : Nat) := by
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  obtain ⟨-, b, hW, ht⟩ := Thread.tileMap_some hT
  have hbb := hW.1
  obtain ⟨hqm, hqk, hk⟩ := hp.lengths b hbb
  have hQ := hp.qLength_fits hbb
  have hqo := hp.qOffset_le_total (b := b + 1) (by omega)
  have hTQ := hp.shape.2.2.2.2.2
  obtain ⟨hl, -⟩ := row_lt hp hW
  have hrow : Iface.row L g < 128 := by unfold Iface.row; omega
  have hn1 := hok.blocks
  have htid := andi_tid (g := g) hp
  have hst : (if Softmax.stg L g = true then 1 else 0) = Iface.softStage L g := by
    rw [stg_eq hw]; unfold Iface.softStage; split <;> simp_all <;> omega
  subst ht
  simp only [Thread.workTile] at hv hval hn1 ⊢
  generalize ha : (Epilogue.assignedCoordinates p b (Iface.cta L g)).1 = a at hv hval hn1 hl
  have h1808 := r1808_W hv.row (by omega) (Softmax.stg L g)
  rw [hst] at h1808
  clear hp hok hW hT
  simp only [Iface.Tile.Valid, Iface.Tile.rowOf, Params.qLength] at hval ⊢
  simp only [Params.qLength] at hqk hQ hl
  have hnK : 128 * (Thread.tileBlocks p b a - 1) + 1 ≤ p.kLength b := by
    simp only [Thread.tileBlocks]; omega
  generalize hn : Thread.tileBlocks p b a = n at hv hn1 hnK
  have hst1 : Iface.softStage L g ≤ 1 := by unfold Iface.softStage; omega
  generalize Iface.softStage L g = st at h1808 hval hst1 ⊢
  generalize hρ : Iface.row L g = ρ at htid hval hrow ⊢
  have hu : v.ukw = W (p.kLength b) := hv.ukw
  have hc0 : v.sc.c0 = W (p.qOffset b) := hv.c0
  have hc1 : v.sc.c1 = W (p.qOffset (b + 1)) := hv.c1
  have h169 : Softmax.Control.r169 p L g v.ctl = W (n - 1) := hv.r169
  have hmax : Softmax.maxi (W (n - 1)) 0 = W (n - 1) := by
    show max32 _ (i32 0) = _
    rw [i32_zero, max32_W (by omega) (by omega)]
    exact congrArg W (by omega)
  have hsh : shl (W (n - 1)) 7 = W (128 * (n - 1)) := by
    rw [show ((7 : Int)) = ((7 : Nat) : Int) from rfl, shl_W (by omega) (by omega)]
    exact congrArg W (by omega)
  have hrest : sub32 (W (p.kLength b)) (W (128 * (n - 1))) =
      W (p.kLength b - 128 * (n - 1)) := sub32_W (by omega) (by omega)
  have hor : or32 (W ρ) (W (256 * a + 128 * st)) = W (256 * a + 128 * st + ρ) := by
    apply BitVec.eq_of_toNat_eq
    simp only [or32, r32, tr32_toNat, BitVec.toNat_or]
    rw [t_W (by omega), t_W (by omega), t_W (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 7) (b := ρ) (by omega) (2 * a + st)
    rw [show 2 ^ 7 * (2 * a + st) = 256 * a + 128 * st by ring] at this
    exact this.symm
  show toSigned 32 (min32 (addi (add32 (add32 (or32 (andi (Softmax.tidW L g) 127)
    (Softmax.Control.r1808 p L g v.ctl)) (sub32 v.sc.c0 v.sc.c1))
    (sub32 v.ukw (shl (Softmax.maxi (Softmax.Control.r169 p L g v.ctl) 0) 7))) 1)
    (sub32 v.ukw (shl (Softmax.maxi (Softmax.Control.r169 p L g v.ctl) 0) 7))) = _
  rw [htid, show Softmax.Control.r1808 p L g v.ctl = W (256 * a + 128 * st) from h1808, hor, hc0,
    hc1, hu, h169, hmax, hsh, hrest]
  rw [Math.signed_min (by omega) (by omega) (by omega) (by omega)]
  simp only [Params.keyCount, Params.qLength]
  push_cast
  omega

/-- **The first round's causal mask** (R1): for a valid row, column `i` of the first round (the
tile's last key block) is kept iff its key is below the row's key count. -/
theorem first_mask (hp : Pre p L m) {t : Iface.Tile} {v : Softmax.V}
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) (hw : Iface.warp L g < 8)
    (hv : PostWords p L g t v.ctl) (hval : t.Valid p (Iface.softStage L g) (Iface.row L g))
    {i : Nat} (hi : i < 128) (x : EReal) :
    Softmax.mre (i / 32) (Softmax.mcnt p L g v) (i % 32) x =
      if t.key 0 i < p.keyCount t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)) then x
      else ⊥ := by
  have hm := mcnt_signed hp hT hw hv hval
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  have hst : Iface.softStage L g < 2 := by unfold Iface.softStage; omega
  have hrow : Iface.row L g < 128 := by unfold Iface.row; omega
  have hkeys := hok.keys _ hst _ hrow hval
  have hlow : 128 * (t.n - 1) ≤ p.keyCount t.batch (t.rowOf (Iface.softStage L g)
      (Iface.row L g)) + 255 := by
    obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some hT
    have := (hp.lengths b hW.1).2.1
    simp only [Thread.workTile, Thread.tileBlocks, Params.keyCount, Iface.Tile.rowOf,
      Params.qLength] at this ⊢
    clear hm hkeys hval hv hT hp
    omega
  have hn1 := hok.blocks
  rw [mre_keep, Math.maskKeep_iff (by rw [hm]; omega) (by rw [hm]; omega)
    ⟨i / 32, by omega⟩ ⟨i % 32, by omega⟩, hm]
  simp only [Iface.Tile.key]
  congr 1
  simp only [decide_eq_true_eq, eq_iff_iff]
  push_cast
  omega

/-! ## The data machine follows the softmax lanes -/

section Follow
open Thread
variable {m : Mem0} {X : Execution}

/-- **The softmax lanes' score loads return FP32 numbers** (the data machine's load check). -/
@[expose] def SoftLoads (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, Iface.IsSoft L h → ∀ k pc a vals sh,
    X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩ → (Softmax.flAll vals).isSome = true

/-- **The softmax lanes' Bias words are accepted** (`Softmax.biasOk`: BF16 payloads or the masked
pattern) at their Bias reads. -/
@[expose] def BiasWords (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ h < L.threads, Iface.IsSoft L h → ∀ k (c : Softmax.Control.D) b cc pc a bs x,
    Frame.stateAt (Thread.ctl p L) X h k = some (some (.inr ⟨.softmax, c⟩)) →
    c.site = .bld b cc → X.get (h, k) = some ⟨pc, .rd a bs⟩ → rebuild 3 bs = .ok x →
    Softmax.biasOk x = true

private theorem ofWarp_sm {w : Nat} (hw : w < 8) : Role.ofWarp w = .softmax := by
  unfold Role.ofWarp; split_ifs; rfl

/-- **The value machine follows a softmax lane** wherever the control machine does, given the
lane's data checks: its loads return `f32` numbers and its Bias words are accepted. -/
theorem code_follows (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) {h : Nat}
    (hh : h < L.threads) (hw : Iface.IsSoft L h) :
    ∀ k c, Frame.stateAt (ctl p L) X h k = some (some c) →
      ∃ d, Frame.stateAt (code p L) X h k = some (some d) ∧ Thread.erase p L h d = c := by
  have hld := hl h hh hw
  have hb := hbw h hh hw
  intro k
  induction k with
  | zero =>
    intro c hc
    rw [Frame.stateAt_zero] at hc ⊢
    exact ⟨_, rfl, (Option.some.inj (Option.some.inj hc)) ▸ (erases p L h).init⟩
  | succ k ih =>
    intro c' hc'
    rcases step_of hc' with ⟨hlen, hk⟩ | ⟨c0, e, hc0, he, hn⟩
    · obtain ⟨d, hd, hde⟩ := ih c' hk
      exact ⟨d, by rw [Frame.stateAt_of_le (by omega), ← Frame.stateAt_of_le hlen]; exact hd, hde⟩
    · obtain ⟨d0, hd0, hde0⟩ := ih c0 hc0
      have he' : (X.tr h)[k]? = some e := he
      rw [Frame.stateAt_succ he', hd0, Option.bind_some]
      suffices hs : ∃ d', (code p L h).next d0 e = some (some d') by
        obtain ⟨d', hd'⟩ := hs
        have := (erases p L h).next hd'
        rw [hde0, hn] at this
        exact ⟨d', hd', (Option.some.inj (Option.some.inj this)).symm⟩
      subst hde0
      rcases d0 with s | ⟨i, d⟩
      · have hn' := (br_next_inl (R := roleCtl p L)).mp hn
        change ((Startup.code p L h).next s e).map _ = _ at hn'
        rcases hs : (Startup.code p L h).next s e with _ | _ | s'
        · rw [hs] at hn'; cases hn'
        · rw [hs] at hn'; cases hn'
        · exact ⟨_, (br_next_inl (R := role p L)).mpr (by rw [hs]; rfl)⟩
      · have hi := no_stub_code hp hX hh hd0
        rw [ofWarp_sm (w := warp L h) (by exact hw)] at hi
        subst hi
        have hn' := (br_next_inr (R := roleCtl p L)).mp hn
        rcases hcs : (roleCtl p L h .softmax).next (roleErase p L h .softmax d) e with
          _ | _ | c''
        · rw [hcs] at hn'; cases hn'
        · rw [hcs] at hn'; cases hn'
        · obtain ⟨d', hd', -⟩ := Softmax.Data.keep (p := p) (L := L) (g := h) (d := d) hcs
            ⟨fun a vals sh hk => hld k e.pc a vals sh (by rw [he]; cases e; simp_all),
             fun b cc a bs x hs hk hr => hb k (Softmax.erase d) b cc e.pc a bs x
              (ctl_of_code_inr hd0) hs (by rw [he]; cases e; simp_all) hr⟩
          exact ⟨_, (br_next_inr (R := role p L)).mpr (by
            change (Softmax.Data.succ p L h d e).map _ = _; rw [hd']; rfl)⟩

end Follow

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! # The event-level link of the softmax data machine (stored bytes, P values, loads) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section


/-- A non-UB weak 32-bit store of one register writes the bytes of the register's stored value. -/
theorem fires_store1 {L : Launch} {g pc b bw src : Nat} {sp : Space} {t : TState} {a : MemAccess}
    {e : Event} {o : Option TState} {acc : Acc} {bs : List Byte}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hw : a.elem.width = 32) (hsrc : a.srcs = [.reg src])
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o) (he : e.kind = .wr acc bs) :
    ∃ v v', t.regs src = some v ∧ storeValue 32 v = .ok v' ∧ bs = v'.toBytes := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [he] at h; cases h
  cases hloc : effAddr L g t sp b a.addr.off with
  | error f =>
    exfalso
    simp only [eventTmpl] at hf
    rw [memTmpl_direct_weakStore hr hs hb hk hsem] at hf
    simp only [storeTmpl, hloc, bind, Except.bind, Fires] at hf
    exact hub f (by rw [hf.1])
  | ok loc =>
    obtain ⟨op, v, hop, hv, hk'⟩ := TraceCorrSite.fires_store hr hs hb hk hsem hw hloc hf hub
    rw [hsrc] at hop
    rw [he] at hk'
    simp only [Kind.wr.injEq] at hk'
    obtain ⟨-, rfl⟩ := hk'
    have hsub : t.sub = 0 := by
      rcases h : t.sub with _ | n
      · rfl
      · rw [h] at hop; simp at hop
    rw [hsub] at hop
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
    subst hop
    cases hr' : t.regs src with
    | none => simp [readValue, readReg, hr', bind, Except.bind] at hv
    | some x =>
      simp only [readValue, readReg, hr', bind, Except.bind] at hv
      exact ⟨x, v, rfl, hv, rfl⟩



/-- The instruction at `pc` is a weak shared 32-bit store of register `src`. -/
@[expose] def stIns (pc src : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem a⟩ =>
    decide (a.rule = some .threadAccess) && decide (a.locSpace? = some .shared) &&
      (match a.addr.base with | .reg _ _ => true | _ => false) && decide (a.kind = .store) &&
      decide (a.sem = .weak) && decide (a.elem.width = 32) && decide (a.srcs = [.reg src])
  | _ => false

theorem stIns_5682 : stIns 5682 1362 = true := by decide +kernel
theorem stIns_6890 : stIns 6890 1492 = true := by decide +kernel
theorem stIns_7614 : stIns 7614 7257 = true := by decide +kernel
theorem stIns_7615 : stIns 7615 7256 = true := by decide +kernel



variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L} {g : Nat}
  {t : Iface.Tile}

private theorem ofWarp_sm' {w : Nat} (hw : w < 8) : Role.ofWarp w = .softmax := by
  unfold Role.ofWarp; split_ifs; rfl

/-- **The data state of a followed softmax state** (`code_follows`). -/
theorem data_state (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    ∃ dd : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
      some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d := by
  obtain ⟨s, hs, he⟩ := code_follows hp hX hl hbw hg hw k _ hσ
  rcases s with s | ⟨i, x⟩
  · simp [Thread.erase, SiteMachine.eraseSum] at he
  · have hi := Thread.no_stub_code hp hX hg hs
    rw [ofWarp_sm' (w := Thread.warp L g) hw] at hi
    subst hi
    refine ⟨x, hs, ?_⟩
    simp only [Thread.erase, SiteMachine.eraseSum, Sum.inr.injEq] at he
    have := (Sigma.mk.inj_iff.mp he).2
    exact eq_of_heq this


theorem stIns_spec {pc src : Nat} (h : stIns pc src = true) :
    ∃ a b bw, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧ a.rule = some .threadAccess ∧
      a.locSpace? = some .shared ∧ a.addr.base = .reg b bw ∧ a.kind = .store ∧
      a.sem = .weak ∧ a.elem.width = 32 ∧ a.srcs = [.reg src] := by
  unfold stIns at h
  split at h
  · rename_i a hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    split at h3
    · rename_i b bw hb
      exact ⟨a, b, bw, hc, h1, h2, hb, h4, h5, h6, h7⟩
    · cases h3
  · cases h

/-- The register a statistics store writes: the factor at `stat` (`%r302`, `%r432`), the row
sum at `fin 0` and the row maximum at `fin 1`. -/
@[expose] def statSrc : Softmax.Site → Nat
  | .stat false => 1362
  | .stat true => 1492
  | .fin 0 => 7257
  | .fin _ => 7256
  | _ => 0

theorem statSrc_ok (s : Softmax.Site) (hs : (∃ pl, s = .stat pl) ∨ ∃ j, s = .fin j) :
    statSrc s ∈ Softmax.Data.trk s ∧ stIns s.pc (statSrc s) = true := by
  rcases hs with ⟨pl, rfl⟩ | ⟨j, rfl⟩
  · cases pl
    · exact ⟨by decide +kernel, stIns_5682⟩
    · exact ⟨by decide +kernel, stIns_6890⟩
  · fin_cases j
    · exact ⟨by decide +kernel, stIns_7614⟩
    · exact ⟨by decide +kernel, stIns_7615⟩

/-- **The statistics stores' bytes** (a): a store of a softmax lane is at `stat` or `fin`, and
writes the stored value of its register's table value in the lane's data state. -/
theorem wr_bytes (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {e : Event} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some e)
    (hk : e.kind = .wr a bs) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    ((∃ pl, d.site = .stat pl) ∨ ∃ j, d.site = .fin j) ∧
      ∃ dd : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧
        ∃ v', storeValue 32 (Softmax.Data.tbl p L g d.site dd.v (statSrc d.site)) = .ok v' ∧
          bs = v'.toBytes := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hsite := wr_site (ev_at hp hX hg he hub hσ).1 hk
  refine ⟨hsite, ?_⟩
  obtain ⟨dd, hdd, her⟩ := data_state hp hX hl hbw hg hw hσ
  refine ⟨dd, hdd, her, ?_⟩
  have hsd : dd.site = d.site := by rw [← her]; rfl
  obtain ⟨t', ins, o, hat, -, hc, hf⟩ := Thread.fires_code hp hX he hub hdd
  obtain ⟨hmem, hst⟩ := statSrc_ok d.site hsite
  obtain ⟨a', b, bw, hcode, h1, h2, h3, h4, h5, h6, h7⟩ := stIns_spec hst
  have hpc : (Thread.role p L g .softmax).pc dd = d.site.pc := by rw [← hsd]
  rw [hpc, hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  rw [hpc] at hf
  obtain ⟨v, v', hv, hsv, hbs⟩ := fires_store1 h1 h2 h3 h4 h5 h6 h7 hf hk
  have hv2 := hat.2.2 (statSrc d.site) (by rw [hsd]; exact hmem)
  rw [hv, hsd] at hv2
  obtain rfl := Option.some.inj hv2
  exact ⟨v', hsv, hbs⟩

/-- The values of a non-UB `tcgen05.st` (shape `32x32b`) are its operands' values. -/
theorem tcTmpl_st_vals {L : Launch} {g pc ta : Nat} {ss : List Opnd} {t : TState} {e : Event}
    {o : Option TState} {a : Nat} {vals : List Value} {sh : TcShape}
    (hf : Fires pc (tcTmpl L g t (.tcSt ta ss .s32x32b)) e o)
    (hk : e.kind = .tc (.st a vals sh)) : ss.mapM (readValue L g t 32) = .ok vals := by
  by_cases h1 : L.block % 32 = 0 <;> by_cases h2 : TcShape.s32x32b.countOk ss.length = true <;>
    cases hb : readBits L g t 32 (.reg ta) <;>
    cases hv : ss.mapM (readValue L g t 32) <;>
    simp only [tcTmpl, ofExec, bind, Except.bind, pure, Except.pure, h1, h2, hb, hv,
      ite_true, ite_false, throw, throwThe, MonadExceptOf.throw] at hf <;>
    (try split_ifs at hf) <;> simp only [Fires] at hf <;> (try rw [hf.1] at hk) <;>
    (try cases hk) <;> (try rfl)

theorem fires_tcSt_vals {L : Launch} {g pc ta : Nat} {ss : List Opnd} {t : TState} {e : Event}
    {o : Option TState} {a : Nat} {vals : List Value} {sh : TcShape}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e o)
    (hk : e.kind = .tc (.st a vals sh)) :
    ∃ t' : TState, t'.regs = t.regs ∧ ss.mapM (readValue L g t' 32) = .ok vals := by
  cases hw : Assumptions.all.any (·.tcStWaitLd t.pc)
  · rw [eventTmpl_tcSt_noWait hw] at hf
    exact ⟨_, rfl, tcTmpl_st_vals hf hk⟩
  · by_cases hs : t.sub = 0
    · by_cases hb : L.block % 32 = 0
      · rw [eventTmpl_tcSt_wait hw hs hb] at hf
        simp only [Fires] at hf; rw [hf.1] at hk; cases hk
      · simp only [eventTmpl, tcStTmpl, hw, hs, hb, ↓reduceIte, Fires] at hf
        rw [hf.1] at hk; cases hk
    · rw [eventTmpl_tcSt_afterWait hw hs] at hf
      exact ⟨{ t with sub := 0 }, rfl, tcTmpl_st_vals hf hk⟩

theorem mapM_regs' {L : Launch} {g : Nat} {t : TState} (V : Nat → Value) :
    ∀ (rs : List Nat), (∀ r ∈ rs, t.regs r = some (V r)) →
      (rs.map Opnd.reg).mapM (readValue L g t 32) = .ok (rs.map V)
  | [], _ => rfl
  | r :: rs, h => by
    have h1 : readValue L g t 32 (.reg r) = .ok (V r) := by
      simp [readValue, readReg, h r (by simp), pure, Except.pure]
    have h2 := mapM_regs' (L := L) (g := g) V rs (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.mapM_cons, h1, h2, bind, Except.bind, pure, Except.pure]

/-- The source registers of the `tcgen05.st` at `pc`. -/
@[expose] def tsSrcs (pc : Nat) : List Nat :=
  match kernel.code[pc]? with
  | some ⟨_, .tcSt _ ss _⟩ => ss.filterMap fun | .reg r => some r | _ => none
  | _ => []

/-- The instruction at `pc` is a `tcgen05.st.32x32b` of the registers `tsSrcs pc`, all tracked
at site `s`. -/
@[expose] def tsIns (pc : Nat) (s : Softmax.Site) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .tcSt _ ss .s32x32b⟩ =>
    ss == (tsSrcs pc).map Opnd.reg && (tsSrcs pc).all (Softmax.Data.trk s).contains
  | _ => false

theorem tsIns_pst (r : Softmax.Rd) (q : Fin 4) :
    tsIns (Softmax.Site.pst r q).pc (.pst r q) = true := by
  cases r <;> fin_cases q <;> decide +kernel

theorem tsIns_spec {pc : Nat} {s : Softmax.Site} (h : tsIns pc s = true) :
    ∃ ta, kernel.code[pc]? = some ⟨none, .tcSt ta ((tsSrcs pc).map Opnd.reg) .s32x32b⟩ ∧
      ∀ r ∈ tsSrcs pc, r ∈ Softmax.Data.trk s := by
  unfold tsIns at h
  split at h
  · rename_i ta ss hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    obtain ⟨rfl, h2⟩ := h
    exact ⟨ta, hc, h2⟩
  · cases h

/-- **The P stores' values** (b): a `tcgen05.st` of a softmax lane is at a `pst` site and stores
the table values of the site's source registers in the lane's data state. -/
theorem st_vals (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some e) (hk : e.kind = .tc (.st a vals sh)) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    ∃ r q, d.site = .pst r q ∧
      ∃ dd : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧
        vals = (tsSrcs (Softmax.Site.pst r q).pc).map
          (Softmax.Data.tbl p L g (.pst r q) dd.v) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, q, hs, -⟩ := st_site hE hi hk
  refine ⟨r, q, hs, ?_⟩
  obtain ⟨dd, hdd, her⟩ := data_state hp hX hl hbw hg hw hσ
  refine ⟨dd, hdd, her, ?_⟩
  have hsd : dd.site = .pst r q := by rw [← hs, ← her]; rfl
  obtain ⟨t', ins, o, hat, -, hc, hf⟩ := Thread.fires_code hp hX he hub hdd
  obtain ⟨ta, hcode, hmem⟩ := tsIns_spec (tsIns_pst r q)
  have hpc : (Thread.role p L g .softmax).pc dd = (Softmax.Site.pst r q).pc := by
    rw [← hsd]
  rw [hpc, hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  rw [hpc] at hf
  obtain ⟨t2, hreg, hv⟩ := fires_tcSt_vals hf hk
  have hall : ∀ x ∈ tsSrcs (Softmax.Site.pst r q).pc,
      t2.regs x = some (Softmax.Data.tbl p L g (.pst r q) dd.v x) := by
    intro x hx
    rw [hreg]
    have := hat.2.2 x (by rw [hsd]; exact hmem x hx)
    rw [hsd] at this
    exact this
  rw [mapM_regs' _ _ hall] at hv
  exact (Except.ok.inj hv).symm

/-- The value-machine state after an event of a followed softmax data state. -/
theorem code_next {p : Params} {L : Launch} {X : Execution} {g k : Nat} {e : Event}
    {dd dd' : Softmax.D}
    (he : X.get (g, k) = some e)
    (hdd : Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)))
    (hn : Softmax.Data.succ p L g dd e = some (some dd')) :
    Frame.stateAt (Thread.code p L) X g (k + 1) = some (some (.inr ⟨.softmax, dd'⟩)) := by
  have he' : (X.tr g)[k]? = some e := he
  rw [Frame.stateAt_succ he', hdd, Option.bind_some]
  exact (Thread.br_next_inr (R := Thread.role p L)).mpr (by
    change (Softmax.Data.succ p L g dd e).map _ = _; rw [hn]; rfl)

/-- **A score load feeds the round's scores** (c): a `tcgen05.ld` of a softmax lane is at
`sld r c`, its values are `f32` numbers `xs`, and the next data state's values are the state's
with chunk `c` of `sv` set to `xs`. -/
theorem ld_sv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some e) (hk : e.kind = .tc (.ld a vals sh)) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    ∃ r c, d.site = .sld r c ∧ ∃ xs, Softmax.flAll vals = some xs ∧
      ∃ dd dd' : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧
        Frame.stateAt (Thread.code p L) X g (k + 1) = some (some (.inr ⟨.softmax, dd'⟩)) ∧
        dd'.v = { dd.v with sv := Function.update dd.v.sv c xs } := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨hE, hi⟩ := ev_at hp hX hg he hub hσ
  obtain ⟨r, c, hs⟩ := ld_site hE hi hk
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp
    (hl g hg hw k e.pc a vals sh (by rw [he]; cases e; simp_all))
  obtain ⟨dd, hdd, her⟩ := data_state hp hX hl hbw hg hw hσ
  have hsd : dd.site = .sld r c := by rw [← hs, ← her]; rfl
  have hn : ∃ dd', Softmax.Data.succ p L g dd e = some (some dd') ∧
      dd'.v = { dd.v with sv := Function.update dd.v.sv c xs } := by
    obtain ⟨site, v, kk, acc⟩ := dd
    simp only at hsd; subst hsd
    simp only [Softmax.Data.succ, Softmax.Data.dataTag, hk, hxs]
    cases r <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨dd', hn, hv⟩ := hn
  exact ⟨r, c, hs, xs, hxs, dd, dd', hdd, her, code_next he hdd hn, hv⟩

/-- **A Bias read feeds the round's Bias halves** (c): at a `bld b c` state, a read whose bytes
rebuild to `x` steps the data state by `Softmax.Data.succ` (appending `x` to the halves read, and
recording them with `recordBias` after the fourth), given the read is an accepted Bias word. -/
theorem rd_bias (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k pc : Nat} {a : Acc} {bs : List (Option Byte)} {x : Value}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hr : rebuild 3 bs = .ok x)
    {d : Softmax.Control.D} {b : Bool} {c : Fin 16}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hs : d.site = .bld b c) :
    ∃ dd dd' : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧
      Frame.stateAt (Thread.code p L) X g (k + 1) = some (some (.inr ⟨.softmax, dd'⟩)) ∧
      dd' = (if dd.k.val < 3 then { dd with k := dd.k + 1, acc := dd.acc ++ [x] }
        else Softmax.D.mk' (if c.val = 15 then .fence b else .bld b (c + 1))
          (Softmax.recordBias dd.v c (dd.acc ++ [x]))) := by
  obtain ⟨dd, hdd, her⟩ := data_state hp hX hl hbw hg hw hσ
  have hsd : dd.site = .bld b c := by rw [← hs, ← her]; rfl
  have hok := hbw g hg hw k d b c pc a bs x hσ hs he hr
  refine ⟨dd, _, hdd, her, code_next he hdd ?_, rfl⟩
  obtain ⟨site, v, kk, acc⟩ := dd
  simp only at hsd; subst hsd
  simp only [Softmax.Data.succ, Softmax.Data.dataTag, hr, hok, ↓reduceIte]
  split_ifs <;> rfl

/-- **What a data step changes in the data fields**: the round state `m`/`l` only at a closing
poll (`afterRound`), the scores only at a score load, the Bias halves only at a Bias read. -/
theorem succ_data {p : Params} {L : Launch} {g : Nat} {dd dd' : Softmax.D} {e : Event}
    (hn : Softmax.Data.succ p L g dd e = some (some dd')) :
    (dd'.v.m = dd.v.m ∧ dd'.v.l = dd.v.l ∨ ∃ r, dd.site = .pwend r ∧
      dd'.v.m = Softmax.Data.endM p L g r dd.v ∧ dd'.v.l = Softmax.Data.endL p L g r dd.v) ∧
    (dd'.v.sv = dd.v.sv ∨ ∃ r c, dd.site = .sld r c) ∧
    (dd'.v.bk = dd.v.bk ∧ dd'.v.br = dd.v.br ∨ ∃ b c, dd.site = .bld b c) := by
  obtain ⟨site, v, kk, acc⟩ := dd
  unfold Softmax.Data.succ at hn
  cases site
  case sld r c =>
    simp only [Softmax.Data.dataTag] at hn
    refine ⟨?_, .inr ⟨r, c, rfl⟩, ?_⟩ <;>
    · repeat' split at hn
      all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
      all_goals (try subst hn)
      all_goals simp
  case bld b c =>
    simp only [Softmax.Data.dataTag] at hn
    refine ⟨?_, ?_, .inr ⟨b, c, rfl⟩⟩ <;>
    · repeat' split at hn
      all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
      all_goals (try subst hn)
      all_goals simp [Softmax.recordBias]
  case pwend r =>
    simp only [Softmax.Data.dataTag] at hn
    repeat' split at hn
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
    all_goals (try subst hn)
    · exact ⟨.inr ⟨r, rfl, rfl, rfl⟩, .inl rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inl ⟨rfl, rfl⟩, .inl rfl, .inl ⟨rfl, rfl⟩⟩
  all_goals
    simp only [Softmax.Data.dataTag] at hn
    rcases hc : Softmax.Control.succ p L g (Softmax.erase ⟨_, v, kk, acc⟩) e with _ | _ | c <;>
      rw [hc] at hn <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
        reduceCtorEq] at hn
    subst hn
    exact ⟨.inl ⟨rfl, rfl⟩, .inl rfl, .inl ⟨rfl, rfl⟩⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! # The strict base of the data machines (strict landings, typed blocks) -/


/-! # The strict base of the softmax/correction data machines (scratch S0)

* `StepsToS` and the strict value runs/chains (`run_stepsS`, `sw_stepsS`, `chain_stepsS`);
* strict steps from deferred ones (`notDead_of_stop`, `stepFor_of_notDead`), typed-path
  prefixes (`check_take`) and register-equality site invariants (`regEq_along`);
* the typed checker's obligations for `Assumptions.all` (`typedOpRules`) and code paths from the
  Cert shards (`sAtT`, `pathOf`);
* strict landings (`Lands`) from typed blocks and value runs, and `notDead_of_lands`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Proof PTX.Assumption PTX.V5 PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-- **A strict stretch** from `pc` to `stop`: as `StepsTo`, without the dead alternative. -/
@[expose] def StepsToS (L : Launch) (g pc stop : Nat) (dom : List Nat) (V : Nat → Value)
    (dom' W : List Nat) (V' : Nat → Value) : Prop :=
  ∀ t : TState, t.pc = pc → t.sub = 0 → t.acc = [] → t.fault = none →
    (∀ r ∈ dom, t.regs r = some (V r)) →
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.pc = stop ∧
      t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧ (∀ r, r ∉ W → t'.regs r = t.regs r) ∧
      ∀ r ∈ dom', t'.regs r = some (V' r)

namespace StepsToS

theorem toStepsTo {pc stop : Nat} {dom dom' W : List Nat} {V V' : Nat → Value}
    (h : StepsToS L g pc stop dom V dom' W V') : StepsTo L g pc stop dom V dom' W V' :=
  fun t a b c d e => .inl (h t a b c d e)

theorem nil (pc : Nat) (dom : List Nat) (V : Nat → Value) :
    StepsToS L g pc pc dom V dom [] V :=
  fun t hpc hsub hacc hf hd => ⟨t, .refl, hpc, hsub, hacc, hf, fun _ _ => rfl, hd⟩

theorem comp {pc mid stop : Nat} {dom dom₁ dom₂ W₁ W₂ : List Nat} {V V₁ V₂ : Nat → Value}
    (h₁ : StepsToS L g pc mid dom V dom₁ W₁ V₁) (h₂ : StepsToS L g mid stop dom₁ V₁ dom₂ W₂ V₂) :
    StepsToS L g pc stop dom V dom₂ (W₁ ++ W₂) V₂ := by
  intro t hpc hsub hacc hf hd
  obtain ⟨t₁, hr₁, hpc₁, hsub₁, hacc₁, hf₁, hfr₁, hd₁⟩ := h₁ t hpc hsub hacc hf hd
  obtain ⟨t₂, hr₂, hpc₂, hsub₂, hacc₂, hf₂, hfr₂, hd₂⟩ := h₂ t₁ hpc₁ hsub₁ hacc₁ hf₁ hd₁
  refine ⟨t₂, hr₁.trans hr₂, hpc₂, hsub₂, hacc₂, hf₂, fun r hr => ?_, hd₂⟩
  simp only [List.mem_append, not_or] at hr
  rw [hfr₂ r hr.2, hfr₁ r hr.1]

end StepsToS

/-- **One value item with an `.ok` outcome** as a strict one-step stretch. -/
theorem item_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    {it : Item} (hop : it.op? = some op) (hc : code pc = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hpc : pc ∉ Assumptions.swExp2Sites) (hs : it.siteOk pc = true)
    {dom : List Nat} (hrd : ∀ r ∈ it.reads, r ∈ dom) {V : Nat → Value} (hq : it.req V = true)
    (hfn : it.FnOk L g pc) (hne : ∀ ws, it ≠ .opq ws) (hok : ∃ ws, it.out V = .ok ws) :
    StepsToS L g pc (pc + 1) dom V (it.dom dom) it.writes (it.upd V) := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have he := Item.exec it hop (L := L) (g := g) (V := V) hpc hs (fun r hr => hd r (hrd r hr)) hq
    hfn
  have hstep := V5.Step.localStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    hk rfl hf hl
  rw [he] at hstep
  obtain ⟨ws, hout⟩ := hok
  rw [hout] at hstep
  have hkeys := Item.out_keys hout hne
  have hvals := Item.vals_of_ok hout
  obtain ⟨h1, h2, h3, h4⟩ := foldl_setReg_skel t ws
  have hdom : it.dom dom = it.writes ++ dom := by
    cases it <;> first | rfl | exact absurd rfl (hne _)
  refine ⟨postOf ws t, .single hstep, by simp [postOf, PTX.next, h1], by
    simp [postOf, PTX.next, h2, hsub], by simp [postOf, PTX.next, h3, hacc], by
    simp [postOf, PTX.next, h4, hf], fun r hr => ?_, fun r hr => ?_⟩
  · simp only [postOf, PTX.next]
    rw [foldl_setReg_regs]
    exact foldl_update_other ws (by rw [hkeys]; exact hr)
  · simp only [postOf, PTX.next]
    rw [foldl_setReg_regs, Item.upd, hvals]
    by_cases hw : r ∈ ws.map Prod.fst
    · exact foldl_update_mem ws hw
    · rw [hdom] at hr
      have hr' : r ∈ dom := by
        rcases List.mem_append.mp hr with h | h
        · rw [← hkeys] at h; exact absurd h hw
        · exact h
      rw [foldl_update_other ws hw, foldl_updateV_other ws hw]
      exact hd r hr'

/-- Every item's outcome along the run is `.ok`. -/
@[expose] def RunOkV : (Nat → Value) → List Item → Prop
  | _, [] => True
  | V, it :: its => (∃ ws, it.out V = .ok ws) ∧ RunOkV (it.upd V) its

/-- No opaque item. -/
@[expose] def noOpq : List Item → Bool
  | [] => true
  | .opq _ :: _ => false
  | _ :: its => noOpq its

/-- **A run without opaque items whose outcomes are all `.ok` is strict.** -/
theorem run_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) :
    ∀ (items : List Item) (pc : Nat) (dom : List Nat) (V : Nat → Value),
      runOk code pc dom items = true → noOpq items = true → runReq V items = true →
      RunFn L g pc items → RunOkV V items →
      StepsToS L g pc (pc + items.length) dom V (runDom dom items) (runW items) (runV V items)
  | [], pc, dom, V, _, _, _, _, _ => StepsToS.nil pc dom V
  | it :: its, pc, dom, V, hok, hno, hq, hfn, hv => by
    simp only [runOk, runReq, Bool.and_eq_true] at hok hq
    have hne : ∀ ws, it ≠ .opq ws := by
      rintro ws rfl; simp [noOpq] at hno
    have hno' : noOpq its = true := by cases it <;> first | exact absurd rfl (hne _) | exact hno
    have h₁ : StepsToS L g pc (pc + 1) dom V (it.dom dom) it.writes (it.upd V) := by
      have hok1 := hok.1
      cases it
      case opq ws => exact absurd rfl (hne ws)
      all_goals
        simp only [itemOk, Item.op?, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
          List.contains_eq_mem, decide_eq_true_eq] at hok1
        obtain ⟨⟨⟨hpc, hrd⟩, hs⟩, hm, hl⟩ := hok1
        have hpc' : pc ∉ Assumptions.swExp2Sites := by simpa using hpc
        exact item_stepsS hcode rfl (instrB_eq hm) hl hpc' hs hrd hq.1 hfn.1 hne hv.1
    have h₂ := run_stepsS hcode its (pc + 1) (it.dom dom) (it.upd V) hok.2 hno' hq.2 hfn.2 hv.2
    have h := StepsToS.comp h₁ h₂
    rw [show pc + 1 + its.length = pc + (it :: its).length by simp; omega] at h
    exact h


/-- **A software `exp2` instance is strict** where its segment executes (`execSwExp2` is `.ok`
from every state at `pc` holding `V` on `dom`, e.g. by `execSwExp2_ok`). -/
theorem sw_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat} {op : Op}
    (hc : code pc = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hs : Assumptions.swExp2Sites.contains pc = true) {m : SegMatch CuteSlot}
    (hm : cuteExp2.matchAt kernel pc = some m) {dom : List Nat}
    (hin : ∀ p ∈ m.shape.io, segReg m p.1 ∈ dom)
    (hno : (m.shape.io.map fun p => segReg m p.2).Nodup)
    (hnc : (m.shape.consts.map fun p => segReg m p.1).Nodup) {V : Nat → Value}
    (hex : ∀ t : TState, t.pc = pc → (∀ r ∈ dom, t.regs r = some (V r)) →
      ∃ u, Assumptions.execSwExp2 m t = .ok u) :
    StepsToS L g pc m.stop dom V ((Piece.sw m).dom dom) (segW m) (valueEx V (segVals m V)) := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hseg := segRule_all (L := L) (g := g) hs hsub hacc hm
  cases he : Assumptions.execSwExp2 m t with
  | error f =>
    obtain ⟨u, hu⟩ := hex t rfl hd
    rw [he] at hu; cases hu
  | ok u =>
    rw [he] at hseg
    have hstep := V5.Step.segStep_or_dead (K := kernel) (A := Assumptions.all) (L := L)
      (g := g) hk rfl hf hl hseg
    unfold Assumptions.execSwExp2 at he
    simp only [bind, Except.bind, pure, Except.pure] at he
    split at he
    all_goals try cases he
    generalize hO : List.mapM (m := Except Fault) _ m.shape.io = O at he
    rcases O with f | outs
    · cases he
    have houts := hO
    simp only [Except.ok.injEq] at he
    subst he
    have hout := sw_outs m.shape.io (fun p hp => hd _ (hin p hp)) outs houts
    subst hout
    refine ⟨_, .single hstep, rfl, rfl, rfl, hf, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [segW, segKeys, List.mem_append, not_or] at hr
      obtain ⟨⟨h1, h2⟩, h3⟩ := hr
      simp only
      rw [List.foldl_map]
      refine (foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
        (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ h1).trans ?_
      have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h3
      split
      · rename_i hdef
        refine (foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
          (val := fun p => some p.2) _ (by simpa [hdef] using h2)).trans hw
      · exact hw
    · have hsk : ∀ x ∈ m.shape.io, ((m.shape.io.map fun io =>
          (segReg m io.2, Value.float .f32 (swLane (V (segReg m io.1)))))).lookup (segReg m x.2) =
          some (.float .f32 (swLane (V (segReg m x.1)))) :=
        fun x hx => lookup_map_mem (k := fun io : CuteSlot × CuteSlot => segReg m io.2)
          (w := fun io => Value.float .f32 (swLane (V (segReg m io.1)))) _ hno x hx
      simp only
      rw [List.foldl_map]
      simp only [Piece.dom, segKeys, List.mem_append, List.mem_map, List.mem_filter] at hr
      by_cases hio : r ∈ m.shape.io.map fun p => segReg m p.2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hio
        rw [foldlF_mem (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
          (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hno x hx]
        simp only [valueEx, segVals, lookup_append_some (hsk x hx), Option.getD_some]
      · rw [foldlF_other (k := fun p : CuteSlot × CuteSlot => segReg m p.2)
          (val := fun p => some (Value.float .f32 (swLane (V (segReg m p.1))))) _ hio]
        have hl0 := lookup_map_none (k := fun io : CuteSlot × CuteSlot => segReg m io.2)
          (w := fun io => Value.float .f32 (swLane (V (segReg m io.1)))) _ hio
        simp only [valueEx, segVals, lookup_append_none hl0]
        by_cases hcs : m.shape.defines = true ∧ r ∈ m.shape.consts.map fun p => segReg m p.1
        · obtain ⟨hdef, hcr⟩ := hcs
          obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hcr
          simp only [hdef, ↓reduceIte]
          rw [foldlF_mem (k := fun p : CuteSlot × Value => segReg m p.1)
            (val := fun p => some p.2) _ hnc c hcm,
            lookup_map_mem (k := fun p : CuteSlot × Value => segReg m p.1) (w := Prod.snd) _ hnc
              c hcm]
          rfl
        · have hdom : r ∈ dom ∧ r ∉ segW m := by
            rcases hr with ((⟨x, hx, rfl⟩ | hr) | ⟨hr1, hr2⟩)
            · exact absurd (List.mem_map_of_mem (f := fun p => segReg m p.2) hx) hio
            · split at hr
              · rename_i hdef; exact absurd ⟨hdef, hr⟩ hcs
              · cases hr
            · exact ⟨hr1, by simpa using hr2⟩
          simp only [segW, segKeys, List.mem_append, not_or] at hdom
          obtain ⟨hdm, ⟨-, h2⟩, h3⟩ := hdom
          have hw := foldlF_other (R := t.regs) (k := segReg m) (val := fun _ => none) _ h3
          split
          · rename_i hdef
            have hnc' : r ∉ m.shape.consts.map fun p => segReg m p.1 := fun h => hcs ⟨hdef, h⟩
            rw [foldlF_other (k := fun p : CuteSlot × Value => segReg m p.1)
              (val := fun p => some p.2) _ hnc', hw,
              lookup_map_none (k := fun p : CuteSlot × Value => segReg m p.1) (w := Prod.snd) _
                hnc']
            exact hd r hdm
          · rw [hw]
            simp only [List.lookup]
            exact hd r hdm

/-- The lanes of an instance read FP32 numbers or the FP32 negative infinity. -/
theorem swExp2Lane_ok {v : Value} (h : (∃ x, v = .float .f32 x) ∨
    v = .bits 32 (BitVec.ofNat 64 0xFF800000)) : ∃ x, Assumptions.swExp2Lane v = .ok x := by
  rcases h with ⟨x, rfl⟩ | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨0, Assumptions.swExp2Lane_negInf⟩

/-- **The segment executes** when its constants are defined (or present) and every lane input
reads (`swExp2Lane` is `.ok`). -/
theorem execSwExp2_ok {m : SegMatch CuteSlot} {t : TState}
    (hdef : m.shape.defines = true ∨ ∀ p ∈ m.shape.consts, t.regs (segReg m p.1) = some p.2)
    (hin : ∀ p ∈ m.shape.io, ∃ v, t.regs (segReg m p.1) = some v ∧
      ∃ x, Assumptions.swExp2Lane v = .ok x) :
    ∃ u, Assumptions.execSwExp2 m t = .ok u := by
  have hmap : ∀ (io : List (CuteSlot × CuteSlot)), (∀ p ∈ io, ∃ v,
      t.regs (segReg m p.1) = some v ∧ ∃ x, Assumptions.swExp2Lane v = .ok x) →
      ∃ outs, io.mapM (m := Except Fault) (fun p => do
        let v ← readReg t ((m.reg.lookup p.1).getD 0)
        let w ← Assumptions.swExp2Lane v
        pure ((m.reg.lookup p.2).getD 0, Value.float .f32 w)) = .ok outs := by
    intro io
    induction io with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons p io ih =>
      intro h
      obtain ⟨v, hv, x, hx⟩ := h p (by simp)
      obtain ⟨outs, ho⟩ := ih fun q hq => h q (by simp [hq])
      have hv' : t.regs ((m.reg.lookup p.1).getD 0) = some v := hv
      refine ⟨((m.reg.lookup p.2).getD 0, Value.float .f32 x) :: outs, ?_⟩
      have hr : readReg t ((m.reg.lookup p.1).getD 0) = .ok v := by
        unfold readReg; rw [hv']; rfl
      rw [List.mapM_cons]
      simp only [hr, hx, bind, Except.bind, pure, Except.pure]
      simp only [bind, Except.bind, pure, Except.pure] at ho
      rw [ho]
  obtain ⟨outs, ho⟩ := hmap _ hin
  unfold Assumptions.execSwExp2
  simp only [bind, Except.bind, pure, Except.pure]
  have hc : (m.shape.defines = true ∨ ∀ p ∈ m.shape.consts,
      t.regs ((m.reg.lookup p.1).getD 0) = some p.2) := hdef
  rw [ite_eq_left hc]
  simp only [bind, Except.bind, pure, Except.pure] at ho
  rw [ho]
  exact ⟨_, rfl⟩

/-- **A strict straight stretch from a per-step invariant**: if every state of `[lo, hi)`
satisfying `I` takes a local step to a later state of the stretch satisfying `I`, the stretch
reaches `hi` with no undefined-behaviour alternative. The per-step obligation is where the
operand facts (types, values) enter. -/
theorem stretchS {lo hi : Nat} (I : TState → Prop)
    (hstep : ∀ t, I t → lo ≤ t.pc → t.pc < hi → t.fault = none → t.sub = 0 → t.acc = [] →
      ∃ u, Tau kernel Assumptions.all L g t u ∧ I u ∧ t.pc < u.pc ∧ u.pc ≤ hi ∧
        u.fault = none ∧ u.sub = 0 ∧ u.acc = []) :
    ∀ t, I t → lo ≤ t.pc → t.pc ≤ hi → t.fault = none → t.sub = 0 → t.acc = [] →
      ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.pc = hi ∧ I t' ∧
        t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] := by
  intro t
  induction h : hi - t.pc using Nat.strongRecOn generalizing t with
  | ind n ih =>
    intro hI hlo hhi hf hs ha
    by_cases hd : t.pc = hi
    · exact ⟨t, .refl, hd, hI, hf, hs, ha⟩
    obtain ⟨u, ht, hu, hlt, hle, huf, hus, hua⟩ := hstep t hI hlo (by omega) hf hs ha
    obtain ⟨t', hr, h1, h2, h3, h4, h5⟩ :=
      ih (hi - u.pc) (by omega) u rfl hu (by omega) hle huf hus hua
    exact ⟨t', .head ht hr, h1, h2, h3, h4, h5⟩


/-! ## Strict jumps, branches and chains -/

theorem jump_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc tgt : Nat}
    {uni : Bool} (hc : code pc = some ⟨none, .bra tgt uni⟩) (hpc : pc ∉ Assumptions.swExp2Sites)
    {dom : List Nat} {V : Nat → Value} : StepsToS L g pc tgt dom V dom [] V := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hstep := V5.Step.localStep_or_dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    hk rfl hf rfl
  rw [execA_core hpc rfl, V5.Cert.execLocal_bra] at hstep
  exact ⟨_, .single hstep, rfl, hsub, hacc, hf, fun _ _ => rfl, hd⟩

theorem br_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc p tgt : Nat}
    {neg uni taken : Bool} (hc : code pc = some ⟨some (p, neg), .bra tgt uni⟩)
    (hpc : pc ∉ Assumptions.swExp2Sites) {dom : List Nat} (hp : p ∈ dom) {V : Nat → Value}
    (hv : V p = .pred (taken != neg)) :
    StepsToS L g pc (if taken then tgt else pc + 1) dom V dom [] V := by
  intro t htp hsub hacc hf hd
  have hk := hcode pc _ hc
  subst htp
  have hg : guardHolds t (some (p, neg)) = .ok taken := by
    have := hd p hp
    rw [hv] at this
    cases taken <;> cases neg <;> simp [guardHolds, readReg, this, bind, Except.bind, pure,
      Except.pure]
  cases taken with
  | false =>
    have ht : Tau kernel Assumptions.all L g t (skip t) := by
      simp [Tau, out, hf, hk, hg]
    exact ⟨skip t, .single ht, rfl, rfl, rfl, hf, fun _ _ => rfl, hd⟩
  | true =>
    have ht : Tau kernel Assumptions.all L g t { t with pc := tgt } := by
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hpc (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]
    exact ⟨_, .single ht, rfl, hsub, hacc, hf, fun _ _ => rfl, hd⟩

/-- The strict premises of one piece: as `PieceOk`, with no opaque item and `.ok` outcomes for a
run, and executable lanes (and constants) for a software `exp2` instance. -/
@[expose] def PieceOkS (code : Nat → Option Instr) (L : Launch) (g pc : Nat) (dm : List Nat)
    (V : Nat → Value) : Piece → Prop
  | .run items => runOk code pc dm items = true ∧ noOpq items = true ∧ runReq V items = true ∧
      RunFn L g pc items ∧ RunOkV V items
  | .sw m => swOk code pc dm m = true ∧ cuteExp2.matchAt kernel pc = some m ∧
      (m.shape.defines = true ∨ ∀ p ∈ m.shape.consts, segReg m p.1 ∈ dm ∧ V (segReg m p.1) = p.2) ∧
      ∀ p ∈ m.shape.io, ∃ x, Assumptions.swExp2Lane (V (segReg m p.1)) = .ok x
  | .jump tgt => jumpOk code pc tgt = true
  | .br p neg tgt taken => brOk code pc p neg tgt dm = true ∧ V p = .pred (taken != neg)

/-- The strict premises of a chain. -/
@[expose] def ChainOkS (code : Nat → Option Instr) (L : Launch) (g : Nat) :
    Nat → List Nat → (Nat → Value) → List Piece → Prop
  | _, _, _, [] => True
  | pc, dm, V, p :: ps => PieceOkS code L g pc dm V p ∧ ChainOkS code L g (p.stop pc) (p.dom dm)
      (p.apply V) ps

theorem piece_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) {pc : Nat}
    {dm : List Nat} {V : Nat → Value} {p : Piece} (h : PieceOkS code L g pc dm V p) :
    StepsToS L g pc (p.stop pc) dm V (p.dom dm) p.writes (p.apply V) := by
  cases p with
  | run items => exact run_stepsS hcode items pc dm V h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  | sw m =>
    obtain ⟨hok, hm, hdef, hio⟩ := h
    simp only [swOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hc, hs⟩, hin⟩, hno⟩, hnc⟩ := hok
    split at hc
    · rename_i op hcp
      refine sw_stepsS hcode hcp hc (by simpa using hs) hm hin hno hnc fun t _ hd => ?_
      refine execSwExp2_ok ?_ fun q hq => ⟨_, hd _ (hin q hq), hio q hq⟩
      rcases hdef with h | h
      · exact .inl h
      · exact .inr fun q hq => by rw [hd _ (h q hq).1, (h q hq).2]
    · cases hc
  | jump tgt =>
    simp only [PieceOkS, jumpOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hpc, hc⟩ := h
    split at hc
    · rename_i tgt' uni hcp
      simp only [beq_iff_eq] at hc
      subst hc
      exact jump_stepsS hcode hcp (by simpa using hpc)
    · cases hc
  | br p neg tgt taken =>
    obtain ⟨hok, hv⟩ := h
    simp only [brOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq] at hok
    obtain ⟨⟨hpc, hp⟩, hc⟩ := hok
    split at hc
    · rename_i p' neg' tgt' uni hcp
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      exact br_stepsS hcode hcp (by simpa using hpc) hp hv
    · cases hc

/-- **A chain of pieces with strict premises is a strict stretch.** -/
theorem chain_stepsS {code : Nat → Option Instr}
    (hcode : ∀ pc ins, code pc = some ins → kernel.code[pc]? = some ins) :
    ∀ (ps : List Piece) (pc : Nat) (dm : List Nat) (V : Nat → Value),
      ChainOkS code L g pc dm V ps →
      StepsToS L g pc (chainStop pc ps) dm V (chainDom dm ps) (chainW ps) (chainV V ps)
  | [], pc, dm, V, _ => StepsToS.nil pc dm V
  | _ :: ps, _, _, _, ⟨h₁, h₂⟩ =>
    StepsToS.comp (piece_stepsS hcode h₁) (chain_stepsS hcode ps _ _ _ h₂)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

namespace PTX.V5.Step
open PTX PTX.V5.Core PTX.V5.Cert

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A post-state whose run reaches a stop without undefined behaviour is not dead.** -/
theorem notDead_of_stop {u t : TState} {m : Tmpl}
    (hr : Relation.ReflTransGen (Tau K A L g) u t) (ho : out K A L g t = .ev m)
    (hm : ∀ f, m ≠ .ub f) : ¬ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u := by
  rintro ⟨t', f, hr', ho'⟩
  have := stop_unique hr' hr ⟨_, ho'⟩ ⟨_, ho⟩
  subst this
  rw [ho] at ho'
  cases ho'
  exact hm f rfl

/-- **A deferred step is strict at an event whose post-state is not dead.** -/
theorem stepFor_of_notDead {C : SiteMachine .deferred K A L g} {d : C.D} {e : Event}
    (hS : C.StepAt d)
    (hnd : ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      ¬ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u) :
    C.StepFor d e := by
  intro t u ins ha hi hc hf
  rcases hS.step ins ha hi hc hf with (h | ⟨d', t', hn, hr, hg⟩) | h
  · exact .inl (.inl h)
  · rcases hg with ⟨ha', hi'⟩ | ⟨f, hub⟩
    · exact .inl (.inr ⟨d', t', hn, hr, ha', hi'⟩)
    · exact absurd ⟨t', f, hr, hub⟩ (hnd ins ha hi hc hf)
  · exact .inr h

/-- A prefix of an accepted typed path is accepted with no output tags. -/
theorem check_take {ideal decline : List Assumption.FloatForm}
    {approx : List Assumption.ApproxForm} {rules : List (Nat × TypedLocalRule)}
    {writes : List Nat} {envOut : List (Nat × VTag)} :
    ∀ (n : Nat) {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)},
      checkTypedIdealGoWith ideal approx pc env writes path envOut rules decline = true →
      checkTypedIdealGoWith ideal approx pc env writes (path.take n) [] rules decline = true
  | 0, _, _, _, _ => by simp [checkTypedIdealGoWith, envEntails]
  | _ + 1, _, _, [], _ => by simp [checkTypedIdealGoWith, envEntails]
  | n + 1, pc, env, (p, ins) :: rest, h => by
    simp only [List.take_succ_cons]
    unfold checkTypedIdealGoWith at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      split at h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, check_take n h.2⟩
      · split at h
        · simp only [Bool.and_eq_true] at h ⊢
          exact ⟨h.1, check_take n h.2⟩
        · cases h
    · cases h

/-- Registers holding fixed values. -/
def RegEq (fixed : List (Nat × Value)) (t : TState) : Prop :=
  ∀ r v, (r, v) ∈ fixed → t.regs r = some v

/-- **A register-equality invariant holds along a typed run** whose writes avoid its registers:
the site invariant of the block's rules may be `RegEq fixed`. -/
theorem regEq_along {ideal decline : List Assumption.FloatForm}
    {approx : List Assumption.ApproxForm} {rules : List (Nat × TypedLocalRule)}
    {writes : List Nat} {envOut : List (Nat × VTag)} {fixed : List (Nat × Value)}
    {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState}
    (hfix : ∀ r v, (r, v) ∈ fixed → r ∉ writes)
    (hc : checkCodeTable K path)
    (hchk : checkTypedIdealGoWith ideal approx pc env writes path envOut rules decline = true)
    (hRules : ∀ p ins rule, (p, ins) ∈ path → rules.lookup p = some rule →
      rule.Sound A L g p ins (RegEq fixed))
    (hOps : ∀ p ins, (p, ins) ∈ path → rules.lookup p = none →
      ∀ s, s.pc = p → TypedOpRules A L g s ins.op ideal decline approx)
    (hpc : t.pc = pc) (hf : t.fault = none) (ht : EnvTyped env t) (h0 : RegEq fixed t) :
    ∀ n u, n < path.length → run K A L g n t = some u → RegEq fixed u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    have hcT : checkCodeTable K (path.take n) := by
      unfold checkCodeTable at hc ⊢
      have := congrArg (List.take n) hc
      simpa [List.map_take] using this
    obtain ⟨t', hr', -, -, -, hfr⟩ := runPath_typedIdealGo_rules_sound (K := K) (A := A)
      (L := L) (g := g) (siteInv := RegEq fixed) (envOut := []) hcT (check_take n hchk)
      (fun p ins rule hm hl => hRules p ins rule (List.mem_of_mem_take hm) hl)
      (fun p ins hm hl => hOps p ins (List.mem_of_mem_take hm) hl)
      (fun m v hm hv => by
        rw [List.length_take] at hm
        exact ih m (by omega) v (by omega) hv) hpc hf ht
    have hl : (path.take n).length = n := by simp; omega
    rw [hl, hu] at hr'
    cases hr'
    intro r v hm
    rw [hfr r (hfix r v hm)]
    exact h0 r v hm

end PTX.V5.Step

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section

variable {L : Launch} {g : Nat}

/-- The numeric forms the typed checker reads ideally (and lets Core answer on a decline). -/
abbrev idealT : List FloatForm := Assumptions.arithScope.float

/-- The exact approximate forms. -/
abbrev approxT : List ApproxForm := Assumptions.approxForms

theorem lg2_none {t : TState} (hl : Assumptions.lg2Sites.contains t.pc = false) (op : Op) :
    Assumptions.lg2.localRule L g t op = none := by
  have hl' : t.pc ∉ Assumptions.lg2Sites := by simpa using hl
  simp only [Assumptions.lg2]
  cases Assumptions.lg2Operands op <;> simp [hl', bind, Option.bind]

theorem bf16_none {t : TState} (hw : Assumptions.biasWidenSites.contains t.pc = false)
    (hp : Assumptions.probPackSites.contains t.pc = false) (op : Op) :
    Assumptions.bf16Convert.localRule L g t op = none := by
  have hw' : t.pc ∉ Assumptions.biasWidenSites := by simpa using hw
  have hp' : t.pc ∉ Assumptions.probPackSites := by simpa using hp
  simp only [Assumptions.bf16Convert]
  cases Assumptions.biasWidenOperands op with
  | some x => simp [hw']
  | none =>
    cases Assumptions.probPackOperands op <;> simp [hp', bind, Option.bind]

/-- **The typed checker's per-op obligations hold** for `Assumptions.all` away from the software
`exp2`, `lg2` and BF16-conversion sites. -/
theorem typedOpRules {s : TState} (hs : s.pc ∉ Assumptions.swExp2Sites)
    (hl : Assumptions.lg2Sites.contains s.pc = false)
    (hw : Assumptions.biasWidenSites.contains s.pc = false)
    (hp : Assumptions.probPackSites.contains s.pc = false) (op : Op) :
    TypedOpRules Assumptions.all L g s op idealT idealT approxT := by
  have hE : ∀ op', execLocalA Assumptions.all L g s op' =
      ((Assumptions.idealArith.localRule L g s op').or
        (Assumptions.approx.localRule L g s op')).getD (execLocal L g s op') := by
    intro op'
    rw [execA_eq hs, findSome_numeric, lg2_none hl, bf16_none hw hp, swExp2_localRule]
    cases Assumptions.idealArith.localRule L g s op' <;>
      cases Assumptions.approx.localRule L g s op' <;> rfl
  refine ⟨fun f hf op' hop e he => ?_, fun f hf hop e he => ?_, fun f hf hop hn => ?_,
    fun hf ha => ?_⟩
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op' = execIdealFloat L g s op' := by
      simp [Assumptions.idealArith, idealReal, hop, hf]
    rw [h1, he]; rfl
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op = none := by
      simp [Assumptions.idealArith, idealReal, floatForm_none_of_approx hop]
    have h2 : Assumptions.approx.localRule L g s op = execApproxExact s op := by
      simp [Assumptions.approx, approxExact, hop, hf]
    rw [h1, h2, he]; rfl
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op = none := by
      simp [Assumptions.idealArith, idealReal, hop, hf, hn]
    have hA : ApproxForm.ofOp op = none := by
      cases hA' : ApproxForm.ofOp op with
      | none => rfl
      | some a => rw [floatForm_none_of_approx hA'] at hop; cases hop
    have h2 : Assumptions.approx.localRule L g s op = none := by
      simp [Assumptions.approx, approxExact, hA]
    rw [h1, h2]; rfl
  · rw [hE]
    have h1 : Assumptions.idealArith.localRule L g s op = none := by
      simp [Assumptions.idealArith, idealReal, hf]
    have h2 : Assumptions.approx.localRule L g s op = none := by
      simp [Assumptions.approx, approxExact, ha]
    rw [h1, h2]; rfl

/-! ## Code paths from the shards -/

/-- The softmax code lookup through the certified shards. -/
def sAtT (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then shardInstr Shard6.shardCode Shard6.basePc pc
  else if Shard5.basePc ≤ pc then shardInstr Shard5.shardCode Shard5.basePc pc
  else if Shard4.basePc ≤ pc then shardInstr Shard4.shardCode Shard4.basePc pc
  else shardInstr Shard3.shardCode Shard3.basePc pc

theorem sAtT_kernel {pc : Nat} {ins : Instr} (h : sAtT pc = some ins) :
    kernel.code[pc]? = some ins := by
  unfold sAtT at h
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok h
  · exact shard_code Shard5.shardCode_ok h
  · exact shard_code Shard4.shardCode_ok h
  · exact shard_code Shard3.shardCode_ok h

/-- The straight path of `n` instructions from `lo`. -/
def pathOf (lo n : Nat) : List (Nat × Instr) :=
  (List.range n).filterMap fun i => (sAtT (lo + i)).map ((lo + i), ·)

theorem mem_pathOf {lo n p : Nat} {ins : Instr} (h : (p, ins) ∈ pathOf lo n) :
    sAtT p = some ins ∧ lo ≤ p ∧ p < lo + n := by
  simp only [pathOf, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨i, hi, x, hx, rfl, rfl⟩ := h
  exact ⟨hx, by omega, by omega⟩

theorem code_pathOf (lo n : Nat) : checkCodeTable kernel (pathOf lo n) := by
  unfold checkCodeTable
  apply List.map_congr_left
  intro e he
  exact sAtT_kernel (mem_pathOf he).1

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

/-! ## Strict landings -/

namespace PTX.V5.Step
open PTX PTX.V5.Core PTX.V5.Cert

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A strict landing**: the local run from `t` reaches pc `stop` with no fault, holding the
tags `env`, and leaves every register outside `W` as `t` held it. -/
@[expose] def LandsS (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (t : TState)
    (stop : Nat) (env : List (Nat × VTag)) (W : List Nat) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau K A L g) t t' ∧ t'.pc = stop ∧ t'.fault = none ∧
    EnvTyped env t' ∧ ∀ r, r ∉ W → t'.regs r = t.regs r

/-- A checked typed block lands strictly. -/
theorem lands_of_block {s e : Nat} {envIn envOut : List (Nat × VTag)}
    (block : TypedBlock K A L g s e envIn envOut) {t : TState}
    (hpc : t.pc = s) (hf : t.fault = none) (ht : EnvTyped envIn t)
    (hInv : ∀ n u, n < block.path.length → run K A L g n t = some u → block.siteInv u) :
    LandsS K A L g t e envOut block.writes := by
  obtain ⟨t', hr, hpc', hf', ht', hfr⟩ := block.sound hpc hf ht hInv
  exact ⟨t', run_rtg hr, hpc', hf', ht', hfr⟩

/-- Landings compose: the second block starts where the first lands, from tags the first
provides or frames. -/
theorem LandsS.trans {t : TState} {m e : Nat} {env₁ env₂ : List (Nat × VTag)} {W₁ W₂ : List Nat}
    (h₁ : LandsS K A L g t m env₁ W₁)
    (h₂ : ∀ t₁, Relation.ReflTransGen (Tau K A L g) t t₁ → t₁.pc = m → t₁.fault = none →
      EnvTyped env₁ t₁ → (∀ r, r ∉ W₁ → t₁.regs r = t.regs r) → LandsS K A L g t₁ e env₂ W₂) :
    LandsS K A L g t e env₂ (W₁ ++ W₂) := by
  obtain ⟨t₁, hr₁, hp₁, hf₁, ht₁, hfr₁⟩ := h₁
  obtain ⟨t₂, hr₂, hp₂, hf₂, ht₂, hfr₂⟩ := h₂ t₁ hr₁ hp₁ hf₁ ht₁ hfr₁
  refine ⟨t₂, hr₁.trans hr₂, hp₂, hf₂, ht₂, fun r hr => ?_⟩
  simp only [List.mem_append, not_or] at hr
  rw [hfr₂ r hr.2, hfr₁ r hr.1]

/-- Weaken a landing's tags and widen its written set. -/
theorem LandsS.mono {t : TState} {e : Nat} {env env' : List (Nat × VTag)} {W W' : List Nat}
    (h : LandsS K A L g t e env W) (henv : ∀ t', EnvTyped env t' → EnvTyped env' t')
    (hW : ∀ r, r ∈ W → r ∈ W') : LandsS K A L g t e env' W' := by
  obtain ⟨t', hr, hp, hf, ht, hfr⟩ := h
  exact ⟨t', hr, hp, hf, henv t' ht, fun r hr' => hfr r fun hm => hr' (hW r hm)⟩

/-- **A landing at a site whose instruction fires no undefined behaviour is not dead.** The site
obligation is stated on the landing state: its pc, fault, tags and framed registers. -/
theorem notDead_of_lands {u : TState} {e : Nat} {env : List (Nat × VTag)} {W : List Nat}
    (h : LandsS K A L g u e env W)
    (hsite : ∀ t', t'.pc = e → t'.fault = none → EnvTyped env t' →
      (∀ r, r ∉ W → t'.regs r = u.regs r) →
      ∃ ins, K.code[e]? = some ins ∧ ins.op.isLocal = false ∧
        guardHolds t' ins.guard = .ok true ∧ ∀ f, eventTmpl A L g t' ins.op ≠ .ub f) :
    ¬ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u := by
  obtain ⟨t', hr, hp, hf, ht, hfr⟩ := h
  obtain ⟨ins, hc, hl, hgd, hub⟩ := hsite t' hp hf ht hfr
  exact notDead_of_stop hr (out_event hf (by rw [hp]; exact hc) hgd hl) hub

/-- **A deferred step is strict at an event whose post-states land at a non-faulting site.** -/
theorem stepFor_of_lands {C : SiteMachine .deferred K A L g} {d : C.D} {ev : Event}
    (hS : C.StepAt d)
    (hl : ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) ev (some u) →
      ∃ e env W, LandsS K A L g u e env W ∧ ∀ t', t'.pc = e → t'.fault = none →
        EnvTyped env t' → (∀ r, r ∉ W → t'.regs r = u.regs r) →
        ∃ ins', K.code[e]? = some ins' ∧ ins'.op.isLocal = false ∧
          guardHolds t' ins'.guard = .ok true ∧ ∀ f, eventTmpl A L g t' ins'.op ≠ .ub f) :
    C.StepFor d ev :=
  stepFor_of_notDead hS fun ins ha hi hc hf => by
    obtain ⟨e, env, W, hL, hs⟩ := hl ins ha hi hc hf
    exact notDead_of_lands hL hs

end PTX.V5.Step

/-! ## Outcomes on `-∞` and the plain round's value points -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption

noncomputable section

/-- The FP32 bits of `-∞`. -/
abbrev ninf : Value := .bits 32 (BitVec.ofNat 64 4286578688)

theorem readEReal_ff' (x : ℝ) : readEReal .f32 (.float .f32 x) = some (.ok (x : EReal)) := rfl

theorem readEReal_ninf' : readEReal .f32 ninf = some (.ok ⊥) :=
  PTX.V5.Core.readEReal_negInf

theorem readEReal_b0' :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok (((0 : ℝ)) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure, EReal.coe_zero]

theorem erealValue_bot : erealValue .f32 ⊥ = ninf := by
  simp [erealValue]; rfl

theorem setpE_ne_nn : setpE (.unord .ne) ninf ninf = .ok false := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ninf', bindRead, erealCompare, pure, Except.pure]

theorem subE_nx {w : Value} {y : ℝ} (hy : readEReal .f32 w = some (.ok (y : EReal))) :
    subE ninf w = .ok ninf := by
  unfold subE
  simp [idealSub, readEReal_ninf', hy, bindRead, addEReal, pure, Except.pure, erealValue_bot]

theorem subE_fx {w : Value} {x y : ℝ} (hy : readEReal .f32 w = some (.ok (y : EReal))) :
    subE (.float .f32 x) w = .ok (.float .f32 (x - y)) := by
  unfold subE
  simp only [idealSub, readEReal_ff', hy, bindRead, addEReal, ← EReal.coe_neg, EReal.coe_ne_top,
    EReal.coe_ne_bot, false_and, or_self, ↓reduceIte, Option.map_some, ← EReal.coe_add,
    erealValue_coe, sub_eq_add_neg, pure, Except.pure]

theorem mulE_sn {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal)))
    (h0 : 0 < σ) : mulE w ninf = .ok ninf := by
  unfold mulE
  have hne : (σ : EReal) ≠ 0 := by exact_mod_cast h0.ne'
  simp [idealMul, hσ, readEReal_ninf', bindRead, mulEReal, hne, EReal.coe_mul_bot_of_pos h0,
    pure, Except.pure, erealValue_bot]

theorem mulE_sx {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (x : ℝ) :
    mulE w (.float .f32 x) = .ok (.float .f32 (σ * x)) := by
  unfold mulE
  simp only [idealMul, hσ, readEReal_ff', bindRead, mulEReal, EReal.coe_ne_top,
    EReal.coe_ne_bot, or_self, and_false, ↓reduceIte, Option.map_some, ← EReal.coe_mul,
    erealValue_coe, pure, Except.pure]

theorem setpE_ge_n (k : Nat) {y : ℝ}
    (hk : readEReal .f32 (.bits 32 (BitVec.ofNat 64 k)) = some (.ok (y : EReal))) :
    setpE (.ord .ge) ninf (.bits 32 (BitVec.ofNat 64 k)) = .ok false := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ninf', hk, bindRead, erealCompare, pure, Except.pure]

theorem ex2E_n (fz : Bool) : ex2E fz ninf = .ok ((FVal.zero false).toValue .f32) := by
  unfold ex2E
  simp [ex2Val, finiteVal, readEReal_ninf', bindRead]
  have hc : classify .f32 ninf = .ok (.inf true) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  cases fz <;>
  simp [coreFloat, hc, floatLane, FloatInstr.lane, FloatInstr.rule, FloatInstr.approx,
    bind, Except.bind, pure, Except.pure, List.mapM, List.mapM.loop, FloatInstr.flushIn,
    FloatInstr.approxTable?, ACls.of, ex2Table, FloatInstr.srcFmt, Layout.flush] <;> rfl

theorem readEReal_m8' :
    readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = some (.ok ((-8 : ℝ) : EReal)) := by
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (.fin (-8)) :=
    classify_bits (fmt := .f32) (by decide) (by decide +kernel)
  simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]
  norm_num

theorem setpE_ne_fn (x : ℝ) : setpE (.unord .ne) (.float .f32 x) ninf = .ok true := by
  unfold setpE
  simp [idealSetp, fcmpBase, readEReal_ff', readEReal_ninf', bindRead, erealCompare, pure,
    Except.pure]

theorem setpE_ge_f (x : ℝ) :
    setpE (.ord .ge) (.float .f32 x) (.bits 32 (BitVec.ofNat 64 3238002688)) =
      .ok (decide (-8 ≤ x)) := by
  unfold setpE
  simp only [idealSetp, fcmpBase, readEReal_ff', readEReal_m8', bindRead, erealCompare, pure,
    Except.pure, EReal.coe_le_coe_iff]

theorem ex2E_f (fz : Bool) (x : ℝ) : ex2E fz (.float .f32 x) = .ok (.float .f32 (Real.rpow 2 x)) :=
  ex2E_fin rfl

/-- The value-point items of a plain round (pcs 6877 to 6886): the guarded maximum, the
rescale exponent, the keep test and the selections. -/
def itMicro : List Item :=
  [.setp (.unord .ne) 645 5509 4286578688, .selp 5510 (.reg 5509) (.f32imm 0) 645,
   .sub 5511 7255 5510, .mul 5512 7133 5511, .ex2 true 5513 5512,
   .setp (.ord .ge) 646 5512 3238002688, .selp 7256 (.reg 7255) (.reg 5509) 646,
   .selp 5514 (.reg 7255) (.reg 5510) 646, .selp 1492 (.f32imm 1065353216) (.reg 5513) 646,
   .andImm 5515 5177 127]

/-- **The value points never fault** when the round maximum and the running maximum are reals or
`-∞` and the scale word is a positive real. -/
theorem micro_ok (V : Nat → Value) (h59 : V5.Cert.NegInfOrF32 (V 5509))
    (h55 : V5.Cert.NegInfOrF32 (V 7255)) {σ : ℝ}
    (hσ : readEReal .f32 (V 7133) = some (.ok (σ : EReal))) (h0 : 0 < σ) :
    RunOkV V itMicro := by
  have hb0 := readEReal_b0'
  rcases h59 with h59 | ⟨M, h59⟩ <;> rcases h55 with h55 | ⟨m, h55⟩
  · simp [RunOkV, itMicro, Item.out, Item.upd, Item.vals, Item.one, opndVal, h59, h55,
      setpE_ne_nn, subE_nx hb0, mulE_sn hσ h0, ex2E_n, setpE_ge_n _ readEReal_m8',
      Function.update, Value.bytes, okPred, Except.map, FVal.toValue, FloatFmt.bytes]
  · by_cases hk : -8 ≤ σ * m <;>
    simp [RunOkV, itMicro, Item.out, Item.upd, Item.vals, Item.one, opndVal, h59, h55,
      setpE_ne_nn, subE_fx hb0, mulE_sx hσ, ex2E_f, setpE_ge_f, hk,
      Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes]
  · simp [RunOkV, itMicro, Item.out, Item.upd, Item.vals, Item.one, opndVal, h59, h55,
      setpE_ne_fn, subE_nx (readEReal_ff' M), mulE_sn hσ h0, ex2E_n, setpE_ge_n _ readEReal_m8',
      Function.update, Value.bytes, okPred, Except.map, FVal.toValue, FloatFmt.bytes]
  · by_cases hk : -8 ≤ σ * (m - M) <;>
    simp [RunOkV, itMicro, Item.out, Item.upd, Item.vals, Item.one, opndVal, h59, h55,
      setpE_ne_fn, subE_fx (readEReal_ff' M), mulE_sx hσ, ex2E_f, setpE_ge_f, hk,
      Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes]

/-- The registers the value points read first. -/
def domMicro : List Nat := [5509, 7255, 7133, 5177]

theorem micro_runOk : runOk sAtT 6877 domMicro itMicro = true := by decide +kernel

/-- **The plain round's value points are a strict run** (pcs 6877 to 6887). -/
theorem micro_stepsS {L : Launch} {g : Nat} (V : Nat → Value)
    (h59 : V5.Cert.NegInfOrF32 (V 5509)) (h55 : V5.Cert.NegInfOrF32 (V 7255)) {σ : ℝ}
    (hσ : readEReal .f32 (V 7133) = some (.ok (σ : EReal))) (h0 : 0 < σ)
    (h77 : ∃ x, V 5177 = .bits 32 x) :
    StepsToS L g 6877 6887 domMicro V (runDom domMicro itMicro) (runW itMicro)
      (runV V itMicro) := by
  obtain ⟨x, hx⟩ := h77
  have hq : runReq V itMicro = true := by
    simp [runReq, itMicro, Item.req, Item.upd, Item.vals, Function.update, isPred, isRegOrF32,
      isBits, hx, fcmpBase]
  exact run_stepsS (fun _ _ h => sAtT_kernel h) itMicro 6877 domMicro V micro_runOk rfl hq
    (runFn_of_noFn _ _ rfl) (micro_ok V h59 h55 hσ h0)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

/-! ## Local frames: `sub` and `acc` along typed runs -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.V5 PTX.V5.Core

theorem lg2_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.lg2.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.lg2] at h
  cases ho : Assumptions.lg2Operands op with
  | none => simp [ho] at h
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [ho, bind, Option.bind] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .f32 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead] at h
          split at h
          · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at h
            subst h
            cases op with
            | float f =>
              simp only [Assumptions.lg2Operands] at ho
              cases hop : f.op <;> simp only [hop] at ho
              all_goals try cases ho
              cases hds : f.dsts with
              | nil => simp [hds] at ho
              | cons d0 ds =>
                cases d0 <;> cases ds <;> simp only [hds] at ho
                all_goals try cases ho
                cases hss : f.srcs with
                | nil => simp [hss] at ho
                | cons s0 ss =>
                  cases s0 <;> cases ss <;> simp only [hss] at ho
                  all_goals try cases ho
                  split at ho
                  · simp only [Option.some.injEq, Prod.mk.injEq] at ho
                    rcases ho with ⟨rfl, rfl⟩
                    refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                    exact Function.update_of_ne (fun he => hr' (by
                      subst he; simp [PTX.Proof.writesRegs, hds])) _ _
                  · cases ho
            | _ => simp [Assumptions.lg2Operands] at ho
          · cases h

theorem bf16Convert_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (h : Assumptions.bf16Convert.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  simp only [Assumptions.bf16Convert] at h
  cases hw : Assumptions.biasWidenOperands op with
  | some p =>
    rcases p with ⟨d, a⟩
    simp only [hw] at h
    split at h
    · cases h
    · cases hr : Assumption.readFinite t .bf16 a with
      | none => simp [hr, Assumption.bindRead] at h
      | some ev =>
        cases ev with
        | error f => simp [hr, Assumption.bindRead] at h
        | ok x =>
          simp only [hr, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
            Except.ok.injEq] at h
          subst h
          cases op with
          | cvt c =>
            simp only [Assumptions.biasWidenOperands] at hw
            split at hw
            · split at hw
              · simp only [Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨rfl, rfl⟩
                refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                exact Function.update_of_ne (fun he => hr' (by
                  subst he; simp [PTX.Proof.writesRegs])) _ _
              · cases hw
            · cases hw
          | _ => simp [Assumptions.biasWidenOperands] at hw
  | none =>
    simp only [hw] at h
    cases hp : Assumptions.probPackOperands op with
    | none => simp [hp, bind, Option.bind] at h
    | some p =>
      rcases p with ⟨d, a, b⟩
      simp only [hp, bind, Option.bind] at h
      split at h
      · cases h
      · cases hra : Assumption.readFinite t .f32 a with
        | none => simp [hra, Assumption.bindRead] at h
        | some eva =>
          cases eva with
          | error f => simp [hra, Assumption.bindRead] at h
          | ok x =>
            cases hrb : Assumption.readFinite t .f32 b with
            | none => simp [hra, hrb, Assumption.bindRead] at h
            | some evb =>
              cases evb with
              | error f => simp [hra, hrb, Assumption.bindRead] at h
              | ok y =>
                simp only [hra, hrb, Assumption.bindRead, pure, Except.pure, Option.some.injEq,
                  Except.ok.injEq] at h
                subst h
                cases op with
                | cvt c =>
                  simp only [Assumptions.probPackOperands] at hp
                  split at hp
                  · split at hp
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨rfl, rfl, rfl⟩
                      refine ⟨.inl rfl, rfl, rfl, rfl, fun r hr' => ?_⟩
                      exact Function.update_of_ne (fun he => hr' (by
                        subst he; simp [PTX.Proof.writesRegs])) _ _
                    · cases hp
                  · cases hp
                | _ => simp [Assumptions.probPackOperands] at hp

theorem rulesFrame_all : PTX.Proof.RulesFrame Assumptions.all := by
  intro a ha L g t op t' hr
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl
  · exact PTX.Proof.idealReal_frame hr
  · exact PTX.Proof.approxExact_frame hr
  · exact lg2_frame hr
  · exact bf16Convert_frame hr
  · simp [Assumptions.swExp2, Assumption.segmentExact] at hr
  · simp [Assumptions.pollAgree, Assumption.pollAgreeAt] at hr
  · simp [Assumptions.commitOrder, Assumption.commitOrderAt] at hr
  · simp [Assumptions.tcLdDataflow, Assumption.tcLdDataflowAt] at hr
  · simp [Assumptions.delayedTmem] at hr
  · simp [Assumptions.inputReadOnly] at hr

theorem segFreePc_of {pc : Nat} (hs : pc ∉ Assumptions.swExp2Sites) :
    SegFreePc Assumptions.all pc := by
  intro a ha L g t hpc
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [Assumptions.swExp2, Assumption.segmentExact, hpc, hs]

/-- **A local step off the software `exp2` sites keeps a clean sub-step and accumulator.** -/
theorem tau_subAcc {L : Launch} {g : Nat} {t u : TState} (hs : t.pc ∉ Assumptions.swExp2Sites)
    (h0 : t.sub = 0) (ha : t.acc = []) (h : Tau kernel Assumptions.all L g t u) :
    u.sub = 0 ∧ u.acc = [] := by
  unfold Tau out at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
      · split at h
        · split at h
          · cases h
            rename_i hex
            have hf := PTX.Proof.execLocalA_frame rulesFrame_all hex (segFreePc_of hs)
            exact ⟨hf.sub.trans h0, hf.acc.trans ha⟩
          · cases h
        · cases h

/-- **A run off the software `exp2` sites keeps a clean sub-step and accumulator.** -/
theorem run_subAcc {L : Launch} {g : Nat} {lo hi : Nat}
    (hs : ∀ pc, lo ≤ pc → pc < hi → pc ∉ Assumptions.swExp2Sites) :
    ∀ (n : Nat) {t u : TState}, lo ≤ t.pc → t.pc + n ≤ hi → t.sub = 0 → t.acc = [] →
      (∀ k v, k ≤ n → run kernel Assumptions.all L g k t = some v → v.pc = t.pc + k) →
      run kernel Assumptions.all L g n t = some u → u.sub = 0 ∧ u.acc = []
  | 0, t, u, _, _, h0, ha, _, h => by
    simp only [run, Option.some.injEq] at h; subst h; exact ⟨h0, ha⟩
  | n + 1, t, u, hlo, hhi, h0, ha, hpcs, h => by
    simp only [run] at h
    cases hst : tauStep kernel Assumptions.all L g t with
    | none => simp [hst] at h
    | some v =>
      simp only [hst, Option.bind_some] at h
      have htau := (tauStep_iff (K := kernel) (A := Assumptions.all) (L := L) (g := g)).mp hst
      obtain ⟨hv0, hva⟩ := tau_subAcc (hs t.pc hlo (by omega)) h0 ha htau
      have hvpc : v.pc = t.pc + 1 := hpcs 1 v (by omega) (by simp [run, hst])
      exact run_subAcc hs n (by omega) (by omega) hv0 hva (fun k w hk hw => by
        have := hpcs (k + 1) w (by omega) (by simp [run, hst, hw])
        omega) h

/-- The prefixes of a rule-free typed block's run advance one pc per step. -/
theorem block_run_pc {L : Launch} {g s e : Nat} {envIn envOut : List (Nat × V5.Cert.VTag)}
    (block : V5.Step.TypedBlock kernel Assumptions.all L g s e envIn envOut)
    (hr : block.rules = []) {t : TState} (hpc : t.pc = s) (hf : t.fault = none)
    (ht : V5.Cert.EnvTyped envIn t)
    (hInv : ∀ n u, n < block.path.length → run kernel Assumptions.all L g n t = some u →
      block.siteInv u) :
    ∀ k v, k ≤ block.path.length → run kernel Assumptions.all L g k t = some v → v.pc = s + k := by
  intro k v hk hv
  have hchk : V5.Cert.checkTypedIdealGoWith block.ideal block.approx s envIn block.writes
      block.path envOut block.rules block.decline = true := by
    have hstart := block.start
    have h := block.accept
    cases hp : block.path with
    | nil => simpa [hp, V5.Cert.checkTypedIdealPathWith, V5.Cert.checkTypedIdealGoWith] using h
    | cons q rest =>
      obtain ⟨pc, ins⟩ := q
      have he : pc = s := by simpa [hp] using hstart
      simpa [hp, he, V5.Cert.checkTypedIdealPathWith] using h
  have hcT : V5.Cert.checkCodeTable kernel (block.path.take k) := by
    have hc := block.code
    unfold V5.Cert.checkCodeTable at hc ⊢
    have := congrArg (List.take k) hc
    simpa [List.map_take] using this
  obtain ⟨t', hr', hpc', -, -, -⟩ := V5.Cert.runPath_typedIdealGo_rules_sound (K := kernel)
    (A := Assumptions.all) (L := L) (g := g) (siteInv := block.siteInv) (envOut := []) hcT
    (V5.Step.check_take k hchk)
    (fun p ins rule hm hl => block.ruleSound p ins rule (List.mem_of_mem_take hm) hl)
    (fun p ins hm hl => block.opSound p ins (List.mem_of_mem_take hm) hl)
    (fun m u hm hu => hInv m u (by rw [List.length_take] at hm; omega) hu) hpc hf ht
  have hl : (block.path.take k).length = k := by simp; omega
  rw [hl, hv] at hr'
  cases hr'
  rw [hpc', hr]
  simp [hl]

/-- **A rule-free typed block off the software `exp2` sites keeps a clean sub-step and
accumulator.** -/
theorem block_subAcc {L : Launch} {g s e : Nat} {envIn envOut : List (Nat × V5.Cert.VTag)}
    (block : V5.Step.TypedBlock kernel Assumptions.all L g s e envIn envOut)
    (hr : block.rules = [])
    (hsw : ∀ k, k < block.path.length → s + k ∉ Assumptions.swExp2Sites) {t u : TState}
    (hpc : t.pc = s) (hf : t.fault = none) (ht : V5.Cert.EnvTyped envIn t)
    (hInv : ∀ n u, n < block.path.length → run kernel Assumptions.all L g n t = some u →
      block.siteInv u)
    (h0 : t.sub = 0) (ha : t.acc = [])
    (hu : run kernel Assumptions.all L g block.path.length t = some u) :
    u.sub = 0 ∧ u.acc = [] :=
  run_subAcc (lo := s) (hi := s + block.path.length)
    (fun pc h1 h2 => by have := hsw (pc - s) (by omega); rwa [Nat.add_sub_cancel' h1] at this)
    block.path.length (by omega) (by omega) h0 ha
    (fun k v hk hv => by rw [block_run_pc block hr hpc hf ht hInv k v hk hv, hpc]) hu


open PTX.V5.Cert PTX.V5.Step PTX.Assumption

variable {L : Launch} {g : Nat}

/-! ## The plain round's maximum stretch -/

/-- The score pairs of a plain round's loads 0 to 2. -/
def pairsP : List Nat := [8690, 8689, 8688, 8687] ++ (List.range 44).map (7431 + ·)

/-- The tags at pc 6731 (`sldw 3`'s successor): the score pairs and the fourth load's scores,
the running maximum (a real or `-∞`) and the integer words. -/
def envPA : List (Nat × VTag) :=
  pairsP.map (·, .floatPair .f32) ++ (List.range 32).map (5284 + ·, .float .f32) ++
  [(7255, .floatOrNegInf), (7133, .bits 32), (5177, .bits 32), (5176, .bits 32),
   (2535, .bits 32)]

/-- The registers the stretch writes. -/
def writesPA : List Nat :=
  ((List.range 146).filterMap fun i => sAtT (6731 + i)).flatMap fun ins =>
    PTX.Proof.writesRegs ins.op

theorem acceptPA : checkTypedIdealPathWith idealT approxT envPA (pathOf 6731 146) writesPA
    [(5509, .floatOrNegInf)] [] idealT = true := by decide +kernel

theorem sitesPA : ∀ p ∈ (List.range 146).map (6731 + ·), p ∉ Assumptions.swExp2Sites ∧
    Assumptions.lg2Sites.contains p = false ∧ Assumptions.biasWidenSites.contains p = false ∧
    Assumptions.probPackSites.contains p = false := by
  simp only [List.forall_mem_map, List.mem_range]
  decide +kernel

/-- **The plain round's maximum stretch is a strict typed run**: from pc 6731 with the tags of
`envPA` it reaches pc 6877 without fault, holding a real or `-∞` in `%r6196`'s source 5509. -/
def blockPA : TypedBlock kernel Assumptions.all L g 6731 6877 envPA [(5509, .floatOrNegInf)] where
  path := pathOf 6731 146
  writes := writesPA
  ideal := idealT
  approx := approxT
  decline := idealT
  code := code_pathOf 6731 146
  start := .inl (by decide +kernel)
  finish := by decide +kernel
  accept := acceptPA
  ruleSound := fun _ _ _ _ h => by simp at h
  opSound := fun p ins hm _ s hs => by
    obtain ⟨-, h1, h2⟩ := mem_pathOf hm
    obtain ⟨a, b, c, d⟩ := sitesPA p (List.mem_map.mpr ⟨p - 6731, List.mem_range.mpr (by omega),
      by omega⟩)
    exact typedOpRules (hs ▸ a) (hs ▸ b) (hs ▸ c) (hs ▸ d) ins.op


/-- The plain round's maximum stretch writes none of the running maximum, the scale word and the
row word. -/
theorem writesPA_keep : (writesPA.contains 7255 || writesPA.contains 7133 ||
    writesPA.contains 5177 || writesPA.contains 5176 || writesPA.contains 2535) = false := by
  decide +kernel

/-- The tags of the address stretch after the value points (pcs 6887 to 6890). -/
def envPQ : List (Nat × VTag) := [(5176, .bits 32), (5515, .bits 32), (2535, .bits 32)]

theorem acceptPQ : checkTypedIdealPathWith idealT approxT envPQ (pathOf 6887 3)
    [5516, 5517, 5518] [(5518, .bits 32)] [] idealT = true := by decide +kernel

theorem sitesPQ : ∀ p ∈ (List.range 3).map (6887 + ·), p ∉ Assumptions.swExp2Sites ∧
    Assumptions.lg2Sites.contains p = false ∧ Assumptions.biasWidenSites.contains p = false ∧
    Assumptions.probPackSites.contains p = false := by
  simp only [List.forall_mem_map, List.mem_range]
  decide +kernel

/-- The statistics store's address stretch of a plain round (pcs 6887 to 6890). -/
def blockPQ : TypedBlock kernel Assumptions.all L g 6887 6890 envPQ [(5518, .bits 32)] where
  path := pathOf 6887 3
  writes := [5516, 5517, 5518]
  ideal := idealT
  approx := approxT
  decline := idealT
  code := code_pathOf 6887 3
  start := .inl (by decide +kernel)
  finish := by decide +kernel
  accept := acceptPQ
  ruleSound := fun _ _ _ _ h => by simp at h
  opSound := fun p ins hm _ s hs => by
    obtain ⟨-, h1, h2⟩ := mem_pathOf hm
    obtain ⟨a, b, c, d⟩ := sitesPQ p (List.mem_map.mpr ⟨p - 6887, List.mem_range.mpr (by omega),
      by omega⟩)
    exact typedOpRules (hs ▸ a) (hs ▸ b) (hs ▸ c) (hs ▸ d) ins.op

theorem swPA : ∀ k, k < 146 → 6731 + k ∉ Assumptions.swExp2Sites := by
  intro k hk
  exact (sitesPA (6731 + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1

theorem swPQ : ∀ k, k < 3 → 6887 + k ∉ Assumptions.swExp2Sites := by
  intro k hk
  exact (sitesPQ (6887 + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1

theorem pathOf_length_PA : (pathOf 6731 146).length = 146 := by decide +kernel
theorem pathOf_length_PQ : (pathOf 6887 3).length = 3 := by decide +kernel

private theorem lookup_tag {env : List (Nat × VTag)} {t : TState} (h : EnvTyped env t) {r : Nat}
    {tg : VTag} (hl : env.lookup r = some tg) : ∃ v, t.regs r = some v ∧ tg.sat v := h r tg hl

theorem envTyped_cons {r : Nat} {tg : VTag} {env : List (Nat × VTag)} {t : TState}
    (h1 : ∃ v, t.regs r = some v ∧ tg.sat v) (h2 : EnvTyped env t) :
    EnvTyped ((r, tg) :: env) t := by
  intro r' tg' hl
  simp only [List.lookup] at hl
  split at hl
  · rename_i hb
    cases hl
    have : r' = r := by simpa using hb
    subst this
    exact h1
  · exact h2 _ _ hl

/-- **The plain round's statistics crossing is strict** (pcs 6731 to 6890, after `sldw 3`):
from the tags of `envPA` and a positive scale word in `%r7133`, the local run reaches the
statistics store at pc 6890 without fault, with a clean sub-step and a 32-bit address word in
`%r5518`. -/
theorem plain_stat_lands {t : TState} (hpc : t.pc = 6731) (hf : t.fault = none)
    (h0 : t.sub = 0) (ha : t.acc = []) (ht : EnvTyped envPA t) {w : Value} {σ : ℝ}
    (hw : t.regs 7133 = some w) (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (hσ0 : 0 < σ) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.pc = 6890 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧ EnvTyped [(5518, .bits 32)] t' := by
  -- the maximum stretch
  obtain ⟨t1, hr1, hp1, hf1, ht1, hfr1⟩ :=
    (blockPA (L := L) (g := g)).sound hpc hf ht (fun _ _ _ _ => trivial)
  obtain ⟨h01, ha1⟩ := block_subAcc (blockPA (L := L) (g := g)) rfl
    (fun k hk => swPA k (by simpa [blockPA, pathOf_length_PA] using hk)) hpc hf ht
    (fun _ _ _ _ => trivial) h0 ha hr1
  have hk := writesPA_keep
  simp only [Bool.or_eq_false_iff] at hk
  obtain ⟨⟨⟨⟨k55, k33⟩, k77⟩, k76⟩, k35⟩ := hk
  have fr : ∀ r, writesPA.contains r = false → t1.regs r = t.regs r := fun r hr =>
    hfr1 r (by simpa [blockPA] using hr)
  obtain ⟨v59, h59, s59⟩ := lookup_tag ht1 (r := 5509) (tg := .floatOrNegInf) (by decide)
  obtain ⟨v55, h55, s55⟩ := lookup_tag ht (r := 7255) (tg := .floatOrNegInf) (by decide +kernel)
  obtain ⟨v77, h77, x77, s77⟩ := lookup_tag ht (r := 5177) (tg := .bits 32) (by decide +kernel)
  -- the value points
  let V : Nat → Value := fun r => (t1.regs r).getD (.bits 32 0)
  have hV : ∀ r v, t1.regs r = some v → V r = v := fun r v h => by simp [V, h]
  have hdom : ∀ r ∈ domMicro, t1.regs r = some (V r) := by
    intro r hr
    simp only [domMicro, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [h59, hV _ _ h59]
    · rw [fr _ k55, h55, hV _ _ ((fr _ k55).trans h55)]
    · rw [fr _ k33, hw, hV _ _ ((fr _ k33).trans hw)]
    · rw [fr _ k77, h77, hV _ _ ((fr _ k77).trans h77)]
  obtain ⟨t2, hr2, hp2, h02, ha2, hf2, hfr2, hv2⟩ := micro_stepsS (L := L) (g := g) V
    (by rw [hV _ _ h59]; exact s59) (by rw [hV _ _ ((fr _ k55).trans h55)]; exact s55)
    (by rw [hV _ _ ((fr _ k33).trans hw)]; exact hσ) hσ0
    ⟨x77, by rw [hV _ _ ((fr _ k77).trans h77)]; exact s77⟩
    t1 hp1 h01 ha1 hf1 hdom
  -- the address stretch
  have hw2 : (runW itMicro).contains 5176 = false ∧ (runW itMicro).contains 2535 = false := by
    decide +kernel
  have g76 : t2.regs 5176 = t.regs 5176 :=
    (hfr2 5176 (by simpa using hw2.1)).trans (fr _ k76)
  have g35 : t2.regs 2535 = t.regs 2535 :=
    (hfr2 2535 (by simpa using hw2.2)).trans (fr _ k35)
  have g15 : t2.regs 5515 = some (runV V itMicro 5515) := hv2 5515 (by decide +kernel)
  have hin : EnvTyped envPQ t2 :=
    envTyped_cons (by rw [g76]; exact lookup_tag ht (by decide +kernel))
      (envTyped_cons ⟨_, g15, by simp [runV, itMicro, Item.upd, Item.vals, Function.update,
        VTag.sat]⟩
        (envTyped_cons (by rw [g35]; exact lookup_tag ht (by decide +kernel))
          (fun _ _ h => by cases h)))
  obtain ⟨t3, hr3, hp3, hf3, ht3, -⟩ :=
    (blockPQ (L := L) (g := g)).sound hp2 hf2 hin (fun _ _ _ _ => trivial)
  obtain ⟨h03, ha3⟩ := block_subAcc (blockPQ (L := L) (g := g)) rfl
    (fun k hk => swPQ k (by simpa [blockPQ, pathOf_length_PQ] using hk)) hp2 hf2 hin
    (fun _ _ _ _ => trivial) h02 ha2 hr3
  exact ⟨t3, (run_rtg hr1).trans (hr2.trans (run_rtg hr3)), hp3, hf3, h03, ha3, ht3⟩

end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

/-! # Strict steps of the plain round -/

/-! # The plain round's statistics store, strictly (`stat true`, pc 6890) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Proof PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

noncomputable section

variable {L : Launch} {g : Nat}

/-- The address stretch before the statistics store (pcs 6887 to 6889). -/
def itAddr : List Item :=
  [.ibin .or .b 5516 (.reg 5176) (.reg 5515), .ibin .shl .b 5517 (.reg 5516) (.imm 2),
   .ibin .add .s 5518 (.reg 2535) (.reg 5517)]

def domAddr : List Nat := [5176, 5515, 2535]

theorem addr_runOk : runOk sAtT 6887 domAddr itAddr = true := by decide +kernel

/-- **The address stretch is a strict run.** -/
theorem addr_stepsS (V : Nat → Value) (h76 : ∃ x, V 5176 = .bits 32 x)
    (h15 : ∃ x, V 5515 = .bits 32 x) (h35 : ∃ x, V 2535 = .bits 32 x) :
    StepsToS L g 6887 6890 domAddr V (runDom domAddr itAddr) (runW itAddr)
      (runV V itAddr) := by
  obtain ⟨a, ha⟩ := h76
  obtain ⟨b, hb⟩ := h15
  obtain ⟨c, hc⟩ := h35
  have hq : runReq V itAddr = true := by
    simp [runReq, itAddr, Item.req, Item.upd, Item.vals, Function.update, bitsOpnd, isBits,
      ha, hb, hc, ibinOp]
    decide
  have hv : RunOkV V itAddr := by
    simp [RunOkV, itAddr, Item.out]
  exact run_stepsS (fun _ _ h => sAtT_kernel h) itAddr 6887 domAddr V addr_runOk rfl hq
    (runFn_of_noFn _ _ rfl) hv

/-- Truncation to 32 bits. -/
theorem tr32 (y : BitVec 64) : (truncBits 32 y).toNat = y.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

/-- The address word is a multiple of four when the base is. -/
theorem addr_al (V : Nat → Value) {sb : Nat} (h35 : V 2535 = b32 sb) (hsb : sb % 4 = 0) :
    ∃ x, runV V itAddr 5518 = .bits 32 x ∧ x.toNat % 4 = 0 ∧
      x.toNat < 2 ^ 32 := by
  refine ⟨_, rfl, ?_⟩
  simp [Item.upd, Item.vals, Function.update, opBits, bitsOf, ibinVal, h35, b32, tr32,
    BitVec.toNat_shiftLeft]
  omega

/-- The statistics store at 6890 (`st.shared.b32 [%r5518 + 368], %r1492`). -/
def ins6890 : Instr := Cert.Shard5.instr_store_13

theorem code6890 : kernel.code[6890]? = some ins6890 := Cert.Shard5.code_store_13

/-- **The statistics store fires no undefined behaviour** at a state whose address word is a
multiple of four and whose stored register holds a four-byte value. -/
theorem site6890 {t : TState} (hsub : t.sub = 0) {x : BitVec 64}
    (h18 : t.regs 5518 = some (.bits 32 x)) (hal : x.toNat % 4 = 0)
    {v : Value} (h92 : t.regs 1492 = some v) (hv : v.bytes = 4) :
    ∀ f, eventTmpl Assumptions.all L g t ins6890.op ≠ .ub f := by
  have hd : effAddr L g t .shared 5518 368 = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 368)).toNat⟩ := by
    simp [effAddr, sharedEffAddr, readReg, h18, readBits, bind, Except.bind, pure,
      Except.pure]
  have hal' : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 368)).toNat % 4 = 0 := by
    simp only [tr32, BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    omega
  have h := tmpl_store_shared_1 (A := Assumptions.all) (L := L) (g := g) (t := t)
    (pc := 6890) (K := kernel) (ins := ins6890) (gd := none) code6890 code6890
    (hd := hd) (hal := by rw [show (DType.int IType.b 32).width / 8 = 4 from rfl]; exact hal')
    (hsub := hsub)
    (hv := by simp [readValue, readReg, h92]; rfl)
    (hsv := storeValue_of_bytes (by rw [hv]; rfl))
  intro f hf
  rw [h] at hf
  cases hf

/-- The stored factor word has four bytes. -/
theorem micro_1492 (V : Nat → Value) (h59 : V5.Cert.NegInfOrF32 (V 5509))
    (h55 : V5.Cert.NegInfOrF32 (V 7255)) {σ : ℝ}
    (hσ : readEReal .f32 (V 7133) = some (.ok (σ : EReal))) (h0 : 0 < σ) :
    (runV V itMicro 1492).bytes = 4 := by
  have hb0 := readEReal_b0'
  rcases h59 with h59 | ⟨M, h59⟩ <;> rcases h55 with h55 | ⟨m, h55⟩
  · simp [runV, itMicro, Item.upd, Item.vals, opndVal, h59, h55,
      setpE_ne_nn, subE_nx hb0, mulE_sn hσ h0, ex2E_n, setpE_ge_n _ readEReal_m8',
      Function.update, Value.bytes, okPred, FVal.toValue, FloatFmt.bytes]
  · by_cases hk : -8 ≤ σ * m <;>
    simp [runV, itMicro, Item.upd, Item.vals, opndVal, h59, h55,
      setpE_ne_nn, subE_fx hb0, mulE_sx hσ, ex2E_f, setpE_ge_f, hk,
      Function.update, Value.bytes, okPred, FloatFmt.bytes]
  · simp [runV, itMicro, Item.upd, Item.vals, opndVal, h59, h55,
      setpE_ne_fn, subE_nx (readEReal_ff' M), mulE_sn hσ h0, ex2E_n, setpE_ge_n _ readEReal_m8',
      Function.update, Value.bytes, okPred, FVal.toValue, FloatFmt.bytes]
  · by_cases hk : -8 ≤ σ * (m - M) <;>
    simp [runV, itMicro, Item.upd, Item.vals, opndVal, h59, h55,
      setpE_ne_fn, subE_fx (readEReal_ff' M), mulE_sx hσ, ex2E_f, setpE_ge_f, hk,
      Function.update, Value.bytes, okPred, FloatFmt.bytes]

/-- **The plain round's crossing from `sldw 3` to its statistics store, with the store's
operands**: from pc 6731 the lane reaches pc 6890 strictly, holding a four-aligned address word
and a four-byte factor word. -/
theorem plain_stat_cross {t : TState} (hpc : t.pc = 6731) (hf : t.fault = none)
    (h0 : t.sub = 0) (ha : t.acc = []) (ht : EnvTyped envPA t) {w : Value} {σ : ℝ}
    (hw : t.regs 7133 = some w) (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (hσ0 : 0 < σ)
    {sb : Nat} (h35 : t.regs 2535 = some (b32 sb)) (hsb : sb % 4 = 0) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧ t'.pc = 6890 ∧
      t'.fault = none ∧ t'.sub = 0 ∧
      (∃ x, t'.regs 5518 = some (.bits 32 x) ∧ x.toNat % 4 = 0) ∧
      ∃ v, t'.regs 1492 = some v ∧ v.bytes = 4 := by
  obtain ⟨t1, hr1, hp1, hf1, ht1, hfr1⟩ :=
    (blockPA (L := L) (g := g)).sound hpc hf ht (fun _ _ _ _ => trivial)
  obtain ⟨h01, ha1⟩ := block_subAcc (blockPA (L := L) (g := g)) rfl
    (fun k hk => swPA k (by simpa [blockPA, pathOf_length_PA] using hk)) hpc hf ht
    (fun _ _ _ _ => trivial) h0 ha hr1
  have hk := writesPA_keep
  simp only [Bool.or_eq_false_iff] at hk
  obtain ⟨⟨⟨⟨k55, k33⟩, k77⟩, k76⟩, k35⟩ := hk
  have fr : ∀ r, writesPA.contains r = false → t1.regs r = t.regs r := fun r hr =>
    hfr1 r (by simpa [blockPA] using hr)
  obtain ⟨v59, h59, s59⟩ := lookup_tag ht1 (r := 5509) (tg := .floatOrNegInf) (by decide)
  obtain ⟨v55, h55, s55⟩ := lookup_tag ht (r := 7255) (tg := .floatOrNegInf) (by decide +kernel)
  obtain ⟨v77, h77, x77, s77⟩ := lookup_tag ht (r := 5177) (tg := .bits 32) (by decide +kernel)
  let V : Nat → Value := fun r => (t1.regs r).getD (.bits 32 0)
  have hV : ∀ r v, t1.regs r = some v → V r = v := fun r v h => by simp [V, h]
  have hdom : ∀ r ∈ domMicro, t1.regs r = some (V r) := by
    intro r hr
    simp only [domMicro, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [h59, hV _ _ h59]
    · rw [fr _ k55, h55, hV _ _ ((fr _ k55).trans h55)]
    · rw [fr _ k33, hw, hV _ _ ((fr _ k33).trans hw)]
    · rw [fr _ k77, h77, hV _ _ ((fr _ k77).trans h77)]
  have e59 : V5.Cert.NegInfOrF32 (V 5509) := by rw [hV _ _ h59]; exact s59
  have e55 : V5.Cert.NegInfOrF32 (V 7255) := by
    rw [hV _ _ ((fr _ k55).trans h55)]; exact s55
  have eσ : readEReal .f32 (V 7133) = some (.ok (σ : EReal)) := by
    rw [hV _ _ ((fr _ k33).trans hw)]; exact hσ
  obtain ⟨t2, hr2, hp2, h02, ha2, hf2, hfr2, hv2⟩ := micro_stepsS (L := L) (g := g) V
    e59 e55 eσ hσ0 ⟨x77, by rw [hV _ _ ((fr _ k77).trans h77)]; exact s77⟩
    t1 hp1 h01 ha1 hf1 hdom
  have hw2 : (runW itMicro).contains 5176 = false ∧ (runW itMicro).contains 2535 = false := by
    decide +kernel
  have g76 : t2.regs 5176 = t.regs 5176 :=
    (hfr2 5176 (by simpa using hw2.1)).trans (fr _ k76)
  have g35 : t2.regs 2535 = some (b32 sb) :=
    (hfr2 2535 (by simpa using hw2.2)).trans ((fr _ k35).trans h35)
  have g15 : t2.regs 5515 = some (runV V itMicro 5515) := hv2 5515 (by decide +kernel)
  have g92 : t2.regs 1492 = some (runV V itMicro 1492) := hv2 1492 (by decide +kernel)
  obtain ⟨v76, h76, x76, s76⟩ := lookup_tag ht (r := 5176) (tg := .bits 32) (by decide +kernel)
  let V2 : Nat → Value := fun r => (t2.regs r).getD (.bits 32 0)
  have hV2 : ∀ r v, t2.regs r = some v → V2 r = v := fun r v h => by simp [V2, h]
  have b15 : ∃ x, runV V itMicro 5515 = .bits 32 x := by
    simp [runV, itMicro, Item.upd, Item.vals, Function.update]
  have hdom2 : ∀ r ∈ domAddr, t2.regs r = some (V2 r) := by
    intro r hr
    simp only [domAddr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [g76, h76, hV2 _ _ (g76.trans h76)]
    · rw [g15, hV2 _ _ g15]
    · rw [g35, hV2 _ _ g35]
  obtain ⟨t3, hr3, hp3, h03, -, hf3, hfr3, hv3⟩ := addr_stepsS (L := L) (g := g) V2
    ⟨x76, by rw [hV2 _ _ (g76.trans h76)]; exact s76⟩
    (by rw [hV2 _ _ g15]; exact b15) ⟨_, by rw [hV2 _ _ g35]; rfl⟩
    t2 hp2 h02 ha2 hf2 hdom2
  obtain ⟨x, hx, hal⟩ := addr_al V2 (hV2 _ _ g35) hsb
  refine ⟨t3, (run_rtg hr1).trans (hr2.trans hr3), hp3, hf3, h03,
    ⟨x, by rw [hv3 5518 (by decide +kernel), hx], hal.1⟩, runV V itMicro 1492, ?_,
    micro_1492 V e59 e55 eσ hσ0⟩
  rw [hfr3 1492 (by decide +kernel), g92]

/-- **The crossing from `sldw 3` is not dead**: the lane reaches the statistics store, which fires
no undefined behaviour. -/
theorem plain_stat_notDead {t : TState} (hpc : t.pc = 6731) (hf : t.fault = none)
    (h0 : t.sub = 0) (ha : t.acc = []) (ht : EnvTyped envPA t) {w : Value} {σ : ℝ}
    (hw : t.regs 7133 = some w) (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (hσ0 : 0 < σ)
    {sb : Nat} (h35 : t.regs 2535 = some (b32 sb)) (hsb : sb % 4 = 0) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t := by
  obtain ⟨t', hr, hp, hf', h0', ⟨x, hx, hal⟩, v, hv, hb⟩ :=
    plain_stat_cross (L := L) (g := g) hpc hf h0 ha ht hw hσ hσ0 h35 hsb
  exact V5.Step.notDead_of_stop hr (out_event hf' (by rw [hp]; exact code6890) rfl rfl)
    (site6890 h0' hx hal hv hb)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

/-! ## The strict step of `sldw 3` -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

/-- The fourth plain score load (`tcgen05.ld … 32x32b.x32`, pc 6730). -/
def ins6730 : Instr := Cert.Shard5.instr_tc_38

theorem code6730 : kernel.code[6730]? = some ins6730 := Cert.Shard5.code_tc_38

/-- A typed environment from its entries. -/
theorem envTyped_of {env : List (Nat × VTag)} {t : TState}
    (h : ∀ x ∈ env, ∃ v, t.regs x.1 = some v ∧ x.2.sat v) : EnvTyped env t := by
  intro r tg hl
  induction env with
  | nil => simp at hl
  | cons x env ih =>
    simp only [List.lookup] at hl
    split at hl
    · rename_i hb
      simp only [Option.some.injEq] at hl
      subst hl
      obtain ⟨v, hv, hs⟩ := h x (by simp)
      have hxr : x.1 = r := by
        have := hb; simp only [beq_iff_eq] at this; exact this.symm
      exact ⟨v, hxr ▸ hv, hs⟩
    · exact ih (fun y hy => h y (by simp [hy])) hl

theorem pairsP_ok : ∀ r ∈ pairsP, (List.finRange 3).any fun c =>
    (List.finRange 16).any fun j => rScorePair .plain ⟨c.val, by omega⟩ j == r := by
  decide +kernel

theorem loaded3 : ∀ i : Fin 32, rLoaded 3 i = 5284 + i.val := by decide +kernel

theorem regs_plain : dstAt 6658 = 7133 ∧ dstAt 6662 = 5176 ∧ dstAt 6663 = 5177 ∧
    dstAt 25 = 2535 := by decide +kernel

/-- **The strict step of `sldw 3`** (the fourth plain load's wait): from a concrete state of the
site the lane crosses the round's maximum, value points and address stretch to its statistics
store, which fires no undefined behaviour. Premises: the running maximum is a real or `-∞`, and
the scale word reads as a positive real. -/
theorem stepFor_sldw3 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {v : V} (hm : NegInfOrF32 v.m) {σ : ℝ}
    (hσ : readEReal .f32 (w32 (paramW p.scaleLog2Bits)) = some (.ok (σ : EReal)))
    (hσ0 : 0 < σ) (e : Event) :
    (warpCode p L g).StepFor ⟨.sldw 3, v, 1, []⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, hsub, hacc, hst, hsr⟩, ⟨hd0, htr⟩⟩ := hat
  have hpc' : t.pc = 6730 := hpc
  have hc' : kernel.code[(warpCode p L g).pc ⟨.sldw 3, v, 1, []⟩]? = some ins6730 := code6730
  obtain ⟨-, hu⟩ := V5.site_tc_ld_wait1 (A := Assumptions.all) (L := L) (g := g) (t := t)
    (e := e) (o := some u) hc hc' (by rw [hpc']; decide +kernel) hsub hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hld, hpre, -⟩ := hd0
  obtain ⟨-, h62, h63, -, -, -, -, -, -, -, h58, -⟩ := hsr.2.2.2
  obtain ⟨-, -, -, -, h25, -⟩ := hst
  have h55 : t.regs 7255 = some v.m := htr 7255 (by show 7255 ∈ trk (.sldw 3); decide)
  obtain ⟨e58, e62, e63, e25⟩ := regs_plain
  rw [e58] at h58; rw [e62] at h62; rw [e63] at h63; rw [e25] at h25
  have hsb : L.sharedBase % 4 = 0 := by have := hp.shared.1; omega
  refine plain_stat_notDead (L := L) (g := g) (by simp [PTX.next, hpc']) hft rfl
    (by simp only [PTX.next]; exact hacc) ?_ h58 hσ hσ0 h25 hsb
  apply envTyped_of
  intro x hx
  simp only [envPA, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with (⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩) | hx
  · have := pairsP_ok r hr
    simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at this
    obtain ⟨c, j, rfl⟩ := this
    exact ⟨_, hpre ⟨c.val, by omega⟩ (by simp) j, _, _, rfl⟩
  · have := hld ⟨i, hi⟩
    rw [loaded3] at this
    exact ⟨_, this, _, rfl⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, h55, hm⟩
    · exact ⟨_, h58, _, rfl⟩
    · exact ⟨_, h63, _, rfl⟩
    · exact ⟨_, h62, _, rfl⟩
    · exact ⟨_, h25, _, rfl⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # Typed straight crossings of the correction code (strict landings) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.V5 PTX.V5.Step PTX.V5.Cert

noncomputable section

/-! ### Typed straight crossings -/

/-- The registers written by the straight path of `n` instructions from `lo`. -/
@[expose] def wrOf (lo n : Nat) : List Nat :=
  ((List.range n).filterMap fun i => sAtT (lo + i)).flatMap fun ins =>
    PTX.Proof.writesRegs ins.op

/-- The pcs of a straight path carry none of the special local rules. -/
@[expose] def sitesOk (lo n : Nat) : Bool :=
  (List.range n).all fun i => decide (lo + i ∉ Assumptions.swExp2Sites) &&
    !Assumptions.lg2Sites.contains (lo + i) && !Assumptions.biasWidenSites.contains (lo + i) &&
    !Assumptions.probPackSites.contains (lo + i)

/-- **A typed straight crossing** of `n` instructions from `lo`, from its decided checks. -/
def blockOf {L : Launch} {g : Nat} (lo n : Nat) (env : List (Nat × VTag))
    (hacc : checkTypedIdealPathWith idealT approxT env (pathOf lo n) (wrOf lo n) [] []
      idealT = true)
    (hs : sitesOk lo n = true) (hlen : (pathOf lo n).length = n)
    (hst : (pathOf lo n).head?.map Prod.fst = some lo ∨ pathOf lo n = []) :
    TypedBlock kernel Assumptions.all L g lo (lo + n) env [] where
  path := pathOf lo n
  writes := wrOf lo n
  ideal := idealT
  approx := approxT
  decline := idealT
  code := code_pathOf lo n
  start := hst
  finish := by simp [typedPathSpan_nilRules, hlen]
  accept := hacc
  ruleSound := fun _ _ _ _ h => by simp at h
  opSound := fun pc ins hm _ s hpc => by
    obtain ⟨-, h1, h2⟩ := mem_pathOf hm
    have hi := List.all_eq_true.mp hs (pc - lo) (List.mem_range.mpr (by omega))
    rw [show lo + (pc - lo) = pc by omega] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hi
    exact typedOpRules (hpc ▸ a) (hpc ▸ b) (hpc ▸ c) (hpc ▸ d) ins.op

/-- **A typed straight crossing lands strictly.** -/
theorem lands_of_checks {L : Launch} {g : Nat} {lo n : Nat} {env : List (Nat × VTag)}
    (hacc : checkTypedIdealPathWith idealT approxT env (pathOf lo n) (wrOf lo n) [] []
      idealT = true)
    (hs : sitesOk lo n = true) (hlen : (pathOf lo n).length = n)
    (hst : (pathOf lo n).head?.map Prod.fst = some lo ∨ pathOf lo n = []) {t : TState}
    (hpc : t.pc = lo) (hf : t.fault = none) (ht : EnvTyped env t) :
    LandsS kernel Assumptions.all L g t (lo + n) [] (wrOf lo n) :=
  lands_of_block (blockOf (L := L) (g := g) lo n env hacc hs hlen hst) hpc hf ht
    (fun _ _ _ _ => trivial)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

/-! # Strict step: `stat true` -/


/-! # Strict steps of the softmax data machine: statistics stores (scratch S2) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

private theorem store_cont {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl,
          ↓reduceIte] at hf
        cases t; simp_all [PTX.next]

private theorem nbW_lt16 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (nbW L g).toNat < 16 := by
  have hb := hp.block
  simp only [nbW, stg, warpW]
  have hw : g % L.block / 32 < 16 := by rw [hb]; omega
  generalize g % L.block / 32 = w at hw ⊢
  interval_cases w <;> decide

private theorem readBits_w32' {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

/-- A state at the named-barrier arrival `bar.arrive nb, 64` (pc 6891) with the barrier word
fires no undefined behaviour. -/
theorem notDead_bar6891 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6891) (hf : u.fault = none)
    (hnb : u.regs 5127 = some (w32 (nbW L g))) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hc : kernel.code[u.pc]? = some Cert.Shard5.instr_bar_10 := by
    rw [hpc]; exact Cert.Shard5.code_bar_10
  have hlt := nbW_lt16 (g := g) hp
  have ht : (truncBits 32 (nbW L g)).toNat < 16 := by
    generalize nbW L g = x at hlt ⊢
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [V5.tmpl_bar_arrive hc hc (readBits_w32' hnb) ht (readBits_imm (n := 64) (by decide))
    (by decide) (by decide)]
  intro f h; cases h

/-- **The plain round's statistics store is a strict step** (`stat true`, pc 6890): the store
continues at the barrier arrival 6891, which fires no undefined behaviour. -/
theorem stepFor_stat_true {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.stat true, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, -, -, hsr⟩, -⟩ := hat
  have hk : k = 0 := by
    rcases hi.1 with ⟨hk, -⟩ | hm
    · exact hk
    · exact absurd hm (by simp [Control.midOk, erase])
  have hc' : kernel.code[(warpCode p L g).pc ⟨.stat true, v, k, acc⟩]? =
      some Cert.Shard5.instr_store_13 := Cert.Shard5.code_store_13
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hu := store_cont (u := u) rfl rfl rfl rfl rfl rfl (by simpa [erase, hk] using hsub) hf
  subst hu
  have h5127 : t.regs 5127 = some (w32 (nbW L g)) := by
    have := hsr.2.2.1
    rwa [show dstAt 3282 = 5127 by decide +kernel] at this
  exact notDead_bar6891 hp (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)
    (by simpa [PTX.next] using h5127)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Correction strict landings (`CorrLand`, `codeStrict_corr`) -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.CorrStrict
open PTX PTX.V5 PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The landing obligation of a correction value state for an event**: every continuing
post-event state runs, without fault, to a non-local site instruction whose guard holds. -/
@[expose] def CorrLand (p : Params) (L : Launch) (g : Nat) (d : Correction.D) (e : Event) :
    Prop :=
  ∀ {t u : TState} (ins : Instr), (Correction.Data.code p L g).AtD d t →
    (Correction.Data.code p L g).inv d →
    kernel.code[(Correction.Data.code p L g).pc d]? = some ins →
    Fires ((Correction.Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e
      (some u) →
    (∃ d', (Correction.Data.code p L g).next d e = some (some d')) →
    ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.fault = none ∧
      kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
      guardHolds t' ins'.guard = .ok true

/-- A correction value state's step is strict once its landings are. -/
theorem stepFor_corr (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Correction.D}
    {e : Event} (hl : CorrLand p L g d e) : (Correction.Data.code p L g).StepFor d e :=
  (Correction.Data.stepAtL hp hg d).stepFor fun ins ha hi hc hf hn => hl ins ha hi hc hf hn

/-- **`CodeStrict` for the correction lanes** from the landing obligations at followed value
states. -/
theorem codeStrict_corr (hp : Pre p L m)
    (hl : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .correction → ∀ j (d : Correction.D) e,
      X.get (g, j) = some e →
      V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.correction, d⟩)) →
      CorrLand p L g d e) :
    NoUb.CodeStrict p L X .correction := by
  intro g hg hw j d e d' he hs _
  exact stepFor_corr hp hg (hl g hg hw j d e he hs)


/-- **A landing obligation from a strict landing** at an unguarded non-local instruction. -/
theorem corrLand_of_lands {g : Nat} {d : Correction.D} {e : Event} {stop : Nat} {ins' : Instr}
    (hc : kernel.code[stop]? = some ins') (hl : ins'.op.isLocal = false)
    (hg : ins'.guard = none)
    (h : ∀ {t u : TState} (ins : Instr), (Correction.Data.code p L g).AtD d t →
      (Correction.Data.code p L g).inv d →
      kernel.code[(Correction.Data.code p L g).pc d]? = some ins →
      Fires ((Correction.Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e
        (some u) →
      (∃ d', (Correction.Data.code p L g).next d e = some (some d')) →
      ∃ env W, LandsS kernel Assumptions.all L g u stop env W) :
    CorrLand p L g d e := by
  intro t u ins ha hi hc0 hf hn
  obtain ⟨env, W, t', hr, hpc, hft, -, -⟩ := h ins ha hi hc0 hf hn
  refine ⟨t', ins', hr, hft, by rw [hpc]; exact hc, hl, ?_⟩
  rw [hg]; rfl


end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.CorrStrict

/-! # Strict steps of the plain round (Warp) -/


/-! # Strict steps of the softmax data machine: warp collectives after the P stores (S3) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core

noncomputable section

theorem readBits_immM1 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := by
  rfl

theorem electMember_full {L : Launch} {g : Nat} :
    electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
  have hl : laneOf L g < 32 := by unfold laneOf; omega
  refine ⟨hl, ?_⟩
  have : (BitVec.ofNat 64 4294967295).toNat = 2 ^ 32 - 1 := by decide
  rw [this, Nat.testBit_two_pow_sub_one]
  simpa using hl

/-- A state at the warp barrier `bar.warp.sync -1` (pc 7448) is not dead. -/
theorem notDead_warpBar7448 {L : Launch} {g : Nat} {u : TState} (hpc : u.pc = 7448)
    (hf : u.fault = none) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hc : kernel.code[u.pc]? = some Cert.Shard5.instr_bar_11 := by
    rw [hpc]; exact Cert.Shard5.code_bar_11
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [tmpl_warp_bar hc hc readBits_immM1 electMember_full]
  intro f h; cases h

/-- A state at the election `elect.sync -1` (pc 7449) is not dead. -/
theorem notDead_elect7449 {L : Launch} {g : Nat} {u : TState} (hpc : u.pc = 7449)
    (hf : u.fault = none) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hc : kernel.code[u.pc]? = some Cert.Shard5.instr_elect_60 := by
    rw [hpc]; exact Cert.Shard5.code_elect_60
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [tmpl_elect hc hc readBits_immM1 electMember_full]
  intro f h; cases h

/-- **The plain round's second P-store wait is a strict step** (`pwst plain 1`, pc 7447): it
continues at the warp barrier 7448. -/
theorem stepFor_pwst_plain1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pwst .plain 1, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, -⟩, -⟩ := hat
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pwst .plain 1, v, k, acc⟩]? =
      some Cert.Shard5.instr_tc_44 := Cert.Shard5.code_tc_44
  obtain ⟨-, hu⟩ := site_tc_wait_st hc hc' (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  exact notDead_warpBar7448 (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)

/-- **The plain round's warp barrier is a strict step** (`pws plain`, pc 7448): it continues
at the election 7449. -/
theorem stepFor_pws_plain {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pws .plain, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, -⟩, -⟩ := hat
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pws .plain, v, k, acc⟩]? =
      some Cert.Shard5.instr_bar_11 := Cert.Shard5.code_bar_11
  obtain ⟨-, -, hu⟩ := site_warp_bar hc hc' readBits_immM1 electMember_full hf
  obtain rfl := Option.some.inj hu
  exact notDead_elect7449 (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Strict steps of the plain round (Arr) -/


/-! # Strict steps of the softmax data machine: the plain round's first P arrival (S3) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

private theorem stS_cases' (L : Launch) (g : Nat) : stS L g = 0 ∨ stS L g = 8 := by
  unfold stS; split <;> simp

private theorem sbS_val' {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    sbS L g = BitVec.ofNat 64 (L.sharedBase + (stS L g + 0)) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add] <;>
    norm_num <;> omega

private theorem loc_bl' {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {r n : Nat} {off : Int} (h0 : 0 ≤ off) (hn : n + off.toNat < 1000)
    (h8 : (n + off.toNat) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + (stS L g + n)))) :
    mbarLoc L g t r off = .ok (bl L g (n + off.toNat)) := by
  have hs := hp.shared
  have hc := stS_cases' L g
  have haddr : L.sharedBase + (stS L g + n) < 2 ^ 32 := by omega
  have hrb : readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (L.sharedBase + (stS L g + n))) :=
    readBits_b32 hr haddr
  have hto : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + (stS L g + n)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (stS L g + (n + off.toNat)) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by omega
    rw [h1]; omega
  have hmod : (L.sharedBase + (stS L g + (n + off.toNat))) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, hrb, hto, hmod, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, bl]

private theorem code7436 :
    kernel.code[7436]? = some ⟨none, .move ⟨.scalar, .int .b 32, [some 5781], [.imm 1]⟩⟩ := by
  kernel_rfl

/-- From the move at 7436 (`mov.b32 %r4721, 1`) the lane strictly reaches the P-arrival
`mbarrier.arrive [%r4127+96], %r4721` (pc 7437), which fires no undefined behaviour, given the
stage's barrier base word. -/
theorem notDead_parr7436 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7436) (hf : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hb : u.regs 5187 = some (w32 (sbS L g))) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hS := item_stepsS (L := L) (g := g) (code := fun pc => kernel.code[pc]?)
    (fun _ _ h => h) (it := .movI 5781 1) rfl code7436 rfl (by decide) (by decide)
    (dom := []) (by simp [Item.reads]) (V := fun _ => .bits 32 0) rfl trivial
    (fun _ h => by cases h) ⟨_, rfl⟩
  obtain ⟨t', hr, hpc', -, -, hf', hfr, hd⟩ := hS u hpc hsub hacc hf (fun _ h => by cases h)
  have h81 : t'.regs 5781 = some (.bits 32 (truncBits 32 1)) := by
    have := hd 5781 (by simp [Item.dom, Item.writes])
    rw [this]; simp [Item.upd, Item.vals]
  have h87 : t'.regs 5187 = some (b32 (L.sharedBase + (stS L g + 0))) := by
    rw [hfr 5187 (by simp [Item.writes]), hb]
    simp [w32, sbS_val' hp, b32]
  have hc : kernel.code[t'.pc]? = some Cert.Shard5.instr_mbarArrive_16 := by
    rw [hpc']; exact Cert.Shard5.code_mbarArrive_16
  have hloc := loc_bl' hp (t := t') (r := 5187) (n := 0) (off := 96) (by decide) (by
    have := hp.shared; omega) (by decide) h87
  have hcnt : readBits L g t' 32 (.reg 5781) = .ok (truncBits 32 1) := by
    simp [readBits, readReg, h81, bind, Except.bind, pure, Except.pure]; decide
  obtain ⟨sc, htm⟩ := tmpl_mbar_arrive_at (A := Assumptions.all) hc hc (by simpa using hloc)
    (readBits_imm (n := 0) (by decide)) hcnt
  refine V5.Step.notDead_of_stop hr (out_event hf' hc rfl rfl) ?_
  rw [htm]; intro f h; cases h

/-- **The plain round's first P-store wait is a strict step** (`pwst plain 0`, pc 7435): it
continues through the move 7436 to the P arrival 7437. -/
theorem stepFor_pwst_plain0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pwst .plain 0, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, hacc, -, hsr⟩, -⟩ := hat
  obtain ⟨hk, ha⟩ : k = 0 ∧ acc = [] := by
    rcases hi.1 with h | hm
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hm (by simp [Control.midOk, erase])
  subst hk ha
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pwst .plain 0, v, 0, []⟩]? =
      some Cert.Shard5.instr_tc_42 := Cert.Shard5.code_tc_42
  obtain ⟨-, hu⟩ := site_tc_wait_st hc hc' (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  have h87 : t.regs 5187 = some (w32 (sbS L g)) := by
    have := hsr.2.2.2.2.2.2.2.2.2.2.2.2.1
    rwa [show dstAt 6674 = 5187 by decide +kernel] at this
  exact notDead_parr7436 hp (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)
    (by simpa [PTX.next, erase] using hsub) (by simpa [PTX.next, erase] using hacc)
    (by simpa [PTX.next] using h87)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # Strict steps without a local crossing (setmax, pws, fin 1, exit) -/


/-! # Strict steps of the softmax data machine: sites without a local crossing (scratch S4) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- `stepFor_of_notDead` needing the non-dead post-state only when the machine continues. -/
theorem stepFor_of_notDeadN {C : SiteMachine .deferred kernel Assumptions.all L g}
    {d : C.D} {e : Event} (hS : C.StepAt d)
    (hnd : ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d →
      kernel.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      ∀ d', C.next d e = some (some d') →
      ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u) :
    C.StepFor d e := by
  intro t u ins ha hi hc hf
  rcases hS.step ins ha hi hc hf with (h | ⟨d', t', hn, hr, hg⟩) | h
  · exact .inl (.inl h)
  · rcases hg with ⟨ha', hi'⟩ | ⟨f, hub⟩
    · exact .inl (.inr ⟨d', t', hn, hr, ha', hi'⟩)
    · exact absurd ⟨t', f, hr, hub⟩ (hnd ins ha hi hc hf d' hn)
  · exact .inr h

/-- **The setup's register limit is a strict step**: `setmaxnreg` continues at the CTA barrier
`bar.sync 2, 416` (pc 3103), which fires no undefined behaviour. -/
theorem stepFor_setmax (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4)
    (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.setmax, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, -, -, -, -⟩, -⟩ := hat
  have hc' : kernel.code[(warpCode p L g).pc ⟨.setmax, v, k, acc⟩]? =
      some Cert.Shard3.instr_setMaxReg_3 := Cert.Shard3.code_setMaxReg_3
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨-, -, hu⟩ := V5.site_set_max_reg hc' hc' (by decide) hf
  obtain rfl := Option.some.inj hu
  have hpc' : (PTX.next t).pc = 3103 := by simp [PTX.next, hpc]; rfl
  have hc3 : kernel.code[(PTX.next t).pc]? = some Cert.Shard3.instr_bar_3 := by
    rw [hpc']; exact Cert.Shard3.code_bar_3
  refine V5.Step.notDead_of_stop .refl (out_event (by simpa [PTX.next] using hft) hc3 rfl rfl) ?_
  rw [V5.tmpl_bar_sync_n hc3 hc3 (readBits_imm (n := 2) (by decide)) (by decide)
    (readBits_imm (n := 416) (by decide)) (by decide)]
  intro f h; cases h


private theorem m1_read {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  pcc_close [readBits, truncBits, pure, Except.pure]

private theorem m1_mem {L : Launch} {g : Nat} :
    electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
  have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  generalize laneOf L g = l at hlt ⊢
  interval_cases l <;> decide

/-- A state at an `elect.sync -1` instruction fires no undefined behaviour. -/
private theorem notDead_elect {L : Launch} {g : Nat} {u : TState} {d q : Nat}
    (hc : kernel.code[u.pc]? = some ⟨none, .warp ⟨.elect, none, [some d, some q], [],
      some (.imm (-1))⟩⟩) (hf : u.fault = none) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [V5.tmpl_elect hc hc m1_read m1_mem]
  intro f h; cases h

/-- **The P-store warp barrier is a strict step** (`pws r`): `bar.warp.sync -1` continues at
the `elect.sync -1` of `pel r`, which fires no undefined behaviour. -/
theorem stepFor_pws (hp : Pre p L m) (hg : g < L.threads) (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pws r, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, -, -, -, -⟩, -⟩ := hat
  cases r
  · have hc' : kernel.code[(warpCode p L g).pc ⟨.pws .first, v, k, acc⟩]? =
        some Cert.Shard4.instr_bar_6 := Cert.Shard4.code_bar_6
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨-, -, hu⟩ := V5.site_warp_bar hc' hc' m1_read m1_mem hf
    obtain rfl := Option.some.inj hu
    exact notDead_elect (q := 623) (d := 3944) (by
      rw [show (PTX.next t).pc = 4859 by simp [PTX.next, hpc]; rfl]
      exact Cert.Shard4.code_elect_58) (by simpa [PTX.next] using hft)
  · have hc' : kernel.code[(warpCode p L g).pc ⟨.pws .bias, v, k, acc⟩]? =
        some Cert.Shard5.instr_bar_9 := Cert.Shard5.code_bar_9
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨-, -, hu⟩ := V5.site_warp_bar hc' hc' m1_read m1_mem hf
    obtain rfl := Option.some.inj hu
    exact notDead_elect (by
      rw [show (PTX.next t).pc = 6544 by simp [PTX.next, hpc]; rfl]
      exact Cert.Shard5.code_elect_59) (by simpa [PTX.next] using hft)
  · have hc' : kernel.code[(warpCode p L g).pc ⟨.pws .plain, v, k, acc⟩]? =
        some Cert.Shard5.instr_bar_11 := Cert.Shard5.code_bar_11
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨-, -, hu⟩ := V5.site_warp_bar hc' hc' m1_read m1_mem hf
    obtain rfl := Option.some.inj hu
    exact notDead_elect (by
      rw [show (PTX.next t).pc = 7449 by simp [PTX.next, hpc]; rfl]
      exact Cert.Shard5.code_elect_60) (by simpa [PTX.next] using hft)

private theorem store_contS4 {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl,
          ↓reduceIte] at hf
        cases t; simp_all [PTX.next]

private theorem nbW_lt16S4 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (nbW L g).toNat < 16 := by
  have hb := hp.block
  simp only [nbW, stg, warpW]
  have hw : g % L.block / 32 < 16 := by rw [hb]; omega
  generalize g % L.block / 32 = w at hw ⊢
  interval_cases w <;> decide

private theorem readBits_w32S4 {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

/-- **The row maximum's store is a strict step** (`fin 1`, pc 7615): it continues at the
statistics barrier arrival `bar.arrive nb, 64` (pc 7616). -/
theorem stepFor_fin1 (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4)
    (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.fin 1, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, -, -, hsr⟩, -⟩ := hat
  have hk : k = 0 := by
    rcases hi.1 with ⟨hk, -⟩ | hm
    · exact hk
    · exact absurd hm (by simp [Control.midOk, erase])
  have hc' : kernel.code[(warpCode p L g).pc ⟨.fin 1, v, k, acc⟩]? =
      some Cert.Shard5.instr_store_15 := Cert.Shard5.code_store_15
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hu := store_contS4 (u := u) rfl rfl rfl rfl rfl rfl (by simpa [erase, hk] using hsub) hf
  subst hu
  have h5127 : t.regs 5127 = some (w32 (nbW L g)) := by
    have := hsr.2.2.1
    rwa [show dstAt 3282 = 5127 by decide +kernel] at this
  have hc3 : kernel.code[(PTX.next t).pc]? = some Cert.Shard5.instr_bar_12 := by
    rw [show (PTX.next t).pc = 7616 by simp [PTX.next, hpc]; rfl]; exact Cert.Shard5.code_bar_12
  have hlt := nbW_lt16S4 (g := g) hp
  have ht : (truncBits 32 (nbW L g)).toNat < 16 := by
    generalize nbW L g = x at hlt ⊢
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  refine V5.Step.notDead_of_stop .refl (out_event (by simpa [PTX.next] using hft) hc3 rfl rfl) ?_
  rw [V5.tmpl_bar_arrive hc3 hc3 (readBits_w32S4 (by simpa [PTX.next] using h5127)) ht
    (readBits_imm (n := 64) (by decide)) (by decide) (by decide)]
  intro f h; cases h

/-- **The final `ret` is a strict step** (it has no successor state). -/
theorem stepFor_exit (hp : Pre p L m) (hg : g < L.threads) (l : Bool) (v : V) (k : Fin 4)
    (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.exit l, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins _ _ hc hf
  have hc' : kernel.code[(warpCode p L g).pc ⟨.exit l, v, k, acc⟩]? =
      some Cert.Shard6.instr_exit_0 := Cert.Shard6.code_exit_0
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  exact (V5.site_ret_succ hc' hc' hf).elim

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # Strict steps (S6 Stat) -/


/-! # Strict steps of the softmax data machine: statistics stores (scratch S6) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

private theorem store_contS6 {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl,
          ↓reduceIte] at hf
        cases t; simp_all [PTX.next]

private theorem nbW_lt16S6 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    (nbW L g).toNat < 16 := by
  have hb := hp.block
  simp only [nbW, stg, warpW]
  have hw : g % L.block / 32 < 16 := by rw [hb]; omega
  generalize g % L.block / 32 = w at hw ⊢
  interval_cases w <;> decide

private theorem readBits_w32S6 {L : Launch} {g : Nat} {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

/-- A state at the named-barrier arrival `bar.arrive nb, 64` (pc 5683) with the barrier word
fires no undefined behaviour. -/
theorem notDead_bar5683 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5683) (hf : u.fault = none)
    (hnb : u.regs 5127 = some (w32 (nbW L g))) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hc : kernel.code[u.pc]? = some Cert.Shard5.instr_bar_8 := by
    rw [hpc]; exact Cert.Shard5.code_bar_8
  have hlt := nbW_lt16S6 (g := g) hp
  have ht : (truncBits 32 (nbW L g)).toNat < 16 := by
    generalize nbW L g = x at hlt ⊢
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [V5.tmpl_bar_arrive hc hc (readBits_w32S6 hnb) ht (readBits_imm (n := 64) (by decide))
    (by decide) (by decide)]
  intro f h; cases h

/-- **The Bias round's statistics store is a strict step** (`stat false`, pc 5682): the store
continues at the barrier arrival 5683, which fires no undefined behaviour. -/
theorem stepFor_stat_false {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.stat false, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, -, -, hsr⟩, -⟩ := hat
  have hk : k = 0 := by
    rcases hi.1 with ⟨hk, -⟩ | hm
    · exact hk
    · exact absurd hm (by simp [Control.midOk, erase])
  have hc' : kernel.code[(warpCode p L g).pc ⟨.stat false, v, k, acc⟩]? =
      some Cert.Shard5.instr_store_12 := Cert.Shard5.code_store_12
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hu := store_contS6 (u := u) rfl rfl rfl rfl rfl rfl (by simpa [erase, hk] using hsub) hf
  subst hu
  have h5127 : t.regs 5127 = some (w32 (nbW L g)) := by
    have := hsr.2.2.1
    rwa [show dstAt 3282 = 5127 by decide +kernel] at this
  exact notDead_bar5683 hp (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)
    (by simpa [PTX.next] using h5127)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Strict steps (S6 Fin) -/


/-! # Strict steps of the softmax data machine: the final statistics stores (scratch S6) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem store_contF {L : Launch} {g pc base w : Nat} {sp : Space}
    {a : MemAccess} {t u : TState} {e : Event}
    (hr : a.rule = some .threadAccess) (hl : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .store) (hs : a.sem = .weak)
    (hlen : a.srcs.length = 1) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    u = PTX.next t := by
  change Fires pc (memTmpl Assumptions.all L g t a) e (some u) at hf
  rw [memTmpl_direct_weakStore hr hl hb hk hs] at hf
  unfold storeTmpl at hf
  cases h1 : (effAddr L g t sp base a.addr.off >>= fun loc =>
      elemAcc loc (a.elem.width / 8) a.srcs.length t.sub) with
  | error f => simp [h1, Fires] at hf
  | ok acc =>
    simp only [h1] at hf
    cases h2 : a.srcs[t.sub]? with
    | none => simp [h2, Fires] at hf
    | some o =>
      simp only [h2] at hf
      cases h3 : (readValue L g t a.elem.width o >>= storeValue a.elem.width) with
      | error f => simp [h3, Fires] at hf
      | ok v =>
        simp only [h3, Fires, afterStore, hlen, hsub, Nat.zero_add, Nat.lt_irrefl,
          ↓reduceIte] at hf
        cases t; simp_all [PTX.next]

private theorem shl2_al (x : BitVec 64) : (shl x 2).toNat % 4 = 0 := by
  have h2 : (i32 2).toNat = 2 := by decide
  simp only [shl, h2]
  simp only [show ¬ (2 ≥ 32) by omega, ↓reduceIte, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The statistics word address is a multiple of four. -/
theorem statA_al (hp : Pre p L m) : (statA L g).toNat % 4 = 0 := by
  have hs := hp.shared.1
  have h := shl2_al (or32 (sel (stg L g) (i32 128) (i32 0)) (andi (tidW L g) 127))
  unfold statA
  generalize shl (or32 (sel (stg L g) (i32 128) (i32 0)) (andi (tidW L g) 127)) 2 = y at h ⊢
  simp only [sbW, add32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

set_option maxRecDepth 8192 in
/-- **The final row-sum store is a strict step** (`fin 0`, pc 7614): it continues at the row
maximum's store (pc 7615), which fires no undefined behaviour once the maximum register holds a
four-byte value. -/
theorem stepFor_fin0 (hp : Pre p L m) (hg : g < L.threads) (v : V) (k : Fin 4)
    (acc : List Value) (hm : v.m.bytes = 4) (e : Event) :
    (warpCode p L g).StepFor ⟨.fin 0, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, -, -, hsr⟩, -, htr⟩ := hat
  have hk : k = 0 := by
    rcases hi.1 with ⟨hk, -⟩ | hm
    · exact hk
    · exact absurd hm (by simp [Control.midOk, erase])
  have hc' : kernel.code[(warpCode p L g).pc ⟨.fin 0, v, k, acc⟩]? =
      some Cert.Shard5.instr_store_14 := Cert.Shard5.code_store_14
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hsub0 : t.sub = 0 := by simpa [erase, hk] using hsub
  have hu := store_contF (u := u) rfl rfl rfl rfl rfl rfl hsub0 hf
  subst hu
  have h14 : t.regs 5814 = some (w32 (statA L g)) := by
    have := hsr.2.2.2.2.1
    rwa [show dstAt 7613 = 5814 by decide +kernel] at this
  have h56 : t.regs 7256 = some v.m := htr 7256 (by simp [trk])
  have hpc7 : (PTX.next t).pc = 7615 := by simp [PTX.next, hpc]; rfl
  have hc7 : kernel.code[7615]? = some Cert.Shard5.instr_store_15 := Cert.Shard5.code_store_15
  have hc3 : kernel.code[(PTX.next t).pc]? = some Cert.Shard5.instr_store_15 := by
    rw [hpc7]; exact hc7
  have hal := statA_al (g := g) hp
  have hd : effAddr L g (PTX.next t) .shared 5814 1392 = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 (statA L g) + BitVec.ofInt 64 1392)).toNat⟩ := by
    simp [effAddr, sharedEffAddr, readReg, PTX.next, h14, readBits, bind, Except.bind, pure,
      Except.pure]
  have hal' : (truncBits 32 (truncBits 32 (statA L g) + BitVec.ofInt 64 1392)).toNat % 4 = 0 := by
    generalize statA L g = x at hal ⊢
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    norm_num
    omega
  have h := tmpl_store_shared_1 (A := Assumptions.all) (L := L) (g := g) (t := PTX.next t)
    (pc := 7615) (K := kernel) (ins := Cert.Shard5.instr_store_15) (gd := none) hc7 hc7
    (hd := hd) (hal := by rw [show (DType.int IType.b 32).width / 8 = 4 from rfl]; exact hal')
    (hsub := by simp [PTX.next, hsub0])
    (hv := by simp [readValue, readReg, PTX.next, h56]; rfl)
    (hsv := storeValue_of_bytes (by rw [hm]; rfl))
  refine V5.Step.notDead_of_stop .refl (out_event (by simpa [PTX.next] using hft) hc3 rfl rfl) ?_
  rw [h]
  intro f hf; cases hf

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Strict steps (S6 Warp) -/


/-! # Strict steps of the softmax data machine: warp collectives after the P stores (scratch S6) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core

noncomputable section

private theorem readBits_immM1S6 {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := by
  rfl

private theorem electMember_fullS6 {L : Launch} {g : Nat} :
    electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
  have hl : laneOf L g < 32 := by unfold laneOf; omega
  refine ⟨hl, ?_⟩
  have : (BitVec.ofNat 64 4294967295).toNat = 2 ^ 32 - 1 := by decide
  rw [this, Nat.testBit_two_pow_sub_one]
  simpa using hl

/-- A state at the warp barrier `bar.warp.sync -1` (pc 4858) is not dead. -/
theorem notDead_warpBar4858 {L : Launch} {g : Nat} {u : TState} (hpc : u.pc = 4858)
    (hf : u.fault = none) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hc : kernel.code[u.pc]? = some Cert.Shard4.instr_bar_6 := by
    rw [hpc]; exact Cert.Shard4.code_bar_6
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [tmpl_warp_bar hc hc readBits_immM1S6 electMember_fullS6]
  intro f h; cases h

/-- **The first round's second P-store wait is a strict step** (`pwst .first 1`, pc W4858): it
continues at the warp barrier 4858. -/
theorem stepFor_pwst_first1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pwst .first 1, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, -⟩, -⟩ := hat
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pwst .first 1, v, k, acc⟩]? =
      some Cert.Shard4.instr_tc_24 := Cert.Shard4.code_tc_24
  obtain ⟨-, hu⟩ := site_tc_wait_st hc hc' (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  exact notDead_warpBar4858 (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)

/-- A state at the warp barrier `bar.warp.sync -1` (pc 6543) is not dead. -/
theorem notDead_warpBar6543 {L : Launch} {g : Nat} {u : TState} (hpc : u.pc = 6543)
    (hf : u.fault = none) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hc : kernel.code[u.pc]? = some Cert.Shard5.instr_bar_9 := by
    rw [hpc]; exact Cert.Shard5.code_bar_9
  refine V5.Step.notDead_of_stop .refl (out_event hf hc rfl rfl) ?_
  rw [tmpl_warp_bar hc hc readBits_immM1S6 electMember_fullS6]
  intro f h; cases h

/-- **The Bias round's second P-store wait is a strict step** (`pwst .bias 1`, pc W6543): it
continues at the warp barrier 6543. -/
theorem stepFor_pwst_bias1 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pwst .bias 1, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat _ hc hf
  obtain ⟨⟨hpc, hft, -⟩, -⟩ := hat
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pwst .bias 1, v, k, acc⟩]? =
      some Cert.Shard5.instr_tc_34 := Cert.Shard5.code_tc_34
  obtain ⟨-, hu⟩ := site_tc_wait_st hc hc' (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  exact notDead_warpBar6543 (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Strict steps (S5 Wait) -/


/-! # Strict steps of the softmax data machine: the plain round's closing arrivals (S5) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S5
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section

private theorem execLocalA_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hpc hop]
  simp [execLocalA, execLocalRule]

private theorem execInstr_core_eq {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  unfold execInstr
  cases t.fault with
  | some _ => rfl
  | none =>
    cases guardHolds t ins.guard with
    | error _ => rfl
    | ok b =>
      cases b
      · rfl
      · by_cases hloc : ins.op.isLocal = true
        · simp only [hloc, ↓reduceIte]
          rw [execLocalA_core hpc hop]
          simp [execLocalA, execLocalRule]
        · simp only [hloc, Bool.false_eq_true, ↓reduceIte]

private theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hcore : path.all (fun p =>
      !(Assumptions.swExp2Sites.contains p.1) && Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hcore
    obtain ⟨⟨hns, hop⟩, htl⟩ := hcore
    simp only [execPath]
    split
    · rename_i hpc
      have hnot : t.pc ∉ Assumptions.swExp2Sites := by
        rw [hpc]; intro hm; rw [List.contains_iff_mem.mpr hm] at hns; cases hns
      rw [execInstr_core_eq hnot hop]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih htl
    · rfl

private theorem execInstr_selp_bits {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {pc : Nat} {regs : Nat → Option Value} {cf : Option Bool} {c : Bool} {xa xb : BitVec 64}
    (hl : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hr : regs p = some (.pred c))
    (ha : readValue L g { pc := pc, regs := regs, cf := cf } w a = .ok (.bits w xa))
    (hb : readValue L g { pc := pc, regs := regs, cf := cf } w b = .ok (.bits w xb))
    (hw : (Value.bits w xa).bytes = w / 8) (hwb : (Value.bits w xb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩
        { pc := pc, regs := regs, cf := cf } =
      some (TState.mk (pc + 1)
        (Function.update regs d (some (.bits w (if c then xa else xb)))) cf 0 [] none) := by
  have hrule : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).rule =
      some .threadMove := rfl
  simp only [execInstr, guardHolds, hl, ↓reduceIte, execLocalA, execLocalRule,
    List.findSome?_nil, execLocal, hrule, execMove, bind, Except.bind, pure, Except.pure,
    readReg, hr, DType.width, PTX.next, setReg]
  cases c <;> simp [ha, hb, hw, hwb]

local macro "pcc_sm_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | pcc_unroll_step [$ts,*]
    | (apply PTX.V5.Cert.execPath_step
       (on_goal 1 => first
         | rfl
         | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
         | omega)
       (on_goal 1 =>
         apply execInstr_selp_bits rfl
         · pcc_read_eval [$ts,*]
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · rfl
         · rfl))))

local macro "pcc_sm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try dsimp only at *
    try rw [execPath_core_eq (by decide +kernel)]
    try (conv_lhs => arg 4; simp only [List.drop, List.take, List.append, $ts,*])
    try (conv_lhs => arg 5; simp only [PTX.next, setReg, mbarStateDest, Site.pc, Rd.pc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd])
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sm_step [PTX.next, setReg, w32, Function.update, $ts,*])
    try rfl))


local macro "sd_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

local macro "sd_sbi" : tactic => `(tactic| (sd_upd; simp [sbSi, sbS, stg, addi, add32, sel16,
  scmpi, compare, sbW, r32, i32, truncBits]))

private theorem stS_cases (L : Launch) (g : Nat) : stS L g = 0 ∨ stS L g = 8 := by
  unfold stS; split <;> simp

/-- The stage's barrier word at offset `n` as a shared address. -/
theorem sbSi_val {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) {n : Nat}
    (hn : n < 1000) : sbSi L g n = b32 (L.sharedBase + (stS L g + n)) := by
  have hs := hp.shared.2.1
  simp only [sbSi, b32, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [addi, sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt] <;> norm_num <;> omega

/-- The path from 7458 (after the second P arrival or the non-leader's branch) to the round's
closing poll 7463: the poll word lands in 5802, the rest is framed. -/
private theorem run814 {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (hcta : regs 1062 = some (b32 (g % L.block / 32)))
    (hsb : regs 2535 = some (b32 L.sharedBase)) :
    ∃ t', execPath Assumptions.all L g Paths5.path_entry_814 ⟨7458, regs, cf, 0, [], none⟩ =
      some t' ∧ t'.pc = 7463 ∧ t'.fault = none ∧ t'.regs 5802 = some (sbSi L g 192) ∧
      t'.regs 7258 = regs 7258 := by
  refine ⟨_, by pcc_sm [Paths5.path_entry_814, hcta, hsb], rfl, rfl, by sd_sbi, by sd_upd⟩

/-- **From 7458 the lane strictly reaches the closing poll 7463, which fires no undefined
behaviour**, given the warp and shared-base words and a 32-bit phase word. -/
theorem notDead_7458 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7458) (hf : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hcta : u.regs 1062 = some (b32 (g % L.block / 32)))
    (hsb : u.regs 2535 = some (b32 L.sharedBase)) {x : BitVec 64}
    (hph : u.regs 7258 = some (.bits 32 x)) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := u
  dsimp only at hpc hf hsub hacc hcta hsb hph
  subst hpc hf hsub hacc
  obtain ⟨t', hx, hpc', hf', h02, h58⟩ := run814 (cf := cf) hcta hsb
  have hr := run_rtg (runPath_generic Paths5.path_entry_814_ok hx)
  have hc : kernel.code[t'.pc]? = some Shard5.instr_mbarWait_41 := by
    rw [hpc']; exact Shard5.code_mbarWait_41
  have hs := hp.shared
  have hreg : t'.regs 5802 = some (b32 (L.sharedBase + (stS L g + 192))) := by
    rw [h02, show (192 : Int) = ((192 : Nat) : Int) from rfl, sbSi_val hp (by norm_num)]
  have hc8 := stS_cases L g
  have hm := mbarLoc_b32 (L := L) (g := g) hreg (by omega) (by omega)
  have hq : readBits L g t' 32 (.reg 7258) = .ok (truncBits 32 x) := by
    simp [readBits, readReg, h58, hph, bind, Except.bind, pure, Except.pure]
  obtain ⟨sc, htm⟩ := tmpl_mbar_wait_at (A := Assumptions.all) hc hc hm hq
  refine V5.Step.notDead_of_stop hr (out_event hf' hc rfl rfl) ?_
  rw [htm]; intro f h; cases h

private theorem sbS_val5 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    sbS L g = BitVec.ofNat 64 (L.sharedBase + (stS L g + 0)) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add] <;>
    norm_num <;> omega

private theorem loc_bl5 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {r n : Nat} {off : Int} (h0 : 0 ≤ off) (hn : n + off.toNat < 1000)
    (h8 : (n + off.toNat) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + (stS L g + n)))) :
    mbarLoc L g t r off = .ok (bl L g (n + off.toNat)) := by
  have hs := hp.shared
  have hc := stS_cases L g
  have haddr : L.sharedBase + (stS L g + n) < 2 ^ 32 := by omega
  have hrb : readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (L.sharedBase + (stS L g + n))) :=
    readBits_b32 hr haddr
  have hto : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + (stS L g + n)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (stS L g + (n + off.toNat)) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by omega
    rw [h1]; omega
  have hmod : (L.sharedBase + (stS L g + (n + off.toNat))) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, hrb, hto, hmod, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, bl]

set_option maxRecDepth 8192 in
/-- The plain round's P-arrival registers at `parr2 plain` (pc 7457) and the round words. -/
private theorem parr2_regs {p : Params} {L : Launch} {g : Nat} {v : Control.V} {t : TState}
    (h : Control.PlainRegs p L g v 7457 t) :
    t.regs 5800 = some (w32 (sbS L g)) ∧ t.regs 5801 = some (w32 (i32 1)) ∧
      t.regs 7258 = some (w32 v.ppar) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h22, -, -, h57, -⟩ := h
  obtain ⟨h55, h56⟩ := h57 rfl
  exact ⟨h55, h56, h22⟩

set_option maxRecDepth 8192 in
private theorem parr2_regs7 {p : Params} {L : Launch} {g : Nat} {v : Control.V} {t : TState}
    {pc : Nat} (h : Control.PlainRegs p L g v pc t) : t.regs 7258 = some (w32 v.ppar) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h22, -⟩ := h
  exact h22

/-- **The plain round's second P arrival is a strict step** (`parr2 plain`, pc 7457): the
leader's arrive continues through 7458–7462 to the round's closing poll. -/
theorem stepFor_parr2_plain {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.parr2 .plain, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, hacc, hst, -, -, -, hpl⟩, -⟩ := hat
  obtain ⟨hk, ha⟩ : k = 0 ∧ acc = [] := by
    rcases hi.1 with h | hm
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hm (by simp [Control.midOk, erase])
  subst hk ha
  obtain ⟨h00, h01, h58⟩ := parr2_regs (v := v.ctl) hpl
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := hst.2.2.2.2.1
  have hc' : kernel.code[(warpCode p L g).pc ⟨.parr2 .plain, v, 0, []⟩]? =
      some Shard5.instr_mbarArrive_17 := Shard5.code_mbarArrive_17
  have h00' : t.regs 5800 = some (b32 (L.sharedBase + (stS L g + 0))) := by
    rw [h00]; simp [w32, sbS_val5 hp, b32]
  have hloc := loc_bl5 hp (t := t) (r := 5800) (n := 0) (off := 112) (by decide) (by
    have := hp.shared; omega) (by decide) h00'
  have hcnt : readBits L g t 32 (.reg 5801) = .ok (truncBits 32 (i32 1)) := by
    simp [readBits, readReg, h01, w32, bind, Except.bind, pure, Except.pure]
  obtain ⟨sc, -, hu⟩ := site_mbar_arrive_at (A := Assumptions.all) hc hc'
    (by simpa using hloc) (readBits_imm (n := 0) (by decide)) hcnt hf
  obtain rfl := Option.some.inj hu
  refine notDead_7458 hp (by simp [PTX.next, mbarStateDest, hpc]; rfl)
    (by simpa [PTX.next, mbarStateDest] using hft)
    (by simpa [PTX.next, mbarStateDest, erase] using hsub)
    (by simpa [PTX.next, mbarStateDest, erase] using hacc)
    (by simp [PTX.next, mbarStateDest, Function.update, hcta])
    (by simp [PTX.next, mbarStateDest, Function.update, hsb])
    (x := v.ctl.ppar) (by simp [PTX.next, mbarStateDest, Function.update, h58, w32])

private theorem readBits_immM1' {L : Launch} {g : Nat} {t : TState} :
    readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 4294967295) := by
  rfl

private theorem electMember_full' {L : Launch} {g : Nat} :
    electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
  have hl : laneOf L g < 32 := by unfold laneOf; omega
  refine ⟨hl, ?_⟩
  have : (BitVec.ofNat 64 4294967295).toNat = 2 ^ 32 - 1 := by decide
  rw [this, Nat.testBit_two_pow_sub_one]
  simpa using hl

/-- The elected lane's path 7450 to the second P arrival 7457. -/
private theorem run812L {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (hcta : regs 1062 = some (b32 (g % L.block / 32)))
    (hsb : regs 2535 = some (b32 L.sharedBase)) (h647 : regs 647 = some (.pred true)) :
    ∃ t', execPath Assumptions.all L g (Paths5.path_entry_812 ++ Paths5.path_entry_813)
      ⟨7450, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = 7457 ∧ t'.fault = none ∧
      t'.regs 5800 = some (w32 (sbS L g)) ∧ t'.regs 5801 = some (w32 (i32 1)) := by
  refine ⟨_, by pcc_sm [Paths5.path_entry_812, Paths5.path_entry_813, hcta, hsb, h647], rfl,
    rfl, ?_, ?_⟩
  · sd_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32, i32, truncBits]
  · sd_upd

/-- The other lanes' path 7450 to the round's closing poll 7463. -/
private theorem run812N {L : Launch} {g : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (hcta : regs 1062 = some (b32 (g % L.block / 32)))
    (hsb : regs 2535 = some (b32 L.sharedBase)) (h647 : regs 647 = some (.pred false)) :
    ∃ t', execPath Assumptions.all L g (Paths5.path_entry_812 ++ Paths5.path_entry_814)
      ⟨7450, regs, cf, 0, [], none⟩ = some t' ∧ t'.pc = 7463 ∧ t'.fault = none ∧
      t'.regs 5802 = some (sbSi L g 192) ∧ t'.regs 7258 = regs 7258 := by
  refine ⟨_, by pcc_sm [Paths5.path_entry_812, Paths5.path_entry_814, hcta, hsb, h647], rfl,
    rfl, by sd_sbi, by sd_upd⟩

/-- **The plain round's election is a strict step** (`pel plain`, pc 7449): the leader reaches
the second P arrival 7457, the others the round's closing poll 7463. -/
theorem stepFor_pel_plain {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pel .plain, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, hacc, hst, -, -, -, hpl⟩, -⟩ := hat
  obtain ⟨hk, ha⟩ : k = 0 ∧ acc = [] := by
    rcases hi.1 with h | hm
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hm (by simp [Control.midOk, erase])
  subst hk ha
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := hst.2.2.2.2.1
  have h58 : t.regs 7258 = some (w32 v.ctl.ppar) := (parr2_regs7 hpl)
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pel .plain, v, 0, []⟩]? =
      some Shard5.instr_elect_60 := Shard5.code_elect_60
  obtain ⟨inst, ld, -, hu⟩ := site_elect (A := Assumptions.all) hc hc' readBits_immM1'
    electMember_full' hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  dsimp only at hpc hft hsub hacc hcta hsb h58
  simp only [erase, Site.pc, Rd.pc] at hpc hsub hacc
  subst hpc hft hsub hacc
  by_cases hld : laneOf L g = ld
  · obtain ⟨t', hx, hpc', hf', h00, h01⟩ := run812L (L := L) (g := g)
      (regs := Function.update (Function.update regs 5798
        (some (.bits 32 (BitVec.ofNat 64 ld)))) 647 (some (.pred (laneOf L g == ld))))
      (cf := cf) (by simp [Function.update, hcta]) (by simp [Function.update, hsb])
      (by simp [Function.update, hld])
    have hr := run_rtg (runPath_generic
      (PTX.V5.Cert.checkCodeTable_append Paths5.path_entry_812_ok Paths5.path_entry_813_ok) hx)
    have hc2 : kernel.code[t'.pc]? = some Shard5.instr_mbarArrive_17 := by
      rw [hpc']; exact Shard5.code_mbarArrive_17
    have h00' : t'.regs 5800 = some (b32 (L.sharedBase + (stS L g + 0))) := by
      rw [h00]; simp [w32, sbS_val5 hp, b32]
    have hloc := loc_bl5 hp (t := t') (r := 5800) (n := 0) (off := 112) (by decide) (by
      have := hp.shared; omega) (by decide) h00'
    have hcnt : readBits L g t' 32 (.reg 5801) = .ok (truncBits 32 (i32 1)) := by
      simp [readBits, readReg, h01, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨sc, htm⟩ := tmpl_mbar_arrive_at (A := Assumptions.all) hc2 hc2
      (by simpa using hloc) (readBits_imm (n := 0) (by decide)) hcnt
    refine V5.Step.notDead_of_stop ?_ (out_event hf' hc2 rfl rfl) ?_
    · simpa [PTX.next, setReg] using hr
    · rw [htm]; intro f h; cases h
  · obtain ⟨t', hx, hpc', hf', h02, h58'⟩ := run812N (L := L) (g := g)
      (regs := Function.update (Function.update regs 5798
        (some (.bits 32 (BitVec.ofNat 64 ld)))) 647 (some (.pred (laneOf L g == ld))))
      (cf := cf) (by simp [Function.update, hcta]) (by simp [Function.update, hsb])
      (by simp [Function.update, hld])
    have hr := run_rtg (runPath_generic
      (PTX.V5.Cert.checkCodeTable_append Paths5.path_entry_812_ok Paths5.path_entry_814_ok) hx)
    have hc2 : kernel.code[t'.pc]? = some Shard5.instr_mbarWait_41 := by
      rw [hpc']; exact Shard5.code_mbarWait_41
    have hs := hp.shared
    have hreg : t'.regs 5802 = some (b32 (L.sharedBase + (stS L g + 192))) := by
      rw [h02, show (192 : Int) = ((192 : Nat) : Int) from rfl, sbSi_val hp (by norm_num)]
    have hc8 := stS_cases L g
    have hm := mbarLoc_b32 (L := L) (g := g) hreg (by omega) (by omega)
    have hq : readBits L g t' 32 (.reg 7258) = .ok (truncBits 32 v.ctl.ppar) := by
      simp [readBits, readReg, h58', Function.update, h58, w32, bind, Except.bind, pure,
        Except.pure]
    obtain ⟨sc, htm⟩ := tmpl_mbar_wait_at (A := Assumptions.all) hc2 hc2 hm hq
    refine V5.Step.notDead_of_stop ?_ (out_event hf' hc2 rfl rfl) ?_
    · simpa [PTX.next, setReg] using hr
    · rw [htm]; intro f h; cases h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S5


/-! # Strict steps (S7 PwstFirst) -/


/-! # Strict steps of the softmax data machine: the first round's first P arrival (S7) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

private theorem stS_cases7 (L : Launch) (g : Nat) : stS L g = 0 ∨ stS L g = 8 := by
  unfold stS; split <;> simp

private theorem sbS_val7 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    sbS L g = BitVec.ofNat 64 (L.sharedBase + (stS L g + 0)) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add] <;>
    norm_num <;> omega

private theorem loc_bl7 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {r n : Nat} {off : Int} (h0 : 0 ≤ off) (hn : n + off.toNat < 1000)
    (h8 : (n + off.toNat) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + (stS L g + n)))) :
    mbarLoc L g t r off = .ok (bl L g (n + off.toNat)) := by
  have hs := hp.shared
  have hc := stS_cases7 L g
  have haddr : L.sharedBase + (stS L g + n) < 2 ^ 32 := by omega
  have hrb : readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (L.sharedBase + (stS L g + n))) :=
    readBits_b32 hr haddr
  have hto : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + (stS L g + n)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (stS L g + (n + off.toNat)) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by omega
    rw [h1]; omega
  have hmod : (L.sharedBase + (stS L g + (n + off.toNat))) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, hrb, hto, hmod, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, bl]

private theorem code4846 :
    kernel.code[4846]? = some ⟨none, .move ⟨.scalar, .int .b 32, [some 3927], [.imm 1]⟩⟩ := by
  kernel_rfl

/-- From the move at 4846 (`mov.b32 %r2867, 1`) the lane strictly reaches the P-arrival
`mbarrier.arrive [%r2157+96], %r2867` (pc 4847), which fires no undefined behaviour, given the
stage's barrier base word. -/
theorem notDead_parr4846 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4846) (hf : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (hb : u.regs 3217 = some (w32 (sbS L g))) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  have hS := item_stepsS (L := L) (g := g) (code := fun pc => kernel.code[pc]?)
    (fun _ _ h => h) (it := .movI 3927 1) rfl code4846 rfl (by decide) (by decide)
    (dom := []) (by simp [Item.reads]) (V := fun _ => .bits 32 0) rfl trivial
    (fun _ h => by cases h) ⟨_, rfl⟩
  obtain ⟨t', hr, hpc', -, -, hf', hfr, hd⟩ := hS u hpc hsub hacc hf (fun _ h => by cases h)
  have h81 : t'.regs 3927 = some (.bits 32 (truncBits 32 1)) := by
    have := hd 3927 (by simp [Item.dom, Item.writes])
    rw [this]; simp [Item.upd, Item.vals]
  have h87 : t'.regs 3217 = some (b32 (L.sharedBase + (stS L g + 0))) := by
    rw [hfr 3217 (by simp [Item.writes]), hb]
    simp [w32, sbS_val7 hp, b32]
  have hc : kernel.code[t'.pc]? = some Cert.Shard4.instr_mbarArrive_11 := by
    rw [hpc']; exact Cert.Shard4.code_mbarArrive_11
  have hloc := loc_bl7 hp (t := t') (r := 3217) (n := 0) (off := 96) (by decide) (by
    have := hp.shared; omega) (by decide) h87
  have hcnt : readBits L g t' 32 (.reg 3927) = .ok (truncBits 32 1) := by
    simp [readBits, readReg, h81, bind, Except.bind, pure, Except.pure]; decide
  obtain ⟨sc, htm⟩ := tmpl_mbar_arrive_at (A := Assumptions.all) hc hc (by simpa using hloc)
    (readBits_imm (n := 0) (by decide)) hcnt
  refine V5.Step.notDead_of_stop hr (out_event hf' hc rfl rfl) ?_
  rw [htm]; intro f h; cases h

/-- **The first round's first P-store wait is a strict step** (`pwst first 0`, pc 7435): it
continues through the move 4846 to the P arrival 4847. -/
theorem stepFor_pwst_first0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pwst .first 0, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, hacc, -, hsr⟩, -⟩ := hat
  obtain ⟨hk, ha⟩ : k = 0 ∧ acc = [] := by
    rcases hi.1 with h | hm
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hm (by simp [Control.midOk, erase])
  subst hk ha
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pwst .first 0, v, 0, []⟩]? =
      some Cert.Shard4.instr_tc_22 := Cert.Shard4.code_tc_22
  obtain ⟨-, hu⟩ := site_tc_wait_st hc hc' (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  have h87 : t.regs 3217 = some (w32 (sbS L g)) := by
    have := hsr.2.2.2.2.2.1
    rwa [show dstAt 3853 = 3217 by decide +kernel] at this
  exact notDead_parr4846 hp (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)
    (by simpa [PTX.next, erase] using hsub) (by simpa [PTX.next, erase] using hacc)
    (by simpa [PTX.next] using h87)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Strict steps (S7 PwstBias) -/


/-! # Strict steps of the softmax data machine: the Bias round's first P arrival (S7) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

private theorem stS_casesB (L : Launch) (g : Nat) : stS L g = 0 ∨ stS L g = 8 := by
  unfold stS; split <;> simp

private theorem sbS_valB {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    sbS L g = BitVec.ofNat 64 (L.sharedBase + (stS L g + 0)) := by
  have hs := hp.shared.2.1
  apply BitVec.eq_of_toNat_eq
  simp only [sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add] <;>
    norm_num <;> omega

private theorem loc_blB {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {r n : Nat} {off : Int} (h0 : 0 ≤ off) (hn : n + off.toNat < 1000)
    (h8 : (n + off.toNat) % 8 = 0)
    (hr : t.regs r = some (b32 (L.sharedBase + (stS L g + n)))) :
    mbarLoc L g t r off = .ok (bl L g (n + off.toNat)) := by
  have hs := hp.shared
  have hc := stS_casesB L g
  have haddr : L.sharedBase + (stS L g + n) < 2 ^ 32 := by omega
  have hrb : readBits L g t 32 (.reg r) = .ok (BitVec.ofNat 64 (L.sharedBase + (stS L g + n))) :=
    readBits_b32 hr haddr
  have hto : (truncBits 32 (BitVec.ofNat 64 (L.sharedBase + (stS L g + n)) +
      BitVec.ofInt 64 off)).toNat = L.sharedBase + (stS L g + (n + off.toNat)) := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h1 : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by omega
    rw [h1]; omega
  have hmod : (L.sharedBase + (stS L g + (n + off.toNat))) % 8 = 0 := by omega
  simp only [mbarLoc, effAddr, sharedEffAddr, readReg, hr, b32, hrb, hto, hmod, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, bl]


/-- `readBits` of a 16-bit register operand. -/
private def rb16B : Value → Exec (BitVec 64)
  | .bits _ x => .ok (truncBits 16 x)
  | .ptr .. | .policy => .error .noRule
  | v => match v.bitPattern with
    | some n => .ok (truncBits 16 (BitVec.ofNat 64 n))
    | none => .error .typeMismatch

private theorem readBits_rb16B {L : Launch} {g : Nat} {t : TState} {r : Nat} {v : Value}
    (h : t.regs r = some v) : readBits L g t 16 (.reg r) = rb16B v := by
  cases v <;> simp [readBits, readReg, h, rb16B, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw] <;> split <;> rename_i heq <;> simp [heq]

/-- `selp.b16 d, 1, 0, p` on its predicate. -/
private def fSelB : List Value → Exec Value
  | [.pred c] => .ok (.bits 16 (BitVec.ofNat 64 (if c then 1 else 0)))
  | _ => .error .typeMismatch

/-- `mul.wide.u16 d, a, 8` on its source. -/
private def fMulB : List Value → Exec Value
  | [v] => (rb16B v).map fun y => .bits 32 (BitVec.ofNat 64 (y.toNat * 8))
  | _ => .error .typeMismatch

private abbrev opSel : Op :=
  .int ⟨.selp, .int .b 16, false, [some 1052], [.imm 1, .imm 0, .reg 637]⟩
private abbrev opMul : Op := .int ⟨.mul .wide, .int .u 16, false, [some 5096], [.reg 1052, .imm 8]⟩

private theorem fnSel {L : Launch} {g : Nat} : (Item.fn opSel 1052 [637] fSelB).FnOk L g 6528 := by
  intro t ht W hW
  have h637 := hW 637 (by simp)
  rw [execA_core (by rw [ht]; decide +kernel) rfl]
  simp only [execLocal_selp (i := ⟨.selp, .int .b 16, false, [some 1052],
    [.imm 1, .imm 0, .reg 637]⟩) rfl, execMove, DType.width, readReg, h637]
  simp only [List.map_cons, List.map_nil]
  rcases hw : W 637 with _ | _ | _ | c | _ <;>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.map,
      fSelB]
  rename_i c
  cases c <;> simp [readValue, bind, Except.bind, pure, Except.pure] <;> rfl

private theorem fnMul {L : Launch} {g : Nat} : (Item.fn opMul 5096 [1052] fMulB).FnOk L g 6529 := by
  intro t ht W hW
  have h1 := readBits_rb16B (L := L) (g := g) (hW 1052 (by simp))
  rw [execA_core (by rw [ht]; decide +kernel) rfl]
  rw [execLocal_int rfl]
  have h8 : (truncBits 16 (8#64 : BitVec 64)).toNat = 8 := by decide
  have hk : ((DType.int IType.u 16).kind? = some IType.s) = False := by simp [DType.kind?]
  simp only [List.map_cons, List.map_nil, fMulB]
  simp only [execInt, DType.width]
  rw [h1]
  cases rb16B (W 1052) <;> simp [bind, Except.bind, pure, Except.pure, Except.map, h8, hk,
    readBits]

/-- The address stretch 6528–6531 of the Bias round's P arrival. -/
private def itB : List Item :=
  [.fn opSel 1052 [637] fSelB, .fn opMul 5096 [1052] fMulB,
   .ibin .add .s 5097 (.reg 2535) (.reg 5096), .movI 5098 1]

private theorem itB_runOk : runOk (fun pc => kernel.code[pc]?) 6528 [637, 2535] itB = true := by
  decide +kernel

private def VB (L : Launch) (g : Nat) : Nat → Value := fun r =>
  if r = 637 then .pred (stg L g) else if r = 2535 then b32 L.sharedBase else .bits 32 0

private theorem itB_steps {L : Launch} {g : Nat} :
    StepsToS L g 6528 6532 [637, 2535] (VB L g) (runDom [637, 2535] itB) (runW itB)
      (runV (VB L g) itB) := by
  have hq : runReq (VB L g) itB = true := by
    cases h : stg L g <;>
      simp [runReq, itB, Item.req, Item.upd, Item.vals, Function.update, bitsOpnd, isBits, VB,
        h, b32, ibinOp, fSelB, fMulB, rb16B, okVal, Except.map] <;> decide
  have hv : RunOkV (VB L g) itB := by
    cases h : stg L g <;>
      simp [RunOkV, itB, Item.out, Item.upd, Item.vals, Function.update, VB, h, fSelB, fMulB,
        rb16B, Except.map, okVal, Item.one]
  exact run_stepsS (fun _ _ h => h) itB 6528 [637, 2535] (VB L g) itB_runOk rfl hq
    ⟨fnSel, fnMul, trivial, trivial, trivial⟩ hv

private theorem itB_5097 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    runV (VB L g) itB 5097 = b32 (L.sharedBase + (stS L g + 0)) := by
  have hs := hp.shared
  simp only [stS]
  cases h : stg L g <;>
    simp [itB, Item.upd, Item.vals, Function.update, VB, h, fSelB, fMulB, rb16B, Except.map,
      okVal, opBits, bitsOf, ibinVal, b32] <;>
    apply BitVec.eq_of_toNat_eq <;> simp [truncBits] <;> omega

private theorem itB_5098 {L : Launch} {g : Nat} :
    runV (VB L g) itB 5098 = .bits 32 (truncBits 32 (BitVec.ofInt 64 1)) := by
  simp [itB, Item.upd, Item.vals, Function.update]

/-- From the address stretch at 6528 the lane strictly reaches the Bias round's P arrival
`mbarrier.arrive [%r4037+96], %r4038` (pc 6532), which fires no undefined behaviour. -/
theorem notDead_parr6528 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6528) (hf : u.fault = none) (hsub : u.sub = 0) (hacc : u.acc = [])
    (h637 : u.regs 637 = some (.pred (stg L g))) (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    ¬ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  obtain ⟨t', hr, hpc', -, -, hf', -, hd⟩ := itB_steps (L := L) (g := g) u hpc hsub hacc hf (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [VB, h637]
    · simp [VB, h2535])
  have h97 : t'.regs 5097 = some (b32 (L.sharedBase + (stS L g + 0))) := by
    rw [hd 5097 (by decide +kernel), itB_5097 hp]
  have h98 : t'.regs 5098 = some (.bits 32 (truncBits 32 (BitVec.ofInt 64 1))) := by
    rw [hd 5098 (by decide +kernel), itB_5098]
  have hc : kernel.code[t'.pc]? = some Cert.Shard5.instr_mbarArrive_14 := by
    rw [hpc']; exact Cert.Shard5.code_mbarArrive_14
  have hloc := loc_blB hp (t := t') (r := 5097) (n := 0) (off := 96) (by decide) (by
    have := hp.shared; omega) (by decide) h97
  have hcnt : readBits L g t' 32 (.reg 5098) = .ok (truncBits 32 1) := by
    simp [readBits, readReg, h98, bind, Except.bind, pure, Except.pure]; decide
  obtain ⟨sc, htm⟩ := tmpl_mbar_arrive_at (A := Assumptions.all) hc hc (by simpa using hloc)
    (readBits_imm (n := 0) (by decide)) hcnt
  refine V5.Step.notDead_of_stop hr (out_event hf' hc rfl rfl) ?_
  rw [htm]; intro f h; cases h

/-- **The Bias round's first P-store wait is a strict step** (`pwst bias 0`, pc 6527): it
continues through the address stretch 6528–6531 to the P arrival 6532. -/
theorem stepFor_pwst_bias0 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.pwst .bias 0, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  obtain ⟨⟨hpc, hft, hsub, hacc, hst, hsr⟩, -⟩ := hat
  obtain ⟨hk, ha⟩ : k = 0 ∧ acc = [] := by
    rcases hi.1 with h | hm
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hm (by simp [Control.midOk, erase])
  subst hk ha
  have hc' : kernel.code[(warpCode p L g).pc ⟨.pwst .bias 0, v, 0, []⟩]? =
      some Cert.Shard5.instr_tc_32 := Cert.Shard5.code_tc_32
  obtain ⟨-, hu⟩ := site_tc_wait_st hc hc' (by rw [hp.block]) hf
  obtain rfl := Option.some.inj hu
  have h637 : t.regs 637 = some (.pred (stg L g)) := by
    have hB := hsr.2.2.2.2.2
    have := (hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by simp [erase, Site.pc, Rd.pc])).1
    rwa [show dstAt 5675 = 637 by decide +kernel] at this
  have h2535 : t.regs 2535 = some (b32 L.sharedBase) := by
    have := hst.2.2.2.2.1
    rwa [show dstAt 25 = 2535 by decide +kernel] at this
  exact notDead_parr6528 hp (by simp [PTX.next, hpc]; rfl) (by simpa [PTX.next] using hft)
    (by simpa [PTX.next, erase] using hsub) (by simpa [PTX.next, erase] using hacc)
    (by simpa [PTX.next] using h637) (by simpa [PTX.next] using h2535)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data


/-! # Strict steps (S8 Ws) -/


/-! # Strict steps of the softmax data machine: the plain round's wait (S8) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S8
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert

noncomputable section

private theorem execLocalA_core {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp op = true) :
    execLocalA Assumptions.all L g t op = execLocal L g t op := by
  rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hpc hop]
  simp [execLocalA, execLocalRule]

private theorem execInstr_core_eq {L : Launch} {g : Nat} {ins : Instr} {t : TState}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) (hop : Assumptions.coreOp ins.op = true) :
    execInstr Assumptions.all L g ins t = execInstr [] L g ins t := by
  unfold execInstr
  cases t.fault with
  | some _ => rfl
  | none =>
    cases guardHolds t ins.guard with
    | error _ => rfl
    | ok b =>
      cases b
      · rfl
      · by_cases hloc : ins.op.isLocal = true
        · simp only [hloc, ↓reduceIte]
          rw [execLocalA_core hpc hop]
          simp [execLocalA, execLocalRule]
        · simp only [hloc, Bool.false_eq_true, ↓reduceIte]

private theorem execPath_core_eq {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hcore : path.all (fun p =>
      !(Assumptions.swExp2Sites.contains p.1) && Assumptions.coreOp p.2.op) = true) :
    execPath Assumptions.all L g path t = execPath [] L g path t := by
  induction path generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hcore
    obtain ⟨⟨hns, hop⟩, htl⟩ := hcore
    simp only [execPath]
    split
    · rename_i hpc
      have hnot : t.pc ∉ Assumptions.swExp2Sites := by
        rw [hpc]; intro hm; rw [List.contains_iff_mem.mpr hm] at hns; cases hns
      rw [execInstr_core_eq hnot hop]
      cases execInstr [] L g hd.2 t with
      | none => rfl
      | some u => exact ih htl
    · rfl

private theorem execInstr_selp_bits {L : Launch} {g d p w : Nat} {ik : IType} {a b : Opnd}
    {pc : Nat} {regs : Nat → Option Value} {cf : Option Bool} {c : Bool} {xa xb : BitVec 64}
    (hl : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).isLocal = true)
    (hr : regs p = some (.pred c))
    (ha : readValue L g { pc := pc, regs := regs, cf := cf } w a = .ok (.bits w xa))
    (hb : readValue L g { pc := pc, regs := regs, cf := cf } w b = .ok (.bits w xb))
    (hw : (Value.bits w xa).bytes = w / 8) (hwb : (Value.bits w xb).bytes = w / 8) :
    execInstr [] L g ⟨none, .int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩⟩
        { pc := pc, regs := regs, cf := cf } =
      some (TState.mk (pc + 1)
        (Function.update regs d (some (.bits w (if c then xa else xb)))) cf 0 [] none) := by
  have hrule : (Op.int ⟨.selp, .int ik w, false, [some d], [a, b, .reg p]⟩).rule =
      some .threadMove := rfl
  simp only [execInstr, guardHolds, hl, ↓reduceIte, execLocalA, execLocalRule,
    List.findSome?_nil, execLocal, hrule, execMove, bind, Except.bind, pure, Except.pure,
    readReg, hr, DType.width, PTX.next, setReg]
  cases c <;> simp [ha, hb, hw, hwb]

local macro "pcc_sm_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | pcc_unroll_step [$ts,*]
    | (apply PTX.V5.Cert.execPath_step
       (on_goal 1 => first
         | rfl
         | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
         | omega)
       (on_goal 1 =>
         apply execInstr_selp_bits rfl
         · pcc_read_eval [$ts,*]
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · rfl
         · rfl))))

local macro "pcc_sm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try dsimp only at *
    try rw [execPath_core_eq (by decide +kernel)]
    try (conv_lhs => arg 4; simp only [List.drop, List.take, List.append, $ts,*])
    try (conv_lhs => arg 5; simp only [PTX.next, setReg, mbarStateDest, Site.pc, Rd.pc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd])
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sm_step [PTX.next, setReg, w32, Function.update, $ts,*])
    try rfl))


local macro "sd_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

local macro "sd_sbi" : tactic => `(tactic| (sd_upd; simp [sbSi, sbS, stg, addi, add32, sel16,
  scmpi, compare, sbW, r32, i32, truncBits]))

private theorem stS_cases (L : Launch) (g : Nat) : stS L g = 0 ∨ stS L g = 8 := by
  unfold stS; split <;> simp

/-- The stage's barrier word at offset `n` as a shared address. -/
private theorem sbSi_val {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) {n : Nat}
    (hn : n < 1000) : sbSi L g n = b32 (L.sharedBase + (stS L g + n)) := by
  have hs := hp.shared.2.1
  simp only [sbSi, b32, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [addi, sbS, stS, add32, sel16, r32, truncBits, sbW]
  cases stg L g <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_ofInt] <;> norm_num <;> omega

private theorem tmS_tab8 : ∀ T : Fin 256,
    (or32 (sel (scmpi .gt .s (BitVec.ofNat 64 (T.val / 32)) 3) (i32 128) (i32 0))
      (andi (shl (truncBits 32 (BitVec.ofNat 64 T.val)) 16) 6291456)) =
      BitVec.ofNat 64 (2 ^ 21 * (T.val % 128 / 32) + 128 * (T.val / 128)) := by
  decide +kernel

/-- The stage's Tensor Memory base address of a softmax lane. -/
private theorem tmS_eq8 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : g % L.block / 32 < 8) :
    tmS L g = BitVec.ofNat 64 (2 ^ 21 * (g % 512 % 128 / 32) + 128 * (g % 512 / 128)) := by
  have hb := hp.block
  have hT : g % 512 < 256 := by rw [hb] at hw; omega
  have h := tmS_tab8 ⟨g % 512, hT⟩
  simp only at h
  rw [← h]
  simp only [tmS, stg, warpW, tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, hb]

/-- The base address is a valid `32x32b` address of the lane's warp. -/
private theorem tmS_ok {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hw : g % L.block / 32 < 8) :
    w32 (tmS L g) = b32 (2 ^ 21 * (g % 512 % 128 / 32) + 128 * (g % 512 / 128)) ∧
      2 ^ 21 * (g % 512 % 128 / 32) + 128 * (g % 512 / 128) < 2 ^ 32 ∧
      tcDataAddressOk L g .s32x32b
        (2 ^ 21 * (g % 512 % 128 / 32) + 128 * (g % 512 / 128)) = true := by
  have hb := hp.block
  have hT : g % 512 < 256 := by rw [hb] at hw; omega
  refine ⟨by rw [tmS_eq8 hp hw]; rfl, by omega, ?_⟩
  have h2 : (2097152 * (g % 128 / 32) + 128 * (g % 512 / 128)) / 65536 = 32 * (g % 128 / 32) := by
    omega
  simp [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, laneBase, TcShape.lanes, hb, h2]
  omega

set_option maxRecDepth 8192 in
private theorem ws_regs {p : Params} {L : Launch} {g : Nat} {v : Control.V} {t : TState}
    {pc : Nat} (h : Control.PlainRegs p L g v pc t) :
    t.regs 5126 = some (sbSi L g 80) ∧ t.regs 5180 = some (w32 (tmS L g)) ∧
      t.regs 7253 = some (w32 v.spar) := by
  obtain ⟨h75, -, -, h66, -, -, -, -, -, -, -, -, h23, -⟩ := h
  exact ⟨h75, h66, h23⟩

/-- **The plain round's barrier wait is a strict step** (`ws plain`, pc 6676): on failure the
lane branches back to the wait, on success it reaches the first score load 6679. -/
theorem stepFor_ws_plain {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (v : V) (k : Fin 4) (acc : List Value) (e : Event) :
    (warpCode p L g).StepFor ⟨.ws .plain, v, k, acc⟩ e := by
  refine V5.Step.stepFor_of_notDead (warpCode_stepAt hp hg _) ?_
  intro t u ins hat hi hc hf
  have hw : g % L.block / 32 < 8 := hi.2
  obtain ⟨⟨hpc, hft, hsub, hacc, hst, -, -, -, hpl⟩, -⟩ := hat
  obtain ⟨hk, ha⟩ : k = 0 ∧ acc = [] := by
    rcases hi.1 with h | hm
    · exact ⟨h.1, h.2.1⟩
    · exact absurd hm (by simp [Control.midOk, erase])
  subst hk ha
  obtain ⟨h26, h80, h53⟩ := ws_regs (v := v.ctl) hpl
  have hs := hp.shared
  have hc8 := stS_cases L g
  have h26' : t.regs 5126 = some (b32 (L.sharedBase + (stS L g + 80))) := by
    rw [h26, show (80 : Int) = ((80 : Nat) : Int) from rfl, sbSi_val hp (by norm_num)]
  have hm := mbarLoc_b32 (L := L) (g := g) h26' (by omega) (by omega)
  have hq : readBits L g t 32 (.reg 7253) = .ok (truncBits 32 v.ctl.spar) := by
    simp [readBits, readReg, h53, w32, bind, Except.bind, pure, Except.pure]
  have hc' : kernel.code[(warpCode p L g).pc ⟨.ws .plain, v, 0, []⟩]? =
      some Shard5.instr_mbarWait_40 := Shard5.code_mbarWait_40
  obtain ⟨ok, sc, -, hu⟩ := site_mbar_wait_at (A := Assumptions.all) hc hc' hm hq hf
  obtain rfl := Option.some.inj hu
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  dsimp only at hpc hft hsub hacc h26' h80 h53
  simp only [erase, Site.pc, Rd.pc] at hpc hsub hacc
  subst hpc hft hsub hacc
  obtain ⟨a26, a80, aok⟩ := tmS_ok hp hw
  cases ok
  · -- failure: back to the wait
    obtain ⟨t', hx, hpc', hf', h26t, h53t⟩ : ∃ t', execPath Assumptions.all L g
        (Paths5.path_entry_801 ++ Paths5.path_entry_802) (PTX.next (setReg
          ⟨6676, regs, cf, 0, [], none⟩ 9821 (.pred false))) = some t' ∧ t'.pc = 6676 ∧
        t'.fault = none ∧ t'.regs 5126 = regs 5126 ∧ t'.regs 7253 = regs 7253 := by
      refine ⟨_, by pcc_sm [Paths5.path_entry_801, Paths5.path_entry_802], rfl, rfl,
        by sd_upd, by sd_upd⟩
    have hr := run_rtg (runPath_generic
      (PTX.V5.Cert.checkCodeTable_append Paths5.path_entry_801_ok Paths5.path_entry_802_ok) hx)
    have hc2 : kernel.code[t'.pc]? = some Shard5.instr_mbarWait_40 := by
      rw [hpc']; exact Shard5.code_mbarWait_40
    have hm' := mbarLoc_b32 (L := L) (g := g) (t := t') (h26t.trans h26') (by omega) (by omega)
    have hq' : readBits L g t' 32 (.reg 7253) = .ok (truncBits 32 v.ctl.spar) := by
      simp [readBits, readReg, h53t, h53, w32, bind, Except.bind, pure, Except.pure]
    obtain ⟨sc', htm⟩ := tmpl_mbar_wait_at (A := Assumptions.all) hc2 hc2 hm' hq'
    refine V5.Step.notDead_of_stop hr (out_event hf' hc2 rfl rfl) ?_
    rw [htm]; intro f h; cases h
  · -- success: the first score load
    obtain ⟨t', hx, hpc', hf', hs', h80t⟩ : ∃ t', execPath Assumptions.all L g
        Paths5.path_entry_801 (PTX.next (setReg
          ⟨6676, regs, cf, 0, [], none⟩ 9821 (.pred true))) = some t' ∧ t'.pc = 6679 ∧
        t'.fault = none ∧ t'.sub = 0 ∧ t'.regs 5180 = regs 5180 := by
      refine ⟨_, by pcc_sm [Paths5.path_entry_801], rfl, rfl, rfl, by sd_upd⟩
    have hr := run_rtg (runPath_generic Paths5.path_entry_801_ok hx)
    have hc2 : kernel.code[t'.pc]? = some Shard5.instr_tc_35 := by
      rw [hpc']; exact Shard5.code_tc_35
    have hwt : Assumptions.all.any (·.tcLdWait t'.pc) = true := by
      rw [hpc', Assumptions.all_tcLdWait]; kernel_rfl
    have hb : L.block % 32 = 0 := by rw [hp.block]
    have hreg : t'.regs 5180 = some (b32 (2 ^ 21 * (g % 512 % 128 / 32) +
        128 * (g % 512 / 128))) := by rw [h80t, h80, a26]
    have htm := tmpl_tc_ld_wait0 (A := Assumptions.all) hc2 hc2 hwt hs' (fun _ h => by cases h)
      hb hreg a80 rfl aok
    refine V5.Step.notDead_of_stop hr (out_event hf' hc2 rfl rfl) ?_
    rw [htm]; intro f h; cases h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S8


/-! # Strict steps (C11 Glue) -/


/-! # The strict chain along a thread's trace with a carried invariant

`SiteMachine.strictQ_fromPc` needs `StepForQ` at every state of a class closed under steps; here
it is needed only at the states the machine reaches on the thread's own trace, each for its own
event (`strictQ_run`). `Frame.strictQ_site`: an event at a followed state fires from a concrete
state of its site that satisfies the invariant. -/

namespace PTX.V5.SiteMachine
open PTX PTX.V5.Core

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
  {C : SiteMachine mode K A L g}

/-- **The strict chain along a fixed event list `F`** with the invariant `Q`. -/
theorem strictQ_run (hC : C.Sound) {Q : TState → Prop} {F : List Event}
    (hS : ∀ pre d e rest d', pre ++ e :: rest = F →
      C.toMachine.after (some C.init) pre = some (some d) → C.next d e = some (some d') →
      C.StepForQ Q (fun _ => True) d e)
    {t : TState} {es : List Event} {o : Option TState} (hr : Run K A L g t es o) :
    ∀ {pre : List Event} {d : C.D}, pre ++ es = F →
      C.toMachine.after (some C.init) pre = some (some d) →
      (∃ t1, Relation.ReflTransGen (Tau K A L g) t t1 ∧ C.AtD d t1 ∧ C.inv d ∧ Q t1) →
      ∀ {n : Nat} {dn : C.D} {e' : Event},
      C.toMachine.after (some d) (es.take n) = some (some dn) → es[n]? = some e' →
      ∃ t1 o', C.AtD dn t1 ∧ C.inv dn ∧ Q t1 ∧ EStep K A L g t1 e' o' := by
  induction hr with
  | nil t => intro pre d _ _ _ n dn e' _ h; simp at h
  | @step t t1 t2 e0 rest o hl he hrest ih =>
    intro pre d hF hpre hland n dn e' hafter hn
    obtain ⟨s1, hl1, ha1, hi1, hq1⟩ := hland
    obtain rfl := stop_unique hl hl1 (stops_of_estep he) (stops_of_atD hC.steps ha1 hi1)
    cases n with
    | zero =>
      rw [List.take_zero] at hafter
      change some (some _) = some (some _) at hafter
      obtain rfl := Option.some.inj (Option.some.inj hafter)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨_, _, ha1, hi1, hq1, he⟩
    | succ n =>
      simp only [List.take_succ_cons] at hafter
      simp only [List.getElem?_cons_succ] at hn
      change (C.next d e0).bind _ = _ at hafter
      rcases hn0 : C.next d e0 with _ | _ | d1
      · rw [hn0] at hafter; cases hafter
      · rw [hn0] at hafter
        change C.toMachine.after none _ = _ at hafter
        rw [after_none] at hafter; cases hafter
      · rw [hn0] at hafter
        obtain ⟨ins, hc, hf⟩ := fired_of_atD hC.steps ha1 hi1 he
        rcases hS pre d e0 rest d1 hF hpre hn0 ins ha1 hi1 hc hq1 trivial hf with
          ⟨d1', t', hn1, hl', ha', hi', hq'⟩ | ⟨hn1, -⟩
        · rw [hn0] at hn1
          obtain rfl := Option.some.inj (Option.some.inj hn1)
          refine ih (pre := pre ++ [e0]) (by rw [List.append_assoc]; exact hF) ?_
            ⟨t', hl', ha', hi', hq'⟩ hafter hn
          refine (Core.Machine.after_snoc _ _ _ _).trans ?_
          rw [hpre]
          change C.next d e0 = _
          rw [hn0]
        · rw [hn0] at hn1; cases hn1
  | @last t t1 e hl he =>
    intro pre d hF hpre hland n dn e' hafter hn
    obtain ⟨s1, hl1, ha1, hi1, hq1⟩ := hland
    obtain rfl := stop_unique hl hl1 (stops_of_estep he) (stops_of_atD hC.steps ha1 hi1)
    cases n with
    | zero =>
      rw [List.take_zero] at hafter
      change some (some _) = some (some _) at hafter
      obtain rfl := Option.some.inj (Option.some.inj hafter)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      exact ⟨_, _, ha1, hi1, hq1, he⟩
    | succ n => simp at hn

end PTX.V5.SiteMachine

namespace PTX.V5.Frame
open PTX PTX.V5.Core

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
  {C : (g : Nat) → SiteMachine mode K A L g} {X : Execution} {g k : Nat}

/-- **An event at a followed state fires from a concrete state of its site satisfying `Q`**,
when every step of the thread's followed states (with a successor) is strict with `Q` carried. -/
theorem strictQ_site {mem0 : Mem0} (hC : ∀ g < L.threads, (C g).Sound)
    (hX : Consistent L K A mem0 X) {Q : TState → Prop} {e : Event} {σ : (C g).D}
    (he : X.get (g, k) = some e) (hσ : stateAt C X g k = some (some σ))
    (hstart : ∃ t, Relation.ReflTransGen (Tau K A L g) {} t ∧ (C g).AtD (C g).init t ∧
      (C g).inv (C g).init ∧ Q t)
    (hstep : ∀ j dj ej d', X.get (g, j) = some ej →
      stateAt C X g j = some (some dj) → (C g).next dj ej = some (some d') →
      (C g).StepForQ Q (fun _ => True) dj ej) :
    ∃ t o ins, (C g).AtD σ t ∧ (C g).inv σ ∧ Q t ∧ K.code[(C g).pc σ]? = some ins ∧
      Fires ((C g).pc σ) (eventTmpl A L g t ins.op) e o := by
  have hg := lt_of_get hX he
  obtain ⟨o0, hr⟩ := hX.thr g hg
  have hS : ∀ pre d e rest d', pre ++ e :: rest = X.tr g →
      (C g).toMachine.after (some (C g).init) pre = some (some d) →
      (C g).next d e = some (some d') → (C g).StepForQ Q (fun _ => True) d e := by
    intro pre d e0 rest d' hF hpre hn
    have hget : X.get (g, pre.length) = some e0 := by
      change (X.tr g)[pre.length]? = some e0
      rw [← hF]; simp
    have hst : stateAt C X g pre.length = some (some d) := by
      unfold stateAt
      rw [← hF, List.take_left' rfl]
      exact hpre
    exact fun {_ _} => hstep _ d e0 d' hget hst hn
  obtain ⟨t, o, ha, hi, hq, hes⟩ := SiteMachine.strictQ_run (hC g hg) hS hr
    (pre := []) (by simp) rfl hstart (n := k) (by exact hσ) he
  obtain ⟨ins, hc, hf⟩ := SiteMachine.fired_of_atD (hC g hg).steps ha hi hes
  exact ⟨t, o, ins, ha, hi, hq, hc, hf⟩

end PTX.V5.Frame

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The value machine's steps of role `r` out of its followed states are strict with the
invariant `Q g` carried** (`SiteMachine.StepForQ`). -/
@[expose] def CodeStrictQ (p : Params) (L : Launch) (X : Execution) (r : Role)
    (Q : Nat → TState → Prop) : Prop :=
  ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r → ∀ j (d : (Thread.role p L g r).D) e d',
    X.get (g, j) = some e →
    V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨r, d⟩)) →
    (Thread.role p L g r).next d e = some (some d') →
    (Thread.role p L g r).StepForQ (Q g) (fun _ => True) d e

/-- The invariant holds at every concrete state of every startup site (in particular at the
start and at the hand-off into a role). -/
@[expose] def StartQ (p : Params) (L : Launch) (Q : Nat → TState → Prop) : Prop :=
  ∀ g < L.threads, ∀ (s : Startup.D) t, (Startup.code p L g).AtD s t → Q g t

/-- **A role's statement of `noUb` from its value machine with a carried invariant**: as
`roleNoUb_code`, with `CodeStrictQ` (strict steps carrying `Q`) for `CodeStrict` and the site
obligation needed only at concrete states satisfying `Q`. -/
theorem roleNoUb_codeQ (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {r : Role} {Q : Nat → TState → Prop} (hq0 : StartQ p L Q) (hs : CodeStrictQ p L X r Q)
    (hsite : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = r →
      ∀ k (d : (Thread.role p L g r).D) e t o ins,
      X.get (g, k) = some e →
      V5.Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨r, d⟩)) →
      (Thread.role p L g r).AtD d t → (Thread.role p L g r).inv d → Q g t →
      kernel.code[(Thread.role p L g r).pc d]? = some ins →
      Fires ((Thread.role p L g r).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
      ∀ f, e.kind ≠ .ub f)
    (hf : CodeFollows p L X r) (hstop : RoleStop p L X r) : RoleNoUb p L X r := by
  intro g hg hw k d e he hσ
  have hub : ∀ f, e.kind ≠ .ub f := by
    obtain ⟨s, hs0, hse⟩ := hf g hg hw k _ hσ
    rcases s with s0 | ⟨i, dd⟩
    · cases hse
    · have hi := Thread.no_stub_code hp hX hg hs0
      rw [hw] at hi
      subst hi
      have hstep : ∀ j dj ej d', X.get (g, j) = some ej →
          V5.Frame.stateAt (Thread.code p L) X g j = some (some dj) →
          (Thread.code p L g).next dj ej = some (some d') →
          (Thread.code p L g).StepForQ (Q g) (fun _ => True) dj ej := by
        intro j dj ej d' hej hdj hn
        rcases dj with s1 | ⟨i1, d1⟩
        · have hn0 : (Startup.code p L g).next s1 ej ≠ some none := fun h0 => by
            rw [Thread.br_next_inl] at hn
            change ((Startup.code p L g).next s1 ej).map _ = _ at hn
            rw [h0] at hn; cases hn
          have hP : Thread.exit L g s1 = none →
              (Startup.code p L g).StepForQ (Q g) (fun _ => True) s1 ej := by
            intro hx t u ins hat hinv hc _ _ hfi
            have hne : ∀ r', s1.site ≠ .enter r' := fun r' hr' => by
              simp [Thread.exit, hr'] at hx
            rcases Startup.stepFor hp hne ej ins hat hinv hc hfi with
              (h0 | ⟨d', t', h1, h2, h3, h4⟩) | h5
            · exact absurd h0 hn0
            · exact .inl ⟨d', t', h1, h2, h3, h4, hq0 g hg _ t' h3⟩
            · exact .inr h5
          have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.role p L g)
              (Thread.exit L g)).StepForQ (Q g) (fun _ => True) (.inl s1) ej :=
            SiteMachine.branch_inl_stepForQ hP (Thread.handoff hp hg)
          exact @h2
        · have hi1 := Thread.no_stub_code hp hX hg hdj
          rw [hw] at hi1
          subst hi1
          rcases hm : (Thread.role p L g _).next d1 ej with _ | _ | d1'
          · rw [Thread.br_next_inr, hm] at hn; cases hn
          · rw [Thread.br_next_inr, hm] at hn; cases hn
          · have h2 : (SiteMachine.branch (Startup.code p L g) (Thread.role p L g)
                (Thread.exit L g)).StepForQ (Q g) (fun _ => True) (.inr ⟨i1, d1⟩) ej :=
              fun ins ha hi hc hq hw' hfi => SiteMachine.branch_inr_stepForQ
                (P := Startup.code p L g) (R := Thread.role p L g) (exit := Thread.exit L g)
                (Q := Q g) (Wf := fun _ => True) (i := i1) (d := d1) (e := ej)
                (fun {_ _} => hs g hg hw j d1 ej d1' hej hdj hm) ins ha hi hc hq hw' hfi
            exact @h2
      obtain ⟨t, o, ins, hat, hin, hq, hc, hfi⟩ :=
        V5.Frame.strictQ_site (fun _ hg' => Thread.sound hp hg') hX he hs0
        (by
          obtain ⟨t, ht, ha, -⟩ := Startup.start_atD (g := g) hp
          exact ⟨t, ht, ha, by simp [SiteMachine.enter, Thread.exit], hq0 g hg _ t ha⟩) hstep
      exact hsite g hg hw k dd e t o ins he hs0 hat hin hq hc hfi
  exact ⟨hub, hstop g hg hw k d e he hσ hub⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.NoUb

namespace PTX.V5.Step
open PTX PTX.V5.Core

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **A `StepAtL` step is strict with a carried invariant** once every continuing post-state runs
unfaulted, to a non-local site instruction whose guard holds, at a state satisfying `Q`. -/
theorem StepAtL.stepForQ {C : SiteMachine .deferred K A L g} (hS : ∀ d, C.StepAt d) {d : C.D}
    {e : Event} {d0 : C.D} (h : StepAtL C d) (hn : C.next d e = some (some d0))
    {Q : TState → Prop}
    (hl : ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Q t → Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      ∃ t' ins', Relation.ReflTransGen (Tau K A L g) u t' ∧ t'.fault = none ∧
        K.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
        guardHolds t' ins'.guard = .ok true ∧ Q t') :
    C.StepForQ Q (fun _ => True) d e := by
  intro t u ins ha hi hc hq _ hf
  obtain ⟨t2, ins', hr2, hf2, hc2, hl2, hg2, hq2⟩ := hl ins ha hi hc hq hf
  rcases h.step ins ha hi hc hf with (h1 | ⟨d', t', hn', hr, hg⟩) | h4
  · rw [hn] at h1; cases h1
  · rcases hg with ⟨ha', hi'⟩ | hfa
    · have hs1 := SiteMachine.stops_of_atD hS ha' hi'
      have hs2 : Stops K A L g t2 := ⟨_, out_event hf2 hc2 hg2 hl2⟩
      obtain rfl := stop_unique hr hr2 hs1 hs2
      exact .inl ⟨d', t', hn', hr, ha', hi', hq2⟩
    · exact absurd ⟨t', hr, hfa⟩ (not_faultEnd hr2 hf2 hc2 hl2 hg2)
  · exact .inr h4

end PTX.V5.Step

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.CorrStrict
open PTX PTX.V5 PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The landing obligation with a carried invariant**: from a concrete state of `d` satisfying
`Q`, every post-event state runs unfaulted to a non-local site instruction whose guard holds, at
a state satisfying `Q`. -/
@[expose] def CorrLandQ (p : Params) (L : Launch) (g : Nat) (Q : TState → Prop)
    (d : Correction.D) (e : Event) : Prop :=
  ∀ {t u : TState} (ins : Instr), (Correction.Data.code p L g).AtD d t →
    (Correction.Data.code p L g).inv d →
    kernel.code[(Correction.Data.code p L g).pc d]? = some ins → Q t →
    Fires ((Correction.Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e
      (some u) →
    ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.fault = none ∧
      kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
      guardHolds t' ins'.guard = .ok true ∧ Q t'

/-- **`CodeStrictQ` for the correction lanes** from the landing obligations with `Q` at the
followed value states that step. -/
theorem codeStrictQ_corr (hp : Pre p L m) {Q : Nat → TState → Prop}
    (hl : ∀ g < L.threads, Role.ofWarp (Thread.warp L g) = .correction →
      ∀ j (d : Correction.D) e (d' : Correction.D), X.get (g, j) = some e →
      V5.Frame.stateAt (Thread.code p L) X g j = some (some (.inr ⟨.correction, d⟩)) →
      (Correction.Data.code p L g).next d e = some (some d') → CorrLandQ p L g (Q g) d e) :
    NoUb.CodeStrictQ p L X .correction Q := by
  intro g hg hw j d e d' he hs hn
  exact StepAtL.stepForQ (fun d => (Correction.Data.stepAtL hp hg d).stepAt)
    (Correction.Data.stepAtL hp hg d) hn
    (fun ins ha hi hc hq hf => hl g hg hw j d e d' he hs hn ins ha hi hc hq hf)

end
end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.CorrStrict

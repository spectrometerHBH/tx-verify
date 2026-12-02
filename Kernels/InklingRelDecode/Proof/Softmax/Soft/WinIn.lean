-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Machine
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Step.OutRun
import Lemmas.V5.Domain.Ops
import Lemmas.Exec.Execution.TraceProjection
public import Kernels.InklingRelDecode.Proof.Common.BiasEntry
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Bias
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowSnapshot
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.RescaleState

/-! ## Softmax.Soft.WinIn -/

section

-- domain: valid-rows
public section

/-! # The inputs of the first window read as the exact scores, biases and scale

With the score words of the value state the loads of the trace returned and the bias words the
loads left, the registers the first window reads are the pairs of those, as `BiasIn` says. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Step (erealValue_coe)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption Control Data

variable {Q : Params} {L : Launch} {g : Nat} {e : Control.Entry}

theorem BW.bw {v : Value} {b : ℝ} (h : BW v b) : Bw v := by
  rcases h with h | ⟨h, -⟩
  · exact .inl ⟨b, h⟩
  · exact .inr h

theorem BW.read {v : Value} {b : ℝ} (h : BW v b) :
    readEReal .bf16 v = some (.ok (b : EReal)) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · simp [readEReal, pure, Except.pure]
  · have hz := classify_bits (fmt := .bf16) (n := 0) (x := .zero false) (by decide) (by decide)
    change classify .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
    change readEReal.ofDatum (classify .bf16 (.bits 16 (BitVec.ofNat 64 0))) = _
    rw [hz]; rfl

/-- **The first window's inputs are the exact scores, biases and reciprocal scale.** -/
theorem bias_in_w1 {m : Mem0} (hp : Pre Q L m) {d : Data.D} {S β : Nat → ℝ}
    (hs : ∀ j < 64, d.v.s[j]? = some (.float .f32 (S j)))
    (hc : ∀ j < 64, BW (d.v.cur j) (β j)) :
    BiasIn (w1V e L g d) S β (1 / Q.scale) := by
  have sget : ∀ j < 64, d.v.s.getD j (b32 0) = .float .f32 (S j) := fun j hj => by
    rw [List.getD_eq_getElem?_getD, hs j hj]; rfl
  have cev : ∀ x : ℝ, Ev (.float .f32 x) (x : EReal) := fun x => ⟨(erealValue_coe x).symm,
    EReal.coe_ne_top _⟩
  have pk : ∀ r, 1916 ≤ r → r < 1948 → w1V e L g d r =
      packV (d.v.cur (2 * (r - 1916))) (d.v.cur (2 * (r - 1916) + 1)) := fun r h1 h2 => by
    rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (pack_mem (canon d) h1 h2)]
    rfl
  refine ⟨fun r h1 h2 => ?_, fun r h1 h2 => ?_, fun r h1 h2 => ?_, ?_⟩
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (score_mem (canon d) h1 h2)]
    change PE (joinValue (d.v.s.getD _ _) (d.v.s.getD _ _)) _ _
    rw [sget (2 * (r - 2447)) (by omega), sget (2 * (r - 2447) + 1) (by omega)]
    exact pe_join (cev _) (cev _)
  · have a1 : 2 * (r - 1916) < 64 := by omega
    have a2 : 2 * (r - 1916) + 1 < 64 := by omega
    rw [pk r h1 h2, packV_split (BW.bw (hc _ a1)) (BW.bw (hc _ a2))]
    exact BW.read (hc _ a1)
  · have a1 : 2 * (r - 1916) < 64 := by omega
    have a2 : 2 * (r - 1916) + 1 < 64 := by omega
    rw [pk r h1 h2, packV_split (BW.bw (hc _ a1)) (BW.bw (hc _ a2))]
    exact BW.read (hc _ a2)
  · have hs := scaleVal_float (L := L) hp
    have h0 : Q.scale ≠ 0 := hp.scalePos.ne'
    rw [w1V, lookupD_mem (base_once (canon d) (by simp)) (step_mem (canon d)), derV_1960 hs h0]
    exact pe_join (cev _) (cev _)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.EntGlue -/

section

public section

/-! # What the entry of a softmax state says about the launch

At a softmax state of a data lane the entry's split, number of splits and first block with relative
logits are the launch's, the words past the first token are the request's `past`, and the entry's
iteration count is the launch's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32

theorem sub_b32 (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 32) :
    Prologue.Control.subValue (b32 a) (b32 b) = b32 (a - b) := by
  have w1 : Lib.word (b32 a) = W a := r32_W ha
  have w2 : Lib.word (b32 b) = W b := r32_W (by omega)
  show Value.bits 32 (sub32 (Lib.word (b32 a)) (Lib.word (b32 b))) = _
  rw [w1, w2, sub32_W hab ha]
  rfl

/-- **The entry of a softmax state is the launch's.** -/
theorem ent_glue {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {w : Value}
    {ent : Control.Entry} {d : Control.D} {n}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n))) :
    EntSp Q L g ent ∧
      ent.prior = Data.w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ) ∧
      ent.limit = Q.numIters ((L.ctaidOf (g / L.block)).get .z)
        ((L.ctaidOf (g / L.block)).get .x) ∧
      ent.qlen = Q.qLen ((L.ctaidOf (g / L.block)).get .z) := by
  have nums := reached_numbers hp hX hg hk hs
  have words := reached_words hp hX hg hk hs
  obtain ⟨-, first, qlen⟩ := nums
  obtain ⟨d1, h1, seq, last⟩ := words
  have first' : d1.first = b32 (Q.qStart ((L.ctaidOf (g / L.block)).get .z)) := by
    rw [h1] at first; exact first
  obtain ⟨hnb, -⟩ := entry_nbias hp hg first' last seq
  obtain ⟨hx, hy, hz⟩ := Lib.coordinate_bounds hp hg
  have lim := reached_limit hp hX hg hk hs
  have mono := hp.cuMono _ hz
  have bound := (Lib.qStart_mono hp (r := (L.ctaidOf (g / L.block)).get .z + 1)
    (r' := Q.b) (by omega) le_rfl).trans hp.cuEnd
  have len := hp.qLenSeq _ hz
  have seqb := hp.seqRange _ hz
  have tok := hp.nTokRange
  refine ⟨⟨by rw [h1]; rfl, by rw [h1]; rfl, by rw [h1]; exact hnb⟩, ?_, lim, qlen⟩
  rw [h1]
  show Prologue.Control.subValue d1.seq (Prologue.Control.subValue d1.last d1.first) = _
  rw [first', last, seq, sub_b32 _ _ mono (by omega)]
  change Prologue.Control.subValue (b32 _) (b32 (Q.qLen _)) = _
  rw [sub_b32 _ _ len (by omega)]
  exact Data.b32_iw (by omega)

/-- **A row of the request loads** for the entry's control. -/
theorem valid_row {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}
    (hq : ent.qlen = Q.qLen ((L.ctaidOf (g / L.block)).get .z))
    (hle : Q.qLen ((L.ctaidOf (g / L.block)).get .z) ≤ 10)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.softRow (g % L.block))) :
    Control.validRow ent (g % L.block) = true := by
  obtain ⟨h1, h2⟩ := hv
  have tk : ∀ r < 64, r * 43 / 256 = r / 6 := by decide
  have h3 : Control.token (g % L.block) = Lib.softRow (g % L.block) / 6 :=
    tk (Control.row (g % L.block)) (by unfold Control.row; omega)
  have h4 : Control.row (g % L.block) < 60 := h1
  simp only [Control.validRow, Control.tokenFits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h4, ?_, by omega⟩
  rw [hq, h3]
  exact h2

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

/-! ## Softmax.Soft.WinMax -/

section

-- domain: valid-rows
public section

/-! # The first window's maximum is the lane's half maximum

From the score and bias words of the value state, the sent word (register 1520 at the shuffle
of pc 1838) is the exact maximum of the lane's 64 columns over the visible keys. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat} {ent : Control.Entry}

theorem canon_canon (d : Data.D) : canon (canon d) = canon d := by
  simp [canon, m0]

theorem w1V_canon (d : Data.D) : w1V ent L g (canon d) = w1V ent L g d := by
  simp [w1V, canon_canon]

/-- **The first window's pairs are the exact scores**, on the words of the scores, biases and
mask: register `2447 + j` holds columns `2 j` and `2 j + 1` of the lane's half. -/
theorem w1_cols {m : Mem0} (hp : Pre Q L m) {y : Data.D} (E : EntSp Q L g ent)
    (hP : ent.prior = w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ))
    (ht : g % L.block < 256) (hn : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z))
    (hseq : Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 511 < 2 ^ 31)
    (hs : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)))
    (hc : ∀ j < 64, BW (y.v.cur j) (Lib.laneBias Q L g y.c.i j)) :
    ∃ W, vFin (w1V ent L g y) = runM.V' W ∧ PairsEv W (fun c => Lib.colX Q
      ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
      (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) y.c.i
      (64 * (g % L.block / 16 % 2) + c)) ∧
      (∃ q, vFin (w1V ent L g y) 179 = .pred q) ∧ ∃ q, vFin (w1V ent L g y) 180 = .pred q := by
  have bi := bias_in_w1 (e := ent) (g := g) hp hs hc
  obtain ⟨hsp, hsc⟩ : 0 < Q.splits ∧ 0 < Q.scale := ⟨hp.splitsPos, hp.scalePos⟩
  have hb1 := E.split
  have hb2 := E.splits
  have hb3 := E.nbias
  have tk : Control.token (g % L.block) = Lib.softRow (g % L.block) / 6 := by
    have : ∀ r < 64, r * 43 / 256 = r / 6 := by decide
    exact this (Control.row (g % L.block)) (by unfold Control.row; omega)
  have hnb : Q.nBias ((L.ctaidOf (g / L.block)).get .z) =
      (Q.past ((L.ctaidOf (g / L.block)).get .z) - 1023) / 128 := rfl
  have hbl : Q.blocks ((L.ctaidOf (g / L.block)).get .z) * 128 ≤
      Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 127 := by
    unfold Params.blocks; omega
  have hpast : Q.past ((L.ctaidOf (g / L.block)).get .z) ≤
      Q.seqK ((L.ctaidOf (g / L.block)).get .z) := Nat.sub_le _ _
  have n1 : ent.split + y.c.i * ent.splits =
      Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x := by
    rw [hb1, hb2]; ring
  have hb : (ent.split + (canon y).c.i * ent.splits) * 128 + 127 < 2 ^ 31 := by
    change (ent.split + y.c.i * ent.splits) * 128 + 127 < 2 ^ 31
    omega
  have p96 := pick96_iff (e := ent) (L := L) (g := g) (d := canon y) rfl
    (by change ((ent.split + y.c.i * ent.splits : Nat) : ℤ) < 2 ^ 31; omega) (by omega)
  have p97 := pick97_iff (e := ent) (L := L) (g := g) (d := canon y) rfl hP hb (by omega)
    (by omega)
  have mi := maskIn_w1 (e := ent) (L := L) (g := g) (d := canon y) rfl hP ht (by omega)
  rw [w1V_canon] at p96 p97 mi
  obtain ⟨W, hvf, hpe⟩ := w1_pairs bi mi
  have heq : ∀ c < 64, w1Score (w1V ent L g y) (Lib.laneScore Q L g y.c.i)
      (Lib.laneBias Q L g y.c.i) (1 / Q.scale) ((g % L.block / 16 % 2 * 64 : Nat) : ℤ)
      (((ent.split + (canon y).c.i * ent.splits) * 128 : Nat) : ℤ)
      ((Q.past ((L.ctaidOf (g / L.block)).get .z) : ℤ) + (token (g % L.block) : Nat)) c =
      Lib.colX Q ((L.ctaidOf (g / L.block)).get .z) ((L.ctaidOf (g / L.block)).get .x)
        (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g) y.c.i
        (64 * (g % L.block / 16 % 2) + c) := by
    intro c hc64
    have ci : (canon y).c.i = y.c.i := rfl
    rw [ci, n1] at p96 p97 mi ⊢
    have key : Lib.laneKey Q L g y.c.i c = 128 * (Q.splits * y.c.i +
        (L.ctaidOf (g / L.block)).get .x) + (64 * (g % L.block / 16 % 2) + c) := by
      unfold Lib.laneKey; omega
    unfold w1Score Lib.colX Lib.keyX
    rw [← key]
    change _ = if _ ≤ _ then ((Lib.laneBias Q L g y.c.i c * (1 / Q.scale) +
      Lib.laneScore Q L g y.c.i c : ℝ) : EReal) else ⊥
    have hc2 : g % L.block / 16 % 2 * 64 + c < 128 := by omega
    by_cases h96 : pick96 (w1V ent L g y) = true
    · have hlt : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
          Q.nBias ((L.ctaidOf (g / L.block)).get .z) := by
        have := of_decide_eq_true (p96.symm.trans h96)
        rw [hb3] at this
        omega
      have hz0 := laneBias_zero hlt c hc64
      have vis : Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
          Lib.softRow (g % L.block) / 6 := by
        unfold Lib.laneKey; omega
      simp [h96, hz0, vis]
    have h96f : pick96 (w1V ent L g y) = false := by simpa using h96
    have tkn : token (g % L.block) < 11 := by rw [tk]; unfold Lib.softRow; omega
    by_cases h97 : pick97 (w1V ent L g y) = true
    · have hle := of_decide_eq_true (p97.symm.trans h97)
      have hle' : (Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x) * 128 + 127 ≤
          Q.past ((L.ctaidOf (g / L.block)).get .z) := by exact_mod_cast hle
      have vis : Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
          Lib.softRow (g % L.block) / 6 := by
        unfold Lib.laneKey; omega
      simp [h96f, h97, vis, biased]
    · have h97f : pick97 (w1V ent L g y) = false := by simpa using h97
      have vi := vis_iff (cO := ((g % L.block / 16 % 2 * 64 : Nat) : ℤ))
        (b := (((Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x) * 128 : Nat) : ℤ))
        (P := (Q.past ((L.ctaidOf (g / L.block)).get .z) : ℤ) + (token (g % L.block) : Nat))
        (by omega) (by omega) (by push_cast; omega) (by omega) (by push_cast; omega) hc64
      have vk : vis ((g % L.block / 16 % 2 * 64 : Nat) : ℤ)
          (((Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x) * 128 : Nat) : ℤ)
          ((Q.past ((L.ctaidOf (g / L.block)).get .z) : ℤ) + (token (g % L.block) : Nat)) c =
          decide (Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
            Lib.softRow (g % L.block) / 6) := by
        rw [vi]
        refine decide_eq_decide.mpr ?_
        rw [← tk]
        unfold Lib.laneKey
        push_cast
        omega
      simp only [h96f, h97f, Bool.false_eq_true, ite_false, vk, decide_eq_true_eq]
      by_cases hv : Lib.laneKey Q L g y.c.i c ≤ Q.past ((L.ctaidOf (g / L.block)).get .z) +
          Lib.softRow (g % L.block) / 6
      · simp [hv, biased]
      · simp [hv]

  have hq := fin_q (V := w1V ent L g y)
    (by rw [← w1V_canon, (w1V_12 (e := ent) (L := L) (g := g) (d := canon y) rfl).1]
        exact (derV_12 ht).1)
    (by rw [← w1V_canon, (w1V_12 (e := ent) (L := L) (g := g) (d := canon y) rfl).2]
        exact (derV_12 ht).2)
    (by obtain ⟨m1, -⟩ := mi; exact ⟨32, _, m1⟩)
    (by obtain ⟨-, m2, -⟩ := mi; exact ⟨32, _, m2⟩)
    (by
      have n484 : (484 : Nat) ∉ runA.outs := by decide +kernel
      have n484' : (484 : Nat) ∉ runP.outs := by decide +kernel
      rw [vA, V'_notin runA runA_ok _ n484, vP, V'_notin runP runP_ok _ n484',
        ← w1V_canon]
      exact w1V_484 (e := ent) (L := L) (g := g) (d := canon y) rfl)
  refine ⟨W, hvf, fun r h1 h2 => ?_, hq⟩
  obtain ⟨a, b, e, ha, hb⟩ := hpe r h1 h2
  exact ⟨a, b, e, by rwa [heq _ (by omega)] at ha, by rwa [heq _ (by omega)] at hb⟩

/-- **The first window's maximum is exact.** -/
theorem w1_half {m : Mem0} (hp : Pre Q L m) {y : Data.D} (E : EntSp Q L g ent)
    (hP : ent.prior = w32 ((Q.past ((L.ctaidOf (g / L.block)).get .z) : Nat) : ℤ))
    (ht : g % L.block < 256) (hn : Q.splits * y.c.i + (L.ctaidOf (g / L.block)).get .x <
      Q.blocks ((L.ctaidOf (g / L.block)).get .z))
    (hseq : Q.seqK ((L.ctaidOf (g / L.block)).get .z) + 511 < 2 ^ 31)
    (hs : ∀ j < 64, y.v.s[j]? = some (.float .f32 (Lib.laneScore Q L g y.c.i j)))
    (hc : ∀ j < 64, BW (y.v.cur j) (Lib.laneBias Q L g y.c.i j)) :
    Ev (vFin (w1V ent L g y) 1520) (Lib.halfMax Q ((L.ctaidOf (g / L.block)).get .z)
      ((L.ctaidOf (g / L.block)).get .x) (Lib.softRow (g % L.block) / 6) (Lib.laneHead L g)
      y.c.i (g % L.block / 16 % 2)) := by
  obtain ⟨W, hvf, hpe, -⟩ := w1_cols hp E hP ht hn hseq hs hc
  have mx := m_exact hpe
  rw [← congrFun hvf 1520] at mx
  exact mx

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Soft

end
end

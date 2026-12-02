-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Operands
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Final
public import Kernels.TmlFa4Fwd.Proof.Protocol.TmemOrder
import Lemmas.Hw.Tcgen05.TcMmaF16Sum
import Lemmas.Hw.Tcgen05.TcMmaResultLayout
import Lemmas.Hw.Tcgen05.TcMmaIdealEval
import Lemmas.Hw.Tcgen05.MmaOperandObservations
import Lemmas.Hw.Tcgen05.TcDataCell
import Lemmas.Hw.Tcgen05.TcFence

public section

/-! # The scores

QK step `j` of tile `u` leaves in the cell of query row `row` and key column `col` the sum of the
first `16 (j + 1)` products (`qk_result`): step 0 overwrites, and a later step accumulates on the
step before, which directly precedes it. A softmax load of tile `u` reads step 7, the last MMA
before the tile's commit, so it returns the scores `Σ_d Q(row, d) K(col, d)` (`score_load`). So
every valid row's softmax lane loads the specification's scores (`scoresOf`).

The MMA lane's step order is `Iface.MmaFacts` (`qk_prev`: QK step `j` directly after step
`j - 1`; `qk_commit`: the commit of a tile two events after its step 7).

Ported from the old `Protocol/Values/{Score,Results}.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX TcMma
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX.Kernels.TmlFa4Fwd.Proof.Tm (Qk Pv sCommits sPolls pPolls pArr qkDsc pvDsc)

noncomputable section

/-- The score of query row `row` of stage `st` and key column `col` of the K block of tile `u`. -/
@[expose] def dot (I : Inputs) (st u row col : Nat) : ℝ :=
  ∑ d ∈ Finset.range 128, I.q st row d * I.k u col d

/-- A sum over sixteen more indices. -/
theorem sum_add16 (f : Nat → ℝ) (n : Nat) : ∑ d ∈ Finset.range (16 * (n + 1)), f d =
    ∑ c ∈ Finset.range 16, f (16 * n + c) + ∑ d ∈ Finset.range (16 * n), f d := by
  rw [show 16 * (n + 1) = 16 * n + 16 by ring, Finset.sum_range_add, add_comm]

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : TileMap} {D : Nat → RowData}
  {I : Nat → Inputs}

/-- A completed MMA recorded its operands. -/
theorem operands_of_done (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    (hd : X.async.mmaDone i = true) : ∃ ops, X.async.mmaOperands i = some ops := by
  have hst := hX.tma.2.1.2 i hd
  cases h : X.async.mmaOperands i with
  | none => simp [AsyncCopy.Snapshot.mmaStarted, h] at hst
  | some ops => exact ⟨ops, rfl⟩

/-- **The ideal value of a 128 × 128 MMA** whose elements of its row and column are `x` and `y`,
over the old value `prev`. -/
theorem eval_mma (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} {c : Nat} (hs : Tm.Spec128 s c)
    {ops : AsyncCopy.MmaOperands} {row col : Nat} {cell : Cell}
    (hi : X.MmaIssue i d s acc mask) (hops : X.async.mmaOperands i = some ops)
    (hpos : writeCell s d mask row col = some cell) {x y : Nat → ℝ}
    (ha : ∀ k, k < 16 → Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok (x k))
    (hb : ∀ k, k < 16 → Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k = .ok (y k))
    {old : Option Value} {prev : ℝ}
    (hprev : Assumption.idealMmaAccumulator .f32 acc old = .ok prev) :
    eval Assumptions.all s.descriptor acc ops.a ops.b old row col =
      .ok (.float .f32 (∑ k ∈ Finset.range 16, x k * y k + prev)) := by
  obtain ⟨hv, hla, hlb⟩ := hX.mma_observation_shape hi hops
  obtain ⟨hrow, hcol⟩ := resultCell_rowcol (writeCell_resultCell hpos)
  have hk : s.descriptor.kind = .f16 .bf16 .f32 ∧ s.descriptor.ws = false ∧
      s.descriptor.negateA = false ∧ s.descriptor.negateB = false := by
    rcases hs.dsc with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
  exact eval_sum16 (name := _) (sc := Assumptions.arithScope) rfl hk.1
    (by rw [hk.1]; exact List.mem_singleton.mpr rfl) hv hk.2.1 hk.2.2.1 hk.2.2.2
    (by rw [hla]; simp [Operand.bytes, Operand.rows, Operand.extent, hk.2.1])
    (by rw [hlb]; simp [Operand.bytes, Operand.rows, Operand.extent]) hrow hcol ha hb hprev

/-- The cell of an output position of a QK MMA. -/
theorem qk_pos {c st row col : Nat} (da db : TcShared.Descriptor) (hst : st < 2) (hrow : row < 128)
    (hcol : col < 128) :
    writeCell ⟨qkDsc, da, db, c, c, none, {}⟩ (128 * st) [0, 0, 0, 0] row col =
      some ⟨c, row, 128 * st + col⟩ :=
  (Tm.writeCell_zero ⟨.inl rfl, rfl, rfl⟩ (by omega)).trans
    (Tm.resultCell_128 ⟨.inl rfl, rfl, rfl⟩ (by omega) hrow hcol)

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X) (hM : MmaFacts L X)
  (hI : OperandVals L X I)
include hp hX ht hH hlive hM hI

omit hp in
/-- **QK step `n` of a tile leaves the sum of the first `16 (n + 1)` products.** -/
theorem qk_result {g st u : Nat} (hst : st < 2) :
    ∀ (n : Nat) {k : Nat} {j : Fin 8} {row col : Nat}, j.val = n → Qk L X g k st u j →
      X.async.mmaDone (g, k) = true → row < 128 → col < 128 →
      Result L Assumptions.all X (g, k) ⟨cta L g, row, 128 * st + col⟩
        (.float .f32 (∑ d ∈ Finset.range (16 * (n + 1)),
          (I (cta L g)).q st row d * (I (cta L g)).k u col d)) := by
  intro n
  induction n with
  | zero =>
    intro k j row col hj hq hd hrow hcol
    obtain ⟨pc, da, db, he⟩ := id hq.issue
    have hi : X.MmaIssue (g, k) _ _ _ _ := ⟨pc, he⟩
    obtain ⟨ops, hops⟩ := operands_of_done hX hd
    have hacc : (j.val != 0) = false := by rw [hj]; rfl
    have hpos := qk_pos (c := g / L.block) da db hst hrow hcol
    have hev := eval_mma hX ⟨.inl rfl, rfl, rfl⟩ hi hops hpos
      (fun c hc => hI.qk_a hst hq hi hd hops hrow hc)
      (fun c hc => hI.qk_b hst hq hi hd hops hcol hc) (old := none) (prev := 0)
      (by rw [hacc]; rfl)
    rw [hacc] at hi hev
    rw [hj] at hev
    simp only [Nat.mul_zero, Nat.zero_add, add_zero, Nat.mul_one] at hev ⊢
    exact .overwrite hi hpos hops hev
  | succ n ih =>
    intro k j row col hj hq hd hrow hcol
    obtain ⟨i, rfl, j', hj', hq'⟩ := hM.qk_prev hq (by rintro rfl; cases hj)
    obtain ⟨pc, da, db, he⟩ := id hq.issue
    have hi : X.MmaIssue (g, i + 1) _ _ _ _ := ⟨pc, he⟩
    obtain ⟨pc', da', db', he'⟩ := id hq'.issue
    have hi' : X.MmaIssue (g, i) _ _ _ _ := ⟨pc', he'⟩
    obtain ⟨ops, hops⟩ := operands_of_done hX hd
    have hacc : (j.val != 0) = true := by rw [hj]; rfl
    have hpos := qk_pos (c := g / L.block) da db hst hrow hcol
    have hc : X.MmaCell (g, i + 1) ⟨g / L.block, row, 128 * st + col⟩ :=
      ⟨_, _, _, _, _, _, hi, hpos⟩
    have hc' : X.MmaCell (g, i) ⟨g / L.block, row, 128 * st + col⟩ :=
      ⟨_, _, _, _, _, _, hi', qk_pos da' db' hst hrow hcol⟩
    obtain ⟨hsame, hw⟩ := ht.same_write hi' hi rfl hc' hc
    have hd' : X.async.mmaDone (g, i) = true :=
      hX.mmaCompletion (g, i) (g, i + 1) ⟨rfl, Nat.lt_succ_self i,
        mma_pipe ht hi' hi rfl (Nat.lt_succ_self i) hsame,
        _, _, _, _, _, _, _, _, hi', hi, hw, row, col, _, qk_pos da' db' hst hrow hcol⟩ hd
    have hprev := ih (by omega) hq' hd' hrow hcol
    have hS : Tm.InS st ⟨g / L.block, row, 128 * st + col⟩ :=
      ⟨by simp only; omega, by simp only; omega⟩
    rw [hacc] at hi
    have hsrc := qk_accSource_last ht hH hlive hst hi hc hS (Nat.lt_succ_self i) hc'
      (hq'.com.trans hq.com.symm) (fun k hk => by have := hk.1; simp only at this; omega)
    have hev := eval_mma hX ⟨.inl rfl, rfl, rfl⟩ hi hops hpos
      (fun c hc => hI.qk_a hst hq ⟨pc, he⟩ hd hops hrow hc)
      (fun c hc => hI.qk_b hst hq ⟨pc, he⟩ hd hops hcol hc)
      (old := some (.float .f32 (∑ d ∈ Finset.range (16 * (n + 1)),
        (I (cta L g)).q st row d * (I (cta L g)).k u col d))) (by rfl)
    rw [hj] at hev
    rw [sum_add16 _ (n + 1)]
    exact .accumulate hi hpos hops hprev hsrc hev


omit hX ht hH hlive hM hI in
/-- The lane of a thread's `.32x32b` cell is its row. -/
theorem cell_row (h a j : Nat) : (tcDataCell32 L h a j).lane = row L h := by
  have hb := hp.block
  simp only [tcDataCell32, laneBase, laneOf, row]
  rw [hb]
  omega

/-- **The scores**: a softmax load of tile `u` returns the scores of its row. -/
theorem score_load (htf : ThreadFacts L X) {h i a j u : Nat} {vals : List Value}
    (hh : h < L.threads) (hw : warp L h < 8) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) (hu : sPolls L X h (warp L h / 4) i = u + 1) :
    vals[j]? = some (.float .f32 (dot (I (cta L h)) (warp L h / 4) u (row L h)
      ((tcDataCell32 L h a j).column - 128 * (warp L h / 4)))) := by
  have hst : warp L h / 4 < 2 := by omega
  have hSc := (htf.soft.ld_round hh hw hld).1 j hj
  obtain ⟨jp, pc, par, acq, sc, hji, hget, hq⟩ := MbarRing.UnitHandoff.exists_poll (X := X)
    (m := Tm.sFull L (h / L.block) (warp L h / 4)) (h := h) (f := i) (c := u)
    (le_of_eq hu.symm)
  obtain ⟨⟨y, K⟩, s, rank, ws, hcom, hcy, hb, hcc, -⟩ := hH.s hh hw hget
  simp only at hcy hb hcc
  have hcc' : sCommits L X y (warp L h / 4) K = u := hcc.trans hq
  obtain ⟨k, rfl, hqk, pce, mke, inste, lde, hel⟩ := hM.qk_commit hst hcom hb
  rw [hcc'] at hqk
  have hl : (tcDataCell32 L h a j).lane < 128 := by
    rw [cell_row hp]; unfold row; omega
  have hsrc : MmaEv X (y, k) := by
    obtain ⟨_, _, _, he⟩ := hqk.issue
    exact ⟨_, _, _, _, _, he⟩
  obtain ⟨pck, dak, dbk, hek⟩ := id hqk.issue
  have hcolb : 128 * (warp L h / 4) ≤ (tcDataCell32 L h a j).column ∧
      (tcDataCell32 L h a j).column < 128 * (warp L h / 4) + 128 := hSc
  have hceq : (⟨y / L.block, (tcDataCell32 L h a j).lane, 128 * (warp L h / 4) +
      ((tcDataCell32 L h a j).column - 128 * (warp L h / 4))⟩ : Cell) =
      tcDataCell32 L h a j := by
    have : 128 * (warp L h / 4) + ((tcDataCell32 L h a j).column -
        128 * (warp L h / 4)) = (tcDataCell32 L h a j).column := by omega
    rw [this, hcy]
    rfl
  have hcell : X.MmaCell (y, k) (tcDataCell32 L h a j) := by
    refine ⟨_, _, _, _, (tcDataCell32 L h a j).lane,
      (tcDataCell32 L h a j).column - 128 * (warp L h / 4), ⟨pck, hek⟩, ?_⟩
    rw [qk_pos dak dbk hst hl (by omega), hceq]
  have hk2 := hqk.com
  have hdone := s_doneBefore ht hH.s hh hw hsrc hcy (by simp only; omega) (tLd_lt hld)
  have hlast : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      sCommits L X x.1 (warp L h / 4) x.2 ≤ sCommits L X y (warp L h / 4) k →
        x = (y, k) ∨ x.2 < k := by
    rintro ⟨y', k'⟩ hx hxc hle
    obtain rfl : y' = y := ht.tc_one hx (.inl hsrc) (by
      rw [mma_lead ht hx hxc]
      exact hcy.symm)
    obtain ⟨d', s', acc', mask', pcx, hxget⟩ := id hx
    rcases Nat.lt_trichotomy k' k with h1 | rfl | h1
    · exact .inr h1
    · exact .inl rfl
    · exfalso
      obtain ⟨pcs, hcget⟩ := id hcom
      have hne1 : k' ≠ k + 1 := by rintro rfl; rw [hel] at hxget; cases hxget
      have hne2 : k' ≠ k + 2 := by rintro rfl; rw [hcget] at hxget; cases hxget
      have h2 : ((X.tr y').take (k + 2 + 1)).countP
          (V5.Domain.commitsTo (Tm.sFull L (y' / L.block) (warp L h / 4))) =
          sCommits L X y' (warp L h / 4) (k + 2) + 1 := by
        have hcg : (X.tr y')[k + 2]? = _ := hcget
        rw [List.take_add_one, hcg, Option.toList_some, List.countP_append]
        simp [sCommits, V5.Domain.commitsTo, hb]
      have h3 := (List.take_sublist_take_left (l := X.tr y')
        (show k + 2 + 1 ≤ k' by omega)).countP_le
          (p := V5.Domain.commitsTo (Tm.sFull L (y' / L.block) (warp L h / 4)))
      unfold sCommits at hle hk2 h2 hcc'
      simp only at hle
      omega
  have hrs := s_readSource hp ht hH.p hH.p2 hH.s hh hw hld hj hsrc hcell
    (by simp only; omega) hlast
    (fun cta r hr hcov rel hrel => .inl (hlive (.inr (.inl ⟨j, loadCell32 hld hj⟩)) cta r hr hcov
      rel hrel))
  have hres := qk_result hX ht hH hlive hM hI hst 7 (row := (tcDataCell32 L h a j).lane)
    (col := (tcDataCell32 L h a j).column - 128 * (warp L h / 4)) rfl hqk
    (hdone.done hX.tcCommit) hl (by omega)
  have hcta : cta L y = y / L.block := rfl
  rw [hcta, hceq, hcy] at hres
  obtain ⟨word, hword, hcw⟩ :=
    hX.tcRead.1 _ a vals _ j _ _ _ hld (loadCell32 hld hj) hrs (.inl hres)
  rw [hword, ← cell_row hp h a j]
  unfold cta
  rcases hcw with ⟨-, rfl⟩ | ⟨hb', -⟩
  · rfl
  · simp [Value.bytes, FloatFmt.bytes] at hb'


omit hp hX ht hH hlive hM hI in
/-- The softmax lane's S-full polls in the interface's counter. -/
theorem polls_sFull {h i : Nat} (hw : warp L h < 8) :
    polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) =
      sPolls L X h (warp L h / 4) i := by
  have : softStage L h % 2 = warp L h / 4 := by unfold softStage; omega
  simp only [polls, sPolls, pre, Mb.loc, Mb.off, this, cta]

/-- **Every valid row's softmax lane loads the specification's scores.** -/
theorem scoresOf (htf : ThreadFacts L X) (hT : TileCover p L T)
    (hIn : ∀ c t, T c = some t → InputsAre p t (I c)) : ScoresOf p L X T := by
  intro c t st ρ hc hst hρ hv
  obtain ⟨hcg, hok⟩ := hT.ok c t hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := softLane_spec hp hcg hst hρ
  have hIc := hIn c t hc
  refine ⟨fun u k => dot (I c) st u ρ k, fun u hu k hk hkey => ?_, ?_⟩
  · have hkl : t.key u k < p.kLength t.batch := by
      unfold Params.keyCount at hkey; omega
    unfold dot Math.specDot
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_range.mp hd
    rw [hIc.q st hst ρ hρ hv d hd', hIc.k u hu k hk hkl d hd']
  · intro i a j u vals hld hj hu
    have hw : warp L (softLane L c st ρ) < 8 := h2
    have hws : warp L (softLane L c st ρ) / 4 = st := h3
    rw [polls_sFull hw, hws] at hu
    have := score_load hp hX ht hH hlive hM hI htf h1 hw hld hj (by rw [hws]; exact hu)
    rw [hws, h4, h5] at this
    rw [this]
    have hss : softStage L (softLane L c st ρ) = st := hws
    rw [hss]

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

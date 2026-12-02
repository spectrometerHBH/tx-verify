-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Score
import Lemmas.Hw.Tcgen05.TcMmaF16Sum
import Lemmas.Hw.Tcgen05.TcMmaACell
import Lemmas.Hw.Tcgen05.TcDataCell
import Lemmas.Hw.Tcgen05.TcFence

public section

/-! # The value chain of the output accumulator

A softmax lane's probability stores are pairs of BF16 numbers of its row data's `P`
(`pStored`, from `Iface.SoftLink` with the scores of `score_load`), so an element of A of a PV MMA
is a probability of its row (`pv_a`). PV step `n` of tile `u` leaves the accumulator before the
tile plus the first `16 (n + 1)` terms of the tile's sum (`pv_result`), by induction over the tiles
and their steps: a step after the first accumulates on the step before; the first step of a later
tile accumulates on the correction lane's store of the tile's credit, when there is one, and else
on the last step of the tile before. So every completed MMA has values (`completedValues`, with
`qk_result` for the QK MMAs).

Ported from the old `Protocol/Values/{Pv,PvChain,Results}.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX TcMma
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX.Kernels.TmlFa4Fwd.Proof.Tm (Qk Pv sCommits sPolls pPolls pArr qkDsc pvDsc InO InP InS)

noncomputable section

/-- **The probabilities a softmax lane stores**: the word of column `c` of its row holds columns
`2 c` and `2 c + 1` of the tile. -/
@[expose] def PStored (L : Launch) (X : Execution) (h : Nat) (P : Nat → Nat → ℝ) : Prop :=
  ∀ {i a j u : Nat} {vals : List Value}, X.TSt (h, i) a vals .s32x32b → (hj : j < vals.length) →
    sPolls L X h (warp L h / 4) i = u + 1 →
    Bf16Pair vals[j]
      (P u (2 * ((tcDataCell32 L h a j).column - (128 * (warp L h / 4) + 64))))
      (P u (2 * ((tcDataCell32 L h a j).column - (128 * (warp L h / 4) + 64)) + 1))

/-- A correction lane stored `y` in a cell of the accumulator with credit `u`. -/
@[expose]
def CorrStored (L : Launch) (X : Execution) (st : Nat) (cell : Cell) (u : Nat) (y : ℝ) : Prop :=
  ∃ g k a j, ∃ vals : List Value, X.TSt (g, k) a vals .s32x32b ∧ j < vals.length ∧
    tcDataCell32 L g a j = cell ∧ pArr L X g st k = u ∧ vals[j]? = some (.float .f32 y)

/-- The stores of a cell of the accumulator with credit at most `u` are numbers. -/
@[expose] def CorrBelow (L : Launch) (X : Execution) (st : Nat) (cell : Cell) (u : Nat) : Prop :=
  ∀ {g k a j : Nat} {vals : List Value}, X.TSt (g, k) a vals .s32x32b → j < vals.length →
    tcDataCell32 L g a j = cell → pArr L X g st k ≤ u → ∃ y : ℝ, vals[j]? = some (.float .f32 y)

theorem CorrBelow.mono {st u v : Nat} {cell : Cell} (h : CorrBelow L X st cell v) (huv : u ≤ v) :
    CorrBelow L X st cell u := fun hs hj hc hp => h hs hj hc (hp.trans huv)

/-- The first `n` terms of the sum of tile `u` at column `d`. -/
@[expose] def pvSum (P : Nat → Nat → ℝ) (I : Inputs) (u d n : Nat) : ℝ :=
  ∑ k ∈ Finset.range n, P u k * I.v u k d

open Classical in
/-- **The accumulator before tile `u`** in the cell of row `row` and column `d`. -/
@[expose]
def before (L : Launch) (X : Execution) (P : Nat → Nat → ℝ) (I : Inputs) (st : Nat) (cell : Cell)
    (d : Nat) : Nat → ℝ
  | 0 => 0
  | u + 1 =>
    if h : ∃ y, CorrStored L X st cell (u + 1) y then Classical.choose h
    else before L X P I st cell d u + pvSum P I u d 128

/-- **The accumulator after tile `u`**. -/
@[expose]
def acc (L : Launch) (X : Execution) (P : Nat → Nat → ℝ) (I : Inputs) (st : Nat) (cell : Cell)
    (d u : Nat) : ℝ :=
  before L X P I st cell d u + pvSum P I u d 128

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : TileMap} {D : Nat → RowData}
  {I : Nat → Inputs}

theorem before_stored {Q : Nat → Nat → ℝ} {J : Inputs} {st u d : Nat} {cell : Cell} {y : ℝ}
    (h : CorrStored L X st cell (u + 1) y)
    (hu : ∀ y', CorrStored L X st cell (u + 1) y' → y' = y) :
    before L X Q J st cell d (u + 1) = y := by
  have hex : ∃ y, CorrStored L X st cell (u + 1) y := ⟨y, h⟩
  rw [before, dite_eq_left hex]
  exact hu _ (Classical.choose_spec hex)

theorem before_skip {Q : Nat → Nat → ℝ} {J : Inputs} {st u d : Nat} {cell : Cell}
    (h : ¬ ∃ y, CorrStored L X st cell (u + 1) y) :
    before L X Q J st cell d (u + 1) = acc L X Q J st cell d u := by
  rw [before, dite_eq_right h, acc]

/-- The cell of an output position of a PV MMA. -/
theorem pv_pos {c st row col a : Nat} (hst : st < 2) (db : TcShared.Descriptor) (hrow : row < 128)
    (hcol : col < 128) :
    writeCell ⟨pvDsc, db, db, c, c, some a, {}⟩ (256 + 128 * st) [0, 0, 0, 0]
      row col = some ⟨c, row, 256 + 128 * st + col⟩ :=
  (Tm.writeCell_zero ⟨.inr rfl, rfl, rfl⟩ (by omega)).trans
    (Tm.resultCell_128 ⟨.inr rfl, rfl, rfl⟩ (by omega) hrow hcol)

/-- The cell of an element of A of a PV MMA. -/
private theorem pv_aCell' {db : TcShared.Descriptor} {c address row k : Nat}
    {col : TcMma.Collectors} (ha : address + 8 ≤ 512) (hrow : row < 128) (hk : k < 16) :
    aCell ⟨pvDsc, db, db, c, c, some address, col⟩ (2 * (row * 16 + k)) =
      some (⟨c, row, address + k / 2⟩, 2 * (k % 2)) := by
  have h1 : 2 * (row * 16 + k) / 32 = row := by omega
  have h2 : 2 * (row * 16 + k) % 32 / 4 = k / 2 := by omega
  have h3 : 2 * (row * 16 + k) % 32 % 4 = 2 * (k % 2) := by omega
  have h4 : address / 2 ^ 16 = 0 := by omega
  have h5 : address % 2 ^ 16 = address := by omega
  have hv := Tm.pvDsc_valid
  have hhd : halfDatapath pvDsc = false := by decide
  have hrows : Operand.rows .a pvDsc = 128 := rfl
  unfold aCell
  simp only [Option.bind_some, hv, hhd, hrows, h4, h5]
  simp only [pvDsc, Kind.k, Kind.width, CtaGroup.size]
  simp [h1, h2, h3, hrow, Nat.mod_eq_of_lt hrow, ha]

/-- The lane whose word a cell of the probabilities is. -/
theorem softLane_of_cell (hp : Pre p L m) {h a j st row : Nat} (hw : warp L h / 4 = st)
    (hl : (tcDataCell32 L h a j).lane = row) : h = softLane L (h / L.block) st row := by
  have hb := hp.block
  have hd := Nat.div_add_mod h L.block
  simp only [tcDataCell32, laneBase, laneOf] at hl
  unfold softLane
  unfold warp at hw
  rw [hb] at hl hw hd ⊢
  omega

/-- A completed MMA's predecessor with the same cells is complete. -/
theorem prev_done (hX : Consistent L kernel Assumptions.all m X) (ht : TcThread L X)
    {g k k' : Nat} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} {cell : Cell} (hi : X.MmaIssue (g, k') d s acc mask)
    (hi' : X.MmaIssue (g, k) d' s' acc' mask') (hk : k' < k) (hc : X.MmaCell (g, k') cell)
    (hc' : X.MmaCell (g, k) cell) (hd : X.async.mmaDone (g, k) = true) :
    X.async.mmaDone (g, k') = true := by
  obtain ⟨hsame, hw⟩ := ht.same_write hi hi' rfl hc hc'
  obtain ⟨d0, s0, a0, m0, row, col, hi0, hpos⟩ := id hc
  obtain ⟨rfl, rfl, rfl, rfl⟩ := issue_uniq hi hi0
  exact hX.mmaCompletion (g, k') (g, k) ⟨rfl, hk, mma_pipe ht hi hi' rfl hk hsame,
    _, _, _, _, _, _, _, _, hi, hi', hw, row, col, cell, hpos⟩ hd

/-- A cell of the accumulator has one value of a credit. -/
theorem corrStored_unique (hp : Pre p L m) (ht : TcThread L X) {st u : Nat} {cell : Cell}
    (hO : InO st cell) {y y' : ℝ}
    (h : CorrStored L X st cell u y) (h' : CorrStored L X st cell u y') : y = y' := by
  have hcorr : ∀ {g k a j : Nat} {vals : List Value}, X.TSt (g, k) a vals .s32x32b →
      j < vals.length → tcDataCell32 L g a j = cell →
      g < L.threads ∧ 8 ≤ warp L g ∧ warp L g < 12 := by
    intro g k a j vals hs hj hceq
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hs)
    refine ⟨hgl, ?_, hgw⟩
    by_contra h8
    have hP' := (ht.soft_st hgl (by omega) hs).1 j hj
    rw [hceq] at hP'
    unfold InP at hP'
    unfold InO at hO
    omega
  obtain ⟨g, k, a, j, vals, hs, hj, hc, hpa, hv⟩ := h
  obtain ⟨g', k', a', j', vals', hs', hj', hc', hpa', hv'⟩ := h'
  obtain ⟨hg, h8, h12⟩ := hcorr hs hj hc
  obtain ⟨hg', h8', h12'⟩ := hcorr hs' hj' hc'
  obtain rfl := corr_cell_thread hp h8 h12 h8' h12' (hc.trans hc'.symm)
  obtain rfl := ht.corr_st_one hg h8 h12 hs hs' hj hj' (hc.trans hc'.symm)
    (by rw [hc]; exact hO) (hpa.trans hpa'.symm)
  obtain ⟨pc, e⟩ := hs
  obtain ⟨pc', e'⟩ := hs'
  rw [e] at e'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at e'
  obtain ⟨-, rfl, rfl, -⟩ := e'
  have : j = j' := by
    have := hc.trans hc'.symm
    simp only [tcDataCell32, Cell.mk.injEq] at this
    omega
  subst this
  rw [hv] at hv'
  simpa using hv'

/-- **The words a correction lane stores are numbers** (`CorrValues.rescale`). -/
theorem corr_f32 (hv : ValueFacts p L X T D) {h i a : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warp L h) (h12 : warp L h < 12)
    (hs : X.TSt (h, i) a vals .s32x32b) : ∀ v ∈ vals, ∃ y : ℝ, v = .float .f32 y := by
  intro v hvm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvm
  obtain ⟨-, -, -, x, -, -, -, f, -, -, -, -, -, -, -, -, -, hval, -⟩ :=
    hv.corr.rescale hh ⟨h8, h12⟩ hs hj
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hval
  exact ⟨_, hval⟩

/-- The stores of a cell of the accumulator are numbers, from the correction lanes' stores. -/
theorem corrBelow_of (ht : TcThread L X) (hcs : ∀ {h i a : Nat} {vals : List Value},
      h < L.threads → 8 ≤ warp L h → warp L h < 12 → X.TSt (h, i) a vals .s32x32b →
      ∀ v ∈ vals, ∃ y : ℝ, v = .float .f32 y) {st u : Nat} {cell : Cell} (hO : InO st cell) :
    CorrBelow L X st cell u := by
  intro g k a j vals hs hj hc _
  obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hs)
  have h8 : 8 ≤ warp L g := by
    by_contra h8
    have hP' := (ht.soft_st hgl (by omega) hs).1 j hj
    rw [hc] at hP'
    unfold InP at hP'
    unfold InO at hO
    omega
  obtain ⟨y, hy⟩ := hcs hgl h8 hgw hs vals[j] (List.getElem_mem hj)
  exact ⟨y, by rw [List.getElem?_eq_getElem hj, hy]⟩

/-- The steps of a tile before an MMA of a later tile or a commit. -/
theorem pv_step_before (htf : ThreadFacts L X) {g K pc st v : Nat} {kK : TcKind}
    (hw : warp L g = 12) (hst : st < 2) (he : X.get (g, K) = some ⟨pc, .tc kK⟩)
    (hk : (∃ d s acc mask, kK = .mma d s acc mask) ∨ ∃ s, kK = .commit s)
    (hv : v + 1 ≤ pPolls L X g st K) (hne : ∀ j, ¬ Pv L X g K st v j) :
    ∀ (n : Nat) (j : Fin 8), j.val = n → ∃ i < K, Pv L X g i st v j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Fin.ext hj
    obtain ⟨i, hi, hq⟩ := htf.mma.pv_before hst hw he hk hv
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact ⟨i, h, hq⟩
    · exact absurd hq (hne 0)
  | succ n ih =>
    intro j hj
    obtain ⟨i, hi, hq⟩ := ih ⟨n, by have := j.isLt; omega⟩ rfl
    obtain ⟨i', -, hi', hq'⟩ := htf.mma.pv_next hq (j' := j) (by simp only; omega) hi he hk
    rcases Nat.lt_or_eq_of_le hi' with h | rfl
    · exact ⟨i', h, hq'⟩
    · exact absurd hq' (hne j)

/-- An MMA writing a cell of the accumulator, of the issuer of another. -/
theorem pv_of_writer (hX : Consistent L kernel Assumptions.all m X) (ht : TcThread L X)
    (htf : ThreadFacts L X) {g k st : Nat} {cell : Cell} (hm : MmaEv X (g, k))
    (hc : X.MmaCell (g, k) cell) (hO : InO st cell) {x : EvId} (hx : MmaEv X x)
    (hxc : X.MmaCell x cell) : x.1 = g ∧ ∃ u j, Pv L X g x.2 st u j := by
  have h1 : x.1 = g := ht.tc_one hx (.inl hm) (by
    rw [mma_lead ht hx hxc, mma_lead ht hm hc])
  refine ⟨h1, ?_⟩
  obtain ⟨d, s, a, mk, hi⟩ := hx
  obtain ⟨-, -, -, -, st', hst', u, j, ⟨-, -, -, hcl⟩ | ⟨hq, -, -, hcl⟩⟩ :=
    mma_class hX htf ht.toTcExtra hi
  · have := (hcl cell hxc).1
    unfold InS at this; unfold InO at hO; omega
  · have := (hcl cell hxc).1
    have hs : st' = st := by unfold InO at this hO; omega
    subst hs
    rw [h1] at hq
    exact ⟨u, j, hq⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
  (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X)
  (hI : OperandVals L X I) (htf : ThreadFacts L X) (hsoft : SoftLink p L X T D)
include hp hX ht hH hlive hI htf hsoft

/-- **A softmax lane stores its row data's probabilities.** -/
theorem pStored {h : Nat} (hh : h < L.threads) (hw : warp L h < 8) : PStored L X h (D h).P := by
  have hss : softStage L h % 2 = warp L h / 4 := by unfold softStage; omega
  obtain ⟨hst, -⟩ := hsoft h hh hw
    (fun u col => dot (I (cta L h)) (warp L h / 4) u (row L h) col) (by
      intro i a j u vals hld hj hu
      rw [polls_sFull hw] at hu
      rw [score_load hp hX ht hH hlive htf.mma hI htf hh hw hld hj hu]
      simp only [softStage])
  intro i a j u vals hs hj hu
  have hP := (ht.soft_st hh hw hs).1 j hj
  unfold InP at hP
  obtain ⟨v, hv1, hv2⟩ := hst i a vals j u
    ((tcDataCell32 L h a j).column - (128 * (warp L h / 4) + 64)) _ hs hj
    (by rw [polls_sFull hw]; exact hu) (by unfold softStage; omega) rfl
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hv1
  rw [hv1]
  exact hv2

/-- **An element of A of a PV MMA** is the softmax lane's probability. -/
theorem pv_a {g k st u : Nat} {j : Fin 8} {d : Nat} {s : OperandSpec} {ac : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {row c : Nat}
    (hq : Pv L X g k st u j) (hi : X.MmaIssue (g, k) d s ac mask)
    (hops : X.async.mmaOperands (g, k) = some ops) (hrow : row < 128) (hc : c < 16) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row c =
      .ok ((D (softLane L (g / L.block) st row)).P u (16 * j.val + c)) := by
  have hj8 := j.isLt
  have hac : aCell s (2 * (row * 16 + c)) =
      some (⟨g / L.block, row, 128 * st + 64 + 8 * j.val + c / 2⟩, 2 * (c % 2)) := by
    obtain ⟨-, -, -, rfl⟩ := pv_spec_eq hq hi
    have hst : st < 2 := by
      obtain ⟨-, -, -, -, st', hst', u', j', ⟨h1, -⟩ | ⟨h1, -⟩⟩ :=
        mma_class hX htf ht.toTcExtra hi
      · obtain ⟨pc, da, db, he⟩ := h1.issue
        obtain ⟨pc', db', he'⟩ := hq.issue
        rw [he] at he'
        simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
        omega
      · obtain ⟨pc, db, he⟩ := h1.issue
        obtain ⟨pc', db', he'⟩ := hq.issue
        rw [he] at he'
        simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
        omega
    exact pv_aCell' (by omega) hrow hc
  obtain ⟨hac1, -, -⟩ := aCell_pair hac
  obtain ⟨cellO, st', hst2, hco, hO, h, kk, a, jj, vals, hh, hw, hs', hj, hceq, hu⟩ :=
    pvAStore hp ht hH.p hi hac
  have hcol := congrArg Cell.column hceq
  have hcta := congrArg Cell.cta hceq
  have hlane := congrArg Cell.lane hceq
  simp only at hcol hcta hlane
  have hstw : warp L h / 4 = st := by
    have := (ht.soft_st hh hw hs').1 jj hj
    unfold InP at this
    rw [← hcol] at this
    omega
  have hhc : h / L.block = g / L.block := hcta.symm
  have hlq : h = softLane L (g / L.block) st row := by
    rw [← hhc]
    exact softLane_of_cell hp hstw hlane.symm
  have hu0 := hu
  have hu1 : sPolls L X h (warp L h / 4) kk = u + 1 := by
    rw [hu, hstw]; exact hq.p
  have hpair := pStored hp hX ht hH hlive hI htf hsoft hh hw hs' hj (u := u) hu1
  rw [← hcol, hstw] at hpair
  have hidx : 128 * st + 64 + 8 * j.val + c / 2 - (128 * st + 64) = 8 * j.val + c / 2 := by omega
  rw [hidx] at hpair
  rw [← hlq]
  have hsrc := fun {index pos : Nat} (ha : aCell s index = some (tcDataCell32 L h a jj, pos)) =>
    p_aReadSource hp ht hH hi hco hO ha hh hw hs' hj hu0
      (sourceLive hlive (.inr (.inr ⟨_, _, _, _, _, _, hi, ha⟩)))
  rw [hceq] at hac hac1
  have hwr : Wrote L Assumptions.all X (h, kk) (tcDataCell32 L h a jj) vals[jj] :=
    .inr (.inl ⟨a, vals, _, jj, hs', List.getElem?_eq_getElem hj,
      (tcDataCell_s32x32b _ _ _ _).symm⟩)
  obtain ⟨h4, hxy⟩ := hpair
  have hb0 := hX.tcRead.2 _ _ _ _ _ _ _ ⟨_, _, _, _, hi, hac⟩ (hsrc hac) hwr hops (by omega)
  have hb1 := hX.tcRead.2 _ _ _ _ _ _ _ ⟨_, _, _, _, hi, hac1⟩ (hsrc hac1) hwr hops (by omega)
  refine element_of_bytes (.inr rfl) fun z hz => ?_
  rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc2 | hc2
  · rw [show 16 * j.val + c = 2 * (8 * j.val + c / 2) by omega]
    rw [hc2] at hb0 hb1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · rw [Nat.add_zero, hb0, (hxy 0 (by omega)).1]
    · rw [hb1, (hxy 1 (by omega)).1]
  · rw [show 16 * j.val + c = 2 * (8 * j.val + c / 2) + 1 by omega]
    rw [hc2] at hb0 hb1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · rw [Nat.add_zero, hb0, ← (hxy 0 (by omega)).2]
    · rw [hb1, ← (hxy 1 (by omega)).2]

theorem pv_result {g st row col : Nat} (hst : st < 2) (hrow : row < 128) (hcol : col < 128) :
    ∀ (u n : Nat) {k : Nat} {j : Fin 8},
      CorrBelow L X st ⟨g / L.block, row, 256 + 128 * st + col⟩ u → j.val = n → Pv L X g k st u j →
      X.async.mmaDone (g, k) = true →
      Result L Assumptions.all X (g, k) ⟨g / L.block, row, 256 + 128 * st + col⟩ (.float .f32
        (before L X (D (softLane L (g / L.block) st row)).P (I (g / L.block)) st
            ⟨g / L.block, row, 256 + 128 * st + col⟩ col u +
          pvSum (D (softLane L (g / L.block) st row)).P (I (g / L.block)) u col
            (16 * (n + 1)))) := by
  have hR : OReady L X := oready ht hH
  set cell : Cell := ⟨g / L.block, row, 256 + 128 * st + col⟩ with hcell
  set Q := (D (softLane L (g / L.block) st row)).P
  set J := I (g / L.block)
  have hO : InO st cell := ⟨by simp only [hcell]; omega, by simp only [hcell]; omega⟩
  -- the issue, the cell and the arithmetic of a step
  have hstep : ∀ {u k : Nat} {j : Fin 8}, Pv L X g k st u j → ∃ db,
      X.MmaIssue (g, k) (256 + 128 * st) ⟨pvDsc, db, db, g / L.block, g / L.block,
        some (128 * st + 64 + 8 * j.val), {}⟩ (j.val != 0 || u != 0) [0, 0, 0, 0] ∧
      X.MmaCell (g, k) cell ∧ ∀ {db' : TcShared.Descriptor} {ops : AsyncCopy.MmaOperands}
        {old : Option Value} {prev : ℝ}, X.MmaIssue (g, k) (256 + 128 * st) ⟨pvDsc, db', db',
          g / L.block, g / L.block, some (128 * st + 64 + 8 * j.val), {}⟩ (j.val != 0 || u != 0)
          [0, 0, 0, 0] → X.async.mmaDone (g, k) = true → X.async.mmaOperands (g, k) = some ops →
        Assumption.idealMmaAccumulator .f32 (j.val != 0 || u != 0) old = .ok prev →
        eval Assumptions.all pvDsc (j.val != 0 || u != 0) ops.a ops.b old row col =
          .ok (.float .f32 (∑ c ∈ Finset.range 16,
            Q u (16 * j.val + c) * J.v u (16 * j.val + c) col + prev)) := by
    intro u k j hq
    obtain ⟨pc, db, he⟩ := id hq.issue
    have hi : X.MmaIssue (g, k) _ _ _ _ := ⟨pc, he⟩
    refine ⟨db, hi, ⟨_, _, _, _, _, _, hi, pv_pos hst db hrow hcol⟩, ?_⟩
    intro db' ops old prev hi' hd hops hprev
    exact eval_mma hX ⟨.inr rfl, rfl, rfl⟩ hi' hops (pv_pos hst db' hrow hcol)
      (fun c hc => pv_a hp hX ht hH hlive hI htf hsoft hq hi' hops hrow hc)
      (fun c hc => hI.pv_b hst hq hi' hd hops hcol hc) hprev
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
  intro n
  induction n with
  | zero =>
    intro k j hcb hj hq hd
    obtain ⟨db, hi, hc, hev⟩ := hstep hq
    obtain ⟨ops, hops⟩ := operands_of_done hX hd
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    cases u with
    | zero =>
      have hv := hev (old := none) (prev := 0) hi hd hops rfl
      simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add, add_zero] at hv
      have h0 : before L X Q J st cell col 0 = 0 := rfl
      rw [h0, zero_add]
      exact .overwrite hi (pv_pos hst db hrow hcol) hops hv
    | succ u =>
      have hw : warp L g = 12 := ht.mma_role hi
      obtain ⟨pc, he⟩ := id hi
      have hpp := hq.p
      -- the last step of the tile before
      obtain ⟨i, hik, hq7⟩ := pv_step_before htf hw hst he (.inl ⟨_, _, _, _, rfl⟩) (v := u)
        (by omega) (fun j' h' => by have := h'.p; omega) 7 7 rfl
      obtain ⟨db7, hi7, hc7, -⟩ := hstep hq7
      have hp7 := hq7.p
      have hd7 := prev_done hX ht hi7 hi hik hc7 hc hd
      have hres7 := ihu u (Nat.lt_succ_self u) 7 (hcb.mono (Nat.le_succ u)) rfl hq7 hd7
      have hmax : ∀ k', k' < k ∧ X.MmaCell (g, k') cell → k' ≤ i := by
        rintro k' ⟨hk', hck'⟩
        obtain ⟨d', s', a', m', -, -, hi', -⟩ := id hck'
        obtain ⟨-, u', j', h'⟩ := pv_of_writer hX ht htf ⟨_, _, _, _, hi⟩ hc hO
          (x := (g, k')) ⟨_, _, _, _, hi'⟩ hck'
        by_contra hgt
        have m1 := pPolls_mono (L := L) (X := X) (g := g) (st := st) (show i ≤ k' by omega)
        have m2 := pPolls_mono (L := L) (X := X) (g := g) (st := st) hk'.le
        have hp' := h'.p
        simp only at h' hp'
        rcases (by omega : u' = u ∨ u' = u + 1) with rfl | rfl
        · have := htf.mma.pv_order hq7 h' (by omega)
          have := j'.isLt
          omega
        · have := htf.mma.pv_order h' hq hk'
          simp at this
      have hthr_of : ∀ x : EvId, MmaEv X x → X.MmaCell x cell → x.1 = g := fun x hx hcx =>
        (pv_of_writer hX ht htf ⟨_, _, _, _, hi⟩ hc hO hx hcx).1
      have hfirst : ∀ x, MmaEv X x → X.MmaCell x cell → u + 2 ≤ pPolls L X x.1 st x.2 →
          x = (g, k) ∨ k < x.2 := by
        rintro ⟨g', k'⟩ hx hcx hle
        obtain rfl : g' = g := hthr_of _ hx hcx
        simp only at hle ⊢
        rcases Nat.lt_trichotomy k' k with h | rfl | h
        · exfalso
          have := hmax k' ⟨h, hcx⟩
          have := pPolls_mono (L := L) (X := X) (g := g') (st := st) this
          omega
        · exact .inl rfl
        · exact .inr h
      have hlive : ∀ src, SourceLive L X src (g, k) cell := fun src =>
        sourceLive hlive (.inl hc)
      have hsum : pvSum Q J (u + 1) col (16 * (0 + 1)) = ∑ c ∈ Finset.range 16,
          Q (u + 1) (16 * (0 : Fin 8).val + c) * J.v (u + 1) (16 * (0 : Fin 8).val + c) col := by
        simp [pvSum]
      rw [hsum, add_comm]
      have hacc : ((0 : Fin 8).val != 0 || u + 1 != 0) = true := by simp
      by_cases hex : ∃ y, CorrStored L X st cell (u + 1) y
      · -- the correction lane's store
        obtain ⟨y, hy⟩ := hex
        rw [before_stored hy (fun y' hy' => corrStored_unique hp ht hO hy' hy)]
        obtain ⟨g', k', a, jj, vals, hs, hj', hceq, hpa, hval⟩ := hy
        obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hs)
        have h8 : 8 ≤ warp L g' := by
          by_contra h8
          have hP' := (ht.soft_st hgl (by omega) hs).1 jj hj'
          rw [hceq] at hP'
          unfold InP at hP'
          unfold InO at hO
          omega
        have hsrc := o_accSource_store hp ht hH.p hR hgl h8 hgw hs hj' (by rw [hceq]; exact hO)
          (c := (g, k)) ⟨_, _, _, _, hi⟩ (by rw [hceq]; exact hc) (by simp only; omega)
          (fun x hx hcx hle => hfirst x hx (by rw [hceq] at hcx; exact hcx) (by omega))
          (by rw [hceq]; exact hlive _)
        rw [hceq] at hsrc
        have hv := hev (old := some (.float .f32 y)) (prev := y) hi hd hops (by rw [hacc]; rfl)
        rw [hacc] at hi hv
        exact .accumulateStored hi (pv_pos hst db hrow hcol) hops
          ⟨a, vals, _, jj, hs, hval, by rw [tcDataCell_s32x32b, hceq]⟩ hsrc hv
      · -- the tile before
        rw [before_skip hex]
        have hsrc := o_accSource_skip ht hH.p hR hO hst (src := (g, i)) (c := (g, k))
          ⟨_, _, _, _, hi7⟩ hc7 ⟨_, _, _, _, hi⟩ hc (by simp only; omega)
          (by
            rintro ⟨g2, k2⟩ hx hcx hle
            obtain rfl : g2 = g := hthr_of _ hx hcx
            simp only at hle ⊢
            rcases Nat.lt_trichotomy k2 i with h | rfl | h
            · exact .inr h
            · exact .inl rfl
            · exfalso
              by_cases hk2 : k2 < k
              · have := hmax k2 ⟨hk2, hcx⟩
                omega
              · have := pPolls_mono (L := L) (X := X) (g := g2) (st := st) (show k ≤ k2 by omega)
                omega)
          (fun x hx hcx hle => hfirst x hx hcx (by simp only at hle; omega))
          (fun g2 k2 a2 j2 vals2 hs2 hj2 hceq2 hpa2 => by
            obtain ⟨y, hy⟩ := hcb hs2 hj2 hceq2 (by simp only at hpa2; omega)
            exact hex ⟨y, g2, k2, a2, j2, vals2, hs2, hj2, hceq2, by simp only at hpa2; omega,
              hy⟩)
          (hlive _)
        have hv := hev (old := some (.float .f32 (acc L X Q J st cell col u)))
          (prev := acc L X Q J st cell col u) hi hd hops (by rw [hacc]; rfl)
        rw [hacc] at hi hv
        exact .accumulate hi (pv_pos hst db hrow hcol) hops hres7 hsrc hv
  | succ n ih =>
    intro k j hcb hj hq hd
    obtain ⟨db, hi, hc, hev⟩ := hstep hq
    obtain ⟨ops, hops⟩ := operands_of_done hX hd
    have hw : warp L g = 12 := ht.mma_role hi
    rcases htf.mma.pv_prev hq with ⟨h0, -⟩ | ⟨i, j', hik, hj', hq', hbt⟩
    · rw [h0] at hj; cases hj
    obtain ⟨db', hi', hc', -⟩ := hstep hq'
    have hd' := prev_done hX ht hi' hi hik hc' hc hd
    have hprev := ih hcb (by omega) hq' hd'
    have hsrc := pv_accSource_tile ht hH.p hR hlive hst hi hc hO hik hc'
      (hq'.p.trans hq.p.symm) (by
        rintro k' ⟨hk', hck'⟩
        by_contra hgt
        obtain ⟨d2, s2, a2, m2, -, -, ⟨pc2, he2⟩, -⟩ := hck'
        obtain ⟨_, _, _, _, _, _, he3⟩ := hbt k' (by omega) hk'
        rw [he3] at he2
        cases he2)
    have hacc : (j.val != 0 || u != 0) = true := by rw [hj]; simp
    have hv := hev (old := some (.float .f32 (before L X Q J st cell col u +
      pvSum Q J u col (16 * (n + 1))))) hi hd hops (by rw [hacc]; rfl)
    have hsum : before L X Q J st cell col u + pvSum Q J u col (16 * (n + 1 + 1)) =
        ∑ c ∈ Finset.range 16, Q u (16 * j.val + c) * J.v u (16 * j.val + c) col +
          (before L X Q J st cell col u + pvSum Q J u col (16 * (n + 1))) := by
      unfold pvSum
      rw [sum_add16 _ (n + 1), hj]
      ring
    rw [hsum]
    rw [hacc] at hi hv
    exact .accumulate hi (pv_pos hst db hrow hcol) hops hprev hsrc hv


/-- **Every completed MMA's cells have values.** -/
theorem completedValues (hcs : ∀ {h i a : Nat} {vals : List Value}, h < L.threads →
      8 ≤ warp L h → warp L h < 12 → X.TSt (h, i) a vals .s32x32b →
      ∀ v ∈ vals, ∃ y : ℝ, v = .float .f32 y) :
    ∀ i d s acc mask, X.MmaIssue i d s acc mask →
    CompletedValues L Assumptions.all X i := by
  rintro ⟨g, k⟩ d s acc mask hi hd cell hc
  obtain ⟨-, -, rfl, hs, st, hst, u, j, ⟨hq, rfl, -, -⟩ | ⟨hq, rfl, -, -⟩⟩ :=
    mma_class hX htf ht.toTcExtra hi
  · obtain ⟨row, col, hr, hcl, rfl⟩ := cell_of hs (by omega) hi hc
    exact ⟨_, qk_result hX ht hH hlive htf.mma hI hst j.val rfl hq hd hr hcl⟩
  · obtain ⟨row, col, hr, hcl, rfl⟩ := cell_of hs (by omega) hi hc
    refine ⟨_, pv_result hp hX ht hH hlive hI htf hsoft hst hr hcl u j.val ?_ rfl hq hd⟩
    exact corrBelow_of ht hcs ⟨by simp only; omega, by simp only; omega⟩

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

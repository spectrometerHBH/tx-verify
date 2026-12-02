-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.Final
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsCredit
public import Kernels.TmlFa4Fwd.Proof.Protocol.KvOrder
import Lemmas.Exec.Order.ReadSame

public section

/-! # The statistics hand-off

A correction lane's statistics read of stage `st` after `u + 1` syncs of its statistics barrier
returns what its row's softmax lane (`softLane`) stored after `u` statistics arrivals:

* the sync of ordinal `u` meets the softmax lane's arrival of ordinal `u` (`stat_rendezvous`), so
  every softmax event before that arrival happens before the read (`rendezvous`);
* a softmax store after more than `u` arrivals follows the lane's credit poll that observes the
  correction lane's `u`-th credit arrival, which is after the read (`after_read`, through
  `StatRounds` and `creditHandoff`);
* the writes of a statistics word are its softmax lane's stores (`writer`), and those after fewer
  arrivals are earlier in program order (`po_before`).

So the read returns the bytes of the last store of its window (`read_last`, `read_of_round`),
which `SoftStats` gives: the factor of round `u` (`factor_read`; the bits of one in the keep case
read as `1`), the row sum after `t.n` arrivals (`sum_read`), and the row maximum (`max_read`).
The stores exist by `SoftFacts.stat_stored` and `SoftStats.max_stored`; the rounds are
`statRounds` (`SoftFacts.stat_wr_poll`, `CorrFacts.stat_rd_round`). Ported from the old
`Protocol/Values/{StatRead,StatPayload,StatVals}.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.MbarRing CtaBarrier
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Protocol (MemFacts StatRounds sh_intent ShAcc lt_len_of_at
  stat_rendezvous stat_sources stat_shape exists_bar bars_eq countP_take_succ countP_take_le
  creditHandoff corrLane_of contains_bounds loc_of_one)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {T : TileMap} {D : Nat → RowData}

/-- The softmax lane of a correction lane's row in stage `st`. -/
theorem partner (hp : Pre p L m) {g st : Nat} (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) :
    softLane L (cta L g) st (row L g) < L.threads ∧ IsSoft L (softLane L (cta L g) st (row L g)) ∧
      softStage L (softLane L (cta L g) st (row L g)) = st ∧
      cta L (softLane L (cta L g) st (row L g)) = cta L g ∧
      row L (softLane L (cta L g) st (row L g)) = row L g ∧
      warp L (softLane L (cta L g) st (row L g)) = (warp L g - 8) + 4 * st ∧
      warp L (softLane L (cta L g) st (row L g)) % 4 = warp L g - 8 := by
  have hb := hp.block
  have hcg : cta L g < L.grid := by
    unfold cta Launch.threads at *
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  obtain ⟨h1, h2, h3, h4, h5⟩ := softLane_spec hp hcg hst (show row L g < 128 by
    unfold row; omega)
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩ <;>
    · simp only [IsCorr, warp, row, softLane, cta, hb] at hc ⊢
      omega

/-- Program order of two accesses of one lane to a common byte. -/
theorem po_before {g i j : Nat} {a b : Acc} {e f : Event} {l : Loc}
    (he : X.get (g, i) = some e) (hf : X.get (g, j) = some f) (hea : e.acc = some a)
    (hfb : f.acc = some b) (ha : a.Covers l) (hb : b.Covers l) (hij : i < j) :
    baseCausality L X (g, i) (g, j) := by
  have hia : (X.get (g, i)).bind Event.acc = some a := by rw [he]; exact hea
  have hjb : (X.get (g, j)).bind Event.acc = some b := by rw [hf]; exact hfb
  exact .single (.inl ⟨rfl, hij, len_of_get hf,
    fun hs => hs.not_overlap rfl hij hia hjb ⟨l, ha, hb⟩⟩)

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hp hX ht

/-- **The rendezvous of a statistics read**: the read of a correction lane after `u + 1` syncs
follows every event of its row's softmax lane before the lane's arrival of ordinal `u`. -/
theorem rendezvous {g j st u : Nat} {e : Event} (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) (he : At X g j e)
    (hb : bars X g j (statId st (warp L g - 8)) = u + 1) :
    ∃ i pc, At X (softLane L (cta L g) st (row L g)) i
        ⟨pc, .bar (statId st (warp L g - 8)) (some 64) .arrive⟩ ∧
      bars X (softLane L (cta L g) st (row L g)) i (statId st (warp L g - 8)) = u ∧
      ∀ k < i, baseCausality L X (softLane L (cta L g) st (row L g), k) (g, j) := by
  obtain ⟨hh, -, -, hcta, -, hwh, -⟩ := partner hp hg hc hst
  set h := softLane L (cta L g) st (row L g)
  have hk : warp L g - 8 < 4 := by simp only [IsCorr] at hc; omega
  have hjl := lt_len_of_at he
  obtain ⟨z, pcz, cntz, mz, hzj, hzget, hzo⟩ := exists_bar (X := X) (g := g) (x := j)
    (id := statId st (warp L g - 8)) (c := u) (by rw [← bars_eq, hb])
  have hmz : mz = .sync := by
    rcases ht.sched.stat_mode hg hst hk hzget with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp only [IsCorr] at hc; omega
    · exact h2
  subst hmz
  have hpass : z + 1 < (X.tr g).length := by omega
  obtain ⟨i', pci, hi', hord, -⟩ := stat_rendezvous hp hX ht hst hk hzget hpass hh hcta hwh
  refine ⟨i', pci, hi', by rw [bars_eq, hord, hzo], fun k hk' => ?_⟩
  exact (stat_sources ht hst hk).arrive_sync_baseCausality hX (stat_shape hp hst hk)
    ⟨hh, hg, hcta⟩ hi' hzget hpass (by rw [hord]) hk' hzj hjl

/-- **A softmax store after more than `u` arrivals follows the read** of a correction lane after
`u + 1` syncs. -/
theorem after_read
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (hR : StatRounds L X)
    {g j st u n ra bs} (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2)
    (hr : At X g j ⟨ra, statRd L g st n bs⟩) (hb : bars X g j (statId st (warp L g - 8)) = u + 1)
    {k pc a ws} (hw : At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩)
    (hwa : Protocol.StatWrAt L (softLane L (cta L g) st (row L g)) a)
    (hgt : u < bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8))) :
    baseCausality L X (g, j) (softLane L (cta L g) st (row L g), k) := by
  obtain ⟨hh, hs, hss, hcta, -, -, hwk⟩ := partner hp hg hc hst
  set h := softLane L (cta L g) st (row L g)
  have hwr := hR.soft_wr hh hs hw hwa
  have hstF : (⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨st, hst⟩ :=
    Fin.ext (by show softStage L h % 2 = st; omega)
  rw [hstF, hss, hwk] at hwr
  have hrd := hR.corr_rd (st := ⟨st, hst⟩) (n := n) hg hc hr rfl
  simp only at hrd
  obtain ⟨a0, ha0⟩ := corrLane_of hp hc
  refine (creditHandoff hp hX ht hspin (cta L g) ⟨st, hst⟩).baseCausality_of_counts
    (h := h) (g := g) (e := j) (f := k) (q := arrs L X g j (.credit ⟨st, hst⟩))
    ⟨hh, hcta, hs, hss⟩ ⟨a0, ha0⟩ le_rfl ?_ (lt_len_of_at hw)
  have : polls L X h k (.credit ⟨st, hst⟩) = okPolls ((Mb.credit ⟨st, hst⟩).loc L (cta L g))
      ((X.tr h).take k) := by simp only [polls, pre, hcta]
  omega

/-- **The writers of a statistics word**: a write covering a byte of stage `st`'s word `n` of a
correction lane's row is a store of its row's softmax lane to that word. -/
theorem writer (hm : MemFacts p L X) {g st n q : Nat} (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) (hn : n < 2) (hq : q < 4) {w : AsyncCopy.Ref} {dst : Acc} {ws : List Byte}
    (hw : X.MemWrites w dst ws) (hcov : dst.Covers ((statLoc L (cta L g) st (row L g) n).at q)) :
    ∃ k pc, w = .thread (softLane L (cta L g) st (row L g), k) ∧
      At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr dst ws⟩ ∧
      Protocol.StatWrAt L (softLane L (cta L g) st (row L g)) dst ∧
      dst.loc = statLoc L (cta L g) st (row L g) n := by
  obtain ⟨hh, hs, hss, hcta, hrow, -, -⟩ := partner hp hg hc hst
  have hb := hp.block
  have hsp : dst.loc.space = .shared := hcov.1.symm
  obtain ⟨-, h2, h3, h4⟩ := id hcov
  have hrl : row L g < 128 := by unfold row; omega
  cases sh_intent hp hX ht hm hw.intent hsp with
  | @statWr g' k pc a bs hw' h he =>
    obtain ⟨hz, n', hn', hloc⟩ := h
    have hsl : softStage L g' < 2 := by simp only [IsSoft, softStage] at hw' ⊢; omega
    rw [hloc] at h2 h3 h4
    rw [hz] at h4
    simp only [statLoc, Loc.at] at h2 h3 h4
    have hrl' : row L g' < 128 := by unfold row; omega
    have hnn : n' = n ∧ softStage L g' = st ∧ row L g' = row L g := by omega
    obtain ⟨rfl, hs1, hr1⟩ := hnn
    have hgg : g' = softLane L (cta L g) st (row L g) := by
      simp only [IsSoft, softStage, row, cta, softLane, warp, hb] at hw' hs1 hr1 h2 ⊢
      have := Nat.div_add_mod' g' 512
      omega
    subst hgg
    have hws : ws = bs := by
      rcases hw with hw | ⟨old, hrmw⟩
      · obtain ⟨pc', he'⟩ := hw
        rw [he] at he'
        cases he'
        rfl
      · obtain ⟨pc', he'⟩ := hrmw
        rw [he] at he'
        cases he'
    subst hws
    refine ⟨k, pc, rfl, he, ⟨hz, n', hn', hloc⟩, ?_⟩
    rw [hloc, hs1, hr1, hcta]
  | allocWr _ h _ =>
    exfalso
    obtain ⟨hz, hloc⟩ := h; rw [hloc] at h3 h4; rw [hz] at h4
    simp only [statLoc, Loc.at] at h3 h4; omega
  | fstWr _ st' h _ =>
    exfalso
    obtain ⟨-, q', -, w', -, hloc⟩ := h; rw [hloc] at h3; simp only [statLoc, Loc.at] at h3
    omega
  | @rowCp g' k pc sp hw' he =>
    exfalso
    obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun)
      (ht.ld.kv_dst (Frame.lt_of_get hX he) hw' he rfl _ hcov)
    simp only [Sh.base, statLoc, Loc.at] at c3'; omega
  | tmaWr _ _ hz _ st' hbx =>
    exfalso
    obtain h0 := loc_of_one hz hcov
    rcases hbx with ⟨-, hq'⟩ | ⟨-, hq'⟩ <;>
      · rw [h0] at hq'
        obtain ⟨-, -, c3', -⟩ := contains_bounds (by nofun) hq'
        simp only [Sh.base, statLoc, Loc.at] at c3'; omega

/-- **A correction read returns the last store of its window**: the read of a correction lane
after `u + 1` syncs returns the bytes of its row's softmax lane's last store to the word made after
`G0 … u` arrivals, when such a store exists before each arrival of ordinal `u`. -/
theorem read_last (hm : MemFacts p L X)
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (hR : StatRounds L X)
    {g j st u n ra bs} (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2) (hn : n < 2)
    (hr : At X g j ⟨ra, statRd L g st n bs⟩) (hb : bars X g j (statId st (warp L g - 8)) = u + 1)
    {G0 : Nat}
    (h0 : ∀ i pc, At X (softLane L (cta L g) st (row L g)) i
        ⟨pc, .bar (statId st (warp L g - 8)) (some 64) .arrive⟩ →
      bars X (softLane L (cta L g) st (row L g)) i (statId st (warp L g - 8)) = u →
      ∃ k < i, ∃ pc' a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc', .wr a ws⟩ ∧
        a.loc = statLoc L (cta L g) st (row L g) n ∧
        G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)))
    (hlen : ∀ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ →
      a.loc = statLoc L (cta L g) st (row L g) n →
      G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) →
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u →
      ws.length = 4) :
    ∃ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ ∧
      a.loc = statLoc L (cta L g) st (row L g) n ∧
      G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ∧
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u ∧
      bs = ws.map some := by
  classical
  set h := softLane L (cta L g) st (row L g)
  set id := statId st (warp L g - 8)
  set l := statLoc L (cta L g) st (row L g) n
  obtain ⟨hh, hs, hss, hcta, hrow, -, hwk⟩ := partner hp hg hc hst
  obtain ⟨i, pci, hi, hiu, hbef⟩ := rendezvous hp hX ht hg hc hst hr hb
  obtain ⟨k0, hk0, pc0, a0, ws0, hw0, hl0, hg0⟩ := h0 i pci hi hiu
  let P : Nat → Prop := fun k => ∃ pc a ws, At X h k ⟨pc, .wr a ws⟩ ∧ a.loc = l ∧
    G0 ≤ bars X h k id ∧ bars X h k id ≤ u
  have hbk : ∀ k, k ≤ i → bars X h k id ≤ u := fun k hk => by
    have h1 : bars X h k id ≤ bars X h i id := countP_take_le _ (X.tr h) hk
    have h2 : bars X h i id = u := hiu
    omega
  have hP0 : P k0 := ⟨pc0, a0, ws0, hw0, hl0, hg0, hbk k0 hk0.le⟩
  set ks := Nat.findGreatest P i with hks
  have hPk : P ks := Nat.findGreatest_spec (P := P) hk0.le hP0
  have hk0s : k0 ≤ ks := Nat.le_findGreatest hk0.le hP0
  have hksi : ks ≤ i := Nat.findGreatest_le i
  obtain ⟨pcs, as, wss, hws, hls, hgs, hus⟩ := hPk
  have hksl : ks < i := by
    rcases Nat.lt_or_eq_of_le hksi with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hws
      have := hws.symm.trans hi
      cases this
  -- every window store is at or before `ks`
  have hmax : ∀ k, P k → k ≤ ks := by
    intro k hk
    by_contra hgt
    by_cases hki : k ≤ i
    · exact Nat.findGreatest_is_greatest (P := P) (by omega) hki hk
    · obtain ⟨-, -, -, -, -, -, hku⟩ := hk
      have h1 : bars X h (i + 1) id = bars X h i id + 1 :=
        countP_take_succ (P := Execution.isBarId id) hi (by simp [Execution.isBarId]; rfl)
      have h2 : bars X h (i + 1) id ≤ bars X h k id :=
        countP_take_le (Execution.isBarId id) (X.tr h) (show i + 1 ≤ k by omega)
      have h3 : bars X h i id = u := hiu
      omega
  have hvis : baseCausality L X (h, ks) (g, j) := hbef ks hksl
  have hrd : X.MemReads (.thread (g, j))
      ⟨l, 4, false, false, .cta, 0, false⟩ bs := .inl ⟨ra, hr⟩
  have hbl : bs.length = 4 := (hX.rf _ _ bs hrd).1
  have hwas : Protocol.StatWrAt L h as := by
    rcases hm.wr_sh hh hws (by rw [hls]; rfl) with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h2
    · simp only [IsCorr, IsSoft] at h1 hs; omega
    · simp only [IsMma, IsSoft] at h1 hs; omega
  have hzs : as.size = 4 := hwas.1
  refine ⟨ks, pcs, as, wss, hws, hls, hgs, hus, ?_⟩
  have hwl : wss.length = 4 := hlen ks pcs as wss hws hls hgs hus
  apply List.ext_getElem?
  intro q
  by_cases hq : q < 4
  · have hcq : as.Covers (l.at q) := by
      rw [show as = { as with loc := l, size := 4 } by cases as; simp_all]
      exact Acc.covers_at hq
    have hws' : X.MemWrites (.thread (h, ks)) as wss := .inl ⟨pcs, hws⟩
    have hres := read_byte_of_writers_hidden hX hrd (k := q) hq
      (fun w => w = .thread (h, ks)) wss[q]? hws' hcq (.direct (.of_base L hvis)) ?_ ?_
    · rw [hres, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · rintro w dst written rfl hw' hcov
      obtain ⟨k', pc', hkk, hw'', -, -⟩ := writer hp hX ht hm hg hc hst hn hq hw' hcov
      cases hkk
      have he2 : X.get (h, ks) = _ := hw''
      rw [hws] at he2
      cases he2
      simp only [wbyte, hls, Loc.at, Nat.add_sub_cancel_left]
    · intro w' dst' bytes hw' hcov
      obtain ⟨k', pc', rfl, hw'', hwa', hl'⟩ := writer hp hX ht hm hg hc hst hn hq hw' hcov
      by_cases hgt : u < bars X h k' id
      · exact .inr (.inr (.direct (.of_base L
          (after_read hp hX ht hspin hR hg hc hst hr hb hw'' hwa' hgt))))
      by_cases heq : k' = ks
      · exact .inl (by rw [heq])
      right; left
      have hkk : k' < ks := by
        by_cases hG : G0 ≤ bars X h k' id
        · have := hmax k' ⟨pc', dst', bytes, hw'', hl', hG, by omega⟩
          omega
        · have hlt : k' < k0 := by
            by_contra hge
            have := countP_take_le (Execution.isBarId id) (X.tr h) (show k0 ≤ k' by omega)
            rw [bars_eq] at hG hg0
            omega
          omega
      exact .direct (.of_base L (po_before hw'' hws rfl rfl hcov hcq hkk))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- The bytes of a store a correction read returns, from the writes the read can see. -/
theorem read_of_round (hm : MemFacts p L X)
    (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit) (hR : StatRounds L X)
    {g j st u n ra bs} (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2) (hn : n < 2)
    (hr : At X g j ⟨ra, statRd L g st n bs⟩) (hb : bars X g j (statId st (warp L g - 8)) = u + 1)
    {G0 : Nat} (v : List Byte) (hv : v.length = 4)
    (h0 : ∀ i pc, At X (softLane L (cta L g) st (row L g)) i
        ⟨pc, .bar (statId st (warp L g - 8)) (some 64) .arrive⟩ →
      bars X (softLane L (cta L g) st (row L g)) i (statId st (warp L g - 8)) = u →
      ∃ k < i, ∃ pc' a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc', .wr a ws⟩ ∧
        a.loc = statLoc L (cta L g) st (row L g) n ∧
        G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)))
    (hval : ∀ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ →
      a.loc = statLoc L (cta L g) st (row L g) n →
      G0 ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) →
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u → ws = v) :
    bs = v.map some := by
  obtain ⟨k, pc, a, ws, hw, hl, hG, hu, rfl⟩ :=
    read_last hp hX ht hm hspin hR hg hc hst hn hr hb h0
      (fun k pc a ws hw hl hG hu => by rw [hval k pc a ws hw hl hG hu, hv])
  rw [hval k pc a ws hw hl hG hu]

end

/-- Two FP32 payloads with the same bytes are equal. -/
theorem f32_of_bytes {x y : ℝ}
    (h : ((Value.float .f32 x).toBytes).map some = ((Value.float .f32 y).toBytes).map some) :
    x = y := by
  have := congrArg (·[0]?) h
  simpa [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes] using this

/-- The statistics rounds of `Protocol/RingsCredit.lean` are interface fields. -/
theorem statRounds (ht : ThreadFacts L X) : StatRounds L X :=
  ⟨ht.soft.stat_wr_poll, ht.corr.stat_rd_round⟩

/-- A factor read is not the bit pattern of one, when the bytes are an FP32 payload. -/
theorem scale_of_bytes {bs : List (Option Byte)} {f y : ℝ} (hf : ReadsScale bs f)
    (h : bs = ((Value.float .f32 y).toBytes).map some) : f = y := by
  rcases hf with hf | ⟨-, hf⟩
  · exact f32_of_bytes (hf.symm.trans h)
  · have := congrArg (·[0]?) (hf.symm.trans h)
    simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes] at this

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hm : MemFacts p L X)
  (hspin : ∀ w pc mb q ok acq sc, X.get w = some ⟨pc, .wait mb q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
  (hv : ValueFacts p L X T D)
include hp hX ht hm hspin hv

omit hX ht hm hspin hv in
/-- The softmax lane's statistics barrier, word and tile, in the correction lane's terms. -/
private theorem partner_eqs {g st : Nat} (hg : g < L.threads) (hc : IsCorr L g) (hst : st < 2) :
    statId (softStage L (softLane L (cta L g) st (row L g)))
        (warp L (softLane L (cta L g) st (row L g)) % 4) = statId st (warp L g - 8) ∧
    (∀ n, statLoc L (cta L (softLane L (cta L g) st (row L g)))
      (softStage L (softLane L (cta L g) st (row L g)))
      (row L (softLane L (cta L g) st (row L g))) n = statLoc L (cta L g) st (row L g) n) := by
  obtain ⟨-, -, hss, hcta, hrow, -, hwk⟩ := partner hp hg hc hst
  exact ⟨by rw [hss, hwk], fun n => by rw [hcta, hss, hrow]⟩

/-- **The factor reads**: a correction lane's read of word 0 after `u + 1` syncs, `1 ≤ u < t.n`,
reads the factor of round `u` of its row's softmax lane, and only that number. -/
theorem factor_reads {g i ra st u : Nat} {bs : List (Option Byte)} {t : Tile}
    (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) (hTc : T (cta L g) = some t) (hr : At X g i ⟨ra, statRd L g st 0 bs⟩)
    (hb : bars X g i (statId st (warp L g - 8)) = u + 1) (hu1 : 1 ≤ u) (hut : u < t.n) :
    ReadsScale bs ((D (softLane L (cta L g) st (row L g))).f u) ∧
      ∀ f, ReadsScale bs f → f = (D (softLane L (cta L g) st (row L g))).f u := by
  obtain ⟨hh, hs, -, hcta, -, -, -⟩ := partner hp hg hc hst
  obtain ⟨hid, hloc⟩ := partner_eqs hp hg hc hst
  have hTc' : T (cta L (softLane L (cta L g) st (row L g))) = some t := by rw [hcta]; exact hTc
  -- the factor stores of round `u`
  have hst' : ∀ k pc a ws, At X (softLane L (cta L g) st (row L g)) k ⟨pc, .wr a ws⟩ →
      a.loc = statLoc L (cta L g) st (row L g) 0 →
      u ≤ bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) →
      bars X (softLane L (cta L g) st (row L g)) k (statId st (warp L g - 8)) ≤ u →
      ws = (Value.float .f32 ((D (softLane L (cta L g) st (row L g))).f u)).toBytes ∨
        ((D (softLane L (cta L g) st (row L g))).f u = 1 ∧
          ws = (Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes) := by
    intro k pc a ws hw hla hG hu
    rw [← hloc] at hla
    obtain ⟨-, -, h1, -⟩ := hv.stats.factor hh hs hw rfl hla t hTc' _ rfl
    have hbu : bars X (softLane L (cta L g) st (row L g)) k
        (statId (softStage L (softLane L (cta L g) st (row L g)))
          (warp L (softLane L (cta L g) st (row L g)) % 4)) = u := by
      rw [hid]; omega
    rw [hbu] at h1
    exact h1 hut
  obtain ⟨k, pc, a, ws, hw, hla, hG, hu, rfl⟩ := read_last hp hX ht hm hspin (statRounds ht)
    hg hc hst (by decide) hr hb (G0 := u) (fun i' pc hi hiu => by
      rw [← hid] at hi hiu
      obtain ⟨k, hk, pc', a, ws, hw, hla, hkb⟩ := ht.soft.stat_stored hh hs hi (by omega)
      rw [hid] at hkb
      rw [hloc] at hla
      exact ⟨k, hk, pc', a, ws, hw, hla, le_of_eq (by rw [hkb, ← hiu, hid])⟩)
    (fun k pc a ws hw hla hG hu => by
      rcases hst' k pc a ws hw hla hG hu with h | ⟨-, h⟩ <;> rw [h] <;> rfl)
  rcases hst' k pc a ws hw hla hG hu with h2 | ⟨h3, h2⟩
  · refine ⟨.inl (by rw [h2]; rfl), fun f hf => scale_of_bytes hf (by rw [h2])⟩
  · refine ⟨.inr ⟨h3, by rw [h2]⟩, fun f hf => ?_⟩
    rw [h3]
    rcases hf with hf | ⟨hf1, -⟩
    · exfalso
      have := congrArg (·[0]?) (hf.symm.trans (by rw [h2]))
      simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes] at this
    · exact hf1

/-- **A factor read returns the factor of its round**: a correction lane's read of word 0 after
`u + 1` syncs, `1 ≤ u < t.n`, is the factor of round `u` of its row's softmax lane. -/
theorem factor_read {g i ra st u : Nat} {bs : List (Option Byte)} {f : ℝ} {t : Tile}
    (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) (hTc : T (cta L g) = some t) (hr : At X g i ⟨ra, statRd L g st 0 bs⟩)
    (hf : ReadsScale bs f) (hb : bars X g i (statId st (warp L g - 8)) = u + 1) (hu1 : 1 ≤ u)
    (hut : u < t.n) : f = (D (softLane L (cta L g) st (row L g))).f u :=
  (factor_reads hp hX ht hm hspin hv hg hc hst hTc hr hb hu1 hut).2 f hf

/-- **The row-sum read returns the row sum**: a correction lane's read of word 0 after `t.n + 1`
syncs. -/
theorem sum_read (hT : TileCover p L T) {g i ra st : Nat} {bs : List (Option Byte)} {rs : ℝ}
    {t : Tile} (hg : g < L.threads)
    (hc : IsCorr L g) (hst : st < 2) (hTc : T (cta L g) = some t)
    (hr : At X g i ⟨ra, statRd L g st 0 bs⟩) (hb : bars X g i (statId st (warp L g - 8)) = t.n + 1)
    (hf : ReadsF32 bs rs) : rs = (D (softLane L (cta L g) st (row L g))).rs := by
  obtain ⟨hh, hs, -, hcta, -, -, -⟩ := partner hp hg hc hst
  obtain ⟨hid, hloc⟩ := partner_eqs hp hg hc hst
  have hn := (hT.ok _ _ hTc).2.blocks
  refine f32_of_bytes (hf.symm.trans (read_of_round hp hX ht hm hspin (statRounds ht)
    hg hc hst (by decide) hr hb (G0 := t.n) _ rfl
    (fun i' pc hi hiu => ?_) (fun k pc a ws hw hla hG hu => ?_)))
  · rw [← hid] at hi hiu
    obtain ⟨k, hk, pc', a, ws, hw, hla, hkb⟩ := ht.soft.stat_stored hh hs hi (by omega)
    rw [hid] at hkb
    rw [hloc] at hla
    exact ⟨k, hk, pc', a, ws, hw, hla, le_of_eq (by rw [hkb, ← hiu, hid])⟩
  · rw [← hloc] at hla
    obtain ⟨-, -, -, h1⟩ := hv.stats.factor hh hs hw rfl hla t (by rw [hcta]; exact hTc) _ rfl
    rw [hid] at h1
    exact h1 (by omega)

/-- **The row-maximum read returns the row maximum**: a correction lane's read of word 1 after
`t.n + 1` syncs. -/
theorem max_read {g i ra st : Nat} {bs : List (Option Byte)} {rm : ℝ} {t : Tile}
    (hg : g < L.threads) (hc : IsCorr L g)
    (hst : st < 2) (hTc : T (cta L g) = some t) (hr : At X g i ⟨ra, statRd L g st 1 bs⟩)
    (hb : bars X g i (statId st (warp L g - 8)) = t.n + 1) (hf : ReadsF32 bs rm)
    (hval : t.Valid p st (row L g)) :
    rm = (D (softLane L (cta L g) st (row L g))).rm := by
  obtain ⟨hh, hs, -, hcta, -, -, -⟩ := partner hp hg hc hst
  obtain ⟨hid, hloc⟩ := partner_eqs hp hg hc hst
  refine f32_of_bytes (hf.symm.trans (read_of_round hp hX ht hm hspin (statRounds ht)
    hg hc hst (by decide) hr hb (G0 := 0) _ rfl
    (fun i' pc hi hiu => ?_) (fun k pc a ws hw hla _ _ => ?_)))
  · rw [← hid] at hi hiu
    obtain ⟨k, hk, pc', a, ws, hw, hla⟩ :=
      hv.stats.max_stored hh hs hi (by rw [hcta]; exact hTc) hiu
    rw [hloc] at hla
    exact ⟨k, hk, pc', a, ws, hw, hla, Nat.zero_le _⟩
  · rw [← hloc] at hla
    obtain ⟨-, -, hss, -, hrow, -, -⟩ := partner hp hg hc hst
    exact hv.stats.rowMax hh hs hw rfl hla t (by rw [hcta]; exact hTc)
      (by rw [hss, hrow]; exact hval)

end

/-- **A final statistics read follows the row-maximum store**: its rendezvous arrival of
ordinal `t.n` follows the store (`SoftStats.max_stored`). -/
theorem maxStoredR_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hss : SoftStats p L X T D) : MaxStoredR L X T := by
  intro g i ra st n bs t hg hc hst hTc hr hb
  obtain ⟨hh, hs, hss', hcta, hrow, -, hwk⟩ := partner hp hg hc hst
  obtain ⟨j, pcj, hj, hju, -⟩ := rendezvous hp hX ht hg hc hst hr hb
  have hid : statId (softStage L (softLane L (cta L g) st (row L g)))
      (warp L (softLane L (cta L g) st (row L g)) % 4) = statId st (warp L g - 8) := by
    rw [hss', hwk]
  rw [← hid] at hj hju
  obtain ⟨k, -, pc', a, ws, hw, hla⟩ := hss.max_stored hh hs hj (by rw [hcta]; exact hTc) hju
  exact ⟨k, pc', a, ws, hw, by rw [hla, hcta, hss', hrow]⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

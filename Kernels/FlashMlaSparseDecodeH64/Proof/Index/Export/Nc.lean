-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.NcApart
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLane
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexPair
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.RefLoop
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.PairCore
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Blocks
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Time
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.IndexAddr
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.PairWord
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.NcRead
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LaunchReads
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Nc
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LenAlloc

public section
-- Merged from Addr.lean
/-! # The index warp's pair loads read the row's index words

Each `.nc` pair load of the index warp reads two 4-byte words (element `el < 2`), the words `j`
and `j + 1` of the lane's index row, `j = 64 b + 2 lane` (`lane = tidOf L g % 32`):

* `index_mainPairAddr`: the main array, `P.indicesBase + 4 ((e s_q + q) topk + j)` with
  `e = ctaidY`, `q = ctaidX` and `j + el < topk`: the first pair (pc `2403`) is block `b = 0`,
  the next pair (pc `2429`, made inside block `n`) block `n + 1`, `n = ixBlocksDone` the arrivals
  so far. So `Pre.idxInput` backs the words (`j + el < topk`, four bytes each);
* `index_extraPairAddr`: the extra array, `P.extraIndicesBase + 4 ((e s_q + q) extra_topk + j)`
  with `j + el < extra_topk` (`Pre.extraIdxInput`): the first extra pair (pc `2501`) is block
  `b = 0`, the next (pc `2517`, inside block `n`) block `n + 1 - M`, `M = numOrigBlocks`
  the length's main blocks (`Data/Indices.lean`).

The block is the machine's (the arrivals' count `blockOf`, the loop counters `Index.Ctr`); the
words' addresses are the code's registers (`Lib/IndexAddr.lean`, the table's `aptr` and `xa`);
the blocks fit the arrays by the lengths' bounds (`Index/Blocks.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32 MbarRow FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The blocks a lane of the index warp has finished**: its arrivals on the four slots of
`valid_coord_ready`, over a trace prefix. -/
@[expose]
def ixBlocksDone (L : Launch) (g : Nat) (tr : List Event) : Nat :=
  arrivals (mbarLoc L (g / L.block) (.coordReady 0)) tr +
    arrivals (mbarLoc L (g / L.block) (.coordReady 1)) tr +
    arrivals (mbarLoc L (g / L.block) (.coordReady 2)) tr +
    arrivals (mbarLoc L (g / L.block) (.coordReady 3)) tr

/-- The state of a pair load: its site, element, block, counters and the lane's length words. -/
private theorem pair_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩)
    (hpc : pc = 2403 ∨ pc = 2429 ∨ pc = 2501 ∨ pc = 2517) :
    ∃ (d : Index.D) (i : Nat), d.site.pc = pc ∧ Index.EvK P L g d ⟨pc, .nc a bs⟩ ∧
      d.el < 2 ∧ Index.Ctr P L g d.site d.c i ∧ ixBlocksDone L g ((X.tr g).take k) = i ∧
      d.c.l0 = lenWA P L (g / L.block) ∧ d.c.l1 = lenWB P L (g / L.block) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he (fun f h => by cases h)
  obtain ⟨d, n, i, -, hw, h1, h2, h3, h4, hb, h5, h6⟩ := pair_state hp hX he hpc hσ hJ hi hev hpcσ
  refine ⟨d, i, h1, h2, h3, h4, ?_, h5, h6⟩
  simp only [Index.blockOf] at hb
  simp only [ixBlocksDone, ix_arrivals hp hX hFw hw]
  exact hb

/-- **The main index array's pair loads** (pcs `2403`, `2429`) read word `64 b + 2 lane + el` of
the lane's row, below `topk`. -/
theorem index_mainPairAddr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩) (hpc : pc = 2403 ∨ pc = 2429) :
    ∃ b el : Nat, el < 2 ∧ (pc = 2403 → b = 0) ∧
      (pc = 2429 → b = ixBlocksDone L g ((X.tr g).take k) + 1) ∧
      64 * b + 2 * (tidOf L g % 32) + el < P.topk ∧ a.size = 4 ∧
      a.loc = ⟨.global, 0, P.indicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) * P.topk +
        (64 * b + 2 * (tidOf L g % 32) + el))⟩ := by
  obtain ⟨d, i, hpcd, hEv, hel, hct, hdone, h0, -⟩ := pair_at hp hX hFw he (by omega)
  obtain ⟨b, h1, h2, h3, h4, h5, h6⟩ := main_pair_core hp hpcd hEv hel hct h0 hpc
  exact ⟨b, d.el, h1, h2, fun h => by rw [h3 h, hdone], h4, h5, h6⟩

/-- **The extra index array's pair loads** (pcs `2501`, `2517`) read word `64 b + 2 lane + el` of
the lane's row, below `extra_topk`. -/
theorem index_extraPairAddr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩) (hpc : pc = 2501 ∨ pc = 2517) :
    ∃ b el : Nat, el < 2 ∧ (pc = 2501 → b = 0) ∧
      (pc = 2517 → b + numOrigBlocks (P.topkLen (ctaidY L g)) =
        ixBlocksDone L g ((X.tr g).take k) + 1) ∧
      64 * b + 2 * (tidOf L g % 32) + el < P.extra_topk ∧ a.size = 4 ∧
      a.loc = ⟨.global, 0, P.extraIndicesBase + 4 * ((ctaidY L g * P.s_q + ctaidX L g) *
        P.extra_topk + (64 * b + 2 * (tidOf L g % 32) + el))⟩ := by
  obtain ⟨d, i, hpcd, hEv, hel, hct, hdone, h0, h1⟩ := pair_at hp hX hFw he (by omega)
  obtain ⟨b, g1, g2, g3, g4, g5, g6⟩ := extra_pair_core hp hpcd hEv hel hct h0 h1 hpc
  exact ⟨b, d.el, g1, g2, fun h => by rw [g3 h, hdone], g4, g5, g6⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Words.lean
/-! # The index warp's pair loads read 32-bit words

A pair load of the index warp (pcs `2403`, `2429`, `2501`, `2517`) reads the four bytes of a word
of the lane's index row (`index_mainPairAddr`, `index_extraPairAddr`), which `Pre` allocates
(`idxInput`, `extraIdxInput`) and which the read-only assumption returns (`rebuild_word`): the bytes
the read records rebuild to a 32-bit word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A main pair load's payload is a 32-bit word.** -/
theorem index_mainPairWord (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩) (hpc : pc = 2403 ∨ pc = 2429) :
    ∃ y, rebuild 3 bs = .ok (.bits 32 y) := by
  obtain ⟨b, el, -, -, -, hlt, hsz, hloc⟩ := index_mainPairAddr hp hX hFw he hpc
  exact ⟨_, main_pair_word hp hX he hpc hlt hsz hloc⟩

/-- **An extra pair load's payload is a 32-bit word.** -/
theorem index_extraPairWord (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .nc a bs⟩) (hpc : pc = 2501 ∨ pc = 2517) :
    ∃ y, rebuild 3 bs = .ok (.bits 32 y) := by
  obtain ⟨b, el, -, -, -, hlt, hsz, hloc⟩ := index_extraPairAddr hp hX hFw he hpc
  exact ⟨_, extra_pair_word hp hX he hpc hlt hsz hloc⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # The index warp's `.nc` reads are allocated

The index warp's `.nc` reads are its two length loads (pcs 2360 and 2365: the row's words,
`Index.topk_read`, `Index.extra_read`) and its four pair loads (`index_mainPairAddr`,
`index_extraPairAddr`: words of the lane's index row), whose bytes `Pre` allocates
(`paramTopkLen`, `paramExtraTopkLen`, `idxInput`, `extraIdxInput`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A main index pair read covers allocated input bytes**: word `j` of its row. -/
private theorem main_read (hp : Pre P L m) {x y j : Nat} {a : Acc} (hx : x < P.s_q) (hy : y < P.b)
    (hlt : j < P.topk) (hsz : a.size = 4)
    (hloc : a.loc = ⟨.global, 0, P.indicesBase + 4 * ((y * P.s_q + x) * P.topk + j)⟩) {l : Loc}
    (hc : a.Covers l) : NcRead P m l := by
  obtain ⟨kk, hkk, rfl⟩ := word_cover hloc hsz hc
  have hr := row_lt hx hy hlt
  have e : 4 * P.b * P.s_q * P.topk = 4 * (P.b * P.s_q * P.topk) := by ring
  refine ⟨fun hn => ?_, rfl, ?_⟩
  · have := hp.idxInput y hy x hx j hlt kk hkk
    rw [hn] at this
    cases this
  · exact ncApart_of hp.idxApartO hp.idxApartLse (by omega) (by omega)

/-- **An extra index pair read covers allocated input bytes.** -/
private theorem extra_read (hp : Pre P L m) {x y j : Nat} {a : Acc} (hx : x < P.s_q)
    (hy : y < P.b) (hlt : j < P.extra_topk) (hsz : a.size = 4)
    (hloc : a.loc = ⟨.global, 0, P.extraIndicesBase +
      4 * ((y * P.s_q + x) * P.extra_topk + j)⟩) {l : Loc} (hc : a.Covers l) :
    NcRead P m l := by
  obtain ⟨kk, hkk, rfl⟩ := word_cover hloc hsz hc
  have hr := row_lt hx hy hlt
  have e : 4 * P.b * P.s_q * P.extra_topk = 4 * (P.b * P.s_q * P.extra_topk) := by ring
  have hpos : 0 < P.extra_topk := by omega
  refine ⟨fun hn => ?_, rfl, ?_⟩
  · rcases hp.extraIdxInput with h0 | ⟨-, h⟩
    · omega
    · have := h y hy x hx j hlt kk hkk
      rw [hn] at this
      cases this
  · exact ncApart_of (hp.extraIdxApartO hpos) (hp.extraIdxApartLse hpos) (by omega) (by omega)

/-- **The site of an index warp's `.nc` event**: the machine's state before it satisfies `ixLenOk`,
fires the event from a good concrete state, and is a length load or one of the four pair loads. -/
private theorem index_ncSite (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.IndexAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs) :
    ∃ d : Index.D, ixLenOk P L g d ∧ (∃ t ins o, (Index.code P L g).AtD d t ∧
      (Index.code P L g).inv d ∧ kernel.code[(Index.code P L g).pc d]? = some ins ∧
      Fires ((Index.code P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) ∧
      e.pc = d.site.pc ∧ (d.site = .lenA ∨ d.site = .lenB ∨ e.pc = 2403 ∨ e.pc = 2429 ∨
        e.pc = 2501 ∨ e.pc = 2517) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, n, rfl, -, hE, -⟩ := index_state hJ hi hev hpcσ ⟨hlo, hhi⟩
  have hok := (ix_ok hp hX hσ d n rfl).1
  obtain ⟨t, ins, o, hat', hinv, hc', hf⟩ := ix_fired hp hX he hub hσ
  obtain ⟨hpc1, hK⟩ := hE
  refine ⟨d, hok, ⟨t, ins, o, hat', hinv, hc', hf⟩, hpc1, ?_⟩
  unfold Index.EvK at hK
  rw [hpc1]
  revert hK
  generalize d.site = s
  intro hK
  cases s <;> simp [IxSite.pc, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
    Index.StoreEv, hk] at hK ⊢

/-- **The index warp's `.nc` events rebuild to 32-bit words**, the second length's word being
nonzero only for a positive `extra_topk`. -/
theorem index_ncWord (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.IndexAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs) :
    (∃ y, rebuild 3 bs = .ok (.bits 32 y)) ∧
      (e.pc = 2365 → ∀ y, rebuild 3 bs = .ok (.bits 32 y) → y.toNat % 2 ^ 32 ≠ 0 →
        0 < P.extra_topk) := by
  obtain ⟨d, hok, ⟨t, ins, o, hat', hinv, hc', hf⟩, hpc1, hs⟩ := index_ncSite hp hX hFw he hat hk
  rcases hs with hs | hs | hs | hs | hs | hs
  · simp only [ixLenOk, hs] at hok
    obtain ⟨x, hx⟩ := len_ptr hok.1
    obtain ⟨bs', hr⟩ := Index.topk_read hp hx hs hat' hinv hc' hf
    obtain ⟨rfl, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    have hw := rebuild_topk hp hX (ctaid_lt hp g).2 hx he ⟨hk, hr.2⟩
    refine ⟨⟨_, hw⟩, fun h => ?_⟩
    have h2 : e.pc = 2360 := by rw [hpc1, hs]; rfl
    exact absurd h (by omega)
  · simp only [ixLenOk, hs] at hok
    obtain ⟨x, hx⟩ := len_ptr hok.1
    obtain ⟨bs', hr⟩ := Index.extra_read hp hx hs hat' hinv hc' hf
    obtain ⟨rfl, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    have hw := rebuild_extra hp hX (ctaid_lt hp g).2 hx he ⟨hk, hr.2⟩
    refine ⟨⟨_, hw⟩, fun _ y hy hy0 => ?_⟩
    have hm := hp.paramExtraTopkLen
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    have hle := (hmem _ (ctaid_lt hp g).2 0 (by norm_num)).2 _ (ctaid_lt hp g).2
    rw [hw] at hy
    simp only [Except.ok.injEq] at hy
    by_contra h0
    have h1 : P.extraTopkLen (ctaidY L g) = 0 := by omega
    rw [h1] at hy
    obtain ⟨-, rfl⟩ := Value.bits.inj hy
    exact hy0 (by simp)
  all_goals obtain ⟨pc, kd⟩ := e
  all_goals have hk' : kd = .nc a bs := hk
  all_goals subst hk'
  · exact ⟨index_mainPairWord hp hX hFw he (by dsimp only at hs; omega),
      fun h => absurd h (by omega)⟩
  · exact ⟨index_mainPairWord hp hX hFw he (by dsimp only at hs; omega),
      fun h => absurd h (by omega)⟩
  · exact ⟨index_extraPairWord hp hX hFw he (by dsimp only at hs; omega),
      fun h => absurd h (by omega)⟩
  · exact ⟨index_extraPairWord hp hX hFw he (by dsimp only at hs; omega),
      fun h => absurd h (by omega)⟩

/-- **The index warp's `.nc` read covers allocated bytes only.** -/
theorem index_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : IndexAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  obtain ⟨d, hok, ⟨t, ins, o, hat', hinv, hc', hf⟩, hpc1, hs⟩ := index_ncSite hp hX hFw he hat hk
  obtain ⟨pc, kd⟩ := e
  rcases hs with hs | hs | hs | hs | hs | hs
  · simp only [ixLenOk, hs] at hok
    obtain ⟨x, hx⟩ := len_ptr hok.1
    obtain ⟨bs', hr⟩ := Index.topk_read hp hx hs hat' hinv hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
  · simp only [ixLenOk, hs] at hok
    obtain ⟨x, hx⟩ := len_ptr hok.1
    obtain ⟨bs', hr⟩ := Index.extra_read hp hx hs hat' hinv hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc
  all_goals have hk' : kd = .nc a bs := hk
  all_goals subst hk'
  all_goals obtain ⟨hx, hy⟩ := ctaid_lt hp g
  all_goals simp only at hs
  · obtain ⟨b, el, -, -, -, hlt, hsz, hloc⟩ := index_mainPairAddr hp hX hFw he (by omega)
    exact main_read hp hx hy hlt hsz hloc hc
  · obtain ⟨b, el, -, -, -, hlt, hsz, hloc⟩ := index_mainPairAddr hp hX hFw he (by omega)
    exact main_read hp hx hy hlt hsz hloc hc
  all_goals obtain ⟨b, el, -, -, -, hlt, hsz, hloc⟩ := index_extraPairAddr hp hX hFw he (by omega)
  all_goals exact extra_read hp hx hy hlt hsz hloc hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TimeLagRings
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanMma
public import Kernels.TmlFa4Fwd.Proof.Ref.FactsRows
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsSchedule
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalWords
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceCross
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaFacts
public import Kernels.TmlFa4Fwd.Proof.Ref.TimeOut
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaIssue
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.FactsSchedSoft
import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar
import Kernels.TmlFa4Fwd.Proof.Ref.StartupV5
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorrSite
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCorr
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5

public section

/-! # The roles' agreement on the CTA's tile (`Ref/Agree.lean`)

All roles run the same scheduler scan (`Ref/TraceScan.lean`), so whether a CTA has a tile and
its K/V block count are functions of `p` and the CTA alone; this file relates each role's closed
form to `Thread.tileMap`:

* `picks_iff`: the first pass picks a request iff the CTA has a tile;
* `tile_n_pos`, `tile_n_le_bmax`: a tile's block count `t.n` is in `1 … bmax p`;

and discharges, from them, the progress premises built on the agreement. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Agree
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.TraceScan

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## The tile and its blocks -/

/-- **The first pass picks a request iff the CTA has a tile.** -/
theorem picks_iff (hp : Pre p L m) {c : Nat} (hc : c < L.grid) :
    picks p c = true ↔ ∃ t, Thread.tileMap p L c = some t := by
  constructor
  · intro hk
    simp only [picks, votes, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact Corr.picked_tile hp hc ⟨end_endR hp, balOf_balv _, hk.1, hk.2⟩
  · rintro ⟨t, ht⟩
    exact (picked_eq hp ((scan_tile hp hc).1 t ht).1).2.2

/-- A CTA without a tile picks no request. -/
theorem picks_none (hp : Pre p L m) {c : Nat} (hc : c < L.grid)
    (h : Thread.tileMap p L c = none) : picks p c = false := by
  cases hk : picks p c
  · rfl
  · obtain ⟨t, ht⟩ := (picks_iff hp hc).1 hk
    rw [h] at ht; cases ht

/-- **A tile has at least one block.** -/
theorem tile_n_pos (hp : Pre p L m) {c : Nat} {t : Iface.Tile}
    (h : Thread.tileMap p L c = some t) : 1 ≤ t.n :=
  (Thread.tileOk hp h).2.blocks

/-- **A tile has at most `bmax p` blocks.** -/
theorem tile_n_le_bmax {c : Nat} {t : Iface.Tile}
    (h : Thread.tileMap p L c = some t) : t.n ≤ Time.bmax p := by
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some h
  have hk : p.kLength b ≤ Time.kMax p :=
    Finset.le_sup (f := p.kLength) (Finset.mem_range.mpr hW.1)
  simp only [Thread.workTile, Thread.tileBlocks, Time.bmax]
  omega

/-! ## The roles' block counts -/

section Blocks
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

variable {g : Nat}

/-- The output warp's reference row word of a CTA with tile `t`. -/
theorem epi_row (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    let D := chosenD p (g / L.block) (endR p (g / L.block) false)
      (balv p (g / L.block) false (endR p (g / L.block) false))
    shl (add32 D.nt (not32 (fdiv (Epilogue.coords p L g D).n2 (Epilogue.coords p L g D).d2)))
      8 = W t.row ∧
    chosenV p (g / L.block) false (endR p (g / L.block) false)
      (balv p (g / L.block) false (endR p (g / L.block) false)) = W t.batch ∧
    t.row + 256 ≤ p.qLength t.batch + 255 ∧ t.batch < p.batch ∧
    t.n = Thread.tileBlocks p t.batch (t.row / 256) ∧ t.row % 256 = 0 := by
  intro D
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨-, hch, hW, ht', -, -, hco⟩ := (scan_tile hp hc).1 t ht
  obtain ⟨hrow, -, -, -⟩ := hco g rfl
  have hl := TraceSoft.row_lt hp hW
  have hrowt : t.row = 256 * (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by
    rw [ht']; rfl
  have hn : t.n = Thread.tileBlocks p t.batch
      (Epilogue.assignedCoordinates p t.batch (g / L.block)).1 := by rw [ht']; rfl
  have hQ := hp.qLength_fits hW.1
  refine ⟨?_, hch, by omega, hW.1, by rw [hn]; congr 1; omega, by omega⟩
  exact Corr.addi30_inv (Corr.shl_lt _ _) (by omega) hrow

/-- The block count of a tile from its words (the code's `ceil128`s and `min`). -/
theorem blocks_arith (hp : Pre p L m) {t : Iface.Tile} (hb : t.batch < p.batch)
    (hl : t.row + 256 ≤ p.qLength t.batch + 255)
    (hn : t.n = Thread.tileBlocks p t.batch (t.row / 256)) (hr : t.row % 256 = 0)
    {x : BitVec 64} (hx : x = W (p.kLength t.batch + t.row + 256 - p.qLength t.batch)) :
    min32 (Correction.ceil128 (W (p.kLength t.batch))) (Correction.ceil128 x) = W t.n := by
  obtain ⟨hq01, hqk, hk31⟩ := hp.lengths t.batch hb
  have hQ := hp.qLength_fits hb
  rw [hx, Corr.ceil128_W (by omega), Corr.ceil128_W (by omega), min32_W (by omega) (by omega),
    hn]
  congr 1
  simp only [Thread.tileBlocks]
  omega

/-- The row-relative block argument `K + row + (c0 - c1)` of the code. -/
theorem arg_W (hp : Pre p L m) {b r : Nat} (hb : b < p.batch)
    (hl : r ≤ p.qLength b + 255) :
    add32 (add32 (W (p.kLength b)) (W r)) (sub32 (W (p.qOffset b)) (W (p.qOffset (b + 1)))) =
      W (p.kLength b + r - p.qLength b) := by
  obtain ⟨hq01, hqk, hk31⟩ := hp.lengths b hb
  have hQ := hp.qLength_fits hb
  have hqo := hp.qOffset_le_total (b := b + 1) (by omega)
  have hTQ := hp.shape.2.2.2.2
  simp only [Params.qLength] at *
  apply BitVec.eq_of_toNat_eq
  rw [TraceSoft.t_add32, TraceSoft.t_add32, TraceSoft.t_sub32, TraceSoft.t_W (by omega),
    TraceSoft.t_W (by omega), TraceSoft.t_W (by omega), TraceSoft.t_W (by omega),
    TraceSoft.t_W (by omega)]
  omega

/-- The scheduler words' chosen request and cu_q words of a CTA with tile `t`. -/
theorem chosen_words (hp : Pre p L m) {c : Nat} {t : Iface.Tile} (hb : t.batch < p.batch)
    (hch : chosenV p c false (endR p c false) (balv p c false (endR p c false)) = W t.batch) :
    Mma.ukv p (chosenV p c false (endR p c false) (balv p c false (endR p c false))) =
      W (p.kLength t.batch) ∧
    qv p (chosenV p c false (endR p c false) (balv p c false (endR p c false))) =
      W (p.qOffset t.batch) ∧
    qv p (addi (chosenV p c false (endR p c false) (balv p c false (endR p c false))) 1) =
      W (p.qOffset (t.batch + 1)) := by
  have hbb := batch_lt hp
  rw [hch]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mma.ukv, r32_W (show t.batch < 2 ^ 32 by omega),
      toNat_W (show t.batch < 2 ^ 64 by omega)]
  · rw [qv_W hp (by omega)]
  · rw [addi1_W (by omega), qv_W hp (by omega)]

/-- **The MMA warp's K/V blocks are the tile's.** -/
theorem mma_blocks (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    TraceScanMma.mmaBlocks p L g = (t.n : Int) := by
  obtain ⟨hrow, hch, hl, hb, hn, hr⟩ := epi_row hp hg ht
  obtain ⟨hu, hc0, hc1⟩ := chosen_words hp hb hch
  have hQ := hp.qLength_fits hb
  have hrowM : (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).row =
      W (t.row + 256) := by
    have e1 := TraceSoft.rowOff_fdiv (TraceScanMma.schedAt p (g / L.block)).nt
      (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).n2
      (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).d2
    have e2 : (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).row =
        addi (shl (add32 (TraceScanMma.schedAt p (g / L.block)).nt (not32 (fdiv
          (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).n2
          (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).d2))) 8) 256 := by
      rw [← e1]; rfl
    rw [e2]
    have e3 : shl (add32 (TraceScanMma.schedAt p (g / L.block)).nt (not32 (fdiv
          (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).n2
          (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).d2))) 8 = W t.row := hrow
    rw [e3, show (256 : Int) = ((256 : Nat) : Int) from rfl, addi_W (by norm_num) (by omega)]
  have hB : Mma.blocks p L g (TraceScanMma.vAt p (g / L.block)) = W t.n := by
    show min32 (Correction.ceil128 (Mma.ukv p (TraceScanMma.chosen1 p (g / L.block))))
      (Correction.ceil128 (add32 (add32 (Mma.ukv p (TraceScanMma.chosen1 p (g / L.block)))
        (Mma.coords p L g (TraceScanMma.schedAt p (g / L.block))).row)
        (sub32 (qv p (TraceScanMma.chosen1 p (g / L.block)))
          (qv p (addi (TraceScanMma.chosen1 p (g / L.block)) 1))))) = _
    rw [hrowM, hu, hc0, hc1]
    refine blocks_arith hp hb hl hn hr ?_
    rw [arg_W hp hb (by omega)]
    exact congrArg W (by omega)
  have hn31 : t.n < 2 ^ 31 := by
    obtain ⟨-, -, hk31⟩ := hp.lengths t.batch hb
    rw [hn]; simp only [Thread.tileBlocks]; omega
  simp only [TraceScanMma.mmaBlocks, Mma.Bs, hB, r32_W (show t.n < 2 ^ 32 by omega)]
  exact toSigned_W hn31

/-- **The MMA warp's loop rounds are the tile's blocks but one.** -/
theorem mma_nLoop (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    TraceScanMma.nLoop p L g = t.n - 1 := by
  have h := mma_blocks hp hg ht
  have h1 := tile_n_pos hp ht
  unfold TraceScanMma.nLoop
  rw [h]
  split <;> omega

/-- **The MMA warp's pipeline broadcasts** of a CTA with tile `t`. -/
theorem mma_pipeLen (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    TraceScanMma.pipeLen p L g = 3 + 6 * (t.n - 1) + 5 := by
  rw [TraceScanMma.pipeLen, mma_nLoop hp hg ht]

/-- The loader's form of the block argument: `row + K + (c0 - c1)`. -/
theorem arg_W' (hp : Pre p L m) {b r : Nat} (hb : b < p.batch)
    (hl : r ≤ p.qLength b + 255) :
    add32 (add32 (W r) (W (p.kLength b))) (sub32 (W (p.qOffset b)) (W (p.qOffset (b + 1)))) =
      W (p.kLength b + r - p.qLength b) := by
  rw [← arg_W hp hb hl]
  apply BitVec.eq_of_toNat_eq
  simp only [TraceSoft.t_add32]
  omega

/-- **The loader's K/V block word is the tile's block count.** -/
theorem ld_blocks (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    toSigned 32 (TraceScanLd.ldB p L g) = t.n := by
  obtain ⟨hrow, hch, hl, hb, hn, hr⟩ := epi_row hp hg ht
  obtain ⟨hu, hc0, hc1⟩ := chosen_words hp hb hch
  have hQ := hp.qLength_fits hb
  obtain ⟨-, hqk, hk31⟩ := hp.lengths t.batch hb
  have hrowL : shl (Loader.coords p L g (TraceScanLd.schedRef p (g / L.block))).row 8 =
      W t.row := by
    have hcta : Loader.ctaW L g = Epilogue.ctaW L g := Corr.cta_eq hp hg
    have hco : (Loader.coords p L g (TraceScanLd.schedRef p (g / L.block))).row =
        add32 (chosenD p (g / L.block) (endR p (g / L.block) false)
          (balv p (g / L.block) false (endR p (g / L.block) false))).nt (not32 (fdiv
          (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
            (balv p (g / L.block) false (endR p (g / L.block) false)))).n2
          (Epilogue.coords p L g (chosenD p (g / L.block) (endR p (g / L.block) false)
            (balv p (g / L.block) false (endR p (g / L.block) false)))).d2)) := by
      simp only [Loader.coords, Epilogue.coords, TraceScanLd.schedRef, chosenD, hcta]
    rw [hco]
    exact hrow
  have hB : TraceScanLd.ldB p L g = W t.n := by
    unfold TraceScanLd.ldB Loader.setup
    dsimp only
    have e1 : (TraceScanLd.vRef p L g).ukw = W (p.kLength t.batch) := hu
    have e2 : (TraceScanLd.vRef p L g).sc.c0 = W (p.qOffset t.batch) := hc0
    have e3 : (TraceScanLd.vRef p L g).sc.c1 = W (p.qOffset (t.batch + 1)) := hc1
    have e4 : shl (TraceScanLd.vRef p L g).co.row 8 = W t.row := hrowL
    rw [e1, e2, e3, e4]
    show min32 (Correction.ceil128 (W (p.kLength t.batch))) (Correction.ceil128 (addi (add32
      (add32 (W t.row) (W (p.kLength t.batch))) (sub32 (W (p.qOffset t.batch))
        (W (p.qOffset (t.batch + 1))))) 256)) = _
    refine blocks_arith hp hb hl hn hr ?_
    rw [arg_W' hp hb (by omega), show (256 : Int) = ((256 : Nat) : Int) from rfl,
      addi_W (by norm_num) (by omega)]
    exact congrArg W (by omega)
  have hn31 : t.n < 2 ^ 31 := by
    rw [hn]; simp only [Thread.tileBlocks]; omega
  rw [hB]
  exact toSigned_W hn31

/-- **The loader's K/V packets are two per block of the tile.** -/
theorem ld_pk (hp : Pre p L m) (hg : g < L.threads) {t : Iface.Tile}
    (ht : Thread.tileMap p L (g / L.block) = some t) :
    TraceScanLd.ldPk p L g = 2 * t.n := by
  have h := ld_blocks hp hg ht
  have h1 := tile_n_pos hp ht
  unfold TraceScanLd.ldPk
  rw [h]
  split <;> omega

end Blocks

/-! ## The output phases (`Time.OutPhases`) -/

section Out
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


private theorem noUb_ev (hub : ¬ HasUb X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  exact hub ⟨(g, k), pc, f, he⟩

/-- **The output lane's reference values at every followed state** (also the last one), in an
execution without undefined behaviour. -/
theorem epiFits (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : EpiSched p L S) {g : Nat} (hg : g < L.threads)
    (hepi : Role.ofWarp (Thread.warp L g) = .epilogue) :
    ∀ k (d : Epilogue.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) →
      RecvBefore L X S g k → Fits p L g d (shc X g k) (vtc X g k) := by
  have hI := Local.inputWords hp hX
  refine Thread.lift (R := Thread.roleCtl p L) (i := .epilogue)
    (fun d k => RecvBefore L X S g k → Fits p L g d (shc X g k) (vtc X g k)) ?_ ?_
  · intro k s e hσ he h1 _
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    rw [h3, h0]
    exact ⟨rfl, rfl⟩
  · intro k d e d' hσ hP he hn hrb
    have hF := hP fun i hi => hrb i (by omega)
    have hub' := noUb_ev hub he
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hub' hσ
    have hev : Epilogue.Ev p L g d e := Epilogue.shape hp hat hc hf
    have hE := expect hp hI hS hg hepi he hF (colls_eq X g k) hev (fun _ => hrb)
    have h2 := fits_next hF hE hev hn
    have hs := Thread.countP_succ (X := X) he Execution.isShfl
    have hv := Thread.countP_succ (X := X) he isVoteE
    simp only [shc, vtc] at h2 ⊢
    rw [hs, hv]
    exact h2

open Corr Arith32 in
/-- **The correction lane's reference values at every followed state** past its entry (also
the last one), in an execution without undefined behaviour. -/
theorem corrFits (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {g : Nat}
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .correction) :
    ∀ k (d : Correction.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      RldwOk d ∧ (RecvBefore L X S g k → (k < (X.tr g).length ∨ d.site ≠ .setmax) →
        CFits p L g d (shc X g k) (vtc X g k) (bcnt X g k)) := by
  have hI := Local.inputWords hp hX
  have hK : InputWordsK p X := Local.usedKWords hp hX
  refine Thread.lift (R := Thread.roleCtl p L) (i := .correction)
    (fun d k => RldwOk d ∧ (RecvBefore L X S g k → (k < (X.tr g).length ∨ d.site ≠ .setmax) →
        CFits p L g d (shc X g k) (vtc X g k) (bcnt X g k))) ?_ ?_
  · intro k s e hσ he h1
    refine ⟨fun st c h => (by cases h), fun _ hlt => ?_⟩
    have hlt : k + 1 < (X.tr g).length := by
      rcases hlt with h | h
      · exact h
      · exact absurd rfl h
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    have hb := entry_bars hp hX hg hσ h1 hlt
    rw [h3, h0, hb]
    exact ⟨0, 0, ⟨rfl, rfl⟩, by simp [Side, IsRound, IsPost, IsPre, lateOf], rfl, rfl⟩
  · intro k d e d' hσ hP he hn
    refine ⟨succ_rldwOk hn, fun hrb _ => ?_⟩
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hF := hP.2 (fun i hi => hrb i (by omega)) (.inl hk)
    have hub := noUb_ev hub he
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Correction.Control.shape hp hat hinv hc hf hub
    have hcta := cta_eq hp hg
    have hEvE := evE_of hcta hat hinv hc hf hev
    have hcnt := cev_counts hev hub
    have hE : Expect p L g (toE d) (shc X g k) e := by
      by_cases hsc : ScanSite d.site ∨ d.site = .tiles false
      · obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := hF
        have hph : phV d.site = 0 := by
          rcases hsc with h | h
          · exact phV_scan h
          · rw [h]; rfl
        have hr' : r = if lateOf d.site then nR p L g else 0 := by
          rcases hsc with h | h
          · exact (side_scan (scanCls_self h)).1 hSide
          · have hcl : ScanCls false 2 d.site := by
              rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            have := (side_scan hcl).1 hSide
            rw [h]
            simpa [lateOf] using this
        refine cexpect hp hI hS hg hr he hFit ?_ hEvE (fun _ => hrb)
        have hl := lateOf_eLate hsc
        rw [colls_eq, hnv, hph]
        show _ = _ + _ + vo p L g (eLate (siteE d.site))
        rw [hl]
        simp only [vo, hr']
        split <;> omega
      · exact expect_triv hsc
    have hs1 := Thread.countP_succ (X := X) he Execution.isShfl
    have hs2 := Thread.countP_succ (X := X) he isVoteE
    have hs3 := Thread.countP_succ (X := X) he Iface.isBarEv
    simp only [shc, vtc, bcnt] at hs1 hs2 hs3 ⊢
    rw [hs1, hs2, hs3]
    change CFits p L g d' (shc X g k + sh e) (vtc X g k + vt e) (bcnt X g k + bb e)
    by_cases hsc : ScanSite d.site
    · have hb0 : bb e = 0 := by rw [hcnt.2.2, scan_cbr hsc]; rfl
      exact cfits_scan hcta hsc hF hE hEvE hb0 ⟨hcnt.1, hcnt.2.1⟩ hn
    by_cases ht : d.site = .tiles false
    · have h3 : sh e = 1 ∧ vt e = 0 ∧ bb e = 0 := by
        rw [hcnt.1, hcnt.2.1, hcnt.2.2, ht]; exact ⟨rfl, rfl, rfl⟩
      exact cfits_tiles hcta ht hF hE h3 hn
    refine cfits_mid hp hsc ht hF ?_ hP.1 hcnt hn
    intro hsu a bs hka
    obtain ⟨bs', hk'⟩ := TraceCorrSite.ev_scan hat hinv hc hf hub (.inr (.inr (.inr hsu)))
    obtain ⟨r, nv', hFit, -⟩ := hF
    have hs0 : (toE d).site = .ready 0 := by
      rcases d with ⟨site, v, kk⟩; simp only at hsu; subst hsu; rfl
    obtain ⟨-, -, -, -, -, -, hch, i, hi, hib⟩ := mid_words hp hs0 hFit
    have ha := ukAddr_eq (g := g) hp (by omega) hsu (hch.trans hi)
    rw [hka] at hk'
    simp only [Kind.rd.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    obtain ⟨pc, kd⟩ := e
    simp only at hka
    subst hka
    rw [ha] at he
    rw [hK g k pc i bs (by omega) he, hi]
    simp only [ukv, r32_W (show i < 2 ^ 32 by have := batch_lt hp; omega),
      toNat_W (show i < 2 ^ 64 by have := batch_lt hp; omega)]

private theorem selN_le (b : BitVec 64) : selN b ≤ 2 := (selN_pos b).2

private theorem chosen_le (hp : Pre p L m) {c R : Nat} {bal : BitVec 64} {d : Epilogue.D}
    {ns nv : Nat} (h : ChosenVals p c R bal d ns nv) : ns + nv ≤ 7 * p.batch + 13 := by
  obtain ⟨⟨hP, -⟩, rfl, rfl⟩ := h
  have := reached_le hp hP.1.1
  have := selN_le bal
  omega

/-- **The collectives of a first-pass or tail state of the output warp** are at most
`7 batch + 13`. -/
theorem fits_early (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : Fits p L g d ns nv) (hl : Time.Out.late d.site = false) :
    ns + nv ≤ 7 * p.batch + 13 := by
  cases hs : d.site <;> simp only [Fits, hs] at hF <;>
    simp only [Time.Out.late, hs] at hl
  case start => omega
  case word k | down k =>
    obtain ⟨r, n0, v0, hP, hR, rfl, rfl, -⟩ := hF
    rw [hl, passStart_false] at hP
    have := reached_le hp hR.1
    omega
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, rfl, rfl, -⟩ := hF
    rw [hl, passStart_false] at hP
    have := reached_le hp hR.1
    have := j.isLt
    omega
  case total k =>
    obtain ⟨r, n0, v0, hP, hR, rfl, rfl, -⟩ := hF
    rw [hl, passStart_false] at hP
    have := reached_le hp hR.1
    omega
  case vote l | pre l =>
    subst hl
    obtain ⟨R, n0, v0, hP, hE, rfl, rfl, -⟩ := hF
    rw [passStart_false] at hP
    have := reached_le hp hE.1.1
    omega
  case tiles l =>
    subst hl
    obtain ⟨R, n0, v0, hP, hE, rfl, rfl, -⟩ := hF
    rw [passStart_false] at hP
    have := reached_le hp hE.1.1
    have := selN_le d.bal
    omega
  case q0 => obtain ⟨R, bal, h⟩ := hF; exact chosen_le hp h
  case q1 => obtain ⟨R, bal, h, -⟩ := hF; exact chosen_le hp h
  case exit l =>
    subst hl
    obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
    rw [passStart_false] at hP
    have := reached_le hp hE.1
    rcases h with ⟨-, rfl, rfl⟩ | ⟨bal, -, -, rfl, rfl, -⟩
    · omega
    · have := selN_le bal; omega
  all_goals obtain ⟨R, bal, h, -⟩ := hF; exact chosen_le hp h

private theorem cta_lt (hp : Pre p L m) {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  have hth : g < L.grid * L.block := hg
  have := hp.block
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)

/-- A tail state of the output warp is of a CTA with a tile. -/
theorem fits_tail (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Epilogue.D}
    {ns nv : Nat} (hF : Fits p L g d ns nv) (ht : Time.Out.tail d.site = true) :
    (Thread.tileMap p L (g / L.block)).isSome = true := by
  have hP : ∃ R bal, Picked p (g / L.block) R bal := by
    cases hs : d.site <;> simp only [Time.Out.tail, hs, Bool.false_eq_true] at ht <;>
      simp only [Fits, hs] at hF
    case q0 => obtain ⟨R, bal, h⟩ := hF; exact ⟨R, bal, h.1.1⟩
    all_goals obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h.1.1⟩
  obtain ⟨R, bal, hP⟩ := hP
  obtain ⟨t, h⟩ := Corr.picked_tile hp (cta_lt hp hg) hP
  rw [h]; rfl

/-- **The return's flag of the output warp is the CTA's tile flag.** -/
theorem fits_exit_tile (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Epilogue.D}
    {ns nv : Nat} {l : Bool} (hF : Fits p L g d ns nv) (hs : d.site = .exit l) :
    l = (Thread.tileMap p L (g / L.block)).isSome := by
  have hc := cta_lt hp hg
  simp only [Fits, hs] at hF
  obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
  cases l
  · cases ht : Thread.tileMap p L (g / L.block) with
    | none => rfl
    | some t =>
      exfalso
      have hPk := ((scan_tile hp hc).1 t ht).1
      obtain rfl := hE.unique hPk.1
      rcases h with ⟨hgx, -⟩ | ⟨bal, hB, -, -, -, hnp⟩
      · rw [hPk.2.2.1] at hgx; cases hgx
      · obtain rfl := hB.unique hPk.2.1
        exact hnp rfl hPk
  · simp only [PassStart, ↓reduceIte] at hP
    obtain ⟨R', bal, hPk, -⟩ := hP
    obtain ⟨t, h⟩ := Corr.picked_tile hp hc hPk
    rw [h]; rfl

private theorem passTime_le (b c : Nat) (co : Bool) : Time.passTime b c co ≤ b + 2 * c := by
  unfold Time.passTime; split <;> omega

private theorem vote_le (X : Execution) (g k : Nat) :
    Time.cnt X g k Time.isVote ≤ vtc X g k := by
  unfold Time.cnt vtc
  apply List.countP_mono_left
  intro x _ h
  obtain ⟨pc, kd⟩ := x
  cases kd <;> simp_all [Time.isVote, isVoteE]

private theorem siteE_late {s : Correction.Site} (h : Time.Cr.late s = false) :
    Time.Out.late (Corr.siteE s) = false := by
  cases s <;> simp_all [Time.Cr.late, Time.Out.late, Corr.siteE]

private theorem first_lt (p : Params) {n : Nat} (hn : n ≤ 7 * p.batch + 14) (co : Bool) :
    Time.passTime Time.scanBase n co < Time.primeBase p := by
  have := passTime_le Time.scanBase n co
  unfold Time.primeBase Time.cmax
  omega

/-- **The output phases** (`Time.OutPhases`) with the CTA's tile flag, from the scheduled
collectives of the output and correction warps. -/
theorem outPhases (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool} (hSe : EpiSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    Time.OutPhases p L X (fun c => (Thread.tileMap p L c).isSome) where
  epi_tail {g k d} hg hk hσ ht := by
    have hr := (Thread.no_stub hp hX hg hσ).symm
    exact fits_tail hp hg (epiFits hp hX hub hSe hg hr k d hk hσ (hrb g hg k)) ht
  epi_exit {g k d l} hg hk hσ hs := by
    have hr := (Thread.no_stub hp hX hg hσ).symm
    exact fits_exit_tile hp hg (epiFits hp hX hub hSe hg hr k d hk hσ (hrb g hg k)) hs
  corr_end {g k d l} hg hk hσ hs := by
    have hr := (Thread.no_stub hp hX hg hσ).symm
    have hne : d.site ≠ .setmax := by rcases hs with h | h <;> rw [h] <;> simp
    obtain ⟨r, nv', hF, -⟩ := (corrFits hp hX hub hSc hg hr k d hk hσ).2 (hrb g hg k) (.inr hne)
    refine fits_exit_tile hp hg hF ?_
    show Corr.siteE d.site = _
    rcases hs with h | h <;> rw [h] <;> rfl
  epi_first {g k d} hg hk hσ h0 ht hl := by
    have hr := (Thread.no_stub hp hX hg hσ).symm
    have hF := epiFits hp hX hub hSe hg hr k d hk hσ (hrb g hg k)
    have hb := fits_early hp hF hl
    have hv := vote_le X g k
    simp only [Time.Out.time, h0, ht, hl, ↓reduceIte, Bool.false_eq_true]
    exact first_lt p (by simp only [shc] at hb; unfold Time.cnt at hv ⊢; omega) _
  corr_first {g k d} hg hk hσ h0 h1 hpart hend hl := by
    have hr := (Thread.no_stub hp hX hg hσ).symm
    obtain ⟨r, nv', hF, -⟩ := (corrFits hp hX hub hSc hg hr k d hk hσ).2 (hrb g hg k) (.inr h0)
    have hb := fits_early hp hF (siteE_late hl)
    have hbal : Time.Cr.ballots d.site ≤ 1 := by
      unfold Time.Cr.ballots; split <;> omega
    unfold Time.Cr.time
    rw [hpart, hend]
    simp only [h0, h1, hl, ↓reduceIte, Bool.false_eq_true]
    exact first_lt p (by simp only [shc] at hb; unfold Time.cnt; omega) _

/-- **The output phases of an execution without undefined behaviour.** -/
theorem out_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool} (hSe : EpiSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ¬ HasUb X → ∃ tile, Time.OutPhases p L X tile :=
  fun hub => ⟨_, outPhases hp hX hub hSe hSc hrb⟩

end Out

/-! ## `SoftFacts.exit_bias` -/

section ExitBias
open PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## Softmax lane 0's Bias-full polls against warp 14's arrivals (`SoftFacts.exit_bias`) -/

/-- The cap of the Bias-full arrivals of softmax lane `g`'s stage by the CTA's loader warp 14:
the first round and the Bias rounds of the CTA's tile, none without a tile. -/
@[expose] def biasCap (p : Params) (L : Launch) (g : Nat) : Nat :=
  match Thread.tileMap p L (cta L g) with
  | some t => 1 + TraceSoft.biasRounds p L g t
  | none => 0

/-- **The loader's Bias-full arrivals against the tile** (the loader premise of
`SoftFacts.exit_bias`): warp 14 of a CTA makes at most `biasCap` Bias-full arrivals on each
softmax stage's object over its whole trace (one with the first block, one per warm round's
Bias group, the tail group's for stage 0). -/
@[expose] def LdBiasTotal (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g y : Nat}, g < L.threads → IsSoft L g → y < L.threads → warp L y = 14 →
    cta L y = cta L g →
    arrs L X y (X.tr y).length (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ≤
      biasCap p L g

/-- **`SoftFacts.exit_bias`** from the loader's Bias-full arrival cap (`LdBiasTotal`) and the
softmax lane's Bias-full polls of its tile's first and Bias rounds (`TraceCross.exit_bf`). -/
theorem exit_bias (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hld : LdBiasTotal p L X) :
    ∀ {g k pc y}, g < L.threads → IsSoft L g → lane L g = 0 → At X g k ⟨pc, .exit⟩ →
      y < L.threads → warp L y = 14 → cta L y = cta L g →
      arrs L X y (X.tr y).length (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) ≤
        polls L X g k (.biasFull ⟨softStage L g % 2, Nat.mod_lt _ (by decide)⟩) := by
  intro g k pc y hg hs _ he hy hw hc
  have hA := hld hg hs hy hw hc
  unfold biasCap at hA
  split at hA
  · rename_i t hT
    have hlast := TraceEpi.exit_last hX he
    have hP := TraceCross.exit_bf hp hX htr hS (hrb g hg) hg hs hT he
      (u := TraceSoft.biasRounds p L g t) le_rfl
    have hpk := TraceSoft.polls_succ (L := L) he (fun _ _ _ _ _ h => by cases h)
      (.biasFull (TraceSoft.sfOf L g))
    rw [← hlast] at hP
    simp only [TraceSoft.sfOf] at hP hpk
    omega
  · omega

end ExitBias

/-! ## `CorrFacts.o_final` -/

section OFinal
open PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr


/-- A Tensor Core commit is an MMA lane's. -/
private theorem commit_isMma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {g k : Nat} (hg : g < L.threads) {e : Event}
    (he : X.get (g, k) = some e) {sp : TcCommit.Spec} (hk : e.kind = .tc (.commit sp)) :
    IsMma L g := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  rcases Thread.start_or_role hp hX ht he hub with hs | hq
  · rcases TraceStart.start_kind hp hX hg he hub hs with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> rw [h] at hk <;> cases hk
  · have hcm : ∀ {Q : Nat → Nat → Prop}, Thread.RoleRows L X Q → Q g k → IsMma L g := by
      intro Q hR hQ
      obtain ⟨b, -, hC, -⟩ := hR.commit hg hQ he hk
      cases b <;> first | exact hC | exact hC.elim
    generalize hr : Role.ofWarp (Thread.warp L g) = r at hq
    cases r with
    | softmax => exact hcm (TraceSoft.rows p hp hX ht) hq
    | mma => exact hcm (TraceMma.rows hp hX ht) hq
    | epilogue => exact hcm (TraceEpi.rows hp hX ht) hq
    | loader b => exact hcm (TraceLoader.rows hp hX b) hq
    | correction =>
      obtain ⟨d, -, hev, -⟩ := TraceCorr.at_role hp hX hq he hub
      exact (TraceCorr.no_kind hev (.inr (.inr (.inl ⟨_, hk⟩)))).elim
    | stub _ =>
      exfalso
      have hb := hp.block
      have := Nat.mod_lt g (show 0 < L.block by omega)
      have hw : Thread.warp L g < 16 := by unfold Thread.warp; omega
      unfold Role.ofWarp at hr
      split_ifs at hr; omega

/-- **An O-full commit of an MMA lane is after its tile's P-full polls, and every MMA lane of
the CTA makes as many.** -/
theorem mma_ofull_polls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hSm : TraceScanMma.MmaSched p L S) {g k : Nat} (hrb : ∀ k, RecvBefore L X S g k)
    (hg : g < L.threads) {e : Event} (he : At X g k e) {sp : TcCommit.Spec}
    (hk : e.kind = .tc (.commit sp)) {st : Fin 2} (hmb : sp.mbar = (Mb.oFull st).loc L (cta L g)) :
    ∃ t, Thread.tileMap p L (cta L g) = some t ∧ ∀ h, h < L.threads → cta L h = cta L g →
      IsMma L h → t.n ≤ polls L X h (X.tr h).length (.pFull st) := by
  have hm := commit_isMma hp hX ht hg he hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hq := TraceMma.in_mma hp hX ht hg hm he hub (by rw [hk]; rfl)
  have hr := hq.1
  obtain ⟨d, hσ, hev, t0, ins, o, hat, hc, hf⟩ := TraceMma.pipe_at hp hX hq he hub (by rw [hk]; rfl)
  obtain ⟨c, hs⟩ := TraceMma.ev_commit hev hk
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨r, w, hQ, rfl, hloc⟩ :=
    TraceMma.cm_atC hp (TraceMma.ledger hp hX hg hkl.le hσ (TraceMma.noUb_of_get hX he)) hs
  obtain ⟨sp', hk', -, hmb', -⟩ := TraceMma.cm_event hp hat hc hf hub hs
  rw [hk] at hk'
  simp only [Kind.tc.injEq, TcKind.commit.injEq] at hk'
  subst hk'
  have ho : Mma.cmO r c = 144 + 8 * st.val := by
    rw [hmb'.trans hloc, TraceMma.loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  -- the reference values at the commit
  obtain ⟨k0, -, hstep⟩ := TraceScanMma.inv hp hX (Local.inputWords hp hX)
    (Local.usedKWords' hp hX) hSm hg hr k _ hkl.le hσ
  have hFit := (hstep hkl (hrb k)).1
  have hPipe : d.site.pipe = true := by rw [hs]; rfl
  obtain ⟨ns, -, hF, hu⟩ := TraceScanMma.mfits_elim (TraceScanMma.pipe_early hPipe).1 hFit
  obtain ⟨hB, hpk⟩ := TraceScanMma.blocks_eq hp hF (TraceScanMma.piS_pipe hPipe) (hu hPipe)
  have hcg : g / L.block < L.grid := TraceCross.cta_lt hg
  obtain ⟨t, hT⟩ := (picks_iff hp hcg).1 hpk
  have hn := mma_blocks hp hg hT
  have hBs : Mma.Bs p L g d.v = t.n := by
    rw [← hn]; simp only [Mma.Bs, TraceScanMma.mmaBlocks, hB]
  have hn1 := tile_n_pos hp hT
  -- the commit's round is the tile's last
  have hcs : (c = 10 ∧ st = 0) ∨ (c = 11 ∧ st = 1) := by
    fin_cases c <;> fin_cases st <;> simp [Mma.cmO] at ho ⊢ <;> omega
  have hq83 : 60 ≤ d.site.ord ∧ d.site.ord < 100 := by
    rw [hs]; rcases hcs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have htail := hQ.1.tail hq83
  rw [hBs] at htail
  have hrn : r + 1 = t.n := by omega
  have hpg : polls L X g k (.pFull st) = r + 1 := by
    rw [TraceMma.polls_cnt, hQ.1.acq, hs]
    rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Mma.acqAt, Mma.pq, Mma.Site.ord, Mb.off]
  -- the election before the commit, in step with every MMA lane of the CTA
  obtain ⟨j, rfl, d0, -, -, pcw, mkw, instw, hew⟩ := TraceMma.prev_cm hkl hσ hs
  refine ⟨t, hT, fun h hh hch hmh => ?_⟩
  obtain ⟨x, pc', inst', ld', hx, hn'⟩ :=
    TraceMma.partner_mma hp hX ht hg hh hm hmh hch.symm hew
  obtain ⟨-, -, -, -, -, hpl⟩ := TraceMma.elect_sync hp hX ht hg hh hm hmh hch.symm hew hx hn'
  have hxl : x ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp hx).1.le
  have hmono : polls L X h x (.pFull st) ≤ polls L X h (X.tr h).length (.pFull st) :=
    Thread.countP_mono _ hxl
  have h1 := hpl (.pFull st)
  rw [← TraceMma.polls_elect hew, hpg] at h1
  omega

/-- A correction lane's final stage is after the tile's rescale rounds: at a final arrival
`fdone` the ledger's round count `r` has `r + 1 ≤ t.n`. -/
private theorem corr_post (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {y : Nat}
    (hrb : ∀ k, RecvBefore L X S y k) (hy : y < L.threads) (hc : IsCorr L y)
    {k : Nat} {e : Event} (he : X.get (y, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.correction, d⟩)))
    {r : Nat} (hR : ∀ o, (pre X y k).countP (o.f L y) = TraceCorr.cnt d.site r o)
    {st kk : Fin 2} (hs : d.site = .fdone st kk)
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L y) = some t) : r + 1 ≤ t.n := by
  have hr : Role.ofWarp (Thread.warp L y) = .correction := TraceCorr.role_corr hc
  obtain ⟨hF, -⟩ := cfits_at (pr := pr) hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords' hp hX g k pc b bs hb he) hSc hy hr hσ
    (hrb k) he hub
  obtain ⟨rS, nv', -, hSide, -, hnb⟩ := hF
  have hround : IsRound d.site = false := by rw [hs]; rfl
  have hpost : IsPost d.site = true := by rw [hs]; rfl
  simp only [Side, hround, hpost, Bool.false_eq_true, ite_false, ite_true] at hSide
  obtain ⟨-, hrS⟩ := hSide
  have hkl : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  have hb := TraceCross.corr_bcnt hp hX ht hy hc k hkl.le
  have h0 := TraceCross.corr_bar0 hp hX ht hc he hσ
  have e2 : bars X y k barTmem = TraceCorr.cnt d.site r .b2 := hR .b2
  have e3 : bars X y k (statId 0 (warp L y - 8)) = TraceCorr.cnt d.site r (.sb 0) := hR (.sb 0)
  have e4 : bars X y k (statId 1 (warp L y - 8)) = TraceCorr.cnt d.site r (.sb 1) := hR (.sb 1)
  have hN := corr_rounds hp hy hT
  have hn1 := tile_n_pos hp hT
  rw [hs] at hnb e2 e3 e4
  rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 kk with rfl | rfl <;>
    simp [TraceCorr.cnt, TraceCorr.vec, baseB] at hnb e2 e3 e4 <;> omega

/-- **A correction lane's P-full arrivals before one are at most the tile's blocks.** -/
theorem corr_pfull_le (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {y : Nat}
    (hrb : ∀ k, RecvBefore L X S y k) (hy : y < L.threads) (hc : IsCorr L y)
    {k : Nat} {e : Event} {st : Fin 2} {tx c : Nat} {rel : Bool} {sc : MbarScope}
    (he : X.get (y, k) = some e) (hk : e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc)
    {t : Iface.Tile} (hT : Thread.tileMap p L (cta L y) = some t) :
    arrs L X y k (.pFull st) ≤ t.n := by
  have hq := TraceCorr.inrole_arrive hp hX ht hc he hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ, hev, -, -, r, hR⟩ := TraceCorr.at_role hp hX hq he hub
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  obtain ⟨-, -, -, -, hl, hs⟩ := TraceCorr.arrive_site hev
  have hoff := TraceCorr.bl_eq hl.symm
  have ha : arrs L X y k (.pFull st) = TraceCorr.cnt d.site r (.pF st) := hR (.pF st)
  have h1 : 1 ≤ t.n := tile_n_pos hp hT
  rw [ha]
  rcases hs with ⟨kk, hs⟩ | hs | ⟨s1, kk, hs⟩ | hs | ⟨s1, hs⟩ | ⟨s1, kk, hs⟩
  · rw [hs] at hoff ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [TraceCorr.cnt, TraceCorr.vec]
  · rw [hs] at hoff
    rcases TraceCorr.fin2 st with rfl | rfl <;> simp [Correction.arrOff, Mb.off] at hoff
  · have hr2 := TraceCross.corr_round hp hX ht hSc hrb hy hc he hub hσ hR (kk := kk) (.inl hs) hT
    rw [hs] at hoff ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 s1 with rfl | rfl <;>
      rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [TraceCorr.cnt, TraceCorr.vec] <;> omega
  · rw [hs] at hoff
    rcases TraceCorr.fin2 st with rfl | rfl <;> simp [Correction.arrOff, Mb.off] at hoff
  · rw [hs] at hoff
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 s1 with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff
  · have hr1 := corr_post hp hX ht hSc hrb hy hc he hub hσ hR hs hT
    rw [hs] at hoff ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;> rcases TraceCorr.fin2 s1 with rfl | rfl <;>
      rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp [Correction.arrOff, Mb.off] at hoff <;> simp [TraceCorr.cnt, TraceCorr.vec] <;> omega

/-- **`Iface.CorrFacts.o_final`**: a correction lane's P-full arrivals of a stage before any of
them are at most the tile's blocks, which every MMA lane of the CTA polls once an O-full commit
of the stage happened. -/
theorem o_final (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (corrColl p L pr) (corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ {y k e g i f h} {sp : TcCommit.Spec} {st : Fin 2} {tx c : Nat} {rel : Bool}
      {sc : MbarScope}, y < L.threads → IsCorr L y → At X y k e →
      e.kind = .arrive ((Mb.pFull st).loc L (cta L y)) tx c rel sc → g < L.threads →
      cta L g = cta L y → At X g i f → f.kind = .tc (.commit sp) →
      sp.mbar = (Mb.oFull st).loc L (cta L g) → h < L.threads → cta L h = cta L y → IsMma L h →
      arrs L X y k (.pFull st) ≤ polls L X h (X.tr h).length (.pFull st) := by
  intro y k e g i f h sp st tx c rel sc hy hc he hk hg hcg hf hfk hmb hh hch hmh
  obtain ⟨t, hT, hpoll⟩ := mma_ofull_polls hp hX ht hSm (hrb g hg) hg hf hfk hmb
  rw [hcg] at hT
  exact (corr_pfull_le hp hX ht hSc (hrb y hy) hy hc he hk hT).trans
    (hpoll h hh (hch.trans hcg.symm) hmh)

end OFinal

/-! ## the K/V lag premises (`Time.LdKvPrem`) -/

section LdKv
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-- A step of the MMA machine into the pipeline from outside it enters at its first site. -/
private theorem mma_enter_pipe {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hs : d.site.pipe = false)
    (hs' : d'.site.pipe = true) : d'.site.ord = 1 := by
  by_cases hea : d.site.early = true
  · obtain ⟨s, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    rcases TraceScanMma.early_of hea with hs0 | hs0 | hs0 <;> simp only at hs0 <;> subst hs0
    · simp only [Mma.succ, Option.some.injEq] at hn; subst hn; simp_all [Mma.Site.pipe]
    · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      split at hn
      · simp only [Option.some.injEq] at hn; subst hn; simp_all [Mma.Site.pipe]
      · cases hn
    · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      obtain ⟨x, rfl⟩ := TraceScanMma.w32_some hn
      revert hs'
      simp only [Mma.passStart, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [Mma.Site.pipe]
  by_cases hu : d.site = .uk
  · obtain ⟨s, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    simp only at hu; subst hu
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    split at hn
    · obtain ⟨x, rfl⟩ := TraceScanMma.w32_some hn
      rfl
    · cases hn
  · have hP : TraceScanMma.InPass d.site.late d.site := ⟨rfl, hs, by simpa using hea⟩
    have := (TraceScanMma.next_inPass hP hu hn).2.1
    rw [hs'] at this; cases this

private theorem start_enter {g : Nat} {s : Mma.Start} {d : Mma.D}
    (h : SiteMachine.enter (Mma.S p L g) (fun _ => Mma.code p L g) Mma.Start.exit s =
      .inr ⟨(), d⟩) : d = (Mma.code p L g).init := by
  cases s <;> simp [SiteMachine.enter, Mma.Start.exit] at h
  exact h.symm

/-- **The blocks of an MMA pipeline state are the reference tile's** (also at the trace's last
state): the state's scheduler words and used-K length are those of the previous pipeline
state, which holds the reference values. -/
theorem mma_pipe_blocks (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : TraceScanMma.MmaSched p L S) {g : Nat}
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {k : Nat} {d : Mma.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hpipe : d.site.pipe = true) (hord : d.site.ord ≠ 1) :
    Mma.blocks p L g d.v = Mma.blocks p L g (TraceScanMma.vAt p (g / L.block)) ∧
      picks p (g / L.block) = true := by
  cases k with
  | zero => rw [Thread.stateAt_zero_br] at hσ; simp at hσ
  | succ k =>
  rcases Thread.step_of hσ with ⟨hl, -⟩ | ⟨σ, e, hσ', he, hn⟩
  · omega
  rcases σ with s | ⟨i0, d0⟩
  · obtain ⟨s', -, -, hd⟩ := Thread.br_next_inl_inr hn
    cases hd
  obtain ⟨rfl, hn'⟩ := Thread.br_next_inr_some hn
  rcases d0 with s | ⟨u, d0⟩
  · change ((Mma.S p L g).next s e).map _ = _ at hn'
    exfalso
    cases s
    all_goals simp only [Mma.S, Option.map_some, Option.some.injEq] at hn'
    all_goals first
      | (rw [start_enter hn'] at hpipe; cases hpipe)
      | simp_all
  change (Mma.succ p L g d0 e).map _ = _ at hn'
  rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn' <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn'
  obtain rfl : d1 = d := by
    simpa using hn'
  cases hp0 : d0.site.pipe
  · exact absurd (mma_enter_pipe hx hp0 hpipe) hord
  have hI := Local.inputWords hp hX
  have hU : TraceScanMma.UsedKWords p X := Local.usedKWords hp hX
  obtain ⟨k0, -, hP⟩ := TraceScanMma.inv hp hX hI hU hS hg hr k _ (by omega) hσ'
  obtain ⟨hF, -, -⟩ := hP (by omega) (hrb k)
  obtain ⟨ns', -, hFit, hu⟩ := TraceScanMma.mfits_elim (TraceScanMma.pipe_early hp0).1 hF
  obtain ⟨hb, hpk⟩ := TraceScanMma.blocks_eq hp hFit (TraceScanMma.piS_pipe hp0) (hu hp0)
  rcases TraceScanMma.pipe_next hp0 hx with ⟨-, hsc, huk, -⟩ | ⟨-, rfl⟩
  · refine ⟨?_, hpk⟩
    rw [← hb]; unfold Mma.blocks; rw [hsc, huk]
  · revert hpipe
    simp only [Mma.passStart, ↓reduceIte]
    split <;> simp [Mma.Site.pipe]

/-- The MMA warp enters its pipeline only from its used-K read. -/
private theorem mma_enter_uk {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hs : d.site.pipe = false)
    (hs' : d'.site.pipe = true) : d.site = .uk := by
  by_cases hea : d.site.early = true
  · obtain ⟨s, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    rcases TraceScanMma.early_of hea with hs0 | hs0 | hs0 <;> simp only at hs0 <;> subst hs0
    · simp only [Mma.succ, Option.some.injEq] at hn; subst hn; simp_all [Mma.Site.pipe]
    · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      split at hn
      · simp only [Option.some.injEq] at hn; subst hn; simp_all [Mma.Site.pipe]
      · cases hn
    · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      obtain ⟨x, rfl⟩ := TraceScanMma.w32_some hn
      revert hs'
      simp only [Mma.passStart, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [Mma.Site.pipe]
  by_cases hu : d.site = .uk
  · exact hu
  · have hP : TraceScanMma.InPass d.site.late d.site := ⟨rfl, hs, by simpa using hea⟩
    have := (TraceScanMma.next_inPass hP hu hn).2.1
    rw [hs'] at this; cases this

/-- **An MMA pipeline state is of a CTA whose first pass picked a request** (also at the
trace's last state): the previous state, a pipeline state or the used-K read, holds the first
pass's choice. -/
theorem mma_pipe_picks (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : TraceScanMma.MmaSched p L S) {g : Nat}
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {k : Nat} {d : Mma.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hpipe : d.site.pipe = true) : picks p (g / L.block) = true := by
  cases k with
  | zero => rw [Thread.stateAt_zero_br] at hσ; simp at hσ
  | succ k =>
  rcases Thread.step_of hσ with ⟨hl, -⟩ | ⟨σ, e, hσ', he, hn⟩
  · omega
  rcases σ with s | ⟨i0, d0⟩
  · obtain ⟨s', -, -, hd⟩ := Thread.br_next_inl_inr hn
    cases hd
  obtain ⟨rfl, hn'⟩ := Thread.br_next_inr_some hn
  rcases d0 with s | ⟨u, d0⟩
  · change ((Mma.S p L g).next s e).map _ = _ at hn'
    exfalso
    cases s
    all_goals simp only [Mma.S, Option.map_some, Option.some.injEq] at hn'
    all_goals first
      | (rw [start_enter hn'] at hpipe; cases hpipe)
      | simp_all
  change (Mma.succ p L g d0 e).map _ = _ at hn'
  rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn' <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn'
  obtain rfl : d1 = d := by
    simpa using hn'
  have hI := Local.inputWords hp hX
  have hU : TraceScanMma.UsedKWords p X := Local.usedKWords hp hX
  obtain ⟨k0, -, hP⟩ := TraceScanMma.inv hp hX hI hU hS hg hr k _ (by omega) hσ'
  obtain ⟨hF, -, -⟩ := hP (by omega) (hrb k)
  have hea : d0.site.early = false := by
    cases hp0 : d0.site.pipe
    · rw [mma_enter_uk hx hp0 hpipe]; rfl
    · exact (TraceScanMma.pipe_early hp0).1
  obtain ⟨ns', -, hFit, -⟩ := TraceScanMma.mfits_elim hea hF
  have hs0 : TraceScanMma.piS d0.site = .ready 0 := by
    cases hp0 : d0.site.pipe
    · rw [mma_enter_uk hx hp0 hpipe]; rfl
    · exact TraceScanMma.piS_pipe hp0
  simp only [TraceScan.Fits, TraceScanMma.pi_site, hs0] at hFit
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, -, -⟩, -⟩ := hFit
  exact (picked_eq hp hPk).2.2

section MmaKv
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Time

/-- The MMA warp's poll sites of the K/V-full objects: place, slot of the poll (as in
`Ref/TimeOut.lean`). -/
private theorem mma_kv_site {r j : Nat} (hj : j < 3) {s : Mma.Site} (hs : Mma.isPoll s = true)
    (ho : Mma.pollO r s = 32 + 8 * j) :
    (s.ord = 2 ∨ s.ord = 20 ∨ s.ord = 29 ∨ s.ord = 64) ∧ s.pipe = true ∧
      (s.ord < 20 → j = 0) ∧ (20 ≤ s.ord → Mma.ringAcq s.ord r % 3 = j) := by
  cases s <;> simp [Mma.isPoll] at hs
  case wt k =>
    fin_cases k <;> simp [Mma.pollO, Mma.Site.ord, Mma.Site.pipe, Mma.ringAcq, Mma.pq] at ho ⊢ <;>
      omega
  case mw b ld =>
    simp only [Mma.pollO] at ho; split_ifs at ho <;> omega

private theorem mma_start_noWait : ∀ s : Mma.Start,
    (kernel.code[s.pc]?.map fun i => decide (opEventClass i.op = .wait)) = some false := by
  intro s; cases s <;> decide +kernel

/-- **A pending MMA lane's K/V-full poll is within its CTA's tile**: polling slot `j` after
`n` successful polls of it, `3 n + j` is below the tile's `2 t.n` K/V packets (the MMA warp's
loop rounds are the tile's blocks less one, `mma_nLoop`). -/
theorem mma_kv_need (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {g : Nat} {j : Fin 3} (hm : Iface.IsMma L g) (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.kvFull j).loc L (Iface.cta L g))
      (Iface.Mb.kvFull j).pollOffset) :
    ∃ t : Iface.Tile, Thread.tileMap p L (Iface.cta L g) = some t ∧
      3 * Iface.polls L X g (X.tr g).length (.kvFull j) + j.val < 2 * t.n := by
  have hg := hpd.1
  obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub hpd hpoll
  obtain ⟨t', ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    pending_fires hp hX hub hpd hσ hpoll
  rcases σ with s | ⟨i, dd⟩
  · have hE := Startup.shape hp hat hc hf
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    rw [he] at hE
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [exit] at hx
  have hw : Thread.warp L g = 12 := hm
  have hr : Role.ofWarp (Thread.warp L g) = .mma := by rw [hw]; rfl
  have hi : i = .mma := by
    have h := no_stub hp hX hg hσ
    rw [h, hw]; rfl
  subst hi
  rcases dd with s | ⟨⟨⟩, d⟩
  · exfalso
    have hcl := fires_eventClass hf
    have hs := mma_start_noWait s
    change kernel.code[s.pc]? = some ins at hc
    rw [hc] at hs
    simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hs
    rw [he] at hcl
    revert hs hcl
    generalize opEventClass ins.op = cl
    cases cl <;> simp [EventInClass]
  have hE : Mma.Ev p L g d e := Mma.shape hp hat hc hf
  have hno : TraceMma.NoUb X g (X.tr g).length := fun _ _ _ he' => noUb_get hub he'
  have hk : e.kind = .wait ((Iface.Mb.kvFull j).loc L (Iface.cta L g)) par ok true sc := by
    rw [he]
  have hs := TraceMma.ev_wait hE hk
  have hL := TraceMma.ledger hp hX hg le_rfl hσ hno
  obtain ⟨r', w, hQ⟩ := hL
  have hl : Mma.pollLoc L g d = Mma.bl L g (Mma.pollO r' d.site) := by
    obtain ⟨site, v⟩ := d
    cases site <;> simp [Mma.isPoll] at hs
    case wt k => exact (TraceMma.poll_wt hp k hQ).1
    case mw b ld => exact (TraceMma.poll_mw hp b ld hQ).1
  replace hQ := hQ.1
  have hoff : Mma.pollO r' d.site = 32 + 8 * j.val := by
    rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;>
      simp only [Kind.wait.injEq, reduceCtorEq] at h
    have h2 := h.1
    rw [hl] at h2
    simp only [Iface.Mb.loc, Tm.bar, Mma.bl, Iface.Mb.off, Iface.cta, Loc.mk.injEq] at h2
    omega
  obtain ⟨hq, hpipe, hq0, hq1⟩ := mma_kv_site j.isLt hs hoff
  have hpolls : Iface.polls L X g (X.tr g).length (.kvFull j) =
      Mma.ringCount (Mma.ringAcq d.site.ord r') j.val := by
    rw [TraceMma.polls_cnt, hQ.acq]
    exact TraceMma.acq_ring j.isLt
  have hA : 3 * Mma.ringCount (Mma.ringAcq d.site.ord r') j.val + j.val =
      Mma.ringAcq d.site.ord r' := by
    by_cases h20 : 20 ≤ d.site.ord
    · have := hq1 h20; unfold Mma.ringCount; omega
    · have hr0 := hQ.pre (by omega)
      have hj0 := hq0 (by omega)
      subst hr0
      have h2 : d.site.ord = 2 := by omega
      rw [h2, hj0]; decide
  rw [hpolls, hA]
  have hcg : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨t, hT⟩ := (picks_iff hp hcg).1
    (mma_pipe_blocks hp hX hS (hrb g hg) hg hr le_rfl hσ hpipe (by omega)).2
  refine ⟨t, hT, ?_⟩
  have hn1 := tile_n_pos hp hT
  have hB : d.site.ord ≠ 2 → Mma.Bs p L g d.v = t.n := fun h2 => by
    have hb := (mma_pipe_blocks hp hX hS (hrb g hg) hg hr le_rfl hσ hpipe (by omega)).1
    have h := mma_blocks hp hg hT
    simp only [TraceScanMma.mmaBlocks] at h
    simp only [Mma.Bs, hb]; exact h
  rcases hq with h | h | h | h
  · have hr0 := hQ.pre (by omega); subst hr0; rw [h]; simp [Mma.ringAcq, Mma.pq]; omega
  · have h1 := (hQ.loop (by omega)).1; rw [hB (by omega)] at h1
    rw [h]; simp [Mma.ringAcq, Mma.pq]; omega
  · have h1 := (hQ.loop (by omega)).1; rw [hB (by omega)] at h1
    rw [h]; simp [Mma.ringAcq, Mma.pq]; omega
  · have h1 := hQ.tail (by omega); rw [hB (by omega)] at h1
    rw [h]; simp [Mma.ringAcq, Mma.pq]; omega

end MmaKv

/-! ## The loader side and the K/V lag premises -/

/-- **The loader-scan premises of the K/V lag**, what the loader's scheduler-scan reference
values must supply (as `TraceScan.Fits` does for the other roles): a first-pass loader state
has made at most `7 * p.batch + 13` shuffles (`first`: the startup's three and the first pass's
at most `7 (R + 1) + 2`, `R ≤ p.batch`), and a loader state of the second pass or the drain is
of a CTA whose first pass picked a request and has published the closed-form packet count
`TraceScanLd.ldPk` (`past`). -/
structure LdScanPrem (p : Params) (L : Launch) (X : Execution) : Prop where
  first : ∀ {y k : Nat} {b : Bool} {d : Loader.D}, y < L.threads → k ≤ (X.tr y).length →
    Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
    TraceLoader.ph d.site = .sched → Time.cnt X y k Execution.isShfl ≤ 7 * p.batch + 13
  past : ∀ {y k : Nat} {b : Bool} {d : Loader.D}, ¬ HasUb X → y < L.threads →
    k ≤ (X.tr y).length →
    Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
    (TraceLoader.ph d.site = .late ∨ ∃ i, TraceLoader.ph d.site = .drain i) →
    (picks p (y / L.block) = true ∧ Iface.kvPackets L X y k = TraceScanLd.ldPk p L y) ∨
      (picks p (y / L.block) = false ∧ Iface.kvPackets L X y k = 0 ∧
        ∃ i, TraceLoader.ph d.site = .drain i)

/-- A past loader state with a published packet is of a CTA that picked a request, and has
published the tile's packets. -/
theorem LdScanPrem.past_pos (H : LdScanPrem p L X) {y k : Nat} {b : Bool} {d : Loader.D}
    (hub : ¬ HasUb X) (hy : y < L.threads) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)))
    (hph : TraceLoader.ph d.site = .late ∨ ∃ i, TraceLoader.ph d.site = .drain i)
    (hpos : Iface.kvPackets L X y k ≠ 0) :
    picks p (y / L.block) = true ∧ Iface.kvPackets L X y k = TraceScanLd.ldPk p L y := by
  rcases H.past hub hy hk hσ hph with h | ⟨-, h0, -⟩
  · exact h
  · exact absurd h0 hpos

private theorem late_of_sched {s : Loader.Site} (h : TraceLoader.ph s = .sched) :
    Time.Ld.late s = false := by
  cases s <;> simp only [TraceLoader.ph, Time.Ld.late] at h ⊢
  all_goals revert h
  all_goals first
    | (cases ‹Epilogue.Scan› <;> simp [Loader.scanLate, Epilogue.Scan.late])
    | (cases ‹Bool› <;> simp)

private theorem blk_ne {per : Loader.Per} {v : Bool} (h : TraceLoader.blkPh per v = .sched) :
    False := by
  cases per <;> cases v <;> simp [TraceLoader.blkPh] at h

/-- A first-pass loader state with at most `7 * p.batch + 13` shuffles is before the
pipeline. -/
theorem ld_first_time {y k : Nat} {b : Bool} {d : Loader.D}
    (hph : TraceLoader.ph d.site = .sched)
    (hc : Time.cnt X y k Execution.isShfl ≤ 7 * p.batch + 13) :
    Time.time p L y (.inr ⟨.loader b, d⟩, Time.cnt X y k) + 1 < Time.pipeBase p := by
  show Time.Ld.time p d (Time.cnt X y k) + 1 < _
  have hpb : Time.scanBase + 2 * (7 * p.batch + 14) + 1 < Time.pipeBase p := by
    simp only [Time.pipeBase, Time.primeBase, Time.cmax]; omega
  have hpr : Time.primeBase p + 3 < Time.pipeBase p := by
    simp only [Time.pipeBase]; omega
  have hsb : Time.scanBase + 1 < Time.pipeBase p := by omega
  have key : ∀ s : Loader.Site, Time.Ld.late s = false →
      Time.passTime (if Time.Ld.late s then Time.endBase p else Time.scanBase)
        (Time.cnt X y k Execution.isShfl - 32 * Time.cnt X y k Time.isCommitGroup +
          Time.Ld.ballots s) (Time.Ld.coll s) + 1 < Time.pipeBase p := by
    intro s hl
    rw [hl]
    have h1 := passTime_le Time.scanBase (Time.cnt X y k Execution.isShfl -
      32 * Time.cnt X y k Time.isCommitGroup + Time.Ld.ballots s) (Time.Ld.coll s)
    have h2 : Time.Ld.ballots s ≤ 1 := by unfold Time.Ld.ballots; split <;> omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  rcases d with ⟨site, v, kk⟩
  cases site
  all_goals first
    | (simp only [Time.Ld.time]; omega)
    | exact key _ (late_of_sched hph)
    | (exfalso; exact blk_ne hph)
    | (exfalso; simp [TraceLoader.ph] at hph)

/-- **The loader-side K/V lag premises** (`Time.LdKvPrem`) from the loader-scan premises
`LdScanPrem` and the MMA warp's reference values: a loader past its pipeline has published the
tile's `2 t.n` packets (`ld_pk`), more than every packet a pending MMA lane of its CTA polls for
(`mma_kv_need`). -/
theorem ldKvPrem (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (H : LdScanPrem p L X) : Time.LdKvPrem p L X where
  first hy hk hσ hph := ld_first_time hph (H.first hy hk hσ hph)
  tile := by
    intro g y k b d j hub hg hm hpd hpoll hy hc hk hσ hph
    obtain ⟨t, hT', hlt⟩ := mma_kv_need hp hX ht hub hS hrb hm hpd hpoll
    have hcy : y / L.block < L.grid := by
      have hth : y < L.grid * L.block := hy
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    have hT : Thread.tileMap p L (y / L.block) = some t := by
      have : y / L.block = Iface.cta L g := hc; rw [this]; exact hT'
    rcases H.past hub hy hk hσ hph with ⟨-, hkv⟩ | ⟨hpk, -⟩
    · rw [hkv, ld_pk hp hy hT]; exact hlt
    · rw [(picks_iff hp hcy).2 ⟨t, hT⟩] at hpk; cases hpk

/-- **The lag of K/V-full slot `j`** from the loader-scan premises. -/
theorem lag_kvFull' (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (H : LdScanPrem p L X) (j : Fin 3) :
    ∃ τ total, Iface.MbarLag L (Time.timed p L) X (.kvFull j) τ total :=
  Time.lag_kvFull hp hX ht (ldKvPrem hp hX ht hS hrb H) j

end LdKv

/-! ## the barrier pcs (`LocalUb.Aligned.BarPcs`) -/

section PinsAll
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


section Pins

private theorem fires_pc' {pc : Nat} {t : Tmpl} {e : Event} {o : Option TState}
    (hf : Fires pc t e o) : e.pc = pc := by
  cases t <;> simp only [Fires] at hf <;> aesop

/-- An event of a followed role state is at the state's pc. -/
theorem role_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) {i : Role}
    {d : (Thread.roleCtl p L g i).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨i, d⟩))) :
    e.pc = (Thread.roleCtl p L g i).pc d := by
  obtain ⟨_t, _ins, _o, -, -, -, hf⟩ := Thread.fires hp hX he hub hσ
  exact fires_pc' hf

/-- A CTA-barrier event of the startup is its `bar.sync 0` (pc 173). -/
theorem start_bar_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hb : Iface.isBarEv e = true) {s : Startup.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s))) : e.pc = 173 := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [Iface.isBarEv] at hb
  obtain ⟨_t, _ins, _o, -, -, -, hf⟩ :=
    Frame.fired_site (Thread.ctlSound hp) hX he hσ (.inr fun pc f h => hub f (by rw [h]))
  have hpc := fires_pc' hf
  have hE := Thread.start_ev hp hX he hub hσ
  have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
  unfold Startup.Ev at hE
  obtain ⟨pc, kd⟩ := e
  cases hs : s.site with
  | bar => simp only at hpc; rw [hpc]; change s.site.pc = 173; rw [hs]; rfl
  | enter r => unfold Thread.exit at hx; rw [hs] at hx; cases hx
  | sh j =>
    rw [hs] at hE
    rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | omega | (obtain ⟨r, ok, h⟩ := hE; simp only at h; subst h; simp [Iface.isBarEv] at hb)
  | elect j =>
    rw [hs] at hE
    rcases hE with ⟨inst, ld, -, h⟩ | ⟨x, h⟩ <;> simp only at h <;> subst h <;>
      simp [Iface.isBarEv] at hb
  | init n =>
    rw [hs] at hE
    rcases hE with ⟨ml, c, h⟩ | ⟨x, h⟩ <;> simp only at h <;> subst h <;>
      simp [Iface.isBarEv] at hb
  | fence => rw [hs] at hE; simp only at hE; subst hE; simp [Iface.isBarEv] at hb

/-- The CTA-barrier events of thread `g` before its event `k`. -/
abbrev nbar (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP Iface.isBarEv

private theorem noUb_ev' (hub : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) : ∀ f, e.kind ≠ .ub f := by
  intro f hf
  obtain ⟨pc, kd⟩ := e
  simp only at hf
  subst hf
  exact hub ⟨(g, k), pc, f, he⟩

/-- The barrier-2 events before an MMA state (none in its startup part). -/
@[expose] def mB : Mma.Start ⊕ (Σ _ : Unit, Mma.D) → Nat
  | .inl _ => 0
  | .inr ⟨_, d⟩ => TraceMma.barN d.site

/-- **The CTA-barrier events before an MMA state**: the startup's, and its barrier-2 events. -/
theorem mma_nbar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) :
    ∀ k (d : (Thread.roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) →
      k < (X.tr g).length → nbar X g k = 1 + mB d := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .mma)
    (fun d k => k < (X.tr g).length → nbar X g k = 1 + mB d) ?_ ?_
  · intro k s e hσ _ h1 hlt
    exact Corr.entry_bars hp hX hg hσ h1 hlt
  · intro k d e d' hσ hP he hn hlt
    have hk : k < (X.tr g).length := by omega
    have hl := hP hk
    have hue := noUb_ev' hub he
    have hc := Thread.countP_succ (X := X) he Iface.isBarEv
    simp only [nbar] at hl hc ⊢
    rw [hc, hl]
    obtain ⟨t, ins, o, hat, -, hcode, hf⟩ := Thread.fires hp hX he hue hσ
    rcases d with s | ⟨u, d0⟩
    · change ((Mma.S p L g).next s e).map _ = _ at hn
      have hx : s.exit = none := by
        cases s <;> first | rfl | simp [Mma.S] at hn
      rcases TraceMma.start_event hp hat hcode hf hx with ⟨rfl, inst, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, bs, rfl⟩
      · simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
        subst hn; rfl
      · simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
        split at hn <;> subst hn <;> rfl
      · simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
        subst hn; rfl
    · change (Mma.succ p L g d0 e).map _ = _ at hn
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      have hev : Mma.Ev p L g d0 e := Mma.shape hp hat hcode hf
      obtain ⟨f1, f2, f3, f4, f5⟩ := TraceMma.succ_fixed hx
      obtain ⟨c1, -⟩ := TraceMma.cnt_step (TraceMma.succ_end hx) f1 f2 f3 f4 f5
      have hbe : Iface.isBarEv e = TraceMma.barSite d0.site := by
        rw [← TraceMma.ev_bar hev hue]
        obtain ⟨pc, kd⟩ := e
        cases kd <;> try rfl
        rename_i id cnt md
        obtain ⟨rfl, -, -⟩ := TraceScanMma.mma_bar_kind hp hX hσ he
        rfl
      rw [hbe]
      simp only [mB]
      omega

/-- **An MMA lane's CTA-barrier events are at pcs 1910 (its first) and 2764 (its second).** -/
theorem mma_bar_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g k : Nat} (hg : g < L.threads) {e : Event}
    (he : X.get (g, k) = some e) (hb : Iface.isBarEv e = true)
    {d : (Thread.roleCtl p L g .mma).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, d⟩))) :
    e.pc = if nbar X g k = 1 then 1910 else 2764 := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hn := mma_nbar hp hX hub hg k d hk.le hσ hk
  have hue := noUb_ev' hub he
  rw [role_pc hp hX he hue hσ, hn]
  obtain ⟨t, ins, o, hat, -, hcode, hf⟩ := Thread.fires hp hX he hue hσ
  rcases d with s | ⟨u, d0⟩
  · have hx : s.exit = none := by
      cases s
      · rfl
      · rfl
      · rfl
      · exact absurd hσ (fun h => TraceMma.not_enter hk.le h)
    rcases TraceMma.start_event hp hat hcode hf hx with ⟨rfl, inst, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, bs, rfl⟩ <;> simp [Iface.isBarEv] at hb
  · have hev : Mma.Ev p L g d0 e := Mma.shape hp hat hcode hf
    have h2 := TraceMma.ev_bar hev hue
    have hbs : TraceMma.barSite d0.site = true := by
      rw [← h2]
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [Iface.isBarEv] at hb
      rename_i id cnt md
      obtain ⟨rfl, -, -⟩ := TraceScanMma.mma_bar_kind hp hX hσ he
      rfl
    rcases d0 with ⟨site, v⟩
    cases site <;> simp [TraceMma.barSite] at hbs <;> rfl

/-- **The correction warps' CTA-barrier pcs**: barrier 2 at the start (7747), with a tile the
two named barriers before the rounds (7985, 7988), one per round (8006, 8225), the final pair
(8465, 8761), then the `bar.arrive 2` (9204). -/
@[expose] def corrPc (p : Params) (L : Launch) (c n : Nat) : Nat :=
  if n ≤ 1 then 7747
  else if picks p c = true ∧ n < 6 + 2 * Corr.nR p L (c * L.block) then
    if n < 4 then 7985 + 3 * (n - 2)
    else if n < 4 + 2 * Corr.nR p L (c * L.block) then 8006 + 219 * ((n - 4) % 2)
    else 8465 + 296 * (n - 4 - 2 * Corr.nR p L (c * L.block))
  else 9204

section CorrPc
variable {c n : Nat}

private theorem corrPc_one : corrPc p L c (1 + 2 * 0) = 7747 := by
  unfold corrPc; simp

private theorem corrPc_nb (hpk : picks p c = true) {j : Nat} (hj : j < 2) :
    corrPc p L c (2 + j + 2 * 0) = 7985 + 3 * j := by
  have h1 : ¬ (2 + j + 2 * 0 ≤ 1) := by omega
  have h2 : picks p c = true ∧ 2 + j + 2 * 0 < 6 + 2 * Corr.nR p L (c * L.block) :=
    ⟨hpk, by omega⟩
  have h3 : 2 + j + 2 * 0 < 4 := by omega
  unfold corrPc
  simp only [h1, h2, h3, ↓reduceIte, and_self]
  omega

private theorem corrPc_rbar (hpk : picks p c = true) {st r : Nat} (hst : st < 2)
    (hr : r < Corr.nR p L (c * L.block)) :
    corrPc p L c (4 + st + 2 * r) = 8006 + 219 * st := by
  have h1 : ¬ (4 + st + 2 * r ≤ 1) := by omega
  have h2 : picks p c = true ∧ 4 + st + 2 * r < 6 + 2 * Corr.nR p L (c * L.block) :=
    ⟨hpk, by omega⟩
  have h3 : ¬ (4 + st + 2 * r < 4) := by omega
  have h4 : 4 + st + 2 * r < 4 + 2 * Corr.nR p L (c * L.block) := by omega
  have h5 : (4 + st + 2 * r - 4) % 2 = st := by omega
  unfold corrPc
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, and_self]

private theorem corrPc_fbar (hpk : picks p c = true) {st : Nat} (hst : st < 2) :
    corrPc p L c (4 + st + 2 * Corr.nR p L (c * L.block)) = 8465 + 296 * st := by
  have h1 : ¬ (4 + st + 2 * Corr.nR p L (c * L.block) ≤ 1) := by omega
  have h2 : picks p c = true ∧
      4 + st + 2 * Corr.nR p L (c * L.block) < 6 + 2 * Corr.nR p L (c * L.block) :=
    ⟨hpk, by omega⟩
  have h3 : ¬ (4 + st + 2 * Corr.nR p L (c * L.block) < 4) := by omega
  have h4 : ¬ (4 + st + 2 * Corr.nR p L (c * L.block) < 4 + 2 * Corr.nR p L (c * L.block)) := by
    omega
  have h5 : 4 + st + 2 * Corr.nR p L (c * L.block) - 4 - 2 * Corr.nR p L (c * L.block) = st := by
    omega
  unfold corrPc
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, and_self]

private theorem corrPc_end (h1 : 2 ≤ n)
    (h : picks p c = false ∨ 6 + 2 * Corr.nR p L (c * L.block) ≤ n) : corrPc p L c n = 9204 := by
  have h1' : ¬ (n ≤ 1) := by omega
  have h2 : ¬ (picks p c = true ∧ n < 6 + 2 * Corr.nR p L (c * L.block)) := by
    rintro ⟨ha, hb⟩
    rcases h with h | h
    · rw [h] at ha; cases ha
    · omega
  unfold corrPc
  simp only [h1', h2, ↓reduceIte]

end CorrPc

open Corr in
/-- **A correction lane's CTA-barrier event is at pc `corrPc`** of its CTA and its count. -/
theorem corr_bar_pc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {pr : Nat → Nat → Bool}
    (hS : Follows L S .correction (corrColl p L pr) (corrTotal p L)) {g k : Nat}
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .correction) {e : Event}
    {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    (hrb : RecvBefore L X S g k) (he : X.get (g, k) = some e) (hb : Iface.isBarEv e = true) :
    e.pc = corrPc p L (g / L.block) (nbar X g k) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [Iface.isBarEv] at hb
  have hI := Local.inputWords hp hX
  have hK : InputWordsK p X := Local.usedKWords hp hX
  obtain ⟨hF, hev, -, -, -, hb3⟩ := cfits_at (pr := pr) hp hX hI hK hS hg hr hσ hrb he hub
  have hcb : cbr d.site = true := by
    by_contra h; simp [h, bb, hb] at hb3
  obtain ⟨r, nv', hFit, hSide, hnv, hnb⟩ := id hF
  have hbc : nbar X g k = baseB d.site + 2 * r := hnb
  have hpc : e.pc = d.site.pc := role_pc hp hX he hub hσ
  rw [hbc, hpc]
  have hR : nR p L g = nR p L (g / L.block * L.block) := nR_block (p := p) (L := L) hp g
  clear hb3 hpc hbc hnb hev
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [cbr, reduceCtorEq] at hcb
  case bar1 =>
    simp only [Side, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte] at hSide
    subst hSide
    exact corrPc_one.symm
  case nb j =>
    simp only [Side, IsRound, IsPost, IsPre, Bool.false_eq_true, ↓reduceIte] at hSide
    obtain ⟨-, rfl⟩ := hSide
    have hpk := mid_picks hp rfl hFit
    exact (corrPc_nb hpk j.isLt).symm
  case rbar st =>
    simp only [Side, IsRound, ↓reduceIte] at hSide
    obtain ⟨-, hR0, hR1, -⟩ := hSide
    have hpk := mid_picks hp rfl hFit
    have hn := nR_of_ge (p := p) (L := L) (g := g) hR0
    exact (corrPc_rbar hpk st.isLt (by omega)).symm
  case fbar st =>
    simp only [Side, IsRound, IsPost, Bool.false_eq_true, ↓reduceIte] at hSide
    obtain ⟨-, hr⟩ := hSide
    have hpk := mid_picks hp rfl hFit
    rw [hr, hR]
    exact (corrPc_fbar hpk st.isLt).symm
  case barEnd l =>
    obtain ⟨nv'', hFit', -⟩ := pass_pos (⟨r, nv', hFit, hSide, hnv, rfl⟩ :
      CFits p L g ⟨.barEnd l, v, kk⟩ _ _ (baseB (.barEnd l) + 2 * r)) rfl rfl rfl
    obtain ⟨-, hpk⟩ := cfits_exit hp hFit' rfl
    simp only [Side, IsRound, IsPost, IsPre, lateOf, Bool.false_eq_true, ↓reduceIte] at hSide
    subst hSide
    refine (corrPc_end ?_ ?_).symm
    · cases l
      · simp [baseB]
      · simp only [baseB, ↓reduceIte]; omega
    · cases l
      · exact .inl hpk
      · right; simp [baseB, hR]

/-- **The softmax lanes' CTA-barrier pcs** (the open premise of `barPcs`): a softmax lane's
CTA-barrier event at a followed role state is at a pc that is a function of the CTA, the warp
and the lane's count of CTA-barrier events. -/
@[expose] def SoftBarPcs (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∃ Ps : Nat → Nat → Nat → Nat, ∀ {g k : Nat} {e : Event}
    {d : (Thread.roleCtl p L g .softmax).D}, g < L.threads →
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
    X.get (g, k) = some e → Iface.isBarEv e = true →
    e.pc = Ps (Iface.cta L g) (Thread.warp L g) (nbar X g k)

/-- The intended softmax pcs for `SoftBarPcs` (by the softmax barrier ledger `bcOf` of the
sched agent's `TraceSoft.cinv`): `bar.sync 2` (3103) first; per round the first round's
`bsync` (3583) and `narr` (4397), each Bias round's `bsync` (5271) and `narr` (5683), each
plain round's `narr` (6891); the final `finarr` (7616); the `bar.arrive 2` (7741). -/
@[expose] def softPc (p : Params) (L : Launch) (c w n : Nat) : Nat :=
  if n ≤ 1 then 3103 else
    match Thread.tileMap p L c with
    | none => 7741
    | some t =>
      let nB := TraceSoft.biasRounds p L (c * L.block + 32 * w) t
      if n < 4 + 2 * nB then
        (if n % 2 = 0 then (if n = 2 then 3583 else 5271) else (if n = 3 then 4397 else 5683))
      else if n < 3 + nB + t.n then 6891
      else if n = 3 + nB + t.n then 7616
      else 7741

private theorem countP_isBar (l : List Event) :
    l.countP Execution.isBar = l.countP Iface.isBarEv := by
  congr 1
  funext e
  rcases e with ⟨pc, kd⟩
  cases kd <;> rfl

/-- The pcs of `barPcs`. -/
@[expose] def barP (p : Params) (L : Launch) (Ps : Nat → Nat → Nat → Nat) (c w n : Nat) :
    Nat :=
  if n = 0 then 173 else
    match Role.ofWarp w with
    | .mma => if n = 1 then 1910 else 2764
    | .correction => corrPc p L c n
    | .softmax => Ps c w n
    | _ => 0

/-- **The barrier pcs in closed form**: the body of `LocalUb.Aligned.BarPcs L X` (stated unfolded
so this file does not import `Ref/LocalUb.lean`), given the softmax lanes'. -/
theorem barPcs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hsoft : SoftBarPcs p L X) :
    ∃ P : Nat → Nat → Nat → Nat, ∀ {g k pc id cnt md}, g < L.threads →
      X.get (g, k) = some ⟨pc, .bar id cnt md⟩ →
      pc = P (Iface.cta L g) (Thread.warp L g) (((X.tr g).take k).countP Execution.isBar) := by
  obtain ⟨Ps, hPs⟩ := hsoft
  refine ⟨barP p L Ps, ?_⟩
  intro g k pc id cnt md hg he
  have hb : Iface.isBarEv ⟨pc, .bar id cnt md⟩ = true := rfl
  rw [countP_isBar]
  change pc = barP p L Ps (Iface.cta L g) (Thread.warp L g) (nbar X g k)
  obtain ⟨i, hi⟩ : ∃ i, Role.ofWarp (Thread.warp L g) = i := ⟨_, rfl⟩
  rcases Thread.role_at hp hX htr he (fun f h => by cases h) hi with ⟨s, hσ⟩ | ⟨d, hσ⟩
  · have h0 := (TraceStart.start_bar_first hp hX he hb ⟨s, hσ⟩).2
    have hpc := start_bar_pc hp hX he hb hσ
    simp only at hpc
    rw [hpc]
    have h0' : nbar X g k = 0 := h0
    unfold barP
    simp only [h0', ↓reduceIte]
  · have hn1 : nbar X g k ≠ 0 := by
      obtain ⟨j, hj, pc0, hj0⟩ := Thread.bar0_before hp hX he hσ
      have := Thread.countP_mono (X := X) (g := g) Iface.isBarEv (show j + 1 ≤ k by omega)
      have hc := Thread.countP_succ (X := X) hj0 Iface.isBarEv
      simp only [Iface.isBarEv, ↓reduceIte] at hc
      simp only [nbar]
      omega
    unfold barP
    simp only [hn1, ↓reduceIte]
    rw [hi]
    cases i with
    | mma =>
      have := mma_bar_pc hp hX hub hg he hb hσ
      simp only at this
      rw [this]
    | correction => exact corr_bar_pc hp hX hSc hg hi hσ (hrb g hg k) he hb
    | softmax => exact hPs hg hσ he hb
    | epilogue =>
      have := barRow (S := S) hp hX (fun _ _ _ => .exit) g k _ hg ⟨hi, d, hσ⟩ (hrb g hg) he hb
      cases this
    | loader b =>
      have := TraceScanLd.barRow (S := S) hp hX (fun _ _ _ => .exit) b g k _ hg ⟨hi, d, hσ⟩
        (hrb g hg) he hb
      cases this
    | stub r =>
      have hw : Thread.warp L g < 16 := by
        have hb := hp.block
        have := Nat.mod_lt g (show 0 < L.block by omega)
        unfold Thread.warp; omega
      exfalso
      unfold Role.ofWarp at hi
      split_ifs at hi; omega

end Pins

end PinsAll

/-! ## Barrier 2's late case (`Time.Bar2Late`) -/

section Bar2All
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-- **The softmax lane's reference values at every followed state** (also the last one), in an
execution without undefined behaviour. -/
theorem smFits (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S) {g : Nat}
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      RecvBefore L X S g k → Fits p L g (TraceSoft.toE d) (shc X g k) (vtc X g k) := by
  have hI := Local.inputWords hp hX
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax)
    (fun d k => RecvBefore L X S g k → Fits p L g (TraceSoft.toE d) (shc X g k) (vtc X g k))
    ?_ ?_
  · intro k s e hσ he h1 _
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    rw [h3, h0]
    exact ⟨rfl, rfl⟩
  · intro k d e d' hσ hP he hn hrb
    have hF := hP fun i hi => hrb i (by omega)
    have hub' := Time.noUb_get hub he
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub' hσ
    have hcta := TraceSoft.cta_eq hp hg
    have hevS := Softmax.Control.shape hp hg hat hi.1 hc hf
    have hev := TraceSoft.evE_of hcta hat hi.1 hc hf hevS
    have hE := TraceSoft.sexpect hp hI hS hg hr he hF (colls_eq X g k) hev (fun _ => hrb)
    have h2 := TraceSoft.sfits_next hcta hF hE hevS hn
    have hs := Thread.countP_succ (X := X) he Execution.isShfl
    have hv := Thread.countP_succ (X := X) he isVoteE
    simp only [shc, vtc] at h2 ⊢
    rw [hs, hv]
    exact h2

/-! ## The output warp's reference values: bounds and the tile flag -/

private theorem passStart_le (hp : Pre p L m) {c n0 v0 : Nat} {late : Bool}
    (h : PassStart p c late n0 v0) : n0 + v0 ≤ 7 * p.batch + 13 := by
  unfold PassStart at h
  split at h
  · obtain ⟨R, bal, hP, rfl, rfl⟩ := h
    have := reached_le hp hP.1.1
    have := (selN_pos bal).2
    omega
  · obtain ⟨rfl, rfl⟩ := h; omega

private theorem passStart_tile (hp : Pre p L m) {g n0 v0 : Nat} (hg : g < L.threads)
    (h : PassStart p (g / L.block) true n0 v0) :
    (Thread.tileMap p L (g / L.block)).isSome = true := by
  simp only [PassStart, ↓reduceIte] at h
  obtain ⟨R, bal, hP, -⟩ := h
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
  obtain ⟨t, ht⟩ := Corr.picked_tile hp hc hP
  rw [ht]; rfl

/-- **The collectives of any state of the output warp's reference** are at most
`14 batch + 30`. -/
theorem fits_le (hp : Pre p L m) {g : Nat} {d : Epilogue.D} {ns nv : Nat}
    (hF : Fits p L g d ns nv) : ns + nv ≤ 14 * p.batch + 30 := by
  cases hs : d.site <;> simp only [Fits, hs] at hF
  case start => omega
  case word k | down k | total k =>
    obtain ⟨r, n0, v0, hP, hR, rfl, rfl, -⟩ := hF
    have := passStart_le hp hP
    have := reached_le hp hR.1
    omega
  case up k j =>
    obtain ⟨r, n0, v0, hP, hR, rfl, rfl, -⟩ := hF
    have := passStart_le hp hP
    have := reached_le hp hR.1
    have := j.isLt
    omega
  case vote l | pre l =>
    obtain ⟨R, n0, v0, hP, hE, rfl, rfl, -⟩ := hF
    have := passStart_le hp hP
    have := reached_le hp hE.1.1
    omega
  case tiles l =>
    obtain ⟨R, n0, v0, hP, hE, rfl, rfl, -⟩ := hF
    have := passStart_le hp hP
    have := reached_le hp hE.1.1
    have := (selN_pos d.bal).2
    omega
  case exit l =>
    obtain ⟨n0, v0, hP, R, hE, h⟩ := hF
    have := passStart_le hp hP
    have := reached_le hp hE.1
    rcases h with ⟨-, rfl, rfl⟩ | ⟨bal, -, -, rfl, rfl, -⟩
    · omega
    · have := (selN_pos bal).2; omega
  case q0 =>
    obtain ⟨R, bal, ⟨hP, -⟩, rfl, rfl⟩ := hF
    have := reached_le hp hP.1.1
    have := (selN_pos bal).2
    omega
  all_goals
    obtain ⟨R, bal, ⟨⟨hP, -⟩, rfl, rfl⟩, -⟩ := hF
    have := reached_le hp hP.1.1
    have := (selN_pos bal).2
    omega

/-- **A second-pass state of the output warp's reference is of a CTA with a tile.** -/
theorem fits_late_tile (hp : Pre p L m) {g : Nat} (hg : g < L.threads) {d : Epilogue.D}
    {ns nv : Nat} (hF : Fits p L g d ns nv) (hl : Time.Out.late d.site = true) :
    (Thread.tileMap p L (g / L.block)).isSome = true := by
  cases hs : d.site <;> simp only [Time.Out.late, hs, Bool.false_eq_true] at hl <;>
    simp only [Fits, hs] at hF
  case word k | down k | up k j | total k =>
    obtain ⟨r, n0, v0, hP, -⟩ := hF
    rw [hl] at hP
    exact passStart_tile hp hg hP
  case vote l | pre l | tiles l =>
    obtain ⟨R, n0, v0, hP, -⟩ := hF
    subst hl
    exact passStart_tile hp hg hP
  case exit l =>
    obtain ⟨n0, v0, hP, -⟩ := hF
    subst hl
    exact passStart_tile hp hg hP

/-! ## The MMA warp's reference values at every state -/

section MmaFits
open TraceScanMma

private theorem scanExit_ps (l : Bool) (d : Mma.D) (gx cur : BitVec 64) :
    (Mma.scanExit p l d gx cur).v.ps = d.v.ps := by
  unfold Mma.scanExit; split <;> rfl

private theorem loopHead_ps {g : Nat} (l : Bool) (d : Mma.D) (grp acc : BitVec 64) :
    (Mma.loopHead p L g l d grp acc).v.ps = d.v.ps := by
  unfold Mma.loopHead
  split
  · exact scanExit_ps ..
  split <;> rfl

private theorem afterTotal_ps {g : Nat} (k : Epilogue.Scan) (d : Mma.D) (x : BitVec 64) :
    (Mma.afterTotal p L g k d x).v.ps = d.v.ps := by
  cases k <;> simp only [Mma.afterTotal] <;> split <;>
    first | exact scanExit_ps .. | exact loopHead_ps ..

/-- A step from a second-pass site keeps the pipeline's broadcast count. -/
private theorem late_ps {g : Nat} {d d' : Mma.D} {e : Event} (hs : d.site.late = true)
    (hn : Mma.succ p L g d e = some (some d')) : d'.v.ps = d.v.ps := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases s <;> simp only [Mma.Site.late, Bool.false_eq_true] at hs
  case exit => simp [Mma.succ] at hn
  case relinq | bar2 | dealloc =>
    simp only [Mma.succ, Option.some.injEq] at hn; subst hn; rfl
  case word k =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    split at hn
    · obtain ⟨x, rfl⟩ := w32_some hn; rfl
    · cases hn
  case down k | pre l =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := w32_some hn
    first | rfl | (split <;> rfl)
  case up k j =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := w32_some hn
    fin_cases j <;> rfl
  case total k =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := w32_some hn
    exact afterTotal_ps (g := g) ..
  case vote l =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
    subst hn
    split <;> rfl
  case tiles l =>
    subst hs
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    rename_i md a b c r o
    cases r <;> try (simp at hn)
    rename_i w x
    by_cases hw : w = 32
    · subst hw
      simp only [Option.some.injEq] at hn
      subst hn; rfl
    · simp [hw] at hn

/-- A step into a second-pass site is from one, or from the pipeline. -/
private theorem step_late {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hl : d'.site.late = true) :
    d.site.late = true ∨ d.site.pipe = true := by
  cases hl0 : d.site.late
  · cases hp0 : d.site.pipe
    · exfalso
      cases hea : d.site.early
      · by_cases hu : d.site = .uk
        · obtain ⟨s, v⟩ := d
          obtain ⟨pc, kd⟩ := e
          simp only at hu; subst hu
          cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
          split at hn
          · obtain ⟨x, rfl⟩ := w32_some hn; cases hl
          · cases hn
        · have := (next_inPass ⟨hl0, hp0, hea⟩ hu hn).1
          rw [hl] at this; cases this
      · obtain ⟨s, v⟩ := d
        obtain ⟨pc, kd⟩ := e
        rcases early_of hea with h | h | h <;> simp only at h <;> subst h
        · simp only [Mma.succ, Option.some.injEq] at hn; subst hn; cases hl
        · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
          split at hn
          · simp only [Option.some.injEq] at hn; subst hn; cases hl
          · cases hn
        · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
          obtain ⟨x, rfl⟩ := w32_some hn
          revert hl
          simp only [Mma.passStart, Bool.false_eq_true, ↓reduceIte]
          split <;> simp [Mma.Site.late, Mma.scanLate]
    · exact .inr rfl
  · exact .inl rfl

/-- The MMA warp's invariant along its trace, without the last-event exclusion. -/
private def MInv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat) :
    Mma.Start ⊕ (Σ _ : Unit, Mma.D) → Nat → Prop
  | .inl _, k => ∃ k0 ≤ k, shc X g k = 3 ∧ vtc X g k = 0 ∧
      ∀ c, c ≠ .bar → cntD L X g k0 k c = 0
  | .inr ⟨_, d⟩, k => ∃ k0 ≤ k, RecvBefore L X S g k →
      MFits p L g d (shc X g k) (vtc X g k) ∧ TraceMma.Ref p L g d (cntD L X g k0 k) ∧
      (d.site.late = true → d.v.ps = pipeLen p L g)

private theorem expect_elect' (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) {k0 k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hm : ∀ mk inst ld, e.kind = .elect mk inst ld → mk = 4294967295) :
    TraceMma.ExpectElect L g (cntD L X g k0 k) e := by
  intro mk inst ld hk
  have := hm mk inst ld hk
  subst this
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have key : ∀ c : Mma.Cnt, (c = .won ∨ c = .lost) → 0 < cntD L X g k0 k c →
      ∃ ld', (c = .won → ld' = laneOf L g) ∧ (c = .lost → ld' ≠ laneOf L g) ∧ ld = ld' := by
    intro c hc h
    have hcb : c ≠ .bar := by rcases hc with rfl | rfl <;> simp
    simp only [cntD, hcb, ite_false] at h
    obtain ⟨e', hm', hf⟩ := List.countP_pos_iff.mp h
    have hm'' := List.mem_of_mem_take (List.mem_of_mem_drop hm')
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm''
    obtain ⟨pc', kd'⟩ := e'
    have hgj : X.get (g, j) = some ⟨pc', kd'⟩ := by
      change (X.tr g)[j]? = _; rw [← hje]; exact List.getElem?_eq_getElem hj
    rcases hc with rfl | rfl <;> cases kd' <;> simp [Mma.cls] at hf <;> obtain ⟨rfl, hf⟩ := hf
    · refine ⟨_, fun _ => hf, (fun h => by cases h), ?_⟩
      exact hX.elect.2.2 (g, k) (g, j) pc pc' 4294967295 inst _ ld _ he hgj ⟨⟨hg, hg, rfl⟩, rfl⟩
    · refine ⟨_, (fun h => by cases h), fun _ => hf, ?_⟩
      exact hX.elect.2.2 (g, k) (g, j) pc pc' 4294967295 inst _ ld _ he hgj ⟨⟨hg, hg, rfl⟩, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ld', h1, -, rfl⟩ := key .won (.inl rfl) h; exact h1 rfl
  · obtain ⟨ld', -, h1, rfl⟩ := key .lost (.inr rfl) h; exact h1 rfl

open Thread in
private theorem minv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S) {g : Nat} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) :
    ∀ k (d : (roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) → MInv p L X S g d k := by
  have hI := Local.inputWords hp hX
  have hU : UsedKWords p X := Local.usedKWords hp hX
  refine lift (R := roleCtl p L) (i := .mma) (fun d k => MInv p L X S g d k) ?_ ?_
  · intro k s e hσ he h1
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    exact ⟨k + 1, le_refl _, h3, h0, fun c _ => cntD_self _ c⟩
  · intro k d e d' hσ hP he hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hub' := Time.noUb_get hub he
    rcases d with s | ⟨u, d0⟩
    · obtain ⟨k0, hk0, h3, h0, hc⟩ := hP
      have hx : s.exit = none := by
        cases s <;> first | rfl | (simp [Mma.S] at hn)
      obtain ⟨q1, q2, q3, -⟩ := s_quiet hp hX hσ he hx
      have hs3 : shc X g (k + 1) = 3 := by
        simp only [shc] at h3 ⊢; rw [countP_succ he, h3, q1]; rfl
      have hv0 : vtc X g (k + 1) = 0 := by
        simp only [vtc] at h0 ⊢; rw [countP_succ he, h0, q2]; rfl
      have hc' : ∀ c, c ≠ .bar → cntD L X g k0 (k + 1) c = 0 := fun c hcb => by
        rw [cntD_succ he hk0 c hcb, SiteMachine.bump, hc c hcb]
        rcases q3 c with h | h
        · rw [h]; rfl
        · exact absurd h hcb
      have hcode : MInv p L X S g (.inr ⟨(), ⟨.bar1, {}⟩⟩) (k + 1) :=
        ⟨k0, by omega, fun _ => ⟨by simp [MFits, Mma.Site.early, hs3, hv0],
          TraceMma.ref_congr TraceMma.ref_init fun c h => hc' c h,
          fun h => by simp [Mma.Site.late] at h⟩⟩
      change ((Mma.S p L g).next s e).map _ = _ at hn
      cases s <;> simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
      · subst hn; exact ⟨k0, by omega, hs3, hv0, hc'⟩
      · split at hn <;> subst hn
        · exact ⟨k0, by omega, hs3, hv0, hc'⟩
        · exact hcode
      · subst hn; exact hcode
      · cases hn
    · change (Mma.succ p L g d0 e).map _ = _ at hn
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      obtain ⟨k0, hk0, hP⟩ := hP
      refine ⟨k0, by omega, fun hrb => ?_⟩
      have hrb' : RecvBefore L X S g k := fun i hi => hrb i (by omega)
      obtain ⟨hF, hJ, hL⟩ := hP hrb'
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub' hσ
      have hev : Mma.Ev p L g d0 e := Mma.shape hp hat hc hf
      have hE : TraceMma.ExpectElect L g (cntD L X g k0 k) e :=
        expect_elect' hX hg he (fun mk inst ld h => TraceMma.ev_elect_mask hev h)
      have hRA : TraceMma.RecvAt d0 e := by
        intro md a b c rv o' hk' hs
        obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        rcases hs with hs | ⟨j, hs⟩
        · exact recv_bcast hp hS hg hr hrb he hF hs hev
        · exact recv_sh hp hS hg hr hrb he hF hJ hs hev
      have hb : ∀ c, c ≠ .bar → cntD L X g k0 (k + 1) c =
          SiteMachine.bump (Mma.cls L g) (cntD L X g k0 k) e c := cntD_succ he hk0
      have hJ' := TraceMma.ref_congr (TraceMma.ref_step hp hJ hE hRA hev hub' hx) hb
      have hExp : ∀ ns', shc X g k = ns' + off p L g d0 → Expect p L g (pi d0) ns' e := by
        intro ns' hns
        by_cases hpipe : d0.site.pipe = true
        · obtain ⟨pc, kd⟩ := e
          simp only [Expect, pi_site, piS_pipe hpipe]
        · have hea : d0.site.early = false ∨ d0.site.early = true := by
            cases d0.site.early <;> simp
          rcases hea with hea | hea
          · obtain ⟨ns'', hns'', hF', -⟩ := mfits_elim hea hF
            have hoff : off p L g d0 = offL p L g d0.site.late := by
              simp only [off, offL]; simp at hpipe; simp [hpipe]
            obtain rfl : ns' = ns'' := by omega
            exact mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
              (fun _ => hrb)
          · rcases early_of hea with h | h | h <;> obtain ⟨pc, kd⟩ := e <;>
              simp only [Expect, pi_site, h, piS]
      have hUk : d0.site = .uk → ∀ pc a bs, e = ⟨pc, .rd a bs⟩ →
          rebuild 3 bs = .ok (.bits 32 (Mma.ukv p (Mma.chosen d0.v.sc))) := by
        intro hs pc a bs hee
        subst hee
        obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
        exact uk_read hp hU hF' hs he hev
      have h2 := mfits_next hp hF hJ hExp hUk hev hx
      have hs1 := countP_succ (X := X) he Execution.isShfl
      have hv1 := countP_succ (X := X) he isVoteE
      refine ⟨?_, hJ', fun hl => ?_⟩
      · simp only [shc, vtc] at h2 ⊢
        rw [hs1, hv1]
        exact h2
      · rcases step_late hx hl with hl0 | hp0
        · rw [late_ps hl0 hx]; exact hL hl0
        · rcases pipe_next hp0 hx with ⟨hs', -⟩ | ⟨h11, rfl⟩
          · rw [(pipe_early hs').2] at hl; cases hl
          · obtain ⟨ns', -, hF', hu⟩ := mfits_elim (pipe_early hp0).1 hF
            have h := ps_end hp hJ h11 hF' (hu hp0)
            rw [← h]
            simp only [Mma.passStart]
            split_ifs <;> rfl

/-- **The MMA lane's reference values at every followed state** (also the last one), with the
pipeline's broadcast count in the second pass, in an execution without undefined behaviour. -/
theorem mmaFits (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S) {g : Nat} (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {k : Nat} {d : Mma.D}
    (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hrb : RecvBefore L X S g k) :
    MFits p L g d (shc X g k) (vtc X g k) ∧ (d.site.late = true → d.v.ps = pipeLen p L g) ∧
      ∃ n, TraceMma.Ref p L g d n := by
  obtain ⟨k0, -, h⟩ := minv hp hX hub hS hg hr k _ hk hσ
  obtain ⟨h1, h2, h3⟩ := h hrb
  exact ⟨h1, h3, _, h2⟩

end MmaFits

/-! ## The barrier-2 classes of a state -/

section Cls
open Time

/-- The CTA's tile flag of thread `g`. -/
abbrev tf (p : Params) (L : Launch) (g : Nat) : Bool := (Thread.tileMap p L (g / L.block)).isSome

/-- The barrier-2 events of thread `g` before its event `k`. -/
abbrev b2c (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP (Execution.isBarId 2)

/-- **The barrier-2 class of a state at time `t`**: before the first barrier-2 event (at most
the first site), between the two (two below the end's site), at the end's barrier-2 site (its
event is the barrier-2 event), or past it. -/
@[expose] def Cls (p : Params) (L : Launch) (X : Execution) (g k t : Nat) : Prop :=
  (b2c X g k = 0 ∧ t ≤ scanBase + 3) ∨
  (b2c X g k = 1 ∧ t + 2 ≤ endT p (tf p L g) 4 ∧
    ∀ e, X.get (g, k) = some e → Execution.isBarId 2 e = false) ∨
  (b2c X g k = 1 ∧ t = endT p (tf p L g) 4 ∧
    ∀ e, X.get (g, k) = some e → Execution.isBarId 2 e = true) ∨
  (b2c X g k = 2 ∧ endT p (tf p L g) 6 ≤ t ∧
    ∀ e, X.get (g, k) = some e → Execution.isBarId 2 e = false)

private theorem passTime_le' (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

private theorem endT_ge' (p : Params) (T : Bool) (o : Nat) :
    primeBase p + 1000 + o ≤ endT p T o := by
  unfold endT doneBase endBase tailBase clk pipeBase
  split <;> omega

private theorem mid_first (p : Params) (T : Bool) {n : Nat} (hn : n ≤ 7 * p.batch + 20)
    (co : Bool) : passTime scanBase n co + 2 ≤ endT p T 4 := by
  have := passTime_le' scanBase n co
  have := endT_ge' p T 4
  unfold primeBase cmax at this
  omega

private theorem mid_late (p : Params) {n : Nat} (hn : n ≤ 14 * p.batch + 32) (co : Bool) :
    passTime (endBase p) n co + 2 ≤ endT p true 4 := by
  have := passTime_le' (endBase p) n co
  unfold endT doneBase cmax
  simp only [↓reduceIte]
  omega

private theorem tail_le_end (p : Params) : tailBase p + span ≤ endT p true 4 := by
  unfold endT doneBase endBase; simp only [↓reduceIte]; omega

private theorem mid_slot (p : Params) {a o : Nat} (ho : o < span) :
    clk p (slotOf p a) o + 2 ≤ endT p true 4 := by
  have := clk_lt_tail (p := p) (a := a) ho
  have := tail_le_end p
  unfold span at this
  omega

private theorem mid_prime (p : Params) (T : Bool) {o : Nat} (ho : o ≤ 1000) :
    primeBase p + o + 2 ≤ endT p T 4 := by
  have := endT_ge' p T 4; omega

private theorem cta_lt' {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  have hth : g < L.grid * L.block := hg
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)

end Cls


/-! ### Barrier-2 events by site -/

section Bar2Ev

private theorem sm_bar2 {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hE : Softmax.Control.Ev p L g d e) (hw : Thread.warp L g < 8)
    (hb : Execution.isBarId 2 e = true) : d.site = .bar1 ∨ ∃ l, d.site = .barEnd l := by
  have hnb : (Softmax.nbW L g).toNat ≠ 2 := by
    rw [TraceSoft.nbW_eq hw]; unfold Iface.statId; omega
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true, beq_iff_eq] at hb
  subst hb
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb] at hE <;> (try split at hE) <;> simp at hE
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact absurd hE.1.symm hnb

private theorem cr_bar2 {g : Nat} {d : Correction.Control.D} {e : Event}
    (hE : Correction.Control.Ev p L g d e) (h8 : 8 ≤ Thread.warp L g)
    (h12 : Thread.warp L g < 12)
    (hb : Execution.isBarId 2 e = true) : d.site = .bar1 ∨ ∃ l, d.site = .barEnd l := by
  have hnb : ∀ x, (Correction.nbW L g x).toNat ≠ 2 := fun x => by
    rw [TraceCorr.nbW_toNat h8 h12]; unfold Iface.statId; omega
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true, beq_iff_eq] at hb
  subst hb
  rcases d with ⟨site, v, k⟩
  cases site <;> simp only [Correction.Control.Ev, Correction.Ev,
    Correction.Control.D.scheduler, Correction.rdOrUb] at hE <;> simp at hE
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact absurd hE.1.symm (hnb _)

end Bar2Ev

/-! ### Softmax -/

section SmCls
open Time

private theorem sm_T2 {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct}
    (h : TraceSoft.Led z ldr d c) :
    (c.T2 = 0 ∧ (d.site = .setmax ∨ d.site = .bar1)) ∨
    (c.T2 = 1 ∧ (∀ l, d.site ≠ .exit l) ∧ d.site ≠ .setmax ∧ d.site ≠ .bar1) ∨
    (c.T2 = 2 ∧ ∃ l, d.site = .exit l) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site
  case word sk | down sk | total sk | up sk _ | vote sk | pre sk | tiles sk | wend sk =>
    cases sk <;> simp only [TraceSoft.Led, TraceSoft.Zero, TraceSoft.Fin'] at h <;>
      simp_all
  all_goals simp only [TraceSoft.Led] at h
  all_goals first
    | (obtain ⟨u, hR, -⟩ := h; have h2 := hR.2.2.2.2.2.2.1; simp_all)
    | (obtain ⟨-, u, hR, -⟩ := h; have h2 := hR.2.2.2.2.2.2.1; simp_all)
    | (obtain ⟨n, hR⟩ := h; have h2 := hR.2.2.2.2.2.2.1; simp_all)
    | simp_all

private theorem sm_late (s : Softmax.Site) : Out.late (TraceSoft.siteE s) = Sm.late s := by
  cases s <;> rfl

private theorem sm_place {st : Nat} {s : Softmax.Site} {b : Nat} {past : Bool} {o : Nat}
    (hst : st ≤ 1) (h : Sm.place st s = some (b, past, o)) :
    TraceSoft.siteE s = .ready 0 ∧ b + o ≤ 2500 := by
  cases s <;> simp only [Sm.place, reduceCtorEq] at h <;> (try split_ifs at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -, rfl⟩ := h <;>
    refine ⟨rfl, ?_⟩ <;> (try simp only [bandS, bandP]) <;> omega

private theorem sm_pre {s : Softmax.Site} {o : Nat} (h : Sm.pre s = some o) :
    Out.tail (TraceSoft.siteE s) = true ∧ o ≤ 3 := by
  cases s <;> simp only [Sm.pre, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    exact ⟨rfl, by omega⟩

private theorem sm_end {s : Softmax.Site} {l : Bool} {o : Nat} (h : Sm.endOff s = some (l, o)) :
    TraceSoft.siteE s = .exit l ∧ ((s = .wend l ∧ o = 2) ∨ s = .barEnd l ∨ s = .exit l) := by
  cases s <;> simp only [Sm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [TraceSoft.siteE]

private theorem sm_ballots (s : Softmax.Site) : Sm.ballots s ≤ 1 := by
  unfold Sm.ballots; split <;> omega

private theorem sm_subOff (d : Softmax.Control.D) : Sm.subOff d ≤ 1 := by
  unfold Sm.subOff; split <;> omega

/-- **The barrier-2 class of a softmax state.** -/
theorem sm_cls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S) {g k : Nat}
    (hg : g < L.threads) (h8 : Thread.warp L g < 8) (hk : k ≤ (X.tr g).length)
    {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hrb : RecvBefore L X S g k) : Cls p L X g k (Sm.time p L g d (cnt X g k)) := by
  have hr : Role.ofWarp (Thread.warp L g) = .softmax := by simp [Role.ofWarp, h8]
  have hno : TraceSoft.NoUb X g k := fun _ _ _ he => noUb_get hub he
  have hL := TraceSoft.ledger hp hX hg h8 hk hσ hno
  have hT : (TraceSoft.ctOf L X g k).T2 = b2c X g k := rfl
  have hF := smFits hp hX hub hS hg hr k d hk hσ hrb
  have hns : cnt X g k Execution.isShfl = shc X g k := rfl
  have hle := fits_le hp hF
  have hsite : (TraceSoft.toE d).site = TraceSoft.siteE d.site := rfl
  rcases sm_T2 hL with ⟨h0, hs⟩ | ⟨h1, hne, hn0, hn1⟩ | ⟨h2, l, hs⟩
  · left
    refine ⟨hT ▸ h0, ?_⟩
    rcases hs with hs | hs <;> simp [Sm.time, Sm.place, Sm.pre, Sm.endOff, hs]
  · rw [hT] at h1
    by_cases hb : ∃ l, d.site = .barEnd l
    · obtain ⟨l, hs⟩ := hb
      have hl := fits_exit_tile hp hg hF (by rw [hsite, hs]; rfl)
      right; right; left
      refine ⟨h1, ?_, fun e he => ?_⟩
      · simp [Sm.time, Sm.place, Sm.pre, Sm.endOff, hs, hl]
      · have hev := (TraceSoft.ev_at hp hX hg he (noUb_get hub he) hσ).1
        obtain ⟨pc, kd⟩ := e
        simp only [Softmax.Control.Ev, hs] at hev
        rcases hev with h | ⟨f, h⟩
        · subst h; rfl
        · exact absurd h (noUb_get hub he f)
    have hnb : ∀ e, X.get (g, k) = some e → Execution.isBarId 2 e = false := fun e he => by
      cases hbe : Execution.isBarId 2 e
      · rfl
      rcases sm_bar2 (TraceSoft.ev_at hp hX hg he (noUb_get hub he) hσ).1 h8 hbe with h | ⟨l, h⟩
      · exact absurd h hn1
      · exact absurd ⟨l, h⟩ hb
    right; left
    refine ⟨h1, ?_, hnb⟩
    unfold Sm.time
    split
    · rename_i b past o hpl
      obtain ⟨he, hbo⟩ := sm_place (by unfold Sm.stage; split <;> omega) hpl
      have ht := fits_tail hp hg hF (by rw [hsite, he]; rfl)
      rw [show tf p L g = true from ht]
      exact mid_slot p (by have := sm_subOff d; unfold span; omega)
    · split
      · rename_i o hpr
        obtain ⟨ht, ho⟩ := sm_pre hpr
        exact mid_prime p _ (by omega)
      · split
        · rename_i l o hend
          obtain ⟨he, h⟩ := sm_end hend
          have hl := fits_exit_tile hp hg hF (by rw [hsite, he])
          rcases h with ⟨-, rfl⟩ | h | h
          · rw [show tf p L g = l from hl.symm]; unfold endT; split <;> omega
          · exact absurd ⟨l, h⟩ hb
          · exact absurd h (hne l)
        · simp only [hn0, hn1, ↓reduceIte]
          have hbal := sm_ballots d.site
          cases hlt : Sm.late d.site
          · have hb' := fits_early hp hF (by rw [hsite, sm_late, hlt])
            exact mid_first p _ (by rw [hns]; omega) _
          · have ht := fits_late_tile hp hg hF (by rw [hsite, sm_late, hlt])
            rw [show tf p L g = true from ht]
            exact mid_late p (by rw [hns]; omega) _
  · rw [hT] at h2
    right; right; right
    have hl := fits_exit_tile hp hg hF (by rw [hsite, hs]; rfl)
    refine ⟨h2, by simp [Sm.time, Sm.place, Sm.pre, Sm.endOff, hs, hl], fun e he => ?_⟩
    cases hbe : Execution.isBarId 2 e
    · rfl
    rcases sm_bar2 (TraceSoft.ev_at hp hX hg he (noUb_get hub he) hσ).1 h8 hbe with h | ⟨l', h⟩ <;>
      rw [hs] at h <;> cases h

end SmCls

/-! ### Correction -/

section CrCls
open Time

/-- The barrier-2 count of a correction site. -/
private def crB2 : Correction.Site → Nat
  | .setmax | .bar1 => 0
  | .exit _ => 2
  | _ => 1

private theorem cr_b2 (s : Correction.Site) (r : Nat) : TraceCorr.cnt s r .b2 = crB2 s := by
  cases s
  all_goals first
    | rfl
    | (rename_i a; cases a <;> rfl)
    | (rename_i a; obtain ⟨_ | _ | _, ha⟩ := a <;> first | omega | rfl)
    | (rename_i a b; obtain ⟨_ | _ | _, ha⟩ := a <;> obtain ⟨_ | _ | _, hb⟩ := b <;>
        first | omega | rfl)
    | (rename_i a b c; obtain ⟨_ | _ | _, ha⟩ := a <;> first | omega | rfl)

private theorem cr_late (s : Correction.Site) : Out.late (Corr.siteE s) = Cr.late s := by
  cases s <;> rfl

private theorem cr_part {s : Correction.Site} {x : Fin 2 × Bool} (h : Cr.part s = some x) :
    Corr.siteE s = .ready 0 := by
  cases s <;> simp only [Cr.part, reduceCtorEq] at h <;> rfl

private theorem cr_end {s : Correction.Site} {l : Bool} {o : Nat}
    (h : Cr.endOff s = some (l, o)) :
    Corr.siteE s = .exit l ∧ ((s = .wend l ∧ o = 2) ∨ s = .barEnd l ∨ s = .exit l) := by
  cases s <;> simp only [Cr.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [Corr.siteE]

private theorem cr_ballots (s : Correction.Site) : Cr.ballots s ≤ 1 := by
  unfold Cr.ballots; split <;> omega

/-- **The barrier-2 class of a correction state.** -/
theorem cr_cls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hS : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L)) {g k : Nat}
    (hg : g < L.threads) (h8 : 8 ≤ Thread.warp L g) (h12 : Thread.warp L g < 12)
    (hk : k ≤ (X.tr g).length) {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    (hrb : RecvBefore L X S g k) : Cls p L X g k (Cr.time p L g d (cnt X g k)) := by
  have hr : Role.ofWarp (Thread.warp L g) = .correction := by
    simp [Role.ofWarp, show ¬ Thread.warp L g < 8 by omega, h12]
  have hcw : Iface.IsCorr L g := by
    unfold Iface.IsCorr Iface.warp; unfold Thread.warp at h8 h12; omega
  obtain ⟨-, r, hrc⟩ :=
    TraceCorr.ledgerU hp hX hg hcw k d hk hσ fun _ _ _ he => noUb_get hub he
  have hT : b2c X g k = crB2 d.site := (hrc .b2).trans (cr_b2 _ _)
  have hns : cnt X g k Execution.isShfl = shc X g k := rfl
  have hsite : (Corr.toE d).site = Corr.siteE d.site := rfl
  by_cases h0 : d.site = .setmax ∨ d.site = .bar1
  · left
    refine ⟨by rw [hT]; rcases h0 with h | h <;> rw [h] <;> rfl, ?_⟩
    rcases h0 with hs | hs <;> simp [Cr.time, Cr.part, Cr.endOff, hs]
  have hn0 : d.site ≠ .setmax := fun h => h0 (.inl h)
  have hn1 : d.site ≠ .bar1 := fun h => h0 (.inr h)
  obtain ⟨r', nv', hF, -⟩ :=
    (corrFits hp hX hub hS hg hr k d hk hσ).2 hrb (.inr hn0)
  have hle := fits_le hp hF
  by_cases hx : ∃ l, d.site = .exit l
  · obtain ⟨l, hs⟩ := hx
    have hl := fits_exit_tile hp hg hF (by rw [hsite, hs]; rfl)
    right; right; right
    refine ⟨by rw [hT, hs]; rfl, by simp [Cr.time, Cr.part, Cr.endOff, hs, hl], fun e he => ?_⟩
    cases hbe : Execution.isBarId 2 e
    · rfl
    have hu := noUb_get hub he
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hu hσ
    rcases cr_bar2 (Correction.Control.shape hp hat hinv hc hf hu) h8 h12 hbe with h | ⟨l', h⟩ <;>
      rw [hs] at h <;> cases h
  have h1 : b2c X g k = 1 := by
    rw [hT]
    cases hs : d.site <;> first | rfl | exact absurd hs hn0 | exact absurd hs hn1 |
      exact absurd ⟨_, hs⟩ hx
  by_cases hb : ∃ l, d.site = .barEnd l
  · obtain ⟨l, hs⟩ := hb
    have hl := fits_exit_tile hp hg hF (by rw [hsite, hs]; rfl)
    right; right; left
    refine ⟨h1, ?_, fun e he => ?_⟩
    · simp [Cr.time, Cr.part, Cr.endOff, hs, hl]
    · have hu := noUb_get hub he
      obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hu hσ
      have hev := Correction.Control.shape hp hat hinv hc hf hu
      obtain ⟨pc, kd⟩ := e
      simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler,
        hs] at hev
      rcases hev with h | ⟨f, h⟩
      · subst h; rfl
      · exact absurd h (hu f)
  have hnb : ∀ e, X.get (g, k) = some e → Execution.isBarId 2 e = false := fun e he => by
    cases hbe : Execution.isBarId 2 e
    · rfl
    have hu := noUb_get hub he
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hu hσ
    rcases cr_bar2 (Correction.Control.shape hp hat hinv hc hf hu) h8 h12 hbe with h | ⟨l, h⟩
    · exact absurd h hn1
    · exact absurd ⟨l, h⟩ hb
  right; left
  refine ⟨h1, ?_, hnb⟩
  unfold Cr.time
  split
  · rename_i st past hpt
    have ht := fits_tail hp hg hF (by rw [hsite, cr_part hpt]; rfl)
    rw [show tf p L g = true from ht]
    have := lagR_corr_off d.site
    have := st.isLt
    exact mid_slot p (by simp only [span, bandC]; omega)
  · split
    · rename_i l o hend
      obtain ⟨he, h⟩ := cr_end hend
      have hl := fits_exit_tile hp hg hF (by rw [hsite, he])
      rcases h with ⟨-, rfl⟩ | h | h
      · rw [show tf p L g = l from hl.symm]; unfold endT; split <;> omega
      · exact absurd ⟨l, h⟩ hb
      · exact absurd ⟨l, h⟩ hx
    · simp only [hn0, hn1, ↓reduceIte]
      have hbal := cr_ballots d.site
      cases hlt : Cr.late d.site
      · have hb' := fits_early hp hF (by rw [hsite, cr_late, hlt])
        exact mid_first p _ (by rw [hns]; omega) _
      · have ht := fits_late_tile hp hg hF (by rw [hsite, cr_late, hlt])
        rw [show tf p L g = true from ht]
        exact mid_late p (by rw [hns]; omega) _

end CrCls

/-! ### The MMA warp -/

section MmCls
open Time TraceScanMma

private theorem mm_late (s : Mma.Site) : Out.late (piS s) = s.late := by
  cases s <;> simp [Out.late, Mma.Site.late, piS, scanLate_eq]

private theorem pipe_ord {s : Mma.Site} (h : s.pipe = true) : s.ord < 86 := by
  cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at h <;>
    simp only [Mma.Site.ord]
  all_goals first | (rename_i a; revert a; decide) | (rename_i a b; revert a b; decide)

private theorem clk_mid (p : Params) {s o : Nat} (hs : s ≤ bmax p) (ho : o < span) :
    clk p s o + 2 ≤ endT p true 4 := by
  have h1 : clk p s o < tailBase p := clk_lt_of_slot (Nat.lt_succ_of_le hs) ho
  have := tail_le_end p
  omega

private theorem mm_ballots (s : Mma.Site) : Mm.ballots s ≤ 1 := by
  unfold Mm.ballots; split <;> omega

/-- **The barrier-2 class of an MMA state.** -/
theorem mm_cls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S) {g k : Nat}
    (hg : g < L.threads) (h12 : Thread.warp L g = 12) (hk : k ≤ (X.tr g).length) {d : Mma.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hrb : RecvBefore L X S g k) : Cls p L X g k (Mm.time p d (cnt X g k)) := by
  have hr : Role.ofWarp (Thread.warp L g) = .mma := by simp [Role.ofWarp, h12]
  have hH := TraceMma.hist hp hX hg k _ hk hσ fun _ _ _ he => noUb_get hub he
  have hbN : b2c X g k = TraceMma.barN d.site := hH.1
  obtain ⟨hMF, hps, n, hJ⟩ := mmaFits hp hX hub hS hg hr hk hσ hrb
  have hns : cnt X g k Execution.isShfl = shc X g k := rfl
  by_cases h1 : d.site = .bar1
  · left
    refine ⟨by rw [hbN, h1]; rfl, ?_⟩
    simp [Mm.time, Mm.endOff, h1, Mma.Site.pipe]
  have hea : d.site.early = true → d.site = .ldAlloc ∨ d.site = .bcast := fun h => by
    rcases early_of h with h' | h' | h'
    · exact absurd h' h1
    · exact .inl h'
    · exact .inr h'
  -- the reference values of a non-early state
  have hFe : d.site.early = false → ∃ ns', shc X g k = ns' + off p L g d ∧
      Fits p L g (pi d) ns' (vtc X g k) ∧
      (d.site.pipe = true → d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc)) := fun he =>
    mfits_elim he hMF
  by_cases hx : ∃ l, d.site = .dealloc l ∨ d.site = .exit l
  · obtain ⟨l, hs⟩ := hx
    have he : d.site.early = false := by rcases hs with h | h <;> rw [h] <;> rfl
    obtain ⟨ns', -, hF, -⟩ := hFe he
    have hl := fits_exit_tile hp hg hF (l := l)
      (by rw [pi_site]; rcases hs with h | h <;> rw [h] <;> rfl)
    right; right; right
    refine ⟨by rw [hbN]; rcases hs with h | h <;> rw [h] <;> rfl, ?_, fun e he => ?_⟩
    · rcases hs with h | h
      · simp [Mm.time, Mm.endOff, h, Mma.Site.pipe, hl]
      · simp only [Mm.time, Mm.endOff, h, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte, hl]
        unfold endT; split <;> omega
    · have hu := noUb_get hub he
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hu hσ
      rw [TraceMma.ev_bar (Mma.shape hp hat hc hf) hu]
      rcases hs with h | h <;> rw [h] <;> rfl
  have hb1 : b2c X g k = 1 := by
    rw [hbN]
    cases hs : d.site
    case bar1 => exact absurd hs h1
    case dealloc l => exact absurd ⟨l, .inl hs⟩ hx
    case exit l => exact absurd ⟨l, .inr hs⟩ hx
    all_goals rfl
  by_cases hb : ∃ l, d.site = .bar2 l
  · obtain ⟨l, hs⟩ := hb
    obtain ⟨ns', -, hF, -⟩ := hFe (by rw [hs]; rfl)
    have hl := fits_exit_tile hp hg hF (l := l) (by rw [pi_site, hs]; rfl)
    right; right; left
    refine ⟨hb1, ?_, fun e he => ?_⟩
    · simp [Mm.time, Mm.endOff, hs, Mma.Site.pipe, hl]
    · have hu := noUb_get hub he
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hu hσ
      rw [TraceMma.ev_bar (Mma.shape hp hat hc hf) hu, hs]
      rfl
  have hnb : ∀ e, X.get (g, k) = some e → Execution.isBarId 2 e = false := fun e he => by
    have hu := noUb_get hub he
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Thread.fires hp hX he hu hσ
    rw [TraceMma.ev_bar (Mma.shape hp hat hc hf) hu]
    cases hs : d.site
    case bar1 => exact absurd hs h1
    case bar2 l => exact absurd ⟨l, hs⟩ hb
    all_goals rfl
  right; left
  refine ⟨hb1, ?_, hnb⟩
  unfold Mm.time
  split
  · rename_i hpipe
    obtain ⟨ns', -, hF, hu⟩ := hFe (pipe_early hpipe).1
    have hs0 : piS d.site = .ready 0 := piS_pipe hpipe
    have ht := fits_tail hp hg hF (by rw [pi_site, hs0]; rfl)
    rw [show tf p L g = true from ht]
    obtain ⟨t, hT⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨hBl, -⟩ := blocks_eq hp hF hs0 (hu hpipe)
    have hB' : Mma.Bs p L g d.v = (t.n : Int) := by
      rw [← mma_blocks hp hg hT]; simp only [Mma.Bs, mmaBlocks, hBl]
    have htn := tile_n_le_bmax hT
    have htp := tile_n_pos hp hT
    obtain ⟨r, w, ⟨hQ, -⟩, -⟩ := hJ
    have hq := pipe_ord hpipe
    by_cases h20 : d.site.ord < 20
    · rw [Mm.pipeT_pre p h20]
      exact clk_mid p (by omega) (by unfold span; omega)
    · have hr' := Mm.round_eq (by omega) hq hQ.ps
      rw [hr', Mm.pipeT_round p (by omega)]
      have hrb' : r + 1 ≤ bmax p := by
        by_cases h60 : d.site.ord < 60
        · have := (hQ.loop ⟨by omega, h60⟩).1; rw [hB'] at this; omega
        · rcases hQ.tail ⟨by omega, by omega⟩ with h | ⟨h, -⟩
          · rw [hB'] at h; omega
          · omega
      exact clk_mid p hrb' (by unfold span; omega)
  · rename_i hpipe
    split
    · rename_i l o hend
      have hs : d.site = .relinq l ∧ o = 0 := by
        cases hs : d.site <;> simp only [Mm.endOff, hs, reduceCtorEq, Option.some.injEq,
          Prod.mk.injEq] at hend
        · exact ⟨by rw [hend.1], hend.2.symm⟩
        · exact absurd ⟨_, hs⟩ hb
        · exact absurd ⟨_, .inl hs⟩ hx
        · exact absurd ⟨_, .inr hs⟩ hx
      obtain ⟨hs, rfl⟩ := hs
      obtain ⟨ns', -, hF, -⟩ := hFe (by rw [hs]; rfl)
      have hl := fits_exit_tile hp hg hF (l := l) (by rw [pi_site, hs]; rfl)
      rw [show tf p L g = l from hl.symm]
      unfold endT; split <;> omega
    · have hbal := mm_ballots d.site
      cases he : d.site.early
      · obtain ⟨ns', hsh, hF, -⟩ := hFe he
        have hle := fits_le hp hF
        cases hlt : d.site.late
        · have hb' := fits_early hp hF (by rw [pi_site, mm_late, hlt])
          have hoff : off p L g d = 1 := by
            simp [off, hlt, hpipe]
          refine mid_first p _ ?_ _
          unfold Mm.scans; rw [hns]; omega
        · have ht := fits_late_tile hp hg hF (by rw [pi_site, mm_late, hlt])
          rw [show tf p L g = true from ht]
          have hoff : off p L g d = 1 + pipeLen p L g := by
            simp only [off, hlt, ↓reduceIte]
          have hp' := hps hlt
          refine mid_late p ?_ _
          unfold Mm.scans; rw [hns, hp']; omega
      · have hs3 : shc X g k = 3 := by
          simp only [MFits, he, ↓reduceIte] at hMF; exact hMF.1
        have hlt : d.site.late = false := by
          rcases hea he with h | h <;> rw [h] <;> rfl
        simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        refine mid_first p _ ?_ _
        unfold Mm.scans; rw [hns]; omega

end MmCls

/-! ## Barrier 2's late case -/

section Bar2
open Time PTX.V5.Progress

/-- **The barrier-2 class of every followed state of warps 0 to 12.** -/
theorem cls_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {g k : Nat} (hg : g < L.threads) (hw : Thread.warp L g < 13) (hk : k ≤ (X.tr g).length)
    {σ : (Thread.ctl p L g).D} (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some σ)) :
    Cls p L X g k (time p L g (σ, cnt X g k)) := by
  rcases σ with s | ⟨i, d⟩
  · left
    refine ⟨Thread.countP_zero _ fun j hj e he =>
      (TraceMma.start_quiet hp hX hg (Thread.inl_le (R := Thread.roleCtl p L) hσ hj.le) he).1,
      ?_⟩
    have := startTime_le hσ
    show startTime s ≤ _
    unfold scanBase; omega
  have hi := Thread.no_stub hp hX hg hσ
  by_cases h8 : Thread.warp L g < 8
  · have : i = .softmax := by rw [hi]; simp [Role.ofWarp, h8]
    subst this
    exact sm_cls hp hX hub hSs hg h8 hk hσ (hrb g hg k)
  by_cases h12 : Thread.warp L g < 12
  · have : i = .correction := by rw [hi]; simp [Role.ofWarp, h8, h12]
    subst this
    exact cr_cls hp hX hub hSc hg (by omega) h12 hk hσ (hrb g hg k)
  have hw12 : Thread.warp L g = 12 := by omega
  have : i = .mma := by rw [hi, hw12]; rfl
  subst this
  rcases d with s | ⟨u, d⟩
  · left
    have hH := TraceMma.hist hp hX hg k _ hk hσ fun _ _ _ he => noUb_get hub he
    refine ⟨hH.1, ?_⟩
    show Mm.startT s ≤ _
    cases s <;> simp only [Mm.startT] <;> omega
  · exact mm_cls hp hX hub hSm hg hw12 hk hσ (hrb g hg k)

private theorem endT_lt (p : Params) (T : Bool) : scanBase + 4 < endT p T 4 := by
  have := endT_ge' p T 4; unfold primeBase scanBase at *; omega

/-- **Barrier 2's late case** (`Time.Bar2Late`): a waiter at its second barrier-2 event is at
or past the end's barrier-2 site of its CTA (the tile flag agrees across the roles), and a
participant with at most one barrier-2 event is at most at it and has not exited. -/
theorem bar2Late (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hSm : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    Bar2Late p L X := by
  intro g pc cnt hub hg hpd hnr hlen hlast hprior y hy hyG hc
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  set Y := g / L.block * L.block + y with hYdef
  have hy13 : y / 32 < 13 := by
    simpa [Iface.barGroup, Iface.barTmem, Iface.barStart] using hyG
  have hwY : Thread.warp L Y < 13 := by unfold Thread.warp; rw [hmod]; exact hy13
  have htf : tf p L Y = tf p L g := by simp only [tf, hdiv]
  have hcls := fun {h k : Nat} {σ : (Thread.ctl p L h).D} (hh : h < L.threads)
    (hwh : Thread.warp L h < 13) (hk : k ≤ (X.tr h).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X h k = some (some σ)) =>
    cls_at hp hX hub hSs hSc hSm hrb hh hwh hk hσ
  -- the waiter
  have hK := hlast
  unfold Execution.IsBarrier at hK
  obtain ⟨σK, hσK⟩ := Thread.followed hp hX ht hK (fun f h => by cases h)
  have hwg : Thread.warp L g < 13 := hf.sched.bar_warp hg hK
  have hbK : Execution.isBarId 2 ⟨pc, .bar Iface.barTmem cnt .sync⟩ = true := rfl
  have hp1 : 1 ≤ b2c X g ((X.tr g).length - 1) := hprior
  have hs := Thread.countP_succ (X := X) hK (Execution.isBarId 2)
  rw [Nat.sub_add_cancel hlen] at hs
  have hcK := hcls hg hwg (Nat.sub_le _ _) hσK
  have hone : b2c X g ((X.tr g).length - 1) = 1 := by
    rcases hcK with ⟨h0, -⟩ | ⟨-, -, hn⟩ | ⟨h1, -⟩ | ⟨-, -, hn⟩
    · omega
    · rw [hn _ hK] at hbK; cases hbK
    · exact h1
    · rw [hn _ hK] at hbK; cases hbK
  have hW : endT p (tf p L g) 4 + 1 ≤ threadTime (timed p L) X g := by
    rcases hσ' : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length with _ | _ | σ'
    · rw [threadTime_stop hσK hσ']
      rcases hcK with ⟨h0, -⟩ | ⟨-, -, hn⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · omega
      · rw [hn _ hK] at hbK; cases hbK
      · omega
      · have : endT p (tf p L g) 4 ≤ endT p (tf p L g) 6 := by unfold endT; split <;> omega
        omega
    · exact (ht g _ hpd.1 hσ').elim
    · rw [threadTime_of hσ']
      have h2 : b2c X g (X.tr g).length = 2 := by
        simp only [b2c] at hone ⊢; rw [hs, hone]; rfl
      rcases hcls hg hwg le_rfl hσ' with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h, -⟩
      · omega
      · omega
      · omega
      · have : endT p (tf p L g) 4 + 1 ≤ endT p (tf p L g) 6 := by
          unfold endT; split <;> omega
        omega
  -- the participant
  have hcY : b2c X Y (X.tr Y).length ≤ 1 := by
    have : (X.tr Y).countP (Execution.isBarId 2) ≤ 1 := by
      have h := hc; simp only [b2c] at hone; exact h.trans hone.le
    simpa [b2c] using this
  refine ⟨fun k pc' hk => ?_, ?_⟩
  · have h2 := hf.sched.bar_exit hY hwY hk
    have hle : Iface.bars X Y k Iface.barTmem ≤ b2c X Y (X.tr Y).length := by
      simp only [b2c, List.take_length]; exact (List.take_sublist _ _).countP_le
    omega
  have hlt := endT_lt p (tf p L g)
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
  · rw [htt]
    rcases hcls hY hwY le_rfl hσ with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h2, -⟩
    · omega
    · rw [htf] at h; omega
    · rw [htf] at h; omega
    · omega
  · rw [htt]
    have hl0 : 0 < (X.tr Y).length := by
      rcases Nat.eq_zero_or_pos (X.tr Y).length with h | h
      · rw [h] at hσ hnone; rw [hσ] at hnone; cases hnone
      · exact h
    obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := Y) (show (X.tr Y).length - 1 < _ by omega)
    have hsY := Thread.countP_succ (X := X) he (Execution.isBarId 2)
    rw [Nat.sub_add_cancel hl0] at hsY
    have hle : b2c X Y ((X.tr Y).length - 1) ≤ b2c X Y (X.tr Y).length := by
      simp only [b2c]; rw [hsY]; omega
    rcases hcls hY hwY (Nat.sub_le _ _) hσ with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨h1, -, hn⟩ | ⟨h2, -⟩
    · omega
    · rw [htf] at h; omega
    · have := hn e he
      simp only [b2c] at h1 hcY
      rw [hsY, h1, this] at hcY
      simp at hcY
    · omega
  · omega

end Bar2

end Bar2All

/-! ## The O-full lag (`Iface.MbarLag … (.oFull st)`) -/

section OFullAll
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## The correction lane's CTA-barrier events -/

section CorrBars
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (statId barTmem isBarEv)

/-- The correction lane's barrier-event classes: barrier 2 and its two statistics barriers. -/
private abbrev bOne (e : Event) (f : Event → Bool) : Nat := if f e then 1 else 0

private abbrev barSum (L : Launch) (g : Nat) (e : Event) : Nat :=
  bOne e (Execution.isBarId barTmem) +
    bOne e (Execution.isBarId (statId 0 (Iface.warp L g - 8))) +
    bOne e (Execution.isBarId (statId 1 (Iface.warp L g - 8)))

/-- A correction event is a CTA-barrier event iff it is one of barrier 2 and the two
statistics barriers, and then of exactly one. -/
private theorem corr_bar_ev {g : Nat} (hw : Iface.IsCorr L g)
    {d : Correction.Control.D} {e : Event} (hev : Correction.Control.Ev p L g d e) :
    bOne e isBarEv = barSum L g e := by
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id cnt md =>
    have h1 := hw.1; have h2 := hw.2
    rcases TraceCorr.bar_site hev with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp [bOne, barSum, Execution.isBarId, isBarEv, statId, barTmem]; omega
    · simp [bOne, barSum, Execution.isBarId, isBarEv, statId, barTmem]; omega
    · rw [TraceCorr.nbW_toNat h1 h2]
      rcases TraceCorr.fin2 (Correction.barK d.site) with h | h <;> rw [h]
      · simp [bOne, barSum, Execution.isBarId, isBarEv, statId, barTmem]; omega
      · simp [bOne, barSum, Execution.isBarId, isBarEv, statId, barTmem]
  all_goals simp [bOne, barSum, Execution.isBarId, isBarEv]

private theorem countP_sum (l : List Event) (f : Event → Bool) (g1 g2 g3 : Event → Bool)
    (h : ∀ e ∈ l, bOne e f = bOne e g1 + bOne e g2 + bOne e g3) :
    l.countP f = l.countP g1 + l.countP g2 + l.countP g3 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have ha := h a (by simp)
    have := ih fun e he => h e (by simp [he])
    simp only [bOne] at ha
    omega

/-- **The CTA-barrier events of a correction lane** past its entry: the startup's one, and its
barrier-2 and statistics-barrier events. -/
theorem corr_bars (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (hw : Iface.IsCorr L g) :
    ∀ k (d : Correction.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      (k < (X.tr g).length ∨ d.site ≠ .setmax) →
      ((X.tr g).take k).countP isBarEv = 1 +
        ((X.tr g).take k).countP (Execution.isBarId barTmem) +
        ((X.tr g).take k).countP (Execution.isBarId (statId 0 (Iface.warp L g - 8))) +
        ((X.tr g).take k).countP (Execution.isBarId (statId 1 (Iface.warp L g - 8))) := by
  have step : ∀ k (d : Correction.Control.D) (e : Event),
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)) →
      X.get (g, k) = some e → bOne e isBarEv = barSum L g e := by
    intro k d e hσ he
    have hu : ∀ f, e.kind ≠ .ub f := fun f h => by
      obtain ⟨pc, kd⟩ := e; simp only at h; subst h; exact hub ⟨(g, k), pc, f, he⟩
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hu hσ
    exact corr_bar_ev hw (Correction.Control.shape hp hat hinv hc hf hu)
  refine Thread.lift (R := Thread.roleCtl p L) (i := .correction)
    (fun d k => (k < (X.tr g).length ∨ d.site ≠ .setmax) →
      ((X.tr g).take k).countP isBarEv = 1 +
        ((X.tr g).take k).countP (Execution.isBarId barTmem) +
        ((X.tr g).take k).countP (Execution.isBarId (statId 0 (Iface.warp L g - 8))) +
        ((X.tr g).take k).countP (Execution.isBarId (statId 1 (Iface.warp L g - 8)))) ?_ ?_
  · intro k s e hσ he h1 hlt
    have hlt : k + 1 < (X.tr g).length := by
      rcases hlt with h | h
      · exact h
      · exact absurd rfl h
    have hb := Corr.entry_bars hp hX hg hσ h1 hlt
    have z : ∀ id, 3 ≤ id ∨ id = 2 →
        ((X.tr g).take (k + 1)).countP (Execution.isBarId id) = 0 := by
      intro id hid
      refine TraceStart.start_countP hp hX hg hσ _ (fun j e' _ hk => ?_) (fun e' x hx => ?_)
      · rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e' <;> simp only at h <;> subst h <;>
          simp [Execution.isBarId, Iface.barStart]; omega
      · obtain ⟨pc, kd⟩ := e'; simp only at hx; subst hx; rfl
    simp only [Corr.bcnt] at hb
    rw [hb, z barTmem (.inr rfl), z _ (.inl (by unfold statId; omega)),
      z _ (.inl (by unfold statId; omega))]
  · intro k d e d' hσ hP he _ _
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have h0 := hP (.inl hk)
    have hs := step k d e hσ he
    rw [Thread.take_succ he]
    simp only [List.countP_append, List.countP_singleton]
    simp only [bOne, barSum] at hs
    split_ifs at hs ⊢ <;> omega

end CorrBars

/-! ## The O-full objects: the correction lanes' poll -/

section OFullPoll
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (statId barTmem isBarEv)
open PTX.Kernels.TmlFa4Fwd.Proof.Time

/-- A correction lane's poll of an O-full object is at its final stage's first poll. -/
theorem corrPollO (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) (hw : Iface.IsCorr L g)
    {σ : (Thread.ctl p L g).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length = some (some σ)) {st : Fin 2}
    {δ : Nat}
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.oFull st).loc L (Iface.cta L g))
      δ) :
    ∃ d : Correction.Control.D, σ = .inr ⟨.correction, d⟩ ∧ d.site = .fw st 0 := by
  obtain ⟨i, d, rfl, hi, t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, hee⟩ :=
    lagR_pollRole hp hX hub hpd hσ hpoll
  rw [lagR_role_corr hw] at hi
  subst hi
  obtain ⟨pce, kd⟩ := e
  simp only [Event.mk.injEq] at hee
  obtain ⟨-, rfl⟩ := hee
  have hE := Correction.Control.shape hp hat hinv hc hf (fun f h => by cases h)
  obtain ⟨-, -, hl, -, hs⟩ := TraceCorr.wait_site hE
  refine ⟨d, rfl, ?_⟩
  rcases hs with ⟨s, kk, hs⟩ | ⟨l, hs⟩
  · rw [hs] at hl ⊢
    rcases TraceCorr.fin2 s with rfl | rfl <;> rcases TraceCorr.fin2 kk with rfl | rfl <;>
      simp only [Correction.pollOff] at hl
    all_goals
      have ho := TraceCorr.bl_eq hl.symm
      simp only [Iface.Mb.off] at ho
      first
      | (obtain rfl : st = 0 := Fin.ext (by omega); rfl)
      | (obtain rfl : st = 1 := Fin.ext (by omega); rfl)
      | omega
  · rw [hs] at hl
    simp only [Correction.pollOff] at hl
    have ho := TraceCorr.bl_eq hl.symm
    simp only [Iface.Mb.off] at ho
    omega

private theorem of_cta_lt' (hp : Pre p L m) {g : Nat} (hg : g < L.threads) :
    g / L.block < L.grid := by
  have hth : g < L.grid * L.block := hg
  have := hp.block
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)

private theorem nb_cls {g : Nat} (hw : Iface.IsCorr L g) (st : Fin 2) :
    Correction.cls L g (.nb st) = Execution.isBarId (statId st.val (Iface.warp L g - 8)) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id c md =>
    simp only [Correction.cls, Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
    by_cases h : id = statId st.val (Iface.warp L g - 8) <;> simp [h]
  all_goals rfl

/-- **The correction lanes' O-full poll table**: a pending correction lane polling O-full
object `st` is of a CTA with a tile `t`, has not polled it before, and is at
`clk p t.n (bandC st + 110)`. -/
theorem corrPollO_table (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g : Nat} (hg : g < L.threads)
    (hw : Iface.IsCorr L g) {d : Correction.Control.D} {st : Fin 2}
    (hσ : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.correction, d⟩)))
    (hs : d.site = .fw st 0) :
    ∃ t, Thread.tileMap p L (Iface.cta L g) = some t ∧
      Iface.polls L X g (X.tr g).length (.oFull st) = 0 ∧
      time p L g (.inr ⟨.correction, d⟩, cnt X g (X.tr g).length) =
        clk p t.n (bandC st.val + 110) := by
  have hr := lagR_role_corr hw
  obtain ⟨-, R, hc⟩ := TraceCorr.ledgerU hp hX hg hw _ d le_rfl hσ (lagR_noUb hub)
  have hF := (corrFits hp hX hub hSc hg hr _ d le_rfl hσ).2 (hrb g hg _)
    (.inr (by rw [hs]; simp))
  obtain ⟨r, nv', hFit, hSide, -, hnb⟩ := hF
  have hpost : Corr.IsPost d.site = true := by rw [hs]; rfl
  have hround : Corr.IsRound d.site = false := by rw [hs]; rfl
  simp only [Corr.Side, hround, hpost, ↓reduceIte, Bool.false_eq_true] at hSide
  obtain ⟨-, hrn⟩ := hSide
  have hs0 : (Corr.toE d).site = .ready 0 := Corr.siteE_post hpost
  simp only [Fits, hs0] at hFit
  obtain ⟨R', bal, ⟨⟨hP, -⟩, -⟩, -⟩ := hFit
  obtain ⟨t, htm⟩ := Corr.picked_tile hp (of_cta_lt' hp hg) hP
  have hnR := Corr.corr_rounds hp hg htm
  have hpos := tile_n_pos hp htm
  have hle := tile_n_le_bmax htm
  have hB := corr_bars hp hX hub hg hw _ d le_rfl hσ (.inr (by rw [hs]; simp))
  have hb2 := hc .b2
  have hs0' := hc (.sb 0)
  have hs1' := hc (.sb 1)
  have hoF := hc (.oF st)
  simp only [TraceCorr.Ob.f, Iface.pre, Fin.val_zero, Fin.val_one] at hb2 hs0' hs1' hoF
  simp only [Corr.bcnt] at hnb
  refine ⟨t, htm, ?_, ?_⟩
  · show okPolls _ _ = 0
    unfold okPolls Iface.pre
    rw [hoF, hs]
    rcases TraceCorr.fin2 st with rfl | rfl <;> simp [TraceCorr.cnt, TraceCorr.vec]
  · have hR : R = Corr.nR p L g := by
      rw [hs] at hb2 hs0' hs1' hnb
      rcases TraceCorr.fin2 st with rfl | rfl <;>
        simp only [TraceCorr.cnt, TraceCorr.vec, Corr.baseB] at hb2 hs0' hs1' hnb <;> omega
    have hsb := hc (.sb st)
    simp only [TraceCorr.Ob.f, Iface.pre] at hsb
    show Cr.time p L g d (cnt X g (X.tr g).length) = _
    simp only [Cr.time, hs, Cr.part, Cr.tailOff, Option.getD_some, cnt, nb_cls hw, ↓reduceIte]
    rw [hsb, hs]
    have h2 : TraceCorr.cnt (.fw st 0) R (.sb st) = 2 + R := by
      rcases TraceCorr.fin2 st with rfl | rfl <;> simp [TraceCorr.cnt, TraceCorr.vec]
    rw [h2, show slotOf p (2 + R - 1) = t.n by unfold slotOf; omega]
    rfl

end OFullPoll


/-! ## The MMA warp's times against its tile -/

section MmaTime
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma PTX.Kernels.TmlFa4Fwd.Proof.Time
variable {g : Nat}

private theorem of_pipe_ord {s : Mma.Site} (h : s.pipe = true) : s.ord < 86 := by
  cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at h <;> rename_i a <;>
    first
    | (fin_cases a <;> decide)
    | (rename_i b; fin_cases a <;> fin_cases b <;> decide)

private theorem late_ord {s : Mma.Site} (h : s.late = true) : s.ord = 100 := by
  cases s <;> simp_all [Mma.Site.late, Mma.Site.ord]

private theorem endT_ord {s : Mma.Site} {o : Nat} (h : Mm.endOff s = some (true, o)) :
    s.ord = 100 := by
  cases s <;> simp_all [Mm.endOff, Mma.Site.ord]

private theorem endOff_le {s : Mma.Site} {l : Bool} {o : Nat} (h : Mm.endOff s = some (l, o)) :
    o ≤ 8 := by
  cases s <;> simp only [Mm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    omega

private theorem piS_late {s : Mma.Site} (hp : s.pipe = false) (h : s.late = false) :
    Out.late (piS s) = false := by
  cases s <;> simp_all [piS, Out.late, Mma.Site.late, scanLate_eq]

private theorem of_passTime_le' (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

/-- A late MMA state of a lane that lost no election has made the O-full commits. -/
private theorem late_commit {q r : Nat} {w : Bool} {v : Mma.V} {n : Mma.Cnt → Nat}
    (hQ : TraceMma.RefQ p L g q v n r w) (hq : q = 100) (hl : n .lost = 0) (st : Fin 2) :
    n (.commit (Mma.bl L g (Iface.Mb.oFull st).off)) = 1 := by
  have hc := hQ.com (Iface.Mb.oFull st).off
  have hlo := hQ.lost
  subst hq
  cases w
  · simp [Mma.electAll, Mma.pq] at hlo; omega
  · rw [hc]; rcases TraceCorr.fin2 st with rfl | rfl <;> simp [Mma.commitAt, Mma.pq, Iface.Mb.off]

/-- **An MMA state of a CTA with tile `t`** that has not made its O-full commit of stage `st`
(and lost no election) is more than one before `clk p t.n 1024`: in the first pass, the
pipeline's first block, or one of its `t.n - 1` loop rounds or its tail. -/
theorem mma_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat}
    {σ : (Thread.ctl p L y).D} (hy : y < L.threads) (hm : Iface.IsMma L y)
    (hk : k ≤ (X.tr y).length) (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some σ))
    (hlost : ((X.tr y).take k).countP (Mma.cls L y .lost) = 0) {t : Iface.Tile}
    (ht : Thread.tileMap p L (y / L.block) = some t) {st : Fin 2}
    (h0 : Iface.commits L X y k (.oFull st) = 0) :
    time p L y (σ, cnt X y k) + 1 < clk p t.n 1024 := by
  have hc1 := primeBase_le_clk p t.n 1024
  have hsp := scanBase_le_primeBase p
  rcases σ with s | ⟨i, dd⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have hi := Thread.no_stub hp hX hy hσ
  have hw : Thread.warp L y = 12 := hm
  have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
  rw [hr] at hi
  subst hi
  rcases dd with s | ⟨⟨⟩, d⟩
  · show Mm.startT s + 1 < _
    cases s <;> simp only [Mm.startT, scanBase] at hsp ⊢ <;> omega
  have hno : TraceMma.NoUb X y k := fun _ _ _ he => noUb_get hub he
  obtain ⟨r, w, hQ, -⟩ := TraceMma.ledger hp hX hy hk hσ hno
  have hF := (mmaFits hp hX hub hS hy hr hk hσ (hrb y hy k)).1
  have hcom : ((X.tr y).take k).countP
      (Mma.cls L y (.commit (Mma.bl L y (Iface.Mb.oFull st).off))) = 0 := by
    rw [← TraceMma.commits_cnt]; exact h0
  have hnot : d.site.ord ≠ 100 := fun h100 => by
    have := late_commit hQ h100 hlost st
    rw [hcom] at this
    cases this
  show Mm.time p d (cnt X y k) + 1 < _
  by_cases hpipe : d.site.pipe = true
  · simp only [Mm.time, hpipe, ↓reduceIte]
    have ho := of_pipe_ord hpipe
    have hslot : (if d.site.ord < 20 then 0 else Mm.round d.site.ord d.v + 1) ≤ t.n := by
      split_ifs with h20
      · exact Nat.zero_le _
      · rw [Mm.round_eq (by omega) ho hQ.ps]
        obtain ⟨ns', -, hF', hu⟩ := mfits_elim (pipe_early hpipe).1 hF
        obtain ⟨hB, -⟩ := blocks_eq hp hF' (piS_pipe hpipe) (hu hpipe)
        have hBs : Mma.Bs p L y d.v = t.n := by
          rw [← mma_blocks hp hy ht]; simp only [Mma.Bs, mmaBlocks, hB]
        have hpos := tile_n_pos hp ht
        by_cases h60 : d.site.ord < 60
        · have := (hQ.loop ⟨by omega, h60⟩).1; rw [hBs] at this; omega
        · have := hQ.tail ⟨by omega, by omega⟩; rw [hBs] at this; omega
    have := Mm.pipeT_lt p (o := 1023) (by omega) hslot (by omega)
    unfold clk at this ⊢; omega
  · simp only [Mm.time, hpipe, Bool.false_eq_true, ↓reduceIte]
    rcases he : Mm.endOff d.site with _ | ⟨l, o⟩
    · simp only
      have hlate : d.site.late = false := by
        cases h : d.site.late
        · rfl
        · exact absurd (late_ord h) hnot
      simp only [hlate, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hb1
      · unfold scanBase at hsp ⊢; omega
      · have hscan : Mm.scans d (cnt X y k) ≤ 7 * p.batch + 15 := by
          unfold Mm.scans
          have hb : Mm.ballots d.site ≤ 1 := by
            unfold Mm.ballots; split <;> omega
          by_cases hea : d.site.early = true
          · simp only [MFits, hea, ↓reduceIte] at hF
            have : cnt X y k Execution.isShfl = 3 := hF.1
            omega
          · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by simpa using hea) hF
            have hpl := piS_late (by simpa using hpipe) hlate
            have := fits_early hp hF' (by rw [pi_site]; exact hpl)
            have hoff : off p L y d = 1 := by
              simp only [off, hlate, Bool.false_eq_true, ↓reduceIte, hpipe]
            have : cnt X y k Execution.isShfl = ns' + 1 := by rw [← hoff]; exact hns
            omega
        have := of_passTime_le' scanBase (Mm.scans d (cnt X y k)) (Mm.coll d.site)
        unfold primeBase cmax at hc1
        omega
    · cases l
      · have := endOff_le he
        simp only [endT, Bool.false_eq_true, ↓reduceIte]
        unfold clk pipeBase at hc1 ⊢
        omega
      · exact absurd (endT_ord he) hnot

end MmaTime

/-! ## The lag of the O-full objects -/

section OFull
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma PTX.Kernels.TmlFa4Fwd.Proof.Time

/-- The block count of CTA `c`'s tile (`0` without a tile). -/
@[expose] def tileN (p : Params) (L : Launch) (c : Nat) : Nat :=
  ((Thread.tileMap p L c).map Iface.Tile.n).getD 0

/-- The bound of O-full productions: one production per tile, at `clk p n 1024`. -/
@[expose] def oTau (p : Params) (L : Launch) (c k : Nat) : Nat :=
  if k = 0 then 2 else clk p (tileN p L c) 1024

/-- The O-full total of CTA `c`: one production with a tile. -/
@[expose] def oTotal (p : Params) (L : Launch) (c : Nat) : Nat :=
  if (Thread.tileMap p L c).isSome then 1 else 0

private theorem tileN_eq {c : Nat} {t : Iface.Tile} (h : Thread.tileMap p L c = some t) :
    tileN p L c = t.n := by
  simp [tileN, h]

private theorem oTotal_eq {c : Nat} {t : Iface.Tile} (h : Thread.tileMap p L c = some t) :
    oTotal p L c = 1 := by
  simp [oTotal, h]

private theorem two_le_clk (p : Params) (s o : Nat) : 2 ≤ clk p s o := by
  unfold clk pipeBase primeBase scanBase; omega

/-- A maker of an O-full object is an MMA lane that lost no election. -/
private theorem o_maker {y k : Nat} {st : Fin 2} (h : (Iface.Mb.oFull st).Maker L X y) :
    Iface.IsMma L y ∧ ((X.tr y).take k).countP (Mma.cls L y .lost) = 0 := by
  obtain ⟨hP, -, hel⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hP with h | h | h
    · exact h.elim
    · exact h
    · exact h.elim
  · rw [List.countP_eq_zero]
    intro e he hc
    obtain ⟨j, hj⟩ := Protocol.at_of_mem (List.mem_of_mem_take he)
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [Mma.cls] at hc
    rename_i mk inst ld
    obtain ⟨hmk, hne⟩ := hc
    subst hmk
    exact hne (hel rfl j pc inst ld hj)

private theorem commits_le_prodAt {y k : Nat} {b : Iface.Mb} :
    Iface.commits L X y k b ≤ prodAt L X y k b := by
  unfold prodAt; omega

private theorem commits_le_produced {y : Nat} {b : Iface.Mb} :
    Iface.commits L X y (X.tr y).length b ≤ b.produced L X y := by
  unfold Iface.Mb.produced; omega

/-- **The lag of O-full object `st`**: the MMA lane's one commit per tile, at its pipeline's
tail (slot `t.n`, below offset 1024), before the correction lanes' poll in their final stage
(slot `t.n` of their statistics syncs, from the band at 1280). -/
theorem lag_oFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSm : MmaSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.oFull st) τ total := by
  refine lagR_split fun hub => ?_
  refine ⟨oTau p L, oTotal p L, mbarLag_of hp hX ht ?_ (fun _ => by simp [oTau]) ?_ ?_ ?_ ?_⟩
  · intro c a b hab
    unfold oTau
    have := two_le_clk p (tileN p L c) 1024
    split_ifs <;> omega
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨d, rfl, hs⟩ := corrPollO hp hX hub' hpd hb hσ hpoll
    obtain ⟨t, htm, hpl, htime⟩ := corrPollO_table hp hX hub' hSc hrb hg hb hσ hs
    rw [hpl, htime]
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, oTau, tileN_eq htm, Nat.zero_add,
      Nat.sub_zero, one_ne_zero, ↓reduceIte]
    simp only [clk, bandC]; omega
  · -- early
    intro y k σ hy hmk _ hk hσ hlt
    obtain ⟨hm, hlost⟩ := o_maker (k := k) hmk
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [oTotal, htm] at hlt
    | some t =>
      rw [oTotal_eq htm] at hlt
      have h0 : Iface.commits L X y k (.oFull st) = 0 := by
        have := commits_le_prodAt (L := L) (X := X) (y := y) (k := k) (b := .oFull st)
        omega
      have hp0 : prodAt L X y k (.oFull st) = 0 := by omega
      rw [hp0]
      simp only [oTau, Nat.zero_add, one_ne_zero, ↓reduceIte, tileN_eq htm]
      exact mma_early hp hX hub hSm hrb hy hm hk hσ hlost htm h0
  · -- exit
    intro y j pc hy hmk hex
    obtain ⟨hm, -⟩ := o_maker (k := 0) hmk
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [oTotal, htm]
    | some t =>
      rw [oTotal_eq htm]
      have hu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
      have hq := TraceMma.in_mma hp hX ht hy hm hex hu rfl
      obtain ⟨d, hσ, hev, -⟩ := TraceMma.pipe_at hp hX hq hex hu rfl
      obtain ⟨l, hs⟩ := TraceMma.ev_exit hev rfl
      have hj : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
      have hw : Thread.warp L y = 12 := hm
      have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
      have hF := (mmaFits hp hX hub hSm hy hr hj.le hσ (hrb y hy j)).1
      obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
      have hl := fits_exit_tile hp hy hF' (by rw [pi_site, hs]; rfl)
      have hc : Iface.cta L y = y / L.block := rfl
      rw [← hc, htm] at hl
      subst hl
      obtain ⟨r, w, hQ, -⟩ := TraceMma.ledger hp hX hy hj.le hσ (TraceMma.noUb_of_get hX hex)
      have h1 := late_commit hQ (by rw [hs]; rfl) (o_maker (k := j) hmk).2 st
      rw [← TraceMma.commits_cnt] at h1
      have hmono := take_countP_mono (X := X) (y := y)
        (Domain.commitsTo ((Iface.Mb.oFull st).loc L (Iface.cta L y))) hj.le
      have h2 := commits_le_produced (L := L) (X := X) (y := y) (b := .oFull st)
      unfold Iface.commits Iface.pre at h1 h2
      omega
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨d, rfl, hs⟩ := corrPollO hp hX hub' hpd hb hσ hpoll
    obtain ⟨t, htm, hpl, -⟩ := corrPollO_table hp hX hub' hSc hrb hg hb hσ hs
    rw [hpl, oTotal_eq htm]
    simp [Iface.Mb.need, Iface.Mb.pollOffset]

end OFull

end OFullAll

/-! ## The S-full lag (`Iface.MbarLag … (.sFull st)`) -/

section SFullAll
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## MMA states before their `c`-th commit of a QK object -/

section MmaS
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma PTX.Kernels.TmlFa4Fwd.Proof.Time
variable {g : Nat}

private theorem p2_pipe_ord {s : Mma.Site} (h : s.pipe = true) : s.ord < 86 := by
  cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at h <;> rename_i a <;>
    first
    | (fin_cases a <;> decide)
    | (rename_i b; fin_cases a <;> fin_cases b <;> decide)

private theorem p2_late_ord {s : Mma.Site} (h : s.late = true) : s.ord = 100 := by
  cases s <;> simp_all [Mma.Site.late, Mma.Site.ord]

private theorem p2_endT_ord {s : Mma.Site} {o : Nat} (h : Mm.endOff s = some (true, o)) :
    s.ord = 100 := by
  cases s <;> simp_all [Mm.endOff, Mma.Site.ord]

private theorem p2_endOff_le {s : Mma.Site} {l : Bool} {o : Nat}
    (h : Mm.endOff s = some (l, o)) : o ≤ 8 := by
  cases s <;> simp only [Mm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    omega

private theorem p2_piS_late {s : Mma.Site} (hp : s.pipe = false) (h : s.late = false) :
    Out.late (piS s) = false := by
  cases s <;> simp_all [piS, Out.late, Mma.Site.late, scanLate_eq]

private theorem p2_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

private theorem p2_ord_late {s : Mma.Site} (h : s.ord = 100) : s.late = true := by
  cases hp : s.pipe
  · cases s <;> simp_all [Mma.Site.late, Mma.Site.ord, Mma.Site.pipe]
  · have := p2_pipe_ord hp; omega

/-- A lane that lost no election in the pipeline won all its elections. -/
private theorem p2_won {q r : Nat} {w : Bool} {v : Mma.V} {n : Mma.Cnt → Nat}
    (hQ : TraceMma.RefQ p L g q v n r w) (hq : 6 ≤ q) (hl : n .lost = 0) : w = true := by
  have hlo := hQ.lost
  cases w
  · have h5 : Mma.pq 5 q r = 1 := by simp [Mma.pq]; omega
    simp only [Mma.electAll, h5, Bool.false_eq_true, ↓reduceIte] at hlo; omega
  · rfl

/-- The QK commits on `sFull st` at place `q` with `r` rounds done. -/
private theorem p2_commitS (q r : Nat) (st : Fin 2) :
    Mma.commitAt q r (Iface.Mb.sFull st).off =
      if st.val = 0 then Mma.pq 8 q r + Mma.pq 34 q r else Mma.pq 14 q r + Mma.pq 47 q r := by
  rcases TraceCorr.fin2 st with rfl | rfl <;> simp [Mma.commitAt, Iface.Mb.off]

/-- **An MMA state that has made `c < t.n` QK commits on `sFull st`** (and lost no election)
is more than one before `clk p c 1024`. -/
theorem p2_mma_sEarly (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat}
    {σ : (Thread.ctl p L y).D} (hy : y < L.threads) (hm : Iface.IsMma L y)
    (hk : k ≤ (X.tr y).length) (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some σ))
    (hlost : ((X.tr y).take k).countP (Mma.cls L y .lost) = 0) {t : Iface.Tile}
    (ht : Thread.tileMap p L (y / L.block) = some t) {st : Fin 2}
    (hc : Iface.commits L X y k (.sFull st) < t.n) :
    time p L y (σ, cnt X y k) + 1 < clk p (Iface.commits L X y k (.sFull st)) 1024 := by
  have hc1 := primeBase_le_clk p (Iface.commits L X y k (.sFull st)) 1024
  have hsp := scanBase_le_primeBase p
  rcases σ with s | ⟨i, dd⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have hi := Thread.no_stub hp hX hy hσ
  have hw : Thread.warp L y = 12 := hm
  have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
  rw [hr] at hi
  subst hi
  rcases dd with s | ⟨⟨⟩, d⟩
  · show Mm.startT s + 1 < _
    cases s <;> simp only [Mm.startT, scanBase] at hsp ⊢ <;> omega
  have hno : TraceMma.NoUb X y k := fun _ _ _ he => noUb_get hub he
  obtain ⟨r, w, hQ, -⟩ := TraceMma.ledger hp hX hy hk hσ hno
  obtain ⟨hF, hps, -⟩ := mmaFits hp hX hub hS hy hr hk hσ (hrb y hy k)
  have hcom : Iface.commits L X y k (.sFull st) =
      if w then Mma.commitAt d.site.ord r (Iface.Mb.sFull st).off else 0 := by
    rw [TraceMma.commits_cnt]; exact hQ.com _
  have hpos := tile_n_pos hp ht
  have hnot : d.site.ord ≠ 100 := fun h100 => by
    have hw' := p2_won hQ (by omega) hlost
    subst hw'
    have hl := p2_ord_late h100
    have h1 := hps hl
    have h2 := hQ.ps
    rw [h100] at h2
    rw [mma_pipeLen hp hy ht] at h1
    have h3 : Mma.shAt 100 r = 8 + 6 * r := by simp [Mma.shAt, Mma.pq]; omega
    have hc' : Iface.commits L X y k (.sFull st) = t.n := by
      rw [hcom, h100, p2_commitS]
      split_ifs <;> first | omega | (simp [Mma.pq]; omega) | simp_all
    omega
  show Mm.time p d (cnt X y k) + 1 < _
  by_cases hpipe : d.site.pipe = true
  · simp only [Mm.time, hpipe, ↓reduceIte]
    have ho := p2_pipe_ord hpipe
    have hslot : (if d.site.ord < 20 then 0 else Mm.round d.site.ord d.v + 1) ≤
        Iface.commits L X y k (.sFull st) := by
      split_ifs with h20
      · exact Nat.zero_le _
      · rw [Mm.round_eq (by omega) ho hQ.ps]
        have hw' := p2_won hQ (by omega) hlost
        subst hw'
        rw [hcom, p2_commitS]
        split_ifs <;> first | omega | (simp only [Mma.pq]; (repeat' split_ifs) <;> omega) | simp_all
    have := Mm.pipeT_lt p (o := 1023) (by omega) hslot (by omega)
    unfold clk at this ⊢; omega
  · simp only [Mm.time, hpipe, Bool.false_eq_true, ↓reduceIte]
    rcases he : Mm.endOff d.site with _ | ⟨l, o⟩
    · simp only
      have hlate : d.site.late = false := by
        cases h : d.site.late
        · rfl
        · exact absurd (p2_late_ord h) hnot
      simp only [hlate, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hb1
      · unfold scanBase at hsp ⊢; omega
      · have hscan : Mm.scans d (cnt X y k) ≤ 7 * p.batch + 15 := by
          unfold Mm.scans
          have hb : Mm.ballots d.site ≤ 1 := by
            unfold Mm.ballots; split <;> omega
          by_cases hea : d.site.early = true
          · simp only [MFits, hea, ↓reduceIte] at hF
            have : cnt X y k Execution.isShfl = 3 := hF.1
            omega
          · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by simpa using hea) hF
            have hpl := p2_piS_late (by simpa using hpipe) hlate
            have := fits_early hp hF' (by rw [pi_site]; exact hpl)
            have hoff : off p L y d = 1 := by
              simp only [off, hlate, Bool.false_eq_true, ↓reduceIte, hpipe]
            have : cnt X y k Execution.isShfl = ns' + 1 := by rw [← hoff]; exact hns
            omega
        have := p2_passTime_le scanBase (Mm.scans d (cnt X y k)) (Mm.coll d.site)
        unfold primeBase cmax at hc1
        omega
    · cases l
      · have := p2_endOff_le he
        simp only [endT, Bool.false_eq_true, ↓reduceIte]
        unfold clk pipeBase at hc1 ⊢
        omega
      · exact absurd (p2_endT_ord he) hnot

end MmaS

/-! ## The softmax lanes' S-full polls -/

section SoftS
open PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem p2_soft_warp {g : Nat} (hw : Iface.IsSoft L g) : Thread.warp L g < 8 := hw

private theorem p2_role_soft {g : Nat} (hw : Iface.IsSoft L g) :
    Role.ofWarp (Thread.warp L g) = .softmax := by
  have h := p2_soft_warp hw
  unfold Role.ofWarp; simp [h]

/-- The softmax lane's stage object is its stage's. -/
private theorem p2_sf {g : Nat} {st : Fin 2} (hs : Iface.softStage L g = st.val) :
    TraceSoft.sf L g = st := by
  apply Fin.ext
  show Iface.softStage L g % 2 = st.val
  have := st.isLt
  omega

/-- A softmax lane's poll of an S-full object is at its round's S-full poll site. -/
theorem p2_softPollS (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) (hw : Iface.IsSoft L g)
    {σ : (Thread.ctl p L g).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length = some (some σ)) {st : Fin 2}
    {δ : Nat}
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.sFull st).loc L (Iface.cta L g))
      δ) :
    ∃ d : Softmax.Control.D, σ = .inr ⟨.softmax, d⟩ ∧ ∃ r, d.site = .ws r := by
  obtain ⟨i, d, rfl, hi, t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, hee⟩ :=
    lagR_pollRole hp hX hub hpd hσ hpoll
  rw [p2_role_soft hw] at hi
  subst hi
  obtain ⟨pce, kd⟩ := e
  simp only [Event.mk.injEq] at hee
  obtain ⟨-, rfl⟩ := hee
  have hE := Softmax.Control.shape hp hpd.1 hat hinv.1 hc hf
  have h8 := p2_soft_warp hw
  refine ⟨d, rfl, ?_⟩
  have key : ∀ o, (o = 192 ∨ o = 80 ∨ o = 320 ∨ o = 336 ∨ o = 96 ∨ o = 112) →
      Softmax.bl L g o = (Iface.Mb.sFull st).loc L (Iface.cta L g) → o = 80 := by
    intro o ho h
    have := TraceSoft.bl_named h8 ho h
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [TraceSoft.objOf] at this ⊢
  obtain ⟨hps, hml⟩ := TraceSoft.sev_poll hE rfl
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [TraceSoft.PollSite] at hps
  case ws r => exact ⟨r, rfl⟩
  all_goals
    have := key _ (by simp [Softmax.pollOff]) hml.symm
    simp [Softmax.pollOff] at this

end SoftS

/-! ## The lag of the S-full objects -/

section SFull
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma PTX.Kernels.TmlFa4Fwd.Proof.Time

/-- The bound of the `k`-th S-full production: the MMA lane's `k`-th QK commit, before offset
1024 of slot `k - 1`. -/
@[expose] def sTau (p : Params) (_c k : Nat) : Nat := if k = 0 then 2 else clk p (k - 1) 1024

private theorem p2_clk_mono {s s' : Nat} (o : Nat) (h : s ≤ s') : clk p s o ≤ clk p s' o := by
  have := Nat.mul_le_mul_left span h
  unfold clk; omega

private theorem p2_sTau_mono (c : Nat) : Monotone (sTau p c) := by
  intro a b hab
  unfold sTau
  have h2 := primeBase_le_clk p (b - 1) 1024
  split_ifs
  · omega
  · omega
  · omega
  · exact p2_clk_mono 1024 (by omega)

private theorem p2_tileN_eq {c : Nat} {t : Iface.Tile} (h : Thread.tileMap p L c = some t) :
    tileN p L c = t.n := by
  simp [tileN, h]

private theorem p2_tileN_none {c : Nat} (h : Thread.tileMap p L c = none) : tileN p L c = 0 := by
  simp [tileN, h]

private theorem p2_cls_acq {g : Nat} :
    Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Softmax.cls, okPoll, sourceWaitSuccess]
  rename_i a b c d e
  cases c <;> simp

/-- A committer maker of `sFull` is an MMA lane that lost no election. -/
private theorem p2_s_maker {y k : Nat} {st : Fin 2} (h : (Iface.Mb.sFull st).Maker L X y) :
    Iface.IsMma L y ∧ ((X.tr y).take k).countP (Mma.cls L y .lost) = 0 := by
  obtain ⟨hP, -, hel⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hP with h | h | h
    · exact h.elim
    · exact h
    · exact h.elim
  · rw [List.countP_eq_zero]
    intro e he hc
    obtain ⟨j, hj⟩ := Protocol.at_of_mem (List.mem_of_mem_take he)
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [Mma.cls] at hc
    rename_i mk inst ld
    obtain ⟨hmk, hne⟩ := hc
    subst hmk
    exact hne (hel rfl j pc inst ld hj)

/-- **A pending softmax poller of `sFull st`**: its CTA has a tile `t`, its successful polls
`u` are below `t.n`, and it is at slot `u` past offset 1024. -/
theorem p2_softPollS_table (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g : Nat} (hg : g < L.threads)
    (hw : Iface.IsSoft L g) {st : Fin 2} (hs : Iface.softStage L g = st.val)
    {d : Softmax.Control.D} {r : Softmax.Rd}
    (hσ : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.softmax, d⟩)))
    (hsite : d.site = .ws r) :
    ∃ t, Thread.tileMap p L (Iface.cta L g) = some t ∧
      Iface.polls L X g (X.tr g).length (.sFull st) < t.n ∧
      clk p (Iface.polls L X g (X.tr g).length (.sFull st)) 1024 ≤
        time p L g (.inr ⟨.softmax, d⟩, cnt X g (X.tr g).length) := by
  have h8 := p2_soft_warp hw
  have hr := p2_role_soft hw
  have hno : TraceSoft.NoUb X g (X.tr g).length := fun _ _ _ he => noUb_get hub he
  have hF := smFits hp hX hub hS hg hr _ d le_rfl hσ (hrb g hg _)
  obtain ⟨R, bal, hC, -, -⟩ := TraceSoft.fits_post hF (by rw [hsite]; trivial)
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨b, hW, -⟩ := pick_vals hp hc hC.1.1.pre
  have hT : Thread.tileMap p L (Iface.cta L g) = some _ := Thread.tileMap_eq hc hW
  refine ⟨_, hT, ?_⟩
  obtain ⟨u, hC1, hu, -⟩ := TraceSoft.round_of hp hX (Local.inputWords hp hX)
    (Local.usedKWords' hp hX) hS (hrb g hg) hg h8 hT le_rfl hσ hno
    (r := r) (by rw [hsite]; rfl)
  have hL := TraceSoft.ledger hp hX hg h8 le_rfl hσ hno
  simp only [TraceSoft.Led, hsite] at hL
  obtain ⟨u', ⟨hS0', hC0, -⟩, -⟩ := hL
  have hS0 : (TraceSoft.ctOf L X g (X.tr g).length).S = u' := by simpa using hS0'
  have huu : u' = u := by omega
  subst huu
  have hpolls : Iface.polls L X g (X.tr g).length (.sFull st) = u' := by
    rw [← hS0]
    have hb := TraceSoft.bl_obj h8 (o := 80) (by omega)
    simp only [TraceSoft.objOf, p2_sf hs] at hb
    simp only [Iface.polls, okPolls, Iface.pre, TraceSoft.ctOf, TraceSoft.ctL, hb]
  rw [hpolls]
  refine ⟨hu, ?_⟩
  have hbm := tile_n_le_bmax hT
  have hslot : slotOf p (cnt X g (X.tr g).length (Softmax.cls L g (.acquire 80))) = u' := by
    have : cnt X g (X.tr g).length (Softmax.cls L g (.acquire 80)) = u' := by
      rw [← hS0, p2_cls_acq]; rfl
    rw [this]; unfold slotOf; omega
  show clk p u' 1024 ≤ Sm.time p L g d (cnt X g (X.tr g).length)
  unfold Sm.time
  rw [hsite]
  simp only [Sm.place, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, hslot]
  unfold clk bandS; omega

/-- **The lag of S-full object `st`**: the MMA lane's `k`-th QK commit is in slot `k - 1`
below offset 1024; the softmax lanes poll for it in slot `k - 1` past offset 1024. -/
theorem lag_sFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hSm : MmaSched p L S)
    (hS : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (st : Fin 2) : ∃ τ total, Iface.MbarLag L (timed p L) X (.sFull st) τ total := by
  refine lagR_split fun hub => ?_
  refine ⟨sTau p, tileN p L, mbarLag_of hp hX ht p2_sTau_mono (fun _ => by simp [sTau]) ?_ ?_
    ?_ ?_⟩
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨d, rfl, r, hs⟩ := p2_softPollS hp hX hub' hpd hb.1 hσ hpoll
    obtain ⟨t, -, -, hle⟩ := p2_softPollS_table hp hX hub' hS hrb hg hb.1 hb.2 hσ hs
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, sTau, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.add_one_ne_zero, ↓reduceIte]
    exact hle
  · -- early
    intro y k σ hy hmk _ hk hσ hlt
    obtain ⟨hm, hlost⟩ := p2_s_maker (k := k) hmk
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [p2_tileN_none htm] at hlt
    | some t =>
      rw [p2_tileN_eq htm] at hlt
      have hcp : Iface.commits L X y k (.sFull st) ≤ prodAt L X y k (.sFull st) := by
        unfold prodAt; omega
      have h1 := p2_mma_sEarly hp hX hub hSm hrb hy hm hk hσ hlost htm (st := st) (by omega)
      have h2 := p2_clk_mono (p := p) 1024 hcp
      simp only [sTau, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      omega
  · -- exit
    intro y j pc hy hmk hex
    obtain ⟨hm, -⟩ := p2_s_maker (k := 0) hmk
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [p2_tileN_none htm]
    | some t =>
      rw [p2_tileN_eq htm]
      have hu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
      have hq := TraceMma.in_mma hp hX ht hy hm hex hu rfl
      obtain ⟨d, hσ, hev, -⟩ := TraceMma.pipe_at hp hX hq hex hu rfl
      obtain ⟨l, hs⟩ := TraceMma.ev_exit hev rfl
      have hj : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
      have hw : Thread.warp L y = 12 := hm
      have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
      obtain ⟨hF, hps, -⟩ := mmaFits hp hX hub hSm hy hr hj.le hσ (hrb y hy j)
      obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
      have hl := fits_exit_tile hp hy hF' (by rw [pi_site, hs]; rfl)
      have hc : Iface.cta L y = y / L.block := rfl
      rw [← hc, htm] at hl
      subst hl
      obtain ⟨r, w, hQ, -⟩ := TraceMma.ledger hp hX hy hj.le hσ (TraceMma.noUb_of_get hX hex)
      have hord : d.site.ord = 100 := by rw [hs]; rfl
      have hw' := p2_won hQ (by omega) (p2_s_maker (k := j) hmk).2
      subst hw'
      have h1 := hps (by rw [hs]; rfl)
      have h2 := hQ.ps
      rw [hord] at h2
      rw [mma_pipeLen hp hy htm] at h1
      have h3 : Mma.shAt 100 r = 8 + 6 * r := by simp [Mma.shAt, Mma.pq]; omega
      have hpos := tile_n_pos hp htm
      have hcom := hQ.com (Iface.Mb.sFull st).off
      simp only [hord, p2_commitS, ↓reduceIte] at hcom
      rw [← TraceMma.commits_cnt] at hcom
      have hcm : Iface.commits L X y j (.sFull st) = t.n := by
        rw [hcom]; split_ifs <;> simp [Mma.pq] <;> omega
      have hmono := take_countP_mono (X := X) (y := y)
        (Domain.commitsTo ((Iface.Mb.sFull st).loc L (Iface.cta L y))) hj.le
      have h4 : Iface.commits L X y (X.tr y).length (.sFull st) ≤
          (Iface.Mb.sFull st).produced L X y := by
        unfold Iface.Mb.produced; omega
      unfold Iface.commits Iface.pre at hcm h4
      omega
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨d, rfl, r, hs⟩ := p2_softPollS hp hX hub' hpd hb.1 hσ hpoll
    obtain ⟨t, htm, hlt, -⟩ := p2_softPollS_table hp hX hub' hS hrb hg hb.1 hb.2 hσ hs
    rw [p2_tileN_eq htm]
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.sub_zero]
    omega

end SFull

end SFullAll

/-! ## The P-full lag (`Iface.MbarLag … (.pFull st)`) -/

section PFullAll
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## The MMA warp's P-full polls -/

section MmaP
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-- The MMA poll sites of the P-full and second P-full objects: in the loop or the tail, with
`r` earlier polls of the object after `r` rounds. -/
private theorem pf_site {r : Nat} {st : Fin 2} {s : Mma.Site} (hs : Mma.isPoll s = true)
    (ho : Mma.pollO r s = 96 + 8 * st.val ∨ Mma.pollO r s = 112 + 8 * st.val) :
    20 ≤ s.ord ∧ s.ord < 86 ∧ s.pipe = true ∧ Mma.acqAt s.ord r (Mma.pollO r s) = r ∧
      (s.ord < 60 ∨ 60 ≤ s.ord) := by
  have hst := st.isLt
  cases s <;> simp [Mma.isPoll] at hs
  case wt k =>
    fin_cases k <;> simp [Mma.pollO, Mma.Site.ord, Mma.Site.pipe, Mma.acqAt, Mma.pq] at ho ⊢ <;>
      omega
  case mw b ld =>
    fin_cases b <;> simp [Mma.pollO, Mma.Site.ord, Mma.Site.pipe, Mma.acqAt, Mma.pq] at ho ⊢


private theorem pf_mma_start_noWait : ∀ s : Mma.Start,
    (kernel.code[s.pc]?.map fun i => decide (opEventClass i.op = .wait)) = some false := by
  intro s; cases s <;> decide +kernel

private theorem pf_cta_lt (hp : Pre p L m) {g : Nat} (hg : g < L.threads) :
    g / L.block < L.grid := by
  have hth : g < L.grid * L.block := hg
  have := hp.block
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)

/-- **The MMA warp's P-full wait table**: a pending MMA lane polling P-full (or second P-full)
object `st` is of a CTA with a tile `t`, has made fewer than `t.n` successful polls `n` of it,
and is at or after `clk p (n + 1) 0`. -/
theorem pf_mma_wait (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hSm : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g : Nat} (hg : g < L.threads)
    (hm : Iface.IsMma L g) (hpd : Frame.Pending L X g) {σ : (ctl p L g).D}
    (hσ : Frame.stateAt (ctl p L) X g (X.tr g).length = some (some σ)) {st : Fin 2}
    {b : Iface.Mb} (hb : b = .pFull st ∨ b = .p2Full st) {δ : Nat}
    (hpoll : PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) δ) :
    ∃ t, Thread.tileMap p L (Iface.cta L g) = some t ∧
      Iface.polls L X g (X.tr g).length b < t.n ∧
      clk p (Iface.polls L X g (X.tr g).length b + 1) 0 ≤
        time p L g (σ, cnt X g (X.tr g).length) := by
  obtain ⟨t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    pending_fires hp hX hub hpd hσ hpoll
  rcases σ with s | ⟨i, dd⟩
  · exfalso
    have hE := Startup.shape hp hat hc hf
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    rw [he] at hE
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [Thread.exit] at hx
  have hw : Thread.warp L g = 12 := hm
  have hr : Role.ofWarp (Thread.warp L g) = .mma := by rw [hw]; rfl
  have hi : i = .mma := by rw [no_stub hp hX hg hσ, hr]
  subst hi
  rcases dd with s | ⟨⟨⟩, d⟩
  · exfalso
    have hcl := fires_eventClass hf
    have hs := pf_mma_start_noWait s
    change kernel.code[s.pc]? = some ins at hc
    rw [hc] at hs
    simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hs
    rw [he] at hcl
    revert hs hcl
    generalize opEventClass ins.op = cl
    cases cl <;> simp [EventInClass]
  have hE : Mma.Ev p L g d e := Mma.shape hp hat hc hf
  have hno : TraceMma.NoUb X g (X.tr g).length := fun _ _ _ he' => noUb_get hub he'
  have hk : e.kind = .wait (b.loc L (Iface.cta L g)) par ok true sc := by rw [he]
  have hs := TraceMma.ev_wait hE hk
  obtain ⟨r', w, hQ⟩ := TraceMma.ledger hp hX hg le_rfl hσ hno
  have hl : Mma.pollLoc L g d = Mma.bl L g (Mma.pollO r' d.site) := by
    obtain ⟨site, v⟩ := d
    cases site <;> simp [Mma.isPoll] at hs
    case wt k => exact (TraceMma.poll_wt hp k hQ).1
    case mw bb ld => exact (TraceMma.poll_mw hp bb ld hQ).1
  replace hQ := hQ.1
  have hoff : Mma.pollO r' d.site = b.off := by
    rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;>
      simp only [Kind.wait.injEq, reduceCtorEq] at h
    have h2 := h.1
    rw [hl] at h2
    simp only [Iface.Mb.loc, Tm.bar, Mma.bl, Iface.cta, Loc.mk.injEq] at h2
    omega
  have hoff' : Mma.pollO r' d.site = 96 + 8 * st.val ∨ Mma.pollO r' d.site = 112 + 8 * st.val := by
    rw [hoff]; rcases hb with rfl | rfl <;> simp [Iface.Mb.off]
  obtain ⟨hq20, hq86, hpipe, hacq, -⟩ := pf_site hs hoff'
  have hpolls : Iface.polls L X g (X.tr g).length b = r' := by
    rw [TraceMma.polls_cnt, hQ.acq, ← hoff, hacq]
  -- the tile and the rounds
  obtain ⟨hF, -, -⟩ := mmaFits hp hX hub hSm hg hr le_rfl hσ (hrb g hg _)
  obtain ⟨ns', -, hF', hu⟩ := mfits_elim (pipe_early hpipe).1 hF
  obtain ⟨hB, hk'⟩ := blocks_eq hp hF' (piS_pipe hpipe) (hu hpipe)
  obtain ⟨t, htm⟩ := (picks_iff hp (pf_cta_lt hp hg)).1 hk'
  have hBs : Mma.Bs p L g d.v = t.n := by
    rw [← mma_blocks hp hg htm]; simp only [Mma.Bs, mmaBlocks, hB]
  have hpos := tile_n_pos hp htm
  have hrn : r' < t.n := by
    by_cases h60 : d.site.ord < 60
    · have := (hQ.loop ⟨hq20, h60⟩).1; rw [hBs] at this; omega
    · have := hQ.tail ⟨by omega, by omega⟩; rw [hBs] at this; omega
  refine ⟨t, htm, by omega, ?_⟩
  rw [hpolls]
  show clk p (r' + 1) 0 ≤ Mm.time p d (cnt X g (X.tr g).length)
  simp only [Mm.time, hpipe, ↓reduceIte]
  rw [Mm.round_eq hq20 hq86 hQ.ps, Mm.pipeT_round p hq20]
  unfold clk; omega

end MmaP

/-! ## The softmax lanes' P-full arrivals -/

section SoftP
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-- A round site's slot is at most the lane's P-full arrivals, and its offset is in the slot. -/
private theorem pf_led_slot {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct}
    (hL : TraceSoft.Led z ldr d c) {st b o : Nat} (hst : st < 2) {past : Bool}
    (hpl : Sm.place st d.site = some (b, past, o)) :
    c.S - (if past then 1 else 0) ≤ c.P ∧ b + o + Sm.subOff d + 1 < span := by
  have hsub : Sm.subOff d ≤ 1 := by
    unfold Sm.subOff; split <;> omega
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Sm.place, reduceCtorEq] at hpl
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at hpl
       obtain ⟨rfl, rfl, rfl⟩ := hpl
       simp only [TraceSoft.Led] at hL
       obtain ⟨u, hR, -⟩ : ∃ u, TraceSoft.Rnd z ldr u c _ _ _ _ _ _ _ _ ∧ True := by
         first
         | (obtain ⟨u, hR, -⟩ := hL; exact ⟨u, hR, trivial⟩)
         | (obtain ⟨-, u, hR, -⟩ := hL; exact ⟨u, hR, trivial⟩)
       simp only [TraceSoft.Rnd] at hR
       refine ⟨by simp; omega, ?_⟩
       simp only [span, bandS, bandP] at hsub ⊢; omega)
    | (split at hpl <;> simp only [Option.some.injEq, Prod.mk.injEq] at hpl <;>
       obtain ⟨rfl, rfl, rfl⟩ := hpl <;> simp only [TraceSoft.Led] at hL <;>
       first
       | (obtain ⟨u, hR, -⟩ := hL
          simp only [TraceSoft.Rnd] at hR
          refine ⟨by simp; omega, ?_⟩
          simp only [span, bandS, bandP] at hsub ⊢; omega)
       | (obtain ⟨n, hF⟩ := hL
          simp only [TraceSoft.Fin'] at hF
          refine ⟨by simp; omega, ?_⟩
          simp only [span, bandS, bandP] at hsub ⊢; omega))


private theorem pf_soft_warp {g : Nat} (hw : Iface.IsSoft L g) : Thread.warp L g < 8 := hw

private theorem pf_role_soft {g : Nat} (hw : Iface.IsSoft L g) :
    Role.ofWarp (Thread.warp L g) = .softmax := by
  have h := pf_soft_warp hw
  unfold Role.ofWarp; simp [h]

private theorem pf_late_eq (s : Softmax.Site) : Sm.late s = TraceCross.lateOf s := by
  cases s <;> simp only [Sm.late, TraceCross.lateOf] <;> rename_i k <;> cases k <;> rfl

private theorem pf_outLate (s : Softmax.Site) (h : Sm.late s = false) :
    Out.late (TraceSoft.siteE s) = false := by
  cases s <;> simp_all [Sm.late, Out.late, TraceSoft.siteE]

private theorem pf_endOff_late {s : Softmax.Site} {o : Nat} (h : Sm.endOff s = some (true, o)) :
    TraceCross.lateOf s = true := by
  cases s <;> simp_all [Sm.endOff, TraceCross.lateOf]

private theorem pf_endOff_le {s : Softmax.Site} {l : Bool} {o : Nat}
    (h : Sm.endOff s = some (l, o)) : o ≤ 6 := by
  cases s <;> simp only [Sm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    omega

private theorem pf_pre_le {s : Softmax.Site} {o : Nat} (h : Sm.pre s = some o) : o ≤ 3 := by
  cases s <;> simp only [Sm.pre, reduceCtorEq, Option.some.injEq] at h <;> omega

private theorem pf_clk_lt {s P o : Nat} (hs : s ≤ P) (ho : o + 1 < span) :
    clk p s o + 1 < clk p (P + 1) 0 := by
  have := Nat.mul_le_mul_left span hs
  unfold clk; rw [Nat.mul_add, Nat.mul_one]; omega

private theorem pf_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

private theorem pf_acq80 {g : Nat} :
    Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Softmax.cls, okPoll, sourceWaitSuccess]
  rename_i a b c d e
  cases c <;> simp

private theorem pf_tileN_some {c : Nat} (h : 0 < tileN p L c) :
    ∃ t, Thread.tileMap p L c = some t ∧ tileN p L c = t.n := by
  cases ht : Thread.tileMap p L c with
  | none => simp [tileN, ht] at h
  | some t => exact ⟨t, rfl, by simp [tileN, ht]⟩

/-- **A softmax lane past the rounds has made every P-full arrival of its tile.** -/
theorem pf_soft_late (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} (hy : y < L.threads)
    (hw : Iface.IsSoft L y) (hk : k ≤ (X.tr y).length) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩)))
    (hl : TraceCross.lateOf d.site = true) {t : Iface.Tile}
    (ht : Thread.tileMap p L (Iface.cta L y) = some t) :
    ∃ j ≤ k, ∃ d0 : Softmax.Control.D,
      Frame.stateAt (ctl p L) X y j = some (some (.inr ⟨.softmax, d0⟩)) ∧
      TraceSoft.Fin' t.n d0.v (TraceSoft.ctOf L X y j) 0 := by
  obtain ⟨j, hj, d0, hσ0, hs0⟩ := TraceCross.late_fin k d hk hσ hl
  have hno : TraceSoft.NoUb X y j := fun _ _ _ he => noUb_get hub he
  refine ⟨j, hj.le, d0, hσ0, ?_⟩
  exact TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS
    (hrb y hy) hy (pf_soft_warp hw) ht (by omega) hσ0 hno (by rw [hs0]; trivial)

/-- **A softmax state with `P` P-full arrivals, fewer than its tile's blocks**, is more than one
before `clk p (P + 1) 0`. -/
theorem pf_soft_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} (hy : y < L.threads)
    (hw : Iface.IsSoft L y) (hk : k ≤ (X.tr y).length) {σ : (ctl p L y).D}
    (hσ : Frame.stateAt (ctl p L) X y k = some (some σ))
    (hlt : (TraceSoft.ctOf L X y k).P < tileN p L (Iface.cta L y)) :
    time p L y (σ, cnt X y k) + 1 < clk p ((TraceSoft.ctOf L X y k).P + 1) 0 := by
  have hc1 := primeBase_le_clk p ((TraceSoft.ctOf L X y k).P + 1) 0
  have hsp := scanBase_le_primeBase p
  rcases σ with s | ⟨i, d⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have hr := pf_role_soft hw
  have hi := Thread.no_stub hp hX hy hσ
  rw [hr] at hi
  subst hi
  have h8 := pf_soft_warp hw
  have hno : TraceSoft.NoUb X y k := fun _ _ _ he => noUb_get hub he
  have hL := TraceSoft.ledger hp hX hy h8 hk hσ hno
  -- a late state contradicts the count
  have hnl : TraceCross.lateOf d.site = false := by
    cases hl : TraceCross.lateOf d.site
    · rfl
    · exfalso
      obtain ⟨t, ht, htn⟩ := pf_tileN_some (p := p) (L := L) (c := Iface.cta L y) (by omega)
      obtain ⟨j, hj, d0, -, hF⟩ := pf_soft_late hp hX hub hS hrb hy hw hk hσ hl ht
      have hm := take_countP_mono (X := X) (y := y) (arrivesOn (Softmax.bl L y 96)) hj
      simp only [TraceSoft.Fin'] at hF
      have : (TraceSoft.ctOf L X y j).P ≤ (TraceSoft.ctOf L X y k).P := hm
      omega
  show Sm.time p L y d (cnt X y k) + 1 < _
  unfold Sm.time
  rcases hpl : Sm.place (Sm.stage L y) d.site with _ | ⟨b, past, o⟩
  · simp only
    rcases hpre : Sm.pre d.site with _ | o
    · simp only
      rcases he : Sm.endOff d.site with _ | ⟨l, o⟩
      · simp only
        have hlate : Sm.late d.site = false := by rw [pf_late_eq]; exact hnl
        simp only [hlate, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact Nat.lt_of_lt_of_le (by omega) hc1
        · exact Nat.lt_of_lt_of_le (by omega) hc1
        · have hF := smFits hp hX hub hS hy hr k d hk hσ (hrb y hy k)
          have hb := fits_early hp hF (by simp only [TraceSoft.toE]; exact pf_outLate _ hlate)
          have hbal : Sm.ballots d.site ≤ 1 := by unfold Sm.ballots; split <;> omega
          have := pf_passTime_le scanBase (cnt X y k Execution.isShfl + Sm.ballots d.site)
            (Sm.coll d.site)
          simp only [shc] at hb
          unfold primeBase cmax at hc1
          unfold cnt at this ⊢
          omega
      · cases l
        · have := pf_endOff_le he
          simp only [endT, Bool.false_eq_true, ↓reduceIte]
          unfold clk pipeBase at hc1 ⊢; omega
        · rw [pf_endOff_late he] at hnl; cases hnl
    · have := pf_pre_le hpre
      simp only
      unfold clk pipeBase at hc1 ⊢; omega
  · simp only
    have hst : Sm.stage L y < 2 := by unfold Sm.stage; split <;> omega
    obtain ⟨hS1, hspan⟩ := pf_led_slot hL hst hpl
    have hcS : cnt X y k (Softmax.cls L y (.acquire 80)) = (TraceSoft.ctOf L X y k).S := by
      rw [pf_acq80]; rfl
    rw [hcS]
    apply pf_clk_lt _ hspan
    unfold slotOf; omega

end SoftP

/-! ## The correction lanes' P-full arrivals -/

section CorrP
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (statId barTmem isBarEv)

/-- A part site's slot is at most the lane's P-full arrivals of either stage. -/
private theorem pf_corr_slot (s : Correction.Site) (R : Nat) (st st' : Fin 2) (past : Bool)
    (h : Cr.part s = some (st', past)) :
    TraceCorr.cnt s R (.sb st') - (if past then 1 else 0) ≤ TraceCorr.cnt s R (.pF st) := by
  rcases TraceCorr.fin2 st' with rfl | rfl <;> rcases TraceCorr.fin2 st with rfl | rfl <;>
    cases s <;> simp only [Cr.part, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    first
    | (obtain ⟨rfl, rfl⟩ := h)
    | (obtain ⟨-, rfl⟩ := h)
  all_goals try (rename_i k; rcases TraceCorr.fin2 k with rfl | rfl)
  all_goals simp [TraceCorr.cnt, TraceCorr.vec, TraceCorr.first1, TraceCorr.final1]


private theorem pf_late_class {s : Correction.Site} (h : Corr.lateOf s = true) :
    Corr.IsRound s = false ∧ Corr.IsPost s = false ∧ Corr.IsPre s = false ∧ s ≠ .setmax := by
  cases s <;> simp_all [Corr.lateOf, Corr.IsRound, Corr.IsPost, Corr.IsPre]

private theorem pf_late_cnt (s : Correction.Site) (R r : Nat) (hl : Corr.lateOf s = true)
    (hnb : 1 + TraceCorr.cnt s R .b2 + TraceCorr.cnt s R (.sb 0) + TraceCorr.cnt s R (.sb 1) =
      Corr.baseB s + 2 * r) (st : Fin 2) : TraceCorr.cnt s R (.pF st) = r + 2 := by
  have h2 : ∀ k : Epilogue.Scan, Correction.scanLate k = true → k = .second ∨ k = .loop2 := by
    intro k hk; cases k <;> simp_all [Correction.scanLate]
  cases s <;> simp only [Corr.lateOf, Bool.false_eq_true] at hl
  all_goals first
    | (rename_i k _; obtain rfl | rfl := h2 k hl)
    | (rename_i k; obtain rfl | rfl := h2 k hl)
    | subst hl
  all_goals rcases TraceCorr.fin2 st with rfl | rfl <;>
    simp [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, Correction.scanLate,
      Corr.baseB] at hnb ⊢ <;> omega

/-- **A correction lane past its final stage has made `t.n + 1` arrivals on each P-full
object** (its rescale rounds' `t.n - 1`, the one before them and the final one). -/
theorem pf_corr_late (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} (hy : y < L.threads)
    (hw : Iface.IsCorr L y) (hk : k ≤ (X.tr y).length) {d : Correction.Control.D}
    (hσ : Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.correction, d⟩)))
    (hl : Corr.lateOf d.site = true) {t : Iface.Tile}
    (ht : Thread.tileMap p L (y / L.block) = some t) (st : Fin 2) :
    t.n + 1 = Iface.arrs L X y k (.pFull st) := by
  have hr := lagR_role_corr hw
  obtain ⟨hR0, hP0, hpre0, hsm⟩ := pf_late_class hl
  obtain ⟨-, R, hc⟩ := TraceCorr.ledgerU hp hX hy hw _ d hk hσ (lagR_noUb hub)
  obtain ⟨r, nv', -, hSide, -, hnb⟩ := (corrFits hp hX hub hSc hy hr k d hk hσ).2 (hrb y hy k)
    (.inr hsm)
  simp only [Corr.Side, hR0, hP0, hpre0, hl, Bool.false_eq_true, ↓reduceIte] at hSide
  have hnR := Corr.corr_rounds hp hy ht
  have hpos := tile_n_pos hp ht
  have hB := corr_bars hp hX hub hy hw k d hk hσ (.inr hsm)
  have hb2 := hc .b2
  have hs0 := hc (.sb 0)
  have hs1 := hc (.sb 1)
  have hpf := hc (.pF st)
  simp only [TraceCorr.Ob.f, Iface.pre, Fin.val_zero, Fin.val_one] at hb2 hs0 hs1 hpf
  simp only [Corr.bcnt] at hnb
  show t.n + 1 = ((X.tr y).take k).countP _
  rw [hpf]
  rw [hB, hb2, hs0, hs1] at hnb
  have := pf_late_cnt d.site R r hl (by omega) st
  omega


private theorem pf_nb_cls {g : Nat} (hw : Iface.IsCorr L g) (st : Fin 2) :
    Correction.cls L g (.nb st) = Execution.isBarId (statId st.val (Iface.warp L g - 8)) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id c md =>
    simp only [Correction.cls, Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
    by_cases h : id = statId st.val (Iface.warp L g - 8) <;> simp [h]
  all_goals rfl

private theorem pf_crLate (s : Correction.Site) : Cr.late s = Corr.lateOf s := by
  cases s <;> simp only [Cr.late, Corr.lateOf] <;> rename_i k <;> cases k <;> rfl

private theorem pf_siteE_late {s : Correction.Site} (h : Cr.late s = false) :
    Out.late (Corr.siteE s) = false := by
  cases s <;> simp_all [Cr.late, Out.late, Corr.siteE]

/-- **A correction state with `P` arrivals on P-full object `st`, fewer than its tile's
blocks**, is more than one before `clk p (P + 1) 0`. -/
theorem pf_corr_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} (hy : y < L.threads)
    (hw : Iface.IsCorr L y) (hk : k ≤ (X.tr y).length) {σ : (ctl p L y).D}
    (hσ : Frame.stateAt (ctl p L) X y k = some (some σ)) (st : Fin 2)
    (hlt : Iface.arrs L X y k (.pFull st) < tileN p L (Iface.cta L y)) :
    time p L y (σ, cnt X y k) + 1 < clk p (Iface.arrs L X y k (.pFull st) + 1) 0 := by
  have hc1 := primeBase_le_clk p (Iface.arrs L X y k (.pFull st) + 1) 0
  have hsp := scanBase_le_primeBase p
  rcases σ with s | ⟨i, d⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have hr := lagR_role_corr hw
  have hi := Thread.no_stub hp hX hy hσ
  rw [hr] at hi
  subst hi
  obtain ⟨-, R, hc⟩ := TraceCorr.ledgerU hp hX hy hw _ d hk hσ (lagR_noUb hub)
  have hpf := hc (.pF st)
  simp only [TraceCorr.Ob.f, Iface.pre] at hpf
  have hP : Iface.arrs L X y k (.pFull st) = TraceCorr.cnt d.site R (.pF st) := hpf
  -- a late state contradicts the count
  have hnl : Corr.lateOf d.site = false := by
    cases hl : Corr.lateOf d.site
    · rfl
    · exfalso
      obtain ⟨t, ht, htn⟩ := pf_tileN_some (p := p) (L := L) (c := Iface.cta L y) (by omega)
      have := pf_corr_late hp hX hub hSc hrb hy hw hk hσ hl ht st
      omega
  show Cr.time p L y d (cnt X y k) + 1 < _
  unfold Cr.time
  rcases hpt : Cr.part d.site with _ | ⟨st', past⟩
  · simp only
    rcases he : Cr.endOff d.site with _ | ⟨l, o⟩
    · simp only
      have hlate : Cr.late d.site = false := by rw [pf_crLate]; exact hnl
      simp only [hlate, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0 h1
      · exact Nat.lt_of_lt_of_le (by omega) hc1
      · exact Nat.lt_of_lt_of_le (by omega) hc1
      · have hrr : Role.ofWarp (Thread.warp L y) = .correction := hr
        obtain ⟨r, nv', hF, -⟩ := (corrFits hp hX hub hSc hy hrr k d hk hσ).2 (hrb y hy k)
          (.inr h0)
        have hb := fits_early hp hF (pf_siteE_late hlate)
        have hbal : Cr.ballots d.site ≤ 1 := by unfold Cr.ballots; split <;> omega
        have := pf_passTime_le scanBase (cnt X y k Execution.isShfl + Cr.ballots d.site)
          (Cr.coll d.site)
        simp only [shc] at hb
        unfold primeBase cmax at hc1
        unfold cnt at this ⊢
        omega
    · obtain ⟨hl, ho⟩ := lagR_endOff_late he
      cases l
      · simp only [endT, Bool.false_eq_true, ↓reduceIte]
        unfold clk pipeBase at hc1 ⊢; omega
      · rw [pf_crLate] at hl; rw [hl] at hnl; cases hnl
  · simp only
    have hslot := pf_corr_slot d.site R st st' past hpt
    have hsb := hc (.sb st')
    simp only [TraceCorr.Ob.f, Iface.pre] at hsb
    have hcn : cnt X y k (Correction.cls L y (.nb st')) = TraceCorr.cnt d.site R (.sb st') := by
      rw [pf_nb_cls hw]; exact hsb
    rw [hcn, hP]
    have hoff := lagR_corr_off d.site
    have hst' := st'.isLt
    apply pf_clk_lt _ (by simp only [span, bandC]; omega)
    unfold slotOf; omega

end CorrP

/-! ## The lag of the P-full objects -/

section PFull
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-- An exited softmax lane of a CTA with tile `t` made `t.n` P-full arrivals before its exit. -/
theorem pf_soft_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {y j pc : Nat} (hy : y < L.threads) (hw : Iface.IsSoft L y)
    (he : X.get (y, j) = some ⟨pc, .exit⟩) {t : Iface.Tile}
    (htm : Thread.tileMap p L (Iface.cta L y) = some t) :
    ∃ j' ≤ (X.tr y).length, (TraceSoft.ctOf L X y j').P = t.n := by
  have h8 := pf_soft_warp hw
  have hkl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dy, hσy⟩ := TraceSoft.soft_state hp hX ht h8 he (fun f h => by cases h) (by simp)
  obtain ⟨hEy, -⟩ := TraceSoft.ev_at hp hX hy he (fun f h => by cases h) hσy
  have hsy : ∃ l, dy.site = .exit l := by
    rcases dy with ⟨site, v, kk, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
      Softmax.tcLdOrUb] at hEy
    simp_all
  obtain ⟨l, hl⟩ := hsy
  cases l
  · exact (TraceCross.exit_late hp hX hS (hrb y hy) hy h8 hkl hσy htm hl).elim
  obtain ⟨j', hj', d0, -, hF⟩ :=
    pf_soft_late hp hX hub hS hrb hy hw hkl.le hσy (by rw [hl]; rfl) htm
  exact ⟨j', by omega, hF.2.2.2.2.1⟩

/-- An exited correction lane of a CTA with tile `t` made `t.n + 1` arrivals on each P-full
object before its exit. -/
theorem pf_corr_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y j pc : Nat} (hy : y < L.threads)
    (hw : Iface.IsCorr L y) (he : X.get (y, j) = some ⟨pc, .exit⟩) {t : Iface.Tile}
    (htm : Thread.tileMap p L (y / L.block) = some t) (st : Fin 2) :
    t.n + 1 = Iface.arrs L X y j (.pFull st) := by
  have hr := lagR_role_corr hw
  have hu : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  have hkl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  rcases Thread.role_at hp hX ht he hu hr with ⟨s, hs⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hy he hu ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only [reduceCtorEq] at h
  obtain ⟨t', ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hu hσ
  have hev := Correction.Control.shape hp hat hinv hc hf hu
  obtain ⟨l, hl⟩ := TraceCorr.exit_site hev
  cases l
  · exfalso
    obtain ⟨r, nv', hFit, -⟩ := (corrFits hp hX hub hSc hy hr j d hkl.le hσ).2 (hrb y hy j)
      (.inl hkl)
    have hx := fits_exit_tile (l := false) hp hy hFit (by simp only [Corr.toE, hl, Corr.siteE])
    rw [htm] at hx
    cases hx
  exact pf_corr_late hp hX hub hSc hrb hy hw hkl.le hσ (by rw [hl]; rfl) htm st

/-- The bound of the `k`-th P-full production: the start of slot `k`. -/
@[expose] def pTau (p : Params) (_c k : Nat) : Nat := if k = 0 then 2 else clk p k 0

private theorem pf_two_le_clk (p : Params) (s o : Nat) : 2 ≤ clk p s o := by
  unfold clk pipeBase primeBase scanBase; omega

private theorem pf_clk_mono {s s' : Nat} (o : Nat) (h : s ≤ s') : clk p s o ≤ clk p s' o := by
  have := Nat.mul_le_mul_left span h
  unfold clk; omega

private theorem pf_pTau_mono (c : Nat) : Monotone (pTau p c) := by
  intro a b hab
  unfold pTau
  have := pf_two_le_clk p b 0
  split_ifs
  · omega
  · omega
  · omega
  · exact pf_clk_mono 0 hab

private theorem pf_tileN_eq {c : Nat} {t : Iface.Tile} (h : Thread.tileMap p L c = some t) :
    tileN p L c = t.n := by
  simp [tileN, h]

private theorem pf_tileN_none {c : Nat} (h : Thread.tileMap p L c = none) :
    tileN p L c = 0 := by
  simp [tileN, h]

/-- A softmax lane's P-full arrivals on its stage's object are its ledger's `P`. -/
private theorem pf_soft_arrs {y k : Nat} (hw : Iface.IsSoft L y) {st : Fin 2}
    (hs : Iface.softStage L y = st.val) :
    Iface.arrs L X y k (.pFull st) = (TraceSoft.ctOf L X y k).P := by
  have h8 := pf_soft_warp hw
  have hb := TraceSoft.bl_obj h8 (o := 96) (by omega)
  have hsf : TraceSoft.sf L y = st := by
    apply Fin.ext
    show Iface.softStage L y % 2 = st.val
    have := st.isLt
    omega
  simp only [TraceSoft.objOf, hsf] at hb
  simp only [Iface.arrs, arrivals, Iface.pre, TraceSoft.ctOf, TraceSoft.ctL, hb]

/-- **The lag of P-full object `st`**: the softmax lanes' and the correction lanes' `k`-th
arrival is before slot `k`; the MMA lane polls for it in slot `k`. -/
theorem lag_pFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hSm : TraceScanMma.MmaSched p L S) (hS : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.pFull st) τ total := by
  refine lagR_split fun hub => ?_
  have hpa : ∀ {y k}, y < L.threads →
      prodAt L X y k (.pFull st) = Iface.arrs L X y k (.pFull st) := fun hy =>
    lagR_prodAt hf hy rfl id id
  refine ⟨pTau p, tileN p L, mbarLag_of hp hX ht pf_pTau_mono (fun _ => by simp [pTau]) ?_ ?_
    ?_ ?_⟩
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨t, -, -, hle⟩ := pf_mma_wait hp hX hub' hSm hrb hg hb hpd hσ (.inl rfl) hpoll
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, pTau, Nat.sub_zero,
      Nat.add_one_ne_zero, ↓reduceIte]
    exact hle
  · -- early
    intro y k σ hy hmk _ hk hσ hlt
    rw [hpa hy] at hlt ⊢
    simp only [pTau, Nat.add_one_ne_zero, ↓reduceIte]
    rcases hmk.1 with (⟨hw, hs⟩ | hw) | hw | hw
    · rw [pf_soft_arrs hw hs] at hlt ⊢
      exact pf_soft_early hp hX hub hS hrb hy hw hk hσ hlt
    · exact pf_corr_early hp hX hub hSc hrb hy hw hk hσ st hlt
    · exact hw.elim
    · exact hw.elim
  · -- exit
    intro y j pc hy hmk hex
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [pf_tileN_none htm]
    | some t =>
      rw [pf_tileN_eq htm, ← prodAt_length, hpa hy]
      rcases hmk.1 with (⟨hw, hs⟩ | hw) | hw | hw
      · obtain ⟨j', hj', hP⟩ := pf_soft_exit hp hX ht hub hS hrb hy hw hex htm
        rw [← pf_soft_arrs (k := j') hw hs] at hP
        have := take_countP_mono (X := X) (y := y)
          (arrivesOn ((Iface.Mb.pFull st).loc L (Iface.cta L y))) hj'
        simp only [Iface.arrs, arrivals, Iface.pre] at hP ⊢
        omega
      · have h1 := pf_corr_exit hp hX ht hub hSc hrb hy hw hex htm st
        have hj : j ≤ (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1.le
        have := take_countP_mono (X := X) (y := y)
          (arrivesOn ((Iface.Mb.pFull st).loc L (Iface.cta L y))) hj
        simp only [Iface.arrs, arrivals, Iface.pre] at h1 ⊢
        omega
      · exact hw.elim
      · exact hw.elim
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨t, htm, hlt, -⟩ := pf_mma_wait hp hX hub' hSm hrb hg hb hpd hσ (.inl rfl) hpoll
    rw [pf_tileN_eq htm]
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.sub_zero]
    omega

end PFull

end PFullAll

/-! ## The credit lag (`Iface.MbarLag … (.credit st)`) -/

section CreditAll
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## The credit bounds -/

section CrArith
open PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX.Kernels.TmlFa4Fwd.Proof.TraceCorr (cnt vec final1 first1)
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan.Corr (IsRound IsPost IsPre baseB)

/-- The bound of the `k`-th credit production of stage `st` in a CTA whose tile has `n` blocks:
the correction lanes' `k`-th arrival is in slot `k - 1` (stage 0, below offset 2048) or slot `k`
(stage 1, below offset 1536); the last (`k = n + 1`) is in the final stage, before the end. -/
@[expose] def crTauN (p : Params) (st : Fin 2) (n k : Nat) : Nat :=
  if k = 0 then 2 else if k ≤ n then clk p (k - 1 + st.val) (2048 - 512 * st.val)
  else doneBase p

private theorem cr_lt {x b o o' : Nat} (h : x < b ∧ o + 1 < 4096 ∨ x ≤ b ∧ o + 1 < o') :
    clk p (slotOf p x) o + 1 < clk p b o' := by
  have hs : slotOf p x ≤ x := by unfold slotOf; omega
  unfold clk span
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := Nat.mul_le_mul_left 4096 (show slotOf p x + 1 ≤ b by omega)
    omega
  · have := Nat.mul_le_mul_left 4096 (show slotOf p x ≤ b by omega)
    omega

-- The arithmetic of `cr2_cr_part` at one site.
set_option hygiene false in
local macro "cr_fin" : tactic => `(tactic| (
  intro hc
  simp only [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1, Time.Cr.tailOff,
    Time.Cr.roundOff,
    TraceScan.Corr.IsRound, TraceScan.Corr.IsPost, TraceScan.Corr.baseB,
    Option.getD_some, Option.getD_none, Time.bandC, Fin.val_zero, Fin.val_one, Fin.isValue,
    ite_true, ite_false, Bool.false_eq_true, ↓reduceIte] at hB hS hlt hc ⊢
  exact cr_lt (by omega)))

/-- **A correction round or final site** that has made `c ≤ n` credit arrivals of stage `st`
is more than one before the bound of the next. -/
private theorem cr2_cr_part {s : Correction.Site} {R r n : Nat} {st st' : Fin 2} {past : Bool}
    (hpart : Cr.part s = some (st', past))
    (hB : 1 + cnt s R .b2 + cnt s R (.sb 0) + cnt s R (.sb 1) = baseB s + 2 * r)
    (hS : if IsRound s then r + 2 ≤ n else if IsPost s then r + 1 = n else r = 0)
    (hlt : cnt s R (.cr st) < n + 1) :
    clk p (slotOf p (cnt s R (.sb st') - if past then 1 else 0))
        (bandC st'.val + (Cr.tailOff s).getD (Cr.roundOff s)) + 1 <
      crTauN p st n (cnt s R (.cr st) + 1) := by
  have hdone : clk p (bmax p) 4095 + 2 ≤ doneBase p := by
    unfold doneBase endBase tailBase clk span; omega
  have hA : clk p (slotOf p (cnt s R (.sb st') - if past then 1 else 0))
      (bandC st'.val + (Cr.tailOff s).getD (Cr.roundOff s)) + 1 < doneBase p := by
    have ho := lagR_corr_off s
    have hst := st'.isLt
    have hbc : bandC st'.val ≤ 1792 := by unfold bandC; omega
    have : slotOf p (cnt s R (.sb st') - if past then 1 else 0) ≤ bmax p := by
      unfold slotOf; omega
    have := Nat.mul_le_mul_left span this
    unfold clk at hdone ⊢; unfold span at *; omega
  suffices hB' : cnt s R (.cr st) + 1 ≤ n →
      clk p (slotOf p (cnt s R (.sb st') - if past then 1 else 0))
        (bandC st'.val + (Cr.tailOff s).getD (Cr.roundOff s)) + 1 <
        clk p (cnt s R (.cr st) + st.val) (2048 - 512 * st.val) by
    generalize clk p (slotOf p (cnt s R (.sb st') - if past then 1 else 0))
      (bandC st'.val + (Cr.tailOff s).getD (Cr.roundOff s)) = x at hA hB' ⊢
    have h0 : cnt s R (.cr st) + 1 ≠ 0 := by omega
    unfold crTauN
    simp only [h0, ↓reduceIte]
    split_ifs with h2
    · exact hB' h2
    · exact hA
  clear hA hdone
  cases s <;> simp only [Cr.part, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hpart
  all_goals (obtain ⟨h1, h2⟩ := hpart; subst h1; subst h2)
  case rld a c | rldw a c | rst a c =>
    have := c.isLt
    rcases TraceCorr.fin2 a with rfl | rfl <;> rcases TraceCorr.fin2 st with rfl | rfl <;>
      cr_fin
  case fld a c | fwl a c =>
    have := c.isLt
    rcases TraceCorr.fin2 a with rfl | rfl <;> rcases TraceCorr.fin2 st with rfl | rfl <;>
      cr_fin
  case fst a c h =>
    have := c.isLt
    rcases TraceCorr.fin2 a with rfl | rfl <;> rcases TraceCorr.fin2 h with rfl | rfl <;>
      rcases TraceCorr.fin2 st with rfl | rfl <;> cr_fin
  case rarr a b | fw a b | fdone a b =>
    rcases TraceCorr.fin2 a with rfl | rfl <;> rcases TraceCorr.fin2 b with rfl | rfl <;>
      rcases TraceCorr.fin2 st with rfl | rfl <;> cr_fin
  case free | farr0 => rcases TraceCorr.fin2 st with rfl | rfl <;> cr_fin
  all_goals
    rename_i a
    rcases TraceCorr.fin2 a with rfl | rfl <;> rcases TraceCorr.fin2 st with rfl | rfl <;> cr_fin

/-- A site with a stage part is a rescale-round, final or pre-round site. -/
private theorem cr_part_cls {s : Correction.Site} {st' : Fin 2} {past : Bool}
    (h : Cr.part s = some (st', past)) : IsRound s = true ∨ IsPost s = true ∨ IsPre s = true := by
  cases s <;> simp_all [Cr.part, IsRound, IsPost, IsPre]

/-- A second-pass or end site after it has made all its credit arrivals: `2 + R` with `R` the
rounds (`R + 1 = n` blocks). -/
private theorem cr_late_cnt {s : Correction.Site} {R r n : Nat} {st : Fin 2}
    (hl : TraceScan.Corr.lateOf s = true)
    (hB : 1 + cnt s R .b2 + cnt s R (.sb 0) + cnt s R (.sb 1) = baseB s + 2 * r)
    (hr : r + 1 = n) : cnt s R (.cr st) = n + 1 := by
  cases s <;> simp only [TraceScan.Corr.lateOf, Bool.false_eq_true] at hl
  all_goals
    simp only [TraceCorr.cnt, hl, ↓reduceIte, baseB] at hB ⊢
    rcases TraceCorr.fin2 st with rfl | rfl <;>
      simp only [TraceCorr.vec, TraceCorr.final1] at hB ⊢ <;> omega

theorem cr_late_of {s : Correction.Site} (h : Cr.late s = true) :
    TraceScan.Corr.lateOf s = true := by
  cases s <;> simp_all [Cr.late, TraceScan.Corr.lateOf, Correction.scanLate]
  all_goals exact h

theorem cr_endOff_late {s : Correction.Site} {o : Nat} (h : Cr.endOff s = some (true, o)) :
    TraceScan.Corr.lateOf s = true := by
  cases s <;> simp_all [Cr.endOff, TraceScan.Corr.lateOf]

theorem cr_endOff_le {s : Correction.Site} {l : Bool} {o : Nat}
    (h : Cr.endOff s = some (l, o)) : o ≤ 6 := by
  cases s <;> simp only [Cr.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    omega

theorem cr_tau_ge (st : Fin 2) (n k : Nat) (hk : k ≠ 0) :
    primeBase p + 1024 ≤ crTauN p st n k := by
  unfold crTauN
  simp only [hk, ↓reduceIte]
  split_ifs
  · exact primeBase_le_clk p _ _
  · unfold doneBase endBase tailBase clk pipeBase; omega

end CrArith

/-! ## The correction lanes before their next credit arrival -/

section CrEarly
open PTX.Kernels.TmlFa4Fwd.Proof.Time
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (statId barTmem isBarEv)

private theorem cr_nb_cls {g : Nat} (hw : Iface.IsCorr L g) (st : Fin 2) :
    Correction.cls L g (.nb st) = Execution.isBarId (statId st.val (Iface.warp L g - 8)) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id c md =>
    simp only [Correction.cls, Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
    by_cases h : id = statId st.val (Iface.warp L g - 8) <;> simp [h]
  all_goals rfl

private theorem cr_siteE_late {s : Correction.Site} (h : Cr.late s = false) :
    Out.late (Corr.siteE s) = false := by
  cases s <;> simp_all [Cr.late, Out.late, Corr.siteE]

private theorem cr_vote_le (X : Execution) (g k : Nat) : cnt X g k isVote ≤ vtc X g k := by
  unfold cnt vtc
  apply List.countP_mono_left
  intro x _ h
  obtain ⟨pc, kd⟩ := x
  cases kd <;> simp_all [isVote, isVoteE]

private theorem cr_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

theorem cr_n_lt (hp : Pre p L m) {c : Nat} {t : Iface.Tile}
    (ht : Thread.tileMap p L c = some t) : t.n < 2 ^ 31 := by
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some ht
  have hkl := (hp.lengths b hW.1).2.2
  simp only [Thread.workTile, Thread.tileBlocks]
  omega

/-- **A correction state of a CTA with tile `t`** that has made `c ≤ t.n` credit arrivals of
stage `st` is more than one before the bound of the next. -/
theorem cr_corr_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat}
    {σ : (Thread.ctl p L y).D} (hy : y < L.threads) (hc : Iface.IsCorr L y)
    (hk : k ≤ (X.tr y).length) (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some σ))
    {t : Iface.Tile} (ht : Thread.tileMap p L (Iface.cta L y) = some t) {st : Fin 2}
    (hlt : Iface.arrs L X y k (.credit st) < t.n + 1) :
    time p L y (σ, cnt X y k) + 1 < crTauN p st t.n (Iface.arrs L X y k (.credit st) + 1) := by
  have hge := cr_tau_ge (p := p) st t.n (Iface.arrs L X y k (.credit st) + 1) (by omega)
  have hsp := scanBase_le_primeBase p
  rcases σ with s | ⟨i, dd⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have hi := Thread.no_stub hp hX hy hσ
  have hr : Role.ofWarp (Thread.warp L y) = .correction := TraceCorr.role_corr hc
  rw [hr] at hi
  subst hi
  change Cr.time p L y dd (cnt X y k) + 1 < _
  by_cases h0 : dd.site = .setmax
  · simp only [Cr.time, h0, Cr.part, Cr.endOff, ↓reduceIte]
    unfold scanBase at hsp ⊢; omega
  have hno : TraceCorr.NoUb X y k := fun _ _ _ he => noUb_get hub he
  obtain ⟨-, R, hR⟩ := TraceCorr.ledgerU hp hX hy hc k dd hk hσ hno
  obtain ⟨r, nv', hF, hSide, -, hnb⟩ :=
    (corrFits hp hX hub hSc hy hr k dd hk hσ).2 (hrb y hy k) (.inr h0)
  have hbars := corr_bars hp hX hub hy hc k dd hk hσ (.inr h0)
  have hB : 1 + TraceCorr.cnt dd.site R .b2 + TraceCorr.cnt dd.site R (.sb 0) +
      TraceCorr.cnt dd.site R (.sb 1) = Corr.baseB dd.site + 2 * r := by
    rw [← hR .b2, ← hR (.sb 0), ← hR (.sb 1)]
    simp only [TraceCorr.Ob.f, Iface.pre]
    have : Corr.bcnt X y k = ((X.tr y).take k).countP isBarEv := rfl
    rw [← hnb, this, hbars]
    rfl
  have hcr : Iface.arrs L X y k (.credit st) = TraceCorr.cnt dd.site R (.cr st) := hR (.cr st)
  rw [hcr] at hlt hge ⊢
  have hy' : y / L.block = Iface.cta L y := rfl
  have hnR := Corr.corr_rounds hp hy (t := t) (by rw [hy']; exact ht)
  have hbl := Corr.corr_blocks hp hy (t := t) (by rw [hy']; exact ht)
  have hpos := tile_n_pos hp ht
  have hbl' : (Corr.refBlocks p L y).toNat = t.n := by
    rw [hbl, Arith32.toNat_W (by have := cr_n_lt hp ht; omega)]
  have hS : if Corr.IsRound dd.site then r + 2 ≤ t.n else if Corr.IsPost dd.site then
      r + 1 = t.n else if Corr.IsPre dd.site then r = 0 else
      r = if Corr.lateOf dd.site then t.n - 1 else 0 := by
    unfold Corr.Side at hSide
    split_ifs at hSide ⊢ <;>
      first
      | exact hbl' ▸ hSide.2.2.1
      | (rw [hSide.2, hnR]; omega)
      | exact hSide.2
      | (rw [hSide, hnR])
      | exact hSide
  unfold Cr.time
  rcases hpa : Cr.part dd.site with _ | ⟨st', past⟩
  · have hnr : Corr.IsRound dd.site = false ∧ Corr.IsPost dd.site = false ∧
        Corr.IsPre dd.site = false := by
      rcases dd with ⟨site, v, kk⟩
      simp only at hpa ⊢
      cases site <;> simp_all [Cr.part, Corr.IsRound, Corr.IsPost, Corr.IsPre]
    simp only [hnr.1, hnr.2.1, hnr.2.2, Bool.false_eq_true, ↓reduceIte] at hS
    rcases he : Cr.endOff dd.site with _ | ⟨l, o⟩
    · simp only [h0, ↓reduceIte]
      split_ifs with h1 hl
      · unfold scanBase at hsp ⊢; omega
      · have hl' := cr_late_of hl
        simp only [hl', ↓reduceIte] at hS
        have := cr_late_cnt (st := st) (n := t.n) hl' hB (by omega)
        omega
      · have hl0 : Cr.late dd.site = false := by simpa using hl
        have hb := fits_early hp hF (cr_siteE_late hl0)
        have hv := cr_vote_le X y k
        have hbal : Cr.ballots dd.site ≤ 1 := by unfold Cr.ballots; split <;> omega
        have := cr_passTime_le scanBase (cnt X y k Execution.isShfl + Cr.ballots dd.site)
          (Cr.coll dd.site)
        simp only [shc] at hb
        unfold cnt at this hv ⊢
        unfold primeBase cmax at hge
        omega
    · cases l
      · have := cr_endOff_le he
        simp only [endT, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hl' := cr_endOff_late he
        simp only [hl', ↓reduceIte] at hS
        have := cr_late_cnt (st := st) (n := t.n) hl' hB (by omega)
        omega
  · simp only
    have hsb : cnt X y k (Correction.cls L y (.nb st')) = TraceCorr.cnt dd.site R (.sb st') := by
      rw [cr_nb_cls hc st', ← hR (.sb st')]
      rfl
    rw [hsb]
    refine cr2_cr_part hpa hB ?_ hlt
    rcases cr_part_cls hpa with h | h | h
    · simpa [h] using hS
    · have h' : Corr.IsRound dd.site = false := by
        cases hh : Corr.IsRound dd.site
        · rfl
        · rcases dd with ⟨site, v, kk⟩
          cases site <;> simp_all [Corr.IsRound, Corr.IsPost]
      simpa [h, h'] using hS
    · have h' : Corr.IsRound dd.site = false ∧ Corr.IsPost dd.site = false := by
        rcases dd with ⟨site, v, kk⟩
        cases site <;> simp_all [Corr.IsRound, Corr.IsPost, Corr.IsPre]
      simpa [h, h'.1, h'.2] using hS

end CrEarly

/-! ## The softmax lanes' credit polls -/

section SoftC
open PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem cr_soft_warp {g : Nat} (hw : Iface.IsSoft L g) : Thread.warp L g < 8 := hw

private theorem cr_role_soft {g : Nat} (hw : Iface.IsSoft L g) :
    Role.ofWarp (Thread.warp L g) = .softmax := by
  have h := cr_soft_warp hw
  unfold Role.ofWarp; simp [h]

private theorem cr_sf {g : Nat} {st : Fin 2} (hs : Iface.softStage L g = st.val) :
    TraceSoft.sf L g = st := by
  apply Fin.ext
  show Iface.softStage L g % 2 = st.val
  have := st.isLt
  omega

/-- A softmax lane's poll of a credit object is at the credit poll before the rounds, at a
round's end or at the end. -/
theorem cr_softPollC (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {g : Nat} (hpd : Frame.Pending L X g) (hw : Iface.IsSoft L g)
    {σ : (Thread.ctl p L g).D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length = some (some σ)) {st : Fin 2}
    {δ : Nat}
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.credit st).loc L (Iface.cta L g))
      δ) :
    ∃ d : Softmax.Control.D, σ = .inr ⟨.softmax, d⟩ ∧
      (d.site = .wq ∨ (∃ r, d.site = .pwend r) ∨ ∃ l, d.site = .wend l) := by
  obtain ⟨i, d, rfl, hi, t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, hee⟩ :=
    lagR_pollRole hp hX hub hpd hσ hpoll
  rw [cr_role_soft hw] at hi
  subst hi
  obtain ⟨pce, kd⟩ := e
  simp only [Event.mk.injEq] at hee
  obtain ⟨-, rfl⟩ := hee
  have hE := Softmax.Control.shape hp hpd.1 hat hinv.1 hc hf
  have h8 := cr_soft_warp hw
  refine ⟨d, rfl, ?_⟩
  have key : ∀ o, (o = 192 ∨ o = 80 ∨ o = 320 ∨ o = 336 ∨ o = 96 ∨ o = 112) →
      Softmax.bl L g o = (Iface.Mb.credit st).loc L (Iface.cta L g) → o = 192 := by
    intro o ho h
    have := TraceSoft.bl_named h8 ho h
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [TraceSoft.objOf] at this ⊢
  obtain ⟨hps, hml⟩ := TraceSoft.sev_poll hE rfl
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [TraceSoft.PollSite] at hps
  case wq => exact .inl rfl
  case pwend r => exact .inr (.inl ⟨r, rfl⟩)
  case wend l => exact .inr (.inr ⟨l, rfl⟩)
  all_goals
    have := key _ (by simp [Softmax.pollOff]) hml.symm
    simp [Softmax.pollOff] at this

/-- **The credit polls of a second-pass softmax state**: one before the rounds and one per
round, `t.n + 1`. -/
theorem cr_late_C (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S) {g : Nat}
    (hrb : ∀ k, RecvBefore L X S g k) (hg : g < L.threads) (hw : Iface.warp L g < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L g) = some t) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      TraceCross.lateOf d.site = true → (∀ l, d.site ≠ .barEnd l) → (∀ l, d.site ≠ .exit l) →
      (TraceSoft.ctOf L X g k).C = t.n + 1 := by
  intro k
  induction k with
  | zero =>
    intro d _ h
    rw [Thread.stateAt_zero_br] at h; simp at h
  | succ k ih =>
    intro d hk hσ hl hb he'
    have hd : d.site ≠ .setmax := by intro h; rw [h] at hl; cases hl
    obtain ⟨n', d0, e, hn', hσ0, he, hs⟩ := TraceSoft.back hσ hk hd
    have hnk : n' = k := by omega
    subst hnk
    have hub0 := noUb_get hub he
    obtain ⟨hE0, -⟩ := TraceSoft.ev_at hp hX hg he hub0 hσ0
    rw [TraceSoft.ctOf_succ he]
    have hC : okPoll (Softmax.bl L g 192) e = false := by
      cases hok : okPoll (Softmax.bl L g 192) e
      · rfl
      exfalso
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [okPoll, sourceWaitSuccess] at hok
      rename_i ml par ok acq sc
      cases ok
      · simp at hok
      obtain ⟨hps, -⟩ := TraceSoft.sev_poll hE0 rfl
      rcases TraceCross.late_pred hs hl with h | h
      · rcases d0 with ⟨site, v, kk, acc⟩
        cases site <;> simp only [TraceSoft.PollSite, TraceCross.lateOf] at hps h
        all_goals simp_all [Softmax.Control.succ, Softmax.Control.D.mk']
        all_goals (subst hs; simp_all)
      · rw [h] at hps; exact hps
    simp only [TraceSoft.tick, hC, TraceSoft.b2n, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero]
    rcases TraceCross.late_pred hs hl with h | h
    · have hb0 : ∀ l, d0.site ≠ .barEnd l := by
        intro l h0
        rcases d0 with ⟨site, v, kk, acc⟩
        simp only at h0; subst h0
        simp only [Softmax.Control.succ, Option.some.injEq] at hs
        subst hs
        exact he' l rfl
      have he0 : ∀ l, d0.site ≠ .exit l := by
        intro l h0
        rcases d0 with ⟨site, v, kk, acc⟩
        simp only at h0; subst h0
        simp [Softmax.Control.succ] at hs
      exact ih d0 (by omega) hσ0 h hb0 he0
    · have hno : TraceSoft.NoUb X g n' := fun _ _ _ he => noUb_get hub he
      have hF := TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS
        hrb hg hw hT (by omega) hσ0 hno (by rw [h]; trivial)
      exact hF.2.2.1

end SoftC

/-! ## The lag of the credit objects -/

section Credit
open PTX.Kernels.TmlFa4Fwd.Proof.Time

/-- The bound of the `k`-th credit production of stage `st` in CTA `c`. -/
@[expose] def crTau (p : Params) (L : Launch) (st : Fin 2) (c k : Nat) : Nat :=
  crTauN p st (tileN p L c) k

/-- The credit productions of each correction lane of CTA `c`: one per block and the final
one, none without a tile. -/
@[expose] def crTotal (p : Params) (L : Launch) (c : Nat) : Nat :=
  if (Thread.tileMap p L c).isSome then tileN p L c + 1 else 0

private theorem cr_tileN_eq {c : Nat} {t : Iface.Tile} (h : Thread.tileMap p L c = some t) :
    tileN p L c = t.n := by
  simp [tileN, h]

private theorem cr_total_eq {c : Nat} {t : Iface.Tile} (h : Thread.tileMap p L c = some t) :
    crTotal p L c = t.n + 1 := by
  simp [crTotal, tileN, h]

private theorem cr_total_none {c : Nat} (h : Thread.tileMap p L c = none) :
    crTotal p L c = 0 := by
  simp [crTotal, h]

private theorem cr_tileN_le (c : Nat) : tileN p L c ≤ bmax p := by
  cases h : Thread.tileMap p L c with
  | none => simp [tileN, h]
  | some t => rw [cr_tileN_eq h]; exact tile_n_le_bmax h

private theorem cr_clk_mono {s s' o o' : Nat} (h : s ≤ s') (ho : o ≤ o') :
    clk p s o ≤ clk p s' o' := by
  have := Nat.mul_le_mul_left span h
  unfold clk; omega

theorem cr_tau_mono (st : Fin 2) (c : Nat) : Monotone (crTau p L st c) := by
  intro a b hab
  have hn := cr_tileN_le (p := p) (L := L) c
  have hst := st.isLt
  have hlo : ∀ s o, 2 ≤ clk p s o := fun s o => by
    unfold clk pipeBase primeBase scanBase; omega
  have hdone : clk p (bmax p) 4095 + 2 ≤ doneBase p := by
    unfold doneBase endBase tailBase clk span; omega
  have hhi : ∀ k, 1 ≤ k → k ≤ tileN p L c →
      clk p (k - 1 + st.val) (2048 - 512 * st.val) + 2 ≤ doneBase p := fun k h1 h2 => by
    have := cr_clk_mono (p := p) (show k - 1 + st.val ≤ bmax p by omega)
      (show 2048 - 512 * st.val ≤ 4095 by omega)
    omega
  have h2d : 2 ≤ doneBase p := by have := hlo (bmax p) 4095; omega
  show crTauN p st (tileN p L c) a ≤ crTauN p st (tileN p L c) b
  unfold crTauN
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [ha, hb]
    · by_cases hb' : b ≤ tileN p L c
      · simp only [ha, hb, hb', ↓reduceIte]; exact hlo _ _
      · simp only [ha, hb, hb', ↓reduceIte]; exact h2d
  · by_cases ha' : a ≤ tileN p L c
    · by_cases hb' : b ≤ tileN p L c
      · simp only [ha, ha', hb', show ¬ b = 0 by omega, ↓reduceIte]
        exact cr_clk_mono (by omega) le_rfl
      · simp only [ha, ha', hb', show ¬ b = 0 by omega, ↓reduceIte]
        have := hhi a (by omega) ha'
        omega
    · simp only [ha, ha', show ¬ b ≤ tileN p L c by omega, show ¬ b = 0 by omega,
        ↓reduceIte]
      exact le_rfl

/-- **A pending softmax poller of `credit st`**: its need is at most the CTA's total, and it is
past the bound of its need. -/
theorem cr_softPollC_table (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g : Nat} (hg : g < L.threads)
    (hw : Iface.IsSoft L g) {st : Fin 2} (hs : Iface.softStage L g = st.val)
    {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length =
      some (some (.inr ⟨.softmax, d⟩)))
    (hsite : d.site = .wq ∨ (∃ r, d.site = .pwend r) ∨ ∃ l, d.site = .wend l) :
    Iface.polls L X g (X.tr g).length (.credit st) ≤ crTotal p L (Iface.cta L g) ∧
      crTau p L st (Iface.cta L g) (Iface.polls L X g (X.tr g).length (.credit st)) ≤
        time p L g (.inr ⟨.softmax, d⟩, cnt X g (X.tr g).length) := by
  have h8 := cr_soft_warp hw
  have hr := cr_role_soft hw
  have hno : TraceSoft.NoUb X g (X.tr g).length := fun _ _ _ he => noUb_get hub he
  have hpolls : Iface.polls L X g (X.tr g).length (.credit st) =
      (TraceSoft.ctOf L X g (X.tr g).length).C := by
    have hb := TraceSoft.bl_obj h8 (o := 192) (by omega)
    simp only [TraceSoft.objOf, cr_sf hs] at hb
    simp only [Iface.polls, okPolls, Iface.pre, TraceSoft.ctOf, TraceSoft.ctL, hb]
  have hL := TraceSoft.ledger hp hX hg h8 le_rfl hσ hno
  have hF := smFits hp hX hub hS hg hr _ d le_rfl hσ (hrb g hg _)
  have hc : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  rw [hpolls]
  change _ ∧ _ ≤ Sm.time p L g d (cnt X g (X.tr g).length)
  have h2 : ∀ c, crTau p L st c 0 = 2 := fun c => by simp [crTau, crTauN]
  rcases hsite with hsite | ⟨r, hsite⟩ | ⟨l, hsite⟩
  · simp only [TraceSoft.Led, hsite] at hL
    rw [hL.2.1, h2]
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [Sm.time, hsite, Sm.place, Sm.pre]
    unfold primeBase scanBase; omega
  · obtain ⟨R, bal, hC, -, -⟩ := TraceSoft.fits_post hF (by rw [hsite]; trivial)
    obtain ⟨b, hW, -⟩ := pick_vals hp hc hC.1.1.pre
    have hT : Thread.tileMap p L (Iface.cta L g) = some _ := Thread.tileMap_eq hc hW
    obtain ⟨u, hC1, hu, -⟩ := TraceSoft.round_of hp hX (Local.inputWords hp hX)
      (Local.usedKWords' hp hX) hS (hrb g hg) hg h8 hT le_rfl hσ hno
      (r := r) (by rw [hsite]; rfl)
    simp only [TraceSoft.Led, hsite] at hL
    obtain ⟨u', ⟨hS0, hC0, -⟩, -⟩ := hL
    have hbm := tile_n_le_bmax hT
    rw [cr_total_eq hT, hC1]
    refine ⟨by omega, ?_⟩
    have hacq : cnt X g (X.tr g).length (Softmax.cls L g (.acquire 80)) = u + 1 := by
      have : Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
        funext e
        obtain ⟨pc, kd⟩ := e
        cases kd <;> simp [Softmax.cls, okPoll, sourceWaitSuccess]
        rename_i a b c d e
        cases c <;> simp
      rw [this]
      show (TraceSoft.ctOf L X g (X.tr g).length).S = u + 1
      omega
    unfold crTau crTauN
    rw [cr_tileN_eq hT]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show u + 1 ≤ _ from hu, Nat.add_sub_cancel]
    unfold Sm.time
    rw [hsite]
    have hst : Sm.stage L g = st.val := by
      unfold Sm.stage; unfold Iface.softStage at hs
      have : Thread.warp L g = Iface.warp L g := rfl
      split_ifs <;> omega
    rcases TraceCorr.fin2 st with rfl | rfl
    all_goals
      simp only [Sm.place, hst, hacq, Sm.subOff, hsite]
      refine cr_clk_mono ?_ ?_ <;> first | omega | (simp [slotOf]; omega) | simp
  · cases l
    · simp only [TraceSoft.Led, hsite, Bool.false_eq_true, ↓reduceIte] at hL
      rw [hL.1.2.1, h2]
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [Sm.time, hsite, Sm.place, Sm.pre, Sm.endOff, endT, Bool.false_eq_true,
        ↓reduceIte]
      unfold primeBase scanBase; omega
    · have htl := fits_late_tile hp hg hF (by rw [show (TraceSoft.toE d).site =
        TraceSoft.siteE d.site from rfl, hsite]; rfl)
      obtain ⟨t, hT⟩ := Option.isSome_iff_exists.mp htl
      have hC := cr_late_C hp hX hub hS (hrb g hg) hg h8 hT _ d le_rfl hσ
        (by rw [hsite]; rfl) (by rw [hsite]; simp) (by rw [hsite]; simp)
      have hT' : Thread.tileMap p L (Iface.cta L g) = some t := hT
      rw [hC, cr_total_eq hT']
      refine ⟨le_rfl, ?_⟩
      unfold crTau crTauN
      rw [cr_tileN_eq hT']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, show ¬ t.n + 1 ≤ t.n by omega]
      simp only [Sm.time, hsite, Sm.place, Sm.pre, Sm.endOff, endT, ↓reduceIte]
      omega

/-- A maker of a credit object is a correction lane. -/
private theorem cr_maker {y : Nat} {st : Fin 2} (h : (Iface.Mb.credit st).Maker L X y) :
    Iface.IsCorr L y := by
  obtain ⟨hP, -, -⟩ := h
  rcases hP with h | h | h
  · exact h
  · exact h.elim
  · exact h.elim

/-- **An exited correction lane of a CTA with tile `t`** has made `t.n + 1` credit arrivals on
each stage's object. -/
theorem cr_exit_arrs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y j pc : Nat} (hy : y < L.threads)
    (hc : Iface.IsCorr L y) (hex : X.get (y, j) = some ⟨pc, .exit⟩) {t : Iface.Tile}
    (htm : Thread.tileMap p L (Iface.cta L y) = some t) (st : Fin 2) :
    Iface.arrs L X y j (.credit st) = t.n + 1 := by
  have hr : Role.ofWarp (Thread.warp L y) = .correction := TraceCorr.role_corr hc
  have hu : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
  have hjl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
  rcases Thread.role_at hp hX ht hex hu hr with ⟨s, hs⟩ | ⟨d, hσ⟩
  · rcases TraceStart.start_kind hp hX hy hex hu ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only [reduceCtorEq] at h
  obtain ⟨hF, hev, -⟩ := Corr.cfits_at (pr := pr) hp hX (Local.inputWords hp hX)
    (fun g k pc b bs hb he => Local.usedKWords' hp hX g k pc b bs hb he) hSc hy hr hσ
    (hrb y hy j) hex hu
  obtain ⟨l, hs⟩ := TraceCorr.exit_site hev
  obtain ⟨r, nv', hFit, hSide, -, hnb⟩ := hF
  have hl := fits_exit_tile hp hy hFit (by
    show Corr.siteE d.site = _
    rw [hs]; rfl)
  have hy' : y / L.block = Iface.cta L y := rfl
  rw [hy', htm] at hl
  simp only [Option.isSome_some] at hl
  subst hl
  have hno : TraceCorr.NoUb X y j := fun _ _ _ he => noUb_get hub he
  obtain ⟨-, R, hR⟩ := TraceCorr.ledgerU hp hX hy hc j d hjl.le hσ hno
  have hne : d.site ≠ .setmax := by rw [hs]; simp
  have hbars := corr_bars hp hX hub hy hc j d hjl.le hσ (.inr hne)
  have hB : 1 + TraceCorr.cnt d.site R .b2 + TraceCorr.cnt d.site R (.sb 0) +
      TraceCorr.cnt d.site R (.sb 1) = Corr.baseB d.site + 2 * r := by
    rw [← hR .b2, ← hR (.sb 0), ← hR (.sb 1)]
    simp only [TraceCorr.Ob.f, Iface.pre]
    have : Corr.bcnt X y j = ((X.tr y).take j).countP Iface.isBarEv := rfl
    rw [← hnb, this, hbars]
    rfl
  have hnR := Corr.corr_rounds hp hy (t := t) (by rw [hy']; exact htm)
  have hpos := tile_n_pos hp htm
  have hr' : r + 1 = t.n := by
    unfold Corr.Side at hSide
    rw [hs] at hSide
    simp only [Corr.IsRound, Corr.IsPost, Corr.IsPre, Corr.lateOf, Bool.false_eq_true,
      ↓reduceIte] at hSide
    omega
  have := cr_late_cnt (st := st) (by rw [hs]; rfl) hB hr'
  rw [show Iface.arrs L X y j (.credit st) = TraceCorr.cnt d.site R (.cr st) from hR (.cr st)]
  exact this

/-- **The lag of credit object `st`**: the correction lanes' `k`-th arrival is in slot
`k - 1` (stage 0) or `k` (stage 1) of their rescale rounds (the last in the final stage), and the
softmax lanes poll for it at the end of round `k - 1`, or at the end. -/
theorem lag_credit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hS : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.credit st) τ total := by
  refine lagR_split fun hub => ?_
  refine ⟨crTau p L st, crTotal p L, mbarLag_of hp hX ht (cr_tau_mono st)
    (fun c => by simp [crTau, crTauN]) ?_ ?_ ?_ ?_⟩
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨d, rfl, hsite⟩ := cr_softPollC hp hX hub' hpd hb.1 hσ hpoll
    obtain ⟨-, hle⟩ := cr_softPollC_table hp hX hub' hS hrb hg hb.1 hb.2 hσ hsite
    simpa only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.add_sub_cancel] using hle
  · -- early
    intro y k σ hy hmk _ hk hσ hlt
    have hc := cr_maker hmk
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [cr_total_none htm] at hlt
    | some t =>
      rw [cr_total_eq htm] at hlt
      have harr : Iface.arrs L X y k (.credit st) ≤ prodAt L X y k (.credit st) := by
        unfold prodAt
        simp only [Iface.Mb.copiesPerArrive, ↓reduceIte]
        omega
      have h1 := cr_corr_early hp hX hub hSc hrb hy hc hk hσ htm (st := st) (by omega)
      have h2 := cr_tau_mono (p := p) (L := L) st (Iface.cta L y)
        (show Iface.arrs L X y k (.credit st) + 1 ≤ prodAt L X y k (.credit st) + 1 by omega)
      simp only [crTau, cr_tileN_eq htm] at h2
      simp only [crTau, cr_tileN_eq htm]
      omega
  · -- exit
    intro y j pc hy hmk hex
    have hc := cr_maker hmk
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [cr_total_none htm]
    | some t =>
      rw [cr_total_eq htm, ← cr_exit_arrs hp hX ht hub hSc hrb hy hc hex htm st]
      have hjl : j ≤ (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1.le
      have hmono := take_countP_mono (X := X) (y := y)
        (arrivesOn ((Iface.Mb.credit st).loc L (Iface.cta L y))) hjl
      unfold Iface.Mb.produced Iface.Mb.arrUses
      simp only [Iface.Mb.copiesPerArrive, ↓reduceIte]
      unfold Iface.arrs arrivals Iface.pre at *
      omega
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨d, rfl, hsite⟩ := cr_softPollC hp hX hub' hpd hb.1 hσ hpoll
    obtain ⟨hle, -⟩ := cr_softPollC_table hp hX hub' hS hrb hg hb.1 hb.2 hσ hsite
    simpa only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.add_sub_cancel] using hle

end Credit

end CreditAll

/-! ## The P2-full lag (`Iface.MbarLag … (.p2Full st)`) -/

section P2FullAll
open PTX PTX.V5 PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.TraceScan
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


section P2Full
open PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-- The sites after a round's election: its second P-full arrival and closing poll, the final
statistics and the second pass. -/
@[expose] def q2A : Softmax.Site → Bool
  | .fin _ | .finarr | .pwend _ | .parr2 _ => true
  | s => TraceCross.lateOf s

/-- The sites after the rounds: the final statistics and the second pass. -/
@[expose] def q2F : Softmax.Site → Bool
  | .fin _ | .finarr => true
  | s => TraceCross.lateOf s

theorem q2_predA {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : q2A d'.site = true) :
    q2A d.site = true ∨ ∃ r, d.site = .pel r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ, Softmax.Control.afterTotal,
      Softmax.Control.scanExit, Softmax.Control.loopHead, Softmax.Control.D.ite,
      Softmax.Control.passStart, Softmax.Control.scAt, Softmax.Control.word32,
      Softmax.Control.afterTiles, Softmax.afterLoads, Softmax.pstNext,
      Softmax.Control.afterRound, Softmax.Control.afterFirst, Softmax.Control.afterBias,
      Softmax.Control.afterPlain, Softmax.Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [q2A, TraceCross.lateOf, Softmax.Scan.late, Softmax.loopOf]

theorem q2_predF {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : q2F d'.site = true) :
    q2F d.site = true ∨ ((∃ r, d.site = .pwend r) ∧ ∃ i, d'.site = .fin i) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ, Softmax.Control.afterTotal,
      Softmax.Control.scanExit, Softmax.Control.loopHead, Softmax.Control.D.ite,
      Softmax.Control.passStart, Softmax.Control.scAt, Softmax.Control.word32,
      Softmax.Control.afterTiles, Softmax.afterLoads, Softmax.pstNext,
      Softmax.Control.afterRound, Softmax.Control.afterFirst, Softmax.Control.afterBias,
      Softmax.Control.afterPlain, Softmax.Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [q2F, TraceCross.lateOf, Softmax.Scan.late, Softmax.loopOf]


/-- **A state after a round's election follows an election site.** -/
theorem q2_elect {g : Nat} :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      q2A d.site = true → ∃ j < k, ∃ d0 : Softmax.Control.D, ∃ r e,
        Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d0⟩)) ∧
        d0.site = .pel r ∧ X.get (g, j) = some e := by
  intro k
  induction k with
  | zero =>
    intro d _ h
    rw [Thread.stateAt_zero_br] at h; simp at h
  | succ k ih =>
    intro d hk hσ hl
    have hd : d.site ≠ .setmax := by intro h; rw [h] at hl; cases hl
    obtain ⟨n', d0, e, hn', hσ0, he, hs⟩ := TraceSoft.back hσ hk hd
    have hnk : n' = k := by omega
    subst hnk
    rcases q2_predA hs hl with h | ⟨r, h⟩
    · obtain ⟨j, hj, d1, r, e', h1, h2, h3⟩ := ih d0 (by omega) hσ0 h
      exact ⟨j, by omega, d1, r, e', h1, h2, h3⟩
    · exact ⟨n', by omega, d0, r, e, hσ0, h, he⟩

/-- **A state after the rounds follows the last round's closing poll**, whose successor is a
final-statistics state. -/
theorem q2_finpw {g : Nat} :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      q2F d.site = true → ∃ j, j + 1 ≤ k ∧ ∃ d0 d1 : Softmax.Control.D, ∃ r i,
        Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d0⟩)) ∧
        d0.site = .pwend r ∧
        Frame.stateAt (Thread.ctl p L) X g (j + 1) = some (some (.inr ⟨.softmax, d1⟩)) ∧
        d1.site = .fin i := by
  intro k
  induction k with
  | zero =>
    intro d _ h
    rw [Thread.stateAt_zero_br] at h; simp at h
  | succ k ih =>
    intro d hk hσ hl
    have hd : d.site ≠ .setmax := by intro h; rw [h] at hl; cases hl
    obtain ⟨n', d0, e, hn', hσ0, he, hs⟩ := TraceSoft.back hσ hk hd
    have hnk : n' = k := by omega
    subst hnk
    rcases q2_predF hs hl with h | ⟨⟨r, h⟩, i, hi⟩
    · obtain ⟨j, hj, d1, d2, r, i, h1, h2, h3, h4⟩ := ih d0 (by omega) hσ0 h
      exact ⟨j, by omega, d1, d2, r, i, h1, h2, h3, h4⟩
    · exact ⟨n', le_rfl, d0, d, r, i, hσ0, h, hσ, hi⟩

/-- A lane whose full-mask elections all name it, with one election, wins its elections. -/
theorem q2_ldr {y j pc inst ld : Nat}
    (hmk : ∀ j pc inst ld, X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩ →
      ld = Iface.lane L y)
    (he : X.get (y, j) = some ⟨pc, .elect (2 ^ 32 - 1) inst ld⟩) :
    TraceSoft.ldrOf L X y = true := by
  have h := hmk j pc inst ld he
  subst h
  simp only [TraceSoft.ldrOf, decide_eq_true_eq]
  exact ⟨j, pc, inst, he⟩

/-- **A lane that wins no election makes no state after a round's election.** -/
theorem q2_noA (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {y : Nat} (hy : y < L.threads)
    (hmk : ∀ j pc inst ld, X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩ →
      ld = Iface.lane L y)
    (hl : TraceSoft.ldrOf L X y = false) {k : Nat} {d : Softmax.Control.D}
    (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩))) :
    q2A d.site = false := by
  cases hA : q2A d.site
  · rfl
  exfalso
  obtain ⟨j, -, d0, r, e, hσ0, hs0, he⟩ := q2_elect k d hk hσ hA
  have hu := noUb_get hub he
  obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hy he hu hσ0
  rcases d0 with ⟨site, v, kk, acc⟩
  simp only at hs0
  subst hs0
  simp only [Softmax.Control.Ev] at hE
  rcases hE with ⟨inst, ld, -, hk'⟩ | ⟨f, hf⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hk'
    subst hk'
    rw [q2_ldr hmk he] at hl
    cases hl
  · exact hu f hf

/-- **A lane that wins no election makes at most one credit poll** (the one before the rounds). -/
theorem q2_credit_le (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {y : Nat} (hy : y < L.threads) (h8 : Iface.warp L y < 8)
    (hmk : ∀ j pc inst ld, X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩ →
      ld = Iface.lane L y)
    (hl : TraceSoft.ldrOf L X y = false) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr y).length →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩)) →
      (TraceSoft.ctOf L X y k).C ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro d _ h
    rw [Thread.stateAt_zero_br] at h; simp at h
  | succ k ih =>
    intro d hk hσ
    have hno : ∀ k', TraceSoft.NoUb X y k' := fun _ _ _ _ he => noUb_get hub he
    by_cases hd : d.site = .setmax
    · have hL := TraceSoft.ledger hp hX hy h8 hk hσ (hno _)
      rcases d with ⟨site, v, kk, acc⟩
      simp only at hd
      subst hd
      simp only [TraceSoft.Led, TraceSoft.Zero] at hL
      omega
    obtain ⟨n', d0, e, hn', hσ0, he, hs⟩ := TraceSoft.back hσ hk hd
    have hnk : n' = k := by omega
    subst hnk
    have h1 := ih d0 (by omega) hσ0
    rw [TraceSoft.ctOf_succ he]
    simp only [TraceSoft.tick, TraceSoft.b2n]
    split
    · rename_i hc
      have hu := noUb_get hub he
      obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hy he hu hσ0
      have hL := TraceSoft.ledger hp hX hy h8 (by omega) hσ0 (hno _)
      have hA := q2_noA hp hX hub hy hmk hl (by omega) hσ0
      rcases TraceCross.credit_site hE hc with h | ⟨r, h⟩ | ⟨lt, h⟩ <;>
        rcases d0 with ⟨site, v, kk, acc⟩ <;> simp only at h <;> subst h
      · simp only [TraceSoft.Led, TraceSoft.Zero] at hL
        omega
      · simp [q2A] at hA
      · cases lt
        · simp only [TraceSoft.Led, TraceSoft.Zero, Bool.false_eq_true, ↓reduceIte] at hL
          omega
        · simp [q2A, TraceCross.lateOf] at hA
    · omega

/-- **A winning lane after the rounds has made every second P-full arrival of its tile.** -/
theorem q2_lead_fin (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y : Nat} (hy : y < L.threads)
    (h8 : Iface.warp L y < 8) (hl : TraceSoft.ldrOf L X y = true) {t : Iface.Tile}
    (ht : Thread.tileMap p L (Iface.cta L y) = some t) {k : Nat} {d : Softmax.Control.D}
    (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩)))
    (hF : q2F d.site = true) : t.n ≤ (TraceSoft.ctOf L X y k).P2 := by
  have hno : ∀ k', TraceSoft.NoUb X y k' := fun _ _ _ _ he => noUb_get hub he
  obtain ⟨j, hj, d0, d1, r, i, hσ0, hs0, hσ1, hs1⟩ := q2_finpw k d hk hσ hF
  have hjl : j < (X.tr y).length := by omega
  obtain ⟨e, he⟩ : ∃ e, X.get (y, j) = some e := by
    simp only [Execution.get]
    exact ⟨_, List.getElem?_eq_getElem hjl⟩
  have hL := TraceSoft.ledger hp hX hy h8 hjl.le hσ0 (hno _)
  have hFn := TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS
    (hrb y hy) hy h8 ht (by omega) hσ1 (hno _) (by rw [hs1]; trivial)
  have hC := TraceSoft.ctOf_succ (L := L) he
  have hm := take_countP_mono (X := X) (y := y) (arrivesOn (Softmax.bl L y 112))
    (show j ≤ k by omega)
  rcases d0 with ⟨site, v, kk, acc⟩
  simp only at hs0
  subst hs0
  simp only [TraceSoft.Led] at hL
  obtain ⟨u, hR, -⟩ := hL
  simp only [TraceSoft.Rnd, hl, ↓reduceIte] at hR
  obtain ⟨-, -, hC1, -⟩ := hFn
  rw [hC] at hC1
  simp only [TraceSoft.tick, TraceSoft.b2n] at hC1
  obtain ⟨-, hCu, -, -, -, hPu, -⟩ := hR
  have hP2 : (TraceSoft.ctOf L X y j).P2 ≤ (TraceSoft.ctOf L X y k).P2 := hm
  split at hC1 <;> omega

/-- A round site's slot against the lane's rounds and its second P-full arrivals. -/
theorem q2_led_slot {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct}
    (hL : TraceSoft.Led z ldr d c) {st b o : Nat} (hst : st < 2) {past : Bool}
    (hpl : Sm.place st d.site = some (b, past, o)) (hF : q2F d.site = false) :
    (∃ u, c.C = u + 1 ∧ c.S - (if past then 1 else 0) ≤ u + (if q2A d.site then 1 else 0)) ∧
      (ldr = true → c.S - (if past then 1 else 0) ≤ c.P2) ∧ b + o + Sm.subOff d + 1 < span := by
  have hsub : Sm.subOff d ≤ 1 := by
    unfold Sm.subOff; split <;> omega
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [Sm.place, reduceCtorEq] at hpl
  all_goals (try split at hpl)
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at hpl
  all_goals obtain ⟨rfl, rfl, rfl⟩ := hpl
  all_goals (try simp only [q2F, q2A, TraceCross.lateOf, Bool.false_eq_true,
    Bool.true_eq_false] at hF ⊢)
  all_goals simp only [TraceSoft.Led] at hL
  all_goals first
    | obtain ⟨u, hR, -⟩ : ∃ u : Nat, _ ∧ _ := hL
    | obtain ⟨-, u, hR, -⟩ := hL
  all_goals (try simp only [TraceSoft.Rnd] at hR)
  all_goals refine ⟨⟨u, by omega, ?_⟩, fun hl => ?_, ?_⟩
  all_goals (try simp only [↓reduceIte])
  all_goals first
    | omega
    | (subst hl; simp only [↓reduceIte] at hR; omega)
    | (simp only [span, bandS, bandP] at hsub ⊢; omega)

private theorem q2_A_of_F {s : Softmax.Site} (h : q2F s = true) : q2A s = true := by
  cases s <;> simp_all [q2F, q2A]

private theorem q2_late_F {s : Softmax.Site} (h : q2F s = false) :
    TraceCross.lateOf s = false := by
  cases s <;> simp_all [q2F]

private theorem q2_late_eq (s : Softmax.Site) : Sm.late s = TraceCross.lateOf s := by
  cases s <;> simp only [Sm.late, TraceCross.lateOf] <;> rename_i k <;> cases k <;> rfl

private theorem q2_outLate (s : Softmax.Site) (h : Sm.late s = false) :
    Out.late (TraceSoft.siteE s) = false := by
  cases s <;> simp_all [Sm.late, Out.late, TraceSoft.siteE]

private theorem q2_endOff_late {s : Softmax.Site} {o : Nat}
    (h : Sm.endOff s = some (true, o)) : TraceCross.lateOf s = true := by
  cases s <;> simp_all [Sm.endOff, TraceCross.lateOf]

private theorem q2_endOff_le {s : Softmax.Site} {l : Bool} {o : Nat}
    (h : Sm.endOff s = some (l, o)) : o ≤ 6 := by
  cases s <;> simp only [Sm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    omega

private theorem q2_pre_le {s : Softmax.Site} {o : Nat} (h : Sm.pre s = some o) : o ≤ 3 := by
  cases s <;> simp only [Sm.pre, reduceCtorEq, Option.some.injEq] at h <;> omega

private theorem q2_clk_lt {s P o : Nat} (hs : s ≤ P) (ho : o + 1 < span) :
    clk p s o + 1 < clk p (P + 1) 0 := by
  have := Nat.mul_le_mul_left span hs
  unfold clk; rw [Nat.mul_add, Nat.mul_one]; omega

private theorem q2_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

private theorem q2_acq80 {g : Nat} :
    Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Softmax.cls, okPoll, sourceWaitSuccess]
  rename_i a b c d e
  cases c <;> simp

private theorem q2_tile {c : Nat} (h : 0 < tileN p L c) :
    ∃ t, Thread.tileMap p L c = some t ∧ tileN p L c = t.n := by
  cases ht : Thread.tileMap p L c with
  | none => simp [tileN, ht] at h
  | some t => exact ⟨t, rfl, by simp [tileN, ht]⟩

/-- **A second P-full maker short of its tile's arrivals** (a softmax lane whose full-mask
elections all name it) is more than one before `clk p (P2 + 1) 0`. -/
theorem q2_soft_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} (hy : y < L.threads)
    (hw : Iface.IsSoft L y)
    (hmk : ∀ j pc inst ld, X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩ →
      ld = Iface.lane L y)
    (hk : k ≤ (X.tr y).length) {σ : (ctl p L y).D}
    (hσ : Frame.stateAt (ctl p L) X y k = some (some σ))
    (hlt : (TraceSoft.ctOf L X y k).P2 < tileN p L (Iface.cta L y)) :
    time p L y (σ, cnt X y k) + 1 < clk p ((TraceSoft.ctOf L X y k).P2 + 1) 0 := by
  have hc1 := primeBase_le_clk p ((TraceSoft.ctOf L X y k).P2 + 1) 0
  have hsp := scanBase_le_primeBase p
  rcases σ with s | ⟨i, d⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have h8 : Thread.warp L y < 8 := hw
  have hr : Role.ofWarp (Thread.warp L y) = .softmax := by unfold Role.ofWarp; simp [h8]
  have hi := Thread.no_stub hp hX hy hσ
  rw [hr] at hi
  subst hi
  have hno : TraceSoft.NoUb X y k := fun _ _ _ he => noUb_get hub he
  have hL := TraceSoft.ledger hp hX hy h8 hk hσ hno
  obtain ⟨t, ht, htn⟩ := q2_tile (p := p) (L := L) (c := Iface.cta L y) (by omega)
  have hF : q2F d.site = false := by
    cases hF : q2F d.site
    · rfl
    exfalso
    cases hl : TraceSoft.ldrOf L X y
    · have := q2_noA hp hX hub hy hmk hl hk hσ
      rw [q2_A_of_F hF] at this; cases this
    · have := q2_lead_fin hp hX hub hS hrb hy h8 hl ht hk hσ hF
      omega
  have hnl := q2_late_F hF
  show Sm.time p L y d (cnt X y k) + 1 < _
  unfold Sm.time
  rcases hpl : Sm.place (Sm.stage L y) d.site with _ | ⟨b, past, o⟩
  · simp only
    rcases hpre : Sm.pre d.site with _ | o
    · simp only
      rcases he : Sm.endOff d.site with _ | ⟨l, o⟩
      · simp only
        have hlate : Sm.late d.site = false := by rw [q2_late_eq]; exact hnl
        simp only [hlate, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact Nat.lt_of_lt_of_le (by omega) hc1
        · exact Nat.lt_of_lt_of_le (by omega) hc1
        · have hF' := smFits hp hX hub hS hy hr k d hk hσ (hrb y hy k)
          have hb := fits_early hp hF' (by simp only [TraceSoft.toE]; exact q2_outLate _ hlate)
          have hbal : Sm.ballots d.site ≤ 1 := by unfold Sm.ballots; split <;> omega
          have := q2_passTime_le scanBase (cnt X y k Execution.isShfl + Sm.ballots d.site)
            (Sm.coll d.site)
          simp only [shc] at hb
          unfold primeBase cmax at hc1
          unfold cnt at this ⊢
          omega
      · cases l
        · have := q2_endOff_le he
          simp only [endT, Bool.false_eq_true, ↓reduceIte]
          unfold clk pipeBase at hc1 ⊢; omega
        · rw [q2_endOff_late he] at hnl; cases hnl
    · have := q2_pre_le hpre
      simp only
      unfold clk pipeBase at hc1 ⊢; omega
  · simp only
    have hst : Sm.stage L y < 2 := by unfold Sm.stage; split <;> omega
    obtain ⟨⟨u, hCu, hSu⟩, hP2, hspan⟩ := q2_led_slot hL hst hpl hF
    have hcS : cnt X y k (Softmax.cls L y (.acquire 80)) = (TraceSoft.ctOf L X y k).S := by
      rw [q2_acq80]; rfl
    rw [hcS]
    have hslot : (TraceSoft.ctOf L X y k).S - (if past then 1 else 0) ≤
        (TraceSoft.ctOf L X y k).P2 := by
      cases hl : TraceSoft.ldrOf L X y
      · have hA := q2_noA hp hX hub hy hmk hl hk hσ
        have hC := q2_credit_le hp hX hub hy h8 hmk hl k d hk hσ
        rw [hA] at hSu
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hSu
        omega
      · exact hP2 hl
    apply q2_clk_lt _ hspan
    unfold slotOf; omega

/-- **An exited second P-full maker of a CTA with tile `t`** made `t.n` second P-full
arrivals. -/
theorem q2_soft_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {y j pc : Nat} (hy : y < L.threads) (hw : Iface.IsSoft L y)
    (hmk : ∀ j pc inst ld, X.get (y, j) = some ⟨pc, .elect 4294967295 inst ld⟩ →
      ld = Iface.lane L y)
    (he : X.get (y, j) = some ⟨pc, .exit⟩) {t : Iface.Tile}
    (htm : Thread.tileMap p L (Iface.cta L y) = some t) :
    t.n ≤ (TraceSoft.ctOf L X y (X.tr y).length).P2 := by
  have h8 : Thread.warp L y < 8 := hw
  have hkl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨dy, hσy⟩ := TraceSoft.soft_state hp hX ht h8 he (fun f h => by cases h) (by simp)
  obtain ⟨hEy, -⟩ := TraceSoft.ev_at hp hX hy he (fun f h => by cases h) hσy
  have hsy : ∃ l, dy.site = .exit l := by
    rcases dy with ⟨site, v, kk, acc⟩
    cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
      Softmax.tcLdOrUb] at hEy
    simp_all
  obtain ⟨l, hl⟩ := hsy
  cases l
  · exact (TraceCross.exit_late hp hX hS (hrb y hy) hy h8 hkl hσy htm hl).elim
  have hF : q2F dy.site = true := by rw [hl]; rfl
  have hm := take_countP_mono (X := X) (y := y) (arrivesOn (Softmax.bl L y 112)) hkl.le
  have hP : (TraceSoft.ctOf L X y j).P2 ≤ (TraceSoft.ctOf L X y (X.tr y).length).P2 := hm
  cases hld : TraceSoft.ldrOf L X y
  · have := q2_noA hp hX hub hy hmk hld hkl.le hσy
    rw [q2_A_of_F hF] at this; cases this
  · have := q2_lead_fin hp hX hub hS hrb hy h8 hld htm hkl.le hσy hF
    omega

private theorem q2_pTau_mono (c : Nat) : Monotone (pTau p c) := by
  intro a b hab
  unfold pTau
  have h2 : 2 ≤ clk p b 0 := by unfold clk pipeBase primeBase scanBase; omega
  have hm : clk p a 0 ≤ clk p b 0 := by
    have := Nat.mul_le_mul_left span hab
    unfold clk; omega
  split_ifs <;> omega

/-- A softmax lane's second P-full arrivals on its stage's object are its ledger's `P2`. -/
private theorem q2_soft_arrs {y k : Nat} (hw : Iface.IsSoft L y) {st : Fin 2}
    (hs : Iface.softStage L y = st.val) :
    Iface.arrs L X y k (.p2Full st) = (TraceSoft.ctOf L X y k).P2 := by
  have h8 : Thread.warp L y < 8 := hw
  have hb := TraceSoft.bl_obj h8 (o := 112) (by omega)
  have hsf : TraceSoft.sf L y = st := by
    apply Fin.ext
    show Iface.softStage L y % 2 = st.val
    have := st.isLt
    omega
  simp only [TraceSoft.objOf, hsf] at hb
  simp only [Iface.arrs, arrivals, Iface.pre, TraceSoft.ctOf, TraceSoft.ctL, hb]

/-- **The lag of the second P-full object `st`**: the winning softmax lane's `k`-th second
P-full arrival is before slot `k`; the MMA lane polls for it in slot `k`. -/
theorem lag_p2Full (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    (hSm : TraceScanMma.MmaSched p L S) (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.p2Full st) τ total := by
  refine lagR_split fun hub => ?_
  have hpa : ∀ {y k}, y < L.threads →
      prodAt L X y k (.p2Full st) = Iface.arrs L X y k (.p2Full st) := fun hy =>
    lagR_prodAt hf hy rfl id id
  refine ⟨pTau p, tileN p L, mbarLag_of hp hX ht q2_pTau_mono (fun _ => by simp [pTau]) ?_ ?_
    ?_ ?_⟩
  · -- wait
    intro g σ hub' hg hb hpd hpoll hσ
    obtain ⟨t, -, -, hle⟩ := pf_mma_wait hp hX hub' hSm hrb hg hb hpd hσ (.inr rfl) hpoll
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, pTau, Nat.sub_zero,
      Nat.add_one_ne_zero, ↓reduceIte]
    exact hle
  · -- early
    intro y k σ hy hmk _ hk hσ hlt
    rw [hpa hy] at hlt ⊢
    simp only [pTau, Nat.add_one_ne_zero, ↓reduceIte]
    rcases hmk.1 with ⟨hw, hs⟩ | hw | hw
    · rw [q2_soft_arrs hw hs] at hlt ⊢
      exact q2_soft_early hp hX hub hS hrb hy hw (hmk.2.2 rfl) hk hσ hlt
    · exact hw.elim
    · exact hw.elim
  · -- exit
    intro y j pc hy hmk hex
    cases htm : Thread.tileMap p L (Iface.cta L y) with
    | none => simp [tileN, htm]
    | some t =>
      have htn : tileN p L (Iface.cta L y) = t.n := by simp [tileN, htm]
      rw [htn, ← prodAt_length, hpa hy]
      rcases hmk.1 with ⟨hw, hs⟩ | hw | hw
      · rw [q2_soft_arrs hw hs]
        exact q2_soft_exit hp hX ht hub hS hrb hy hw (hmk.2.2 rfl) hex htm
      · exact hw.elim
      · exact hw.elim
  · -- bound
    intro g hub' hg hb hpd hpoll
    obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub' hpd hpoll
    obtain ⟨t, htm, hlt, -⟩ := pf_mma_wait hp hX hub' hSm hrb hg hb hpd hσ (.inr rfl) hpoll
    have htn : tileN p L (Iface.cta L g) = t.n := by simp [tileN, htm]
    rw [htn]
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.sub_zero]
    omega

end P2Full

end P2FullAll

/-! ## The lag premises of the progress contract (`Time.LagRest`) -/

section LagRestAll
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

/-- The loader-side objects (Q, K/V-empty and Bias rings), whose lags rest on the loader's
scheduler scan. -/
@[expose] def ldObj : Iface.Mb → Bool
  | .qFull _ | .qEmpty _ | .kvEmpty _ | .biasFull _ | .biasEmpty _ => true
  | _ => false

/-- The lags of the loader-side objects (the open loader premise of `lagRest`). -/
@[expose] def LdLags (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ b : Iface.Mb, ldObj b = true → ∃ τ total, Iface.MbarLag L (Time.timed p L) X b τ total

/-- **The lag premises of the progress contract** (`Time.LagRest`) from the lags proved here,
given the loader-scan premises (`LdScanPrem`, `LdLags`) and the lags still open: the P2-full
objects and the statistics and softmax stage barriers. -/
theorem lagRest (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hSe : EpiSched p L S) (hSm : TraceScanMma.MmaSched p L S)
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hL : LdScanPrem p L X)
    (hld : LdLags p L X)
    (hp2 : ∀ st : Fin 2, ∃ τ total, Iface.MbarLag L (Time.timed p L) X (.p2Full st) τ total)
    (hstat : ∀ id, 3 ≤ id → id < 11 → Time.BarIdLag p L X id)
    (hsoft : ∀ st < 2, Time.BarIdLag p L X (Iface.barSoft st)) : Time.LagRest p L X where
  out := out_of hp hX hSe hSc hrb
  kv := ldKvPrem hp hX ht hSm hrb hL
  mbar b hb := by
    cases b with
    | qFull st => exact hld _ rfl
    | qEmpty st => exact hld _ rfl
    | kvEmpty j => exact hld _ rfl
    | biasFull st => exact hld _ rfl
    | biasEmpty st => exact hld _ rfl
    | sFull st => exact lag_sFull hp hX ht hSm hSs hrb st
    | pFull st => exact lag_pFull hp hX ht hf hSm hSs hSc hrb st
    | p2Full st => exact hp2 st
    | oFull st => exact lag_oFull hp hX ht hSm hSc hrb st
    | credit st => exact lag_credit hp hX ht hSs hSc hrb st
    | ready _ | free _ | kvFull _ | unused _ => cases hb
  bar2 := bar2Late hp hX ht hf hSs hSc hSm hrb
  stat := hstat
  soft := hsoft

end LagRestAll

/-! ## The softmax lanes' barrier pcs (`SoftBarPcs`) -/

section SoftPcAll
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft


/-- **The softmax lanes' CTA-barrier pcs** (`SoftBarPcs`, by `softPc`) from the softmax barrier
ledger (`TraceSoft.cinv`, `rf_at`), given the scheduled collectives. -/
theorem softBarPcs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) : SoftBarPcs p L X := by
  have hI := Local.inputWords hp hX
  have hU : UsedKWords p X := Local.usedKWords' hp hX
  refine ⟨softPc p L, ?_⟩
  intro g k e d hg hσ he hbe
  have hr : Role.ofWarp (Thread.warp L g) = .softmax := (Thread.no_stub hp hX hg hσ).symm
  have hw := soft_warp hr
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by
    obtain ⟨pc, kd⟩ := e; simp only at h; subst h; simp [Iface.isBarEv] at hbe
  have hrbg := hrb g hg
  obtain ⟨hcnt, -, -⟩ := cinv hp hX hI hU hS hrbg hg hr k d hk.le hσ hk
  have hrf := rf_at hp hX hI hU hS hrbg hg hr hk hσ
  obtain ⟨t0, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hev := Softmax.Control.shape hp hg hat hin.1 hc hf
  have hpc := PTX.Proof.fires_event_pc hf
  change e.pc = softPc p L (g / L.block) (Thread.warp L g) (((X.tr g).take k).countP Iface.isBarEv)
  rw [hcnt]
  generalize (ctOf L X g k).C = C at hrf ⊢
  have hbr := rep_bias hp g
  have htile : TraceSoft.Post d.site ∨ TraceSoft.lateS d.site = true →
      ∃ t, Thread.tileMap p L (g / L.block) = some t :=
    tile_at hp hX hI hS hg hr hk hσ (hrbg k)
  have hnB : nBOf p L g ≤ nOf p L g - 1 := nB_le
  obtain ⟨pc, kd⟩ := e
  simp only at hub hbe hpc ⊢
  rw [hpc]
  rcases d with ⟨site, v, kk, acc⟩
  have h0 : (∃ f, kd = .ub f) ↔ False := ⟨fun ⟨f, h⟩ => hub f h, False.elim⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, h0,
    or_false] at hev <;> (try split at hev) <;>
    (repeat' (first | subst hev | obtain ⟨_, hev⟩ := hev)) <;>
    simp only [Iface.isBarEv, Bool.false_eq_true] at hbe
  · rfl
  all_goals simp only [Softmax.Site.pc]
  · rename_i b _
    obtain ⟨t, hT⟩ := htile (.inl trivial)
    obtain ⟨-, -, h3, h4, -⟩ := hrf.1 _ rfl
    simp only [nBOf, nOf, hT] at h3 h4 hnB ⊢
    have hu : C - 1 ≤ biasRounds p L g t := by
      cases b <;> simp [Softmax.rdOf] at h3 h4 <;> omega
    simp only [bcOf, rbase, roff, hu, ↓reduceIte, Nat.add_zero, softPc, hT, hbr]
    cases b <;> simp [Softmax.rdOf] at h3 h4 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> omega
  · rename_i b _
    obtain ⟨t, hT⟩ := htile (.inl trivial)
    obtain ⟨-, -, h3, h4, -⟩ := hrf.1 _ rfl
    simp only [nBOf, nOf, hT] at h3 h4 hnB ⊢
    have hu : C - 1 ≤ biasRounds p L g t := by
      cases b <;> simp [Softmax.rdOf] at h3 h4 <;> omega
    simp only [bcOf, rbase, roff, hu, ↓reduceIte, Nat.add_zero, softPc, hT, hbr]
    cases b <;> simp [Softmax.rdOf] at h3 h4 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> omega
  · rename_i r
    obtain ⟨t, hT⟩ := htile (.inl trivial)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrf.1 _ rfl
    simp only [nBOf, nOf, hT] at h2 h3 h4 h5 hnB ⊢
    cases r <;> simp at h3 h4 h5
    · simp only [bcOf, rbase, roff, show C - 1 ≤ biasRounds p L g t by omega,
        ↓reduceIte, reduceCtorEq, softPc, hT, hbr, Softmax.Rd.pc]
      split_ifs <;> omega
    · simp only [bcOf, rbase, roff, show C - 1 ≤ biasRounds p L g t by omega,
        ↓reduceIte, reduceCtorEq, softPc, hT, hbr, Softmax.Rd.pc]
      split_ifs <;> omega
    · simp only [bcOf, rbase, roff, show ¬ C - 1 ≤ biasRounds p L g t by omega,
        ↓reduceIte, softPc, hT, hbr, Softmax.Rd.pc]
      split_ifs <;> omega
  · obtain ⟨t, hT⟩ := htile (.inl trivial)
    have hn1 := (Thread.tileOk hp hT).2.blocks
    simp only [nBOf, nOf, hT] at hnB ⊢
    simp only [bcOf, softPc, hT, hbr]
    split_ifs <;> omega
  · rename_i l
    cases l
    · have hT := notile_at hp hX hI hS hg hr hk hσ (hrbg k) rfl
      simp only [bcOf, Bool.false_eq_true, ↓reduceIte, softPc, hT]
      split_ifs <;> omega
    · obtain ⟨t, hT⟩ := htile (.inr rfl)
      have hn1 := (Thread.tileOk hp hT).2.blocks
      simp only [nBOf, nOf, hT] at hnB ⊢
      simp only [bcOf, ↓reduceIte, softPc, hT, hbr]
      split_ifs <;> omega

end SoftPcAll

/-! ## The statistics and softmax stage barriers (`Time.BarIdLag`) -/

section StatAll
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


section StatBars
open Time PTX.V5.Progress

/-- The time of the correction lanes' `c`-th statistics sync of stage `st` (of `N` in all). -/
@[expose] def stT (p : Params) (st N c : Nat) : Nat :=
  if c < N then clk p c (bandC st) else clk p N (bandC st + 102)

/-- The stage of a correction site's statistics sync. -/
@[expose] def stSync : Correction.Site → Option Nat
  | .nb k | .rbar k | .fbar k => some k.val
  | _ => none

/-- The arithmetic form of `stT` bounds. -/
private abbrev StHi (p : Params) (st N c x : Nat) (sync : Prop) : Prop :=
  (c < N → (sync → x = clk p c (bandC st)) ∧ (¬ sync → x < clk p c (bandC st))) ∧
  (c = N → (sync → x = clk p N (bandC st + 102)) ∧ (¬ sync → x < clk p N (bandC st + 102)))

private abbrev StLo (p : Params) (st N c x : Nat) : Prop :=
  (1 ≤ c → c - 1 < N → clk p (c - 1) (bandC st) < x) ∧
  (c - 1 = N → clk p N (bandC st + 102) < x)

private theorem stHi_of {st N c x : Nat} {sync : Prop} (h : StHi p st N c x sync)
    (hc : c ≤ N) : (sync → x = stT p st N c) ∧ (¬ sync → x < stT p st N c) := by
  unfold stT
  rcases Nat.lt_or_ge c N with h1 | h1
  · simp only [h1, ↓reduceIte]; exact h.1 h1
  · simp only [show ¬ c < N by omega, ↓reduceIte]; exact h.2 (by omega)

private theorem stLo_of {st N c x : Nat} (h : StLo p st N c x) (hc : 1 ≤ c)
    (hcN : c ≤ N + 1) : stT p st N (c - 1) < x := by
  unfold stT
  rcases Nat.lt_or_ge (c - 1) N with h1 | h1
  · simp only [h1, ↓reduceIte]; exact h.1 hc h1
  · simp only [show ¬ c - 1 < N by omega, ↓reduceIte]; exact h.2 (by omega)

/-- **The statistics-sync table of a correction part site**: a part site with `c` statistics
syncs of stage `st` is before the `c`-th sync's time (at it only at that sync) and past the
`c - 1`-st. -/
private theorem st_part (p : Params) {s : Correction.Site} {st' : Fin 2} {past : Bool}
    (h : Cr.part s = some (st', past)) {r R : Nat}
    (hr : Corr.IsRound s = true → r + 1 ≤ R) (hpo : Corr.IsPost s = true → r = R)
    (hb : R + 1 ≤ bmax p) (st : Fin 2) :
    StHi p st.val (R + 1) (TraceCorr.cnt s r (.sb st))
      (clk p (slotOf p (TraceCorr.cnt s r (.sb st') - if past then 1 else 0))
          (bandC st'.val + (Cr.tailOff s).getD (Cr.roundOff s))) (stSync s = some st.val) ∧
    StLo p st.val (R + 1) (TraceCorr.cnt s r (.sb st))
      (clk p (slotOf p (TraceCorr.cnt s r (.sb st') - if past then 1 else 0))
          (bandC st'.val + (Cr.tailOff s).getD (Cr.roundOff s))) := by
  cases s <;> simp only [Cr.part, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals (obtain ⟨h1, rfl⟩ := h)
  all_goals (try subst h1)
  all_goals (rcases TraceCorr.fin2 st with rfl | rfl)
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (simp only [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1,
    Cr.tailOff, Nat.sub_zero, Cr.roundOff, StHi, StLo, stSync, clk, span, slotOf,
    Corr.IsRound, Corr.IsPost, Option.getD_some, Option.getD_none, Fin.val_zero, Fin.val_one,
    Fin.isValue, bandC, ite_true, ite_false, Bool.false_eq_true, Option.some.injEq,
    reduceCtorEq, true_and, false_implies, and_true, true_implies,
    not_true_eq_false, not_false_eq_true] at *)
  all_goals omega

/-- The ledger's round of a correction site is the reference one where the counts read it. -/
private theorem st_r_eq (s : Correction.Site) {r1 r2 : Nat}
    (h : Corr.baseB s + 2 * r2 = 1 + TraceCorr.cnt s r1 .b2 + TraceCorr.cnt s r1 (.sb 0) +
      TraceCorr.cnt s r1 (.sb 1)) (st : Fin 2) :
    TraceCorr.cnt s r1 (.sb st) = TraceCorr.cnt s r2 (.sb st) := by
  rcases TraceCorr.fin2 st with rfl | rfl
  all_goals cases s
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; cases (a : Epilogue.Scan)))
  all_goals (try (rename_i l; cases l))
  all_goals (simp only [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1,
    Corr.baseB, Correction.scanLate, ↓reduceIte, Bool.false_eq_true] at h ⊢)
  all_goals omega

/-- The statistics syncs of a correction site off the parts: none before the second pass, all
`2 + r` in it and after it. -/
private theorem st_off (s : Correction.Site) (r : Nat) (hp : Cr.part s = none)
    (st : Fin 2) :
    (Cr.late s = false → TraceCorr.cnt s r (.sb st) = 0) ∧
    (Cr.late s = true → TraceCorr.cnt s r (.sb st) = 2 + r) := by
  rcases TraceCorr.fin2 st with rfl | rfl
  all_goals cases s
  all_goals (simp only [Cr.part, reduceCtorEq] at hp)
  all_goals (try (rename_i a; rcases TraceCorr.fin2 a with rfl | rfl))
  all_goals (try (rename_i a b; cases (a : Epilogue.Scan)))
  all_goals (try (rename_i l; cases (l : Bool)))
  all_goals (try (rename_i l; cases (l : Epilogue.Scan)))
  all_goals (simp [TraceCorr.cnt, TraceCorr.vec, TraceCorr.final1, TraceCorr.first1,
    Cr.late, Correction.scanLate, Epilogue.Scan.late])

private theorem st_crLate (s : Correction.Site) : Out.late (Corr.siteE s) = Cr.late s := by
  cases s <;> rfl

private theorem st_part_none {s : Correction.Site} (h : Cr.part s = none) :
    Corr.IsRound s = false ∧ Corr.IsPost s = false ∧ Corr.IsPre s = false := by
  cases s <;> simp_all [Cr.part, Corr.IsRound, Corr.IsPost, Corr.IsPre]

private theorem st_lateOf {s : Correction.Site} (h : Cr.part s = none) :
    Corr.lateOf s = Cr.late s := by
  cases s <;> simp_all [Cr.part, Corr.lateOf, Cr.late, Correction.scanLate] <;>
    (rename_i k; cases k <;> rfl)

private theorem st_nb_cls {g : Nat} (hw : Iface.IsCorr L g) (st : Fin 2) :
    Correction.cls L g (.nb st) =
      Execution.isBarId (Iface.statId st.val (Iface.warp L g - 8)) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd
  case bar id c md =>
    simp only [Correction.cls, Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
    by_cases h : id = Iface.statId st.val (Iface.warp L g - 8) <;> simp [h]
  all_goals rfl

private theorem st_tn {c : Nat} {t : Iface.Tile} (hp : Pre p L m)
    (h : Thread.tileMap p L c = some t) : 1 ≤ t.n ∧ t.n ≤ bmax p ∧ t.n < 2 ^ 31 := by
  refine ⟨tile_n_pos hp h, tile_n_le_bmax h, ?_⟩
  obtain ⟨-, b, hW, rfl⟩ := Thread.tileMap_some h
  have hkl := (hp.lengths b hW.1).2.2
  simp only [Thread.workTile, Thread.tileBlocks]
  omega

private theorem st_end_lt (p : Params) {N : Nat} (hN : N ≤ bmax p) (o : Nat) (st : Nat)
    (hst : st < 2) : clk p N (bandC st + 102) < endT p true o := by
  unfold endT doneBase endBase tailBase clk span bandC
  simp only [↓reduceIte]
  have : 4096 * N ≤ 4096 * bmax p := Nat.mul_le_mul_left _ hN
  omega

private theorem st_pass_lt (p : Params) {N : Nat} (hN : N ≤ bmax p) (n : Nat) (co : Bool)
    (st : Nat) (hst : st < 2) : clk p N (bandC st + 102) < passTime (endBase p) n co := by
  have := passTime_ge (endBase p) n co
  unfold endBase tailBase clk span bandC at *
  have : 4096 * N ≤ 4096 * bmax p := Nat.mul_le_mul_left _ hN
  omega

private theorem st_first_lt (p : Params) {n : Nat} (hn : n ≤ 7 * p.batch + 14) (co : Bool)
    (o : Nat) : passTime scanBase n co < clk p 0 o := by
  have : passTime scanBase n co ≤ scanBase + 2 * n := by unfold passTime; split <;> omega
  unfold clk pipeBase primeBase cmax
  omega

/-- **The statistics table of a correction state** of a CTA with tile `t`: with `c` statistics
syncs of stage `st` before it, it is before the `c`-th sync's time (at it only at that sync),
and past the `c - 1`-st. -/
theorem st_cr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g k : Nat} (hg : g < L.threads)
    (hw : Iface.IsCorr L g) (hk : k ≤ (X.tr g).length) {d : Correction.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.correction, d⟩)))
    {t : Iface.Tile} (htm : Thread.tileMap p L (Iface.cta L g) = some t) (st : Fin 2) :
    (Iface.bars X g k (Iface.statId st.val (Iface.warp L g - 8)) ≤ t.n →
      (stSync d.site = some st.val → Cr.time p L g d (cnt X g k) =
          stT p st.val t.n (Iface.bars X g k (Iface.statId st.val (Iface.warp L g - 8)))) ∧
      (stSync d.site ≠ some st.val → Cr.time p L g d (cnt X g k) <
          stT p st.val t.n (Iface.bars X g k (Iface.statId st.val (Iface.warp L g - 8))))) ∧
    (1 ≤ Iface.bars X g k (Iface.statId st.val (Iface.warp L g - 8)) →
      Iface.bars X g k (Iface.statId st.val (Iface.warp L g - 8)) ≤ t.n + 1 →
      stT p st.val t.n (Iface.bars X g k (Iface.statId st.val (Iface.warp L g - 8)) - 1) <
        Cr.time p L g d (cnt X g k)) := by
  have hr : Role.ofWarp (Thread.warp L g) = .correction := TraceCorr.role_corr hw
  obtain ⟨hn1, hnb, hn31⟩ := st_tn hp htm
  have htm' : Thread.tileMap p L (g / L.block) = some t := htm
  have hnR := Corr.corr_rounds hp hg htm'
  obtain ⟨-, r1, hc⟩ := TraceCorr.ledgerU hp hX hg hw k d hk hσ fun _ _ _ he => noUb_get hub he
  have hb : ∀ st' : Fin 2, Iface.bars X g k (Iface.statId st'.val (Iface.warp L g - 8)) =
      TraceCorr.cnt d.site r1 (.sb st') := fun st' => hc (.sb st')
  have hcl : ∀ st' : Fin 2, cnt X g k (Correction.cls L g (.nb st')) =
      TraceCorr.cnt d.site r1 (.sb st') := fun st' => by
    rw [← hb st']; simp only [cnt, st_nb_cls hw]; rfl
  rw [hb st]
  have hT0 : pipeBase p ≤ stT p st.val t.n 0 := by
    unfold stT; simp only [show 0 < t.n by omega, ↓reduceIte]; unfold clk; omega
  by_cases hsm : d.site = .setmax
  · have h0 : TraceCorr.cnt d.site r1 (.sb st) = 0 := by rw [hsm]; rfl
    rw [h0]
    refine ⟨fun _ => ⟨fun h => (by rw [hsm] at h; cases h), fun _ => ?_⟩,
      fun h => absurd h (by omega)⟩
    have : Cr.time p L g d (cnt X g k) = scanBase := by simp [Cr.time, Cr.part, Cr.endOff, hsm]
    rw [this]; unfold pipeBase primeBase at hT0; omega
  obtain ⟨r2, nv', hFit, hSide, -, hnbc⟩ := (corrFits hp hX hub hSc hg hr k d hk hσ).2
    (hrb g hg k) (.inr hsm)
  have hB := corr_bars hp hX hub hg hw k d hk hσ (.inr hsm)
  have hcb : ((X.tr g).take k).countP (Execution.isBarId Iface.barTmem) =
      TraceCorr.cnt d.site r1 .b2 := hc .b2
  have hc0 : ((X.tr g).take k).countP (Execution.isBarId (Iface.statId 0
      (Iface.warp L g - 8))) = TraceCorr.cnt d.site r1 (.sb 0) := hc (.sb 0)
  have hc1 : ((X.tr g).take k).countP (Execution.isBarId (Iface.statId 1
      (Iface.warp L g - 8))) = TraceCorr.cnt d.site r1 (.sb 1) := hc (.sb 1)
  simp only [Corr.bcnt] at hnbc
  have heq := st_r_eq d.site (r1 := r1) (r2 := r2) (by omega)
  have hRnd : Corr.IsRound d.site = true → r2 + 1 ≤ t.n - 1 := fun h => by
    simp only [Corr.Side, h, ↓reduceIte] at hSide
    have h2 := hSide.2.2.1
    rw [Corr.corr_blocks hp hg htm', Arith32.toNat_W (by omega)] at h2
    omega
  have hPst : Corr.IsPost d.site = true → r2 = t.n - 1 := fun h => by
    have hr0 : Corr.IsRound d.site = false := by
      rcases d with ⟨site, v, kk⟩; cases site <;> simp_all [Corr.IsRound, Corr.IsPost]
    simp only [Corr.Side, h, hr0, ↓reduceIte, Bool.false_eq_true] at hSide
    rw [hSide.2, hnR]
  have hLt : Cr.part d.site = none → r2 = if Cr.late d.site then t.n - 1 else 0 := fun h => by
    obtain ⟨h1, h2, h3⟩ := st_part_none h
    simp only [Corr.Side, h1, h2, h3, ↓reduceIte, Bool.false_eq_true, st_lateOf h] at hSide
    rw [hSide, hnR]
  have hcl2 : ∀ st', cnt X g k (Correction.cls L g (.nb st')) =
      TraceCorr.cnt d.site r2 (.sb st') := fun st' => (hcl st').trans (heq st')
  rw [heq st]
  unfold Cr.time
  rcases hpt : Cr.part d.site with _ | ⟨st', past⟩
  · have hoff := st_off d.site r2 hpt st
    have hns : stSync d.site = none := by
      rcases d with ⟨site, v, kk⟩; cases site <;> simp_all [Cr.part, stSync]
    have hns' : stSync d.site ≠ some st.val := by rw [hns]; simp
    rcases hend : Cr.endOff d.site with _ | ⟨l, o⟩
    · simp only
      by_cases hb1 : d.site = .bar1
      · have h0 : TraceCorr.cnt d.site r2 (.sb st) = 0 := by
          rw [hb1]; rcases TraceCorr.fin2 st with rfl | rfl <;> rfl
        rw [h0]
        refine ⟨fun _ => ⟨fun h => absurd h hns', fun _ => ?_⟩, fun h => absurd h (by omega)⟩
        simp only [hb1, ↓reduceIte, reduceCtorEq]
        unfold pipeBase primeBase at hT0; omega
      simp only [hsm, hb1, ↓reduceIte]
      cases hl : Cr.late d.site
      · rw [hoff.1 hl]
        refine ⟨fun _ => ⟨fun h => absurd h hns', fun _ => ?_⟩, fun h => absurd h (by omega)⟩
        have hsite : (Corr.toE d).site = Corr.siteE d.site := rfl
        have hle := fits_early hp hFit (by rw [hsite, st_crLate, hl])
        have hbal : Cr.ballots d.site ≤ 1 := by unfold Cr.ballots; split <;> omega
        have hns : cnt X g k Execution.isShfl = shc X g k := rfl
        simp only [↓reduceIte, Bool.false_eq_true]
        have := st_first_lt p (n := cnt X g k Execution.isShfl + Cr.ballots d.site)
          (by omega) (Cr.coll d.site) (bandC st.val)
        unfold stT; simp only [show 0 < t.n by omega, ↓reduceIte]; exact this
      · have hr2 := hLt hpt
        rw [hl] at hr2; simp only [↓reduceIte] at hr2
        rw [hoff.2 hl]
        refine ⟨fun h => absurd h (by omega), fun _ _ => ?_⟩
        simp only [↓reduceIte]
        have e1 : stT p st.val t.n (2 + r2 - 1) = clk p t.n (bandC st.val + 102) := by
          unfold stT; simp only [show ¬ 2 + r2 - 1 < t.n by omega, ↓reduceIte]
        rw [e1]
        exact st_pass_lt p hnb _ _ _ st.isLt
    · obtain ⟨hlt, ho⟩ := lagR_endOff_late hend
      simp only
      cases l
      · rw [hoff.1 hlt]
        refine ⟨fun _ => ⟨fun h => absurd h hns', fun _ => ?_⟩, fun h => absurd h (by omega)⟩
        unfold endT; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold pipeBase at hT0; omega
      · have hr2 := hLt hpt
        rw [hlt] at hr2; simp only [↓reduceIte] at hr2
        rw [hoff.2 hlt]
        refine ⟨fun h => absurd h (by omega), fun _ _ => ?_⟩
        have e1 : stT p st.val t.n (2 + r2 - 1) = clk p t.n (bandC st.val + 102) := by
          unfold stT; simp only [show ¬ 2 + r2 - 1 < t.n by omega, ↓reduceIte]
        rw [e1]
        exact st_end_lt p hnb _ _ st.isLt
  · simp only
    rw [hcl2 st']
    have h := st_part p hpt (r := r2) (R := t.n - 1) hRnd hPst (by omega) st
    rw [show t.n - 1 + 1 = t.n by omega] at h
    exact ⟨fun hc => stHi_of h.1 hc, fun h1 h2 => stLo_of h.2 h1 h2⟩

private theorem stT_gt {st N c x : Nat} (h1 : c < N → x < clk p c (bandC st))
    (h2 : c = N → x < clk p N (bandC st + 102)) (hc : c ≤ N) : x < stT p st N c := by
  unfold stT
  rcases Nat.lt_or_ge c N with h | h
  · simp only [h, ↓reduceIte]; exact h1 h
  · simp only [show ¬ c < N by omega, ↓reduceIte]; exact h2 (by omega)

private theorem stT_ge (p : Params) (st N c : Nat) : pipeBase p ≤ stT p st N c := by
  unfold stT clk; split <;> omega

/-- **The statistics table of a softmax round or final site**: with `c.N ≤ N` statistics
arrivals it is before the correction lanes' `c.N`-th statistics sync. -/
private theorem st_smPlace {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct}
    (hL : TraceSoft.Led z ldr d c) {st : Nat} (hst : st < 2) {b o : Nat} {past : Bool}
    (hpl : Sm.place st d.site = some (b, past, o)) {N : Nat} (hN : 1 ≤ N)
    (hNb : N ≤ bmax p) (hrd : ∀ r, TraceSoft.rk d.site = some r → c.C ≤ N)
    (hfin : TraceSoft.FinS d.site → TraceSoft.Fin' N d.v c 0) (hsub : Sm.subOff d ≤ 1)
    (hc : c.N ≤ N) :
    clk p (slotOf p (c.S - if past then 1 else 0)) (b + o + Sm.subOff d) < stT p st N c.N := by
  refine stT_gt (fun h1 => ?_) (fun h2 => ?_) hc <;>
  · rcases d with ⟨site, v, kk, acc⟩
    have hst2 : st = 0 ∨ st = 1 := by omega
    rcases hst2 with rfl | rfl <;> cases site <;>
      simp only [Sm.place, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, ↓reduceIte,
        one_ne_zero] at hpl
    all_goals (obtain ⟨rfl, rfl, rfl⟩ := hpl)
    all_goals (simp only [TraceSoft.Led, TraceSoft.rk, TraceSoft.FinS] at hL hrd hfin)
    all_goals first
      | (obtain ⟨u, hR, -⟩ := hL
         have hC := hrd _ rfl
         have e1 : c.S = _ := hR.1
         have e2 : c.C = _ := hR.2.1
         have e3 : c.N = _ := hR.2.2.1)
      | (obtain ⟨-, u, hR, -⟩ := hL
         have hC := hrd _ rfl
         have e1 : c.S = _ := hR.1
         have e2 : c.C = _ := hR.2.1
         have e3 : c.N = _ := hR.2.2.1)
      | (obtain ⟨-, e1, -, e3, -⟩ := hfin trivial)
    all_goals (simp only [slotOf, clk, span, bandS, bandP, bandC, ↓reduceIte] at *)
    all_goals (first | omega | (split <;> omega))

private theorem st_smLateEq (s : Softmax.Site) : Sm.late s = TraceCross.lateOf s := by
  cases s <;> rfl

private theorem st_smOutLate (s : Softmax.Site) : Out.late (TraceSoft.siteE s) = Sm.late s := by
  cases s <;> rfl

private theorem st_smEnd {s : Softmax.Site} {l : Bool} {o : Nat}
    (h : Sm.endOff s = some (l, o)) : o ≤ 6 ∧ TraceCross.lateOf s = l := by
  cases s <;> simp only [Sm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [TraceCross.lateOf]

private theorem st_smPre {s : Softmax.Site} {o : Nat} (h : Sm.pre s = some o) : o ≤ 3 := by
  cases s <;> simp only [Sm.pre, reduceCtorEq, Option.some.injEq] at h <;> omega

private theorem st_cls80 {g : Nat} :
    Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
  funext ⟨pc, k⟩; cases k <;> try rfl

private theorem st_firstPipe (p : Params) {n : Nat} (hn : n ≤ 7 * p.batch + 14) (co : Bool) :
    passTime scanBase n co < pipeBase p := by
  have : passTime scanBase n co ≤ scanBase + 2 * n := by unfold passTime; split <;> omega
  unfold pipeBase primeBase cmax
  omega

/-- A softmax state of the second pass or the end after it has made all its tile's statistics
arrivals (one per round and the final one). -/
private theorem st_smLate (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S) {y : Nat}
    (hrb : ∀ k, RecvBefore L X S y k) (hy : y < L.threads) (hw : Iface.warp L y < 8)
    {t : Iface.Tile} (htm : Thread.tileMap p L (Iface.cta L y) = some t) {k : Nat}
    {d : Softmax.Control.D} (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩)))
    (hl : TraceCross.lateOf d.site = true) : t.n + 1 ≤ (TraceSoft.ctOf L X y k).N := by
  obtain ⟨j, hj, d0, hσ0, hs0⟩ := TraceCross.late_fin k d hk hσ hl
  obtain ⟨e0, he0⟩ := Thread.get_of_lt (X := X) (g := y) (k := j) (by omega)
  have hF := TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hrb
    hy hw htm (by omega) hσ0 (TraceSoft.noUb_of hX he0) (by rw [hs0]; trivial)
  obtain ⟨hE0, -⟩ := TraceSoft.ev_at hp hX hy he0 (noUb_get hub he0) hσ0
  have hk0 : e0.kind = .bar (Softmax.nbW L y).toNat (some 64) .arrive := by
    rcases d0 with ⟨site, v, kk, acc⟩
    simp only at hs0; subst hs0
    exact hE0
  have hN : (TraceSoft.ctOf L X y (j + 1)).N = t.n + 1 := by
    rw [TraceSoft.ctOf_succ he0]
    obtain ⟨pc0, kd0⟩ := e0
    simp only at hk0; subst hk0
    rw [TraceSoft.tick_bar]
    have := hF.2.2.2.1
    simp [TraceSoft.b2n]; omega
  have hm : (TraceSoft.ctOf L X y (j + 1)).N ≤ (TraceSoft.ctOf L X y k).N :=
    V5.Core.countP_take_mono (Execution.isBarId (Softmax.nbW L y).toNat) (X.tr y)
      (show j + 1 ≤ k by omega)
  omega

/-- **The statistics table of a softmax state** of a CTA with tile `t`: with `c ≤ t.n`
statistics arrivals before it, it is before the correction lanes' `c`-th statistics sync. -/
theorem st_sm (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceSoft.SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} (hy : y < L.threads)
    (hw : Iface.warp L y < 8) (hk : k ≤ (X.tr y).length) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩)))
    {t : Iface.Tile} (htm : Thread.tileMap p L (Iface.cta L y) = some t)
    (hc : Iface.bars X y k (Iface.statId (Iface.softStage L y) (Iface.warp L y % 4)) ≤ t.n) :
    Sm.time p L y d (cnt X y k) <
      stT p (Iface.softStage L y) t.n
        (Iface.bars X y k (Iface.statId (Iface.softStage L y) (Iface.warp L y % 4))) := by
  rw [← TraceSoft.ct_N hw] at hc ⊢
  have hno : TraceSoft.NoUb X y k := fun _ _ _ he => noUb_get hub he
  have hL := TraceSoft.ledger hp hX hy hw hk hσ hno
  obtain ⟨hn1, hnb, -⟩ := st_tn hp htm
  have hst : Sm.stage L y = Iface.softStage L y := by
    have hw' : y % L.block / 32 < 8 := hw
    simp only [Sm.stage, Iface.softStage, Iface.warp, Thread.warp]
    by_cases h4 : y % L.block / 32 < 4
    · simp only [h4, ↓reduceIte]; omega
    · simp only [h4, ↓reduceIte]; omega
  have hS80 : cnt X y k (Softmax.cls L y (.acquire 80)) = (TraceSoft.ctOf L X y k).S := by
    simp only [cnt, st_cls80]; rfl
  have hT0 := stT_ge p (Iface.softStage L y) t.n (TraceSoft.ctOf L X y k).N
  have hr : Role.ofWarp (Thread.warp L y) = .softmax := TraceCross.role_soft hw
  have hlate : TraceCross.lateOf d.site = true → False := fun h => by
    have := st_smLate hp hX hub hS (hrb y hy) hy hw htm hk hσ h
    omega
  unfold Sm.time
  rcases hpl : Sm.place (Sm.stage L y) d.site with _ | ⟨b, past, o⟩
  · rcases hpre : Sm.pre d.site with _ | o
    · rcases hend : Sm.endOff d.site with _ | ⟨l, o⟩
      · simp only
        by_cases h1 : d.site = .setmax
        · simp only [h1, ↓reduceIte]; unfold pipeBase primeBase at hT0; omega
        by_cases h2 : d.site = .bar1
        · simp only [h2, ↓reduceIte, reduceCtorEq]; unfold pipeBase primeBase at hT0; omega
        simp only [h1, h2, ↓reduceIte]
        cases hl : Sm.late d.site
        · have hF := smFits hp hX hub hS hy hr k d hk hσ (hrb y hy k)
          have hsite : (TraceSoft.toE d).site = TraceSoft.siteE d.site := rfl
          have hle := fits_early hp hF (by rw [hsite, st_smOutLate, hl])
          have hbal : Sm.ballots d.site ≤ 1 := by unfold Sm.ballots; split <;> omega
          have hns : cnt X y k Execution.isShfl = shc X y k := rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          have := st_firstPipe p (n := cnt X y k Execution.isShfl + Sm.ballots d.site)
            (by omega) (Sm.coll d.site)
          omega
        · exact (hlate (by rw [← st_smLateEq, hl])).elim
      · obtain ⟨ho, hl⟩ := st_smEnd hend
        cases l
        · simp only; unfold endT; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold pipeBase at hT0; omega
        · exact (hlate hl).elim
    · simp only
      have := st_smPre hpre
      unfold pipeBase at hT0; omega
  · simp only
    rw [hS80]
    rw [hst] at hpl
    refine st_smPlace hL (by unfold Iface.softStage; omega) hpl hn1 hnb
      (fun r hr' => ?_) (fun hf => ?_) (by unfold Sm.subOff; split <;> omega) hc
    · obtain ⟨u, hC, hu, -⟩ := TraceSoft.round_of hp hX (Local.inputWords hp hX)
        (Local.usedKWords' hp hX) hS (hrb y hy) hy hw htm hk hσ hno hr'
      omega
    · exact TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS
        (hrb y hy) hy hw htm hk hσ hno hf

private theorem stT_mono (p : Params) (st : Nat) {N a b : Nat} (hab : a ≤ b) :
    stT p st N a ≤ stT p st N b := by
  unfold stT clk span
  split <;> split <;> omega

private theorem stT_smono (p : Params) (st : Nat) {N a b : Nat} (hab : a < b) (hb : b ≤ N) :
    stT p st N a < stT p st N b := by
  unfold stT clk span
  split <;> split <;> omega

private theorem stT_le (p : Params) (st N c : Nat) :
    stT p st N c ≤ clk p N (bandC st + 102) := by
  unfold stT clk span
  split <;> omega

private theorem st_bars_len (X : Execution) (g id : Nat) :
    Iface.bars X g (X.tr g).length id = (X.tr g).countP (Execution.isBarId id) := by
  simp [Iface.bars, Iface.pre]

private theorem st_bars_le (X : Execution) (g k id : Nat) :
    Iface.bars X g k id ≤ (X.tr g).countP (Execution.isBarId id) :=
  (List.take_sublist _ _).countP_le

/-- The statistics sync of a correction sync site. -/
private theorem st_syncEv {g : Nat} {d : Correction.Control.D} {e : Event} {a : Nat}
    (hev : Correction.Control.Ev p L g d e) (hs : stSync d.site = some a) :
    ∃ st : Fin 2, st.val = a ∧ e.kind = .bar (Correction.nbW L g st).toNat (some 64) .sync := by
  rcases d with ⟨site, v, kk⟩
  cases site <;> simp only [stSync, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    simp only [Correction.Control.Ev, Correction.Ev, Correction.Control.D.scheduler] at hev <;>
    exact ⟨_, rfl, hev⟩

private theorem st_startTime {g k : Nat} {s : Startup.D}
    (h : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inl s))) :
    time p L g (.inl s, cnt X g k) + 1 < pipeBase p := by
  have := startTime_le h
  show startTime s + 1 < _
  unfold pipeBase primeBase scanBase; omega

/-- **A correction participant of a statistics barrier** that has made at most `n ≤ t.n` of
its syncs has not exited and is no later than the `n`-th sync's time. -/
theorem st_partCorr (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    {pr : Nat → Nat → Bool}
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {Y : Nat} (hY : Y < L.threads)
    (hw : Iface.IsCorr L Y) {t : Iface.Tile}
    (htm : Thread.tileMap p L (Iface.cta L Y) = some t) (st : Fin 2) {n : Nat} (hn : n ≤ t.n)
    (hcY : (X.tr Y).countP (Execution.isBarId (Iface.statId st.val (Iface.warp L Y - 8))) ≤ n) :
    (∀ j pc, X.get (Y, j) ≠ some ⟨pc, .exit⟩) ∧
      threadTime (timed p L) X Y ≤ stT p st.val t.n n := by
  have hr : Role.ofWarp (Thread.warp L Y) = .correction := TraceCorr.role_corr hw
  obtain ⟨hn1, hnb, -⟩ := st_tn hp htm
  have hT0 := stT_ge p st.val t.n 0
  have tab := fun {k} (hk : k ≤ (X.tr Y).length) {d} hσ =>
    st_cr (k := k) (d := d) hp hX hub hSc hrb hY hw hk hσ htm st
  refine ⟨fun j pc hj => ?_, ?_⟩
  · have hu : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
    rcases Thread.role_at hp hX ht hj hu hr with ⟨s, hs⟩ | ⟨d, hσ⟩
    · rcases TraceStart.start_kind hp hX hY hj hu ⟨s, hs⟩ with
        ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
    have hjl : j < (X.tr Y).length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨t', ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX hj hu hσ
    obtain ⟨l, hl⟩ := TraceCorr.exit_site (Correction.Control.shape hp hat hinv hc hf hu)
    obtain ⟨r2, nv', hFit, -⟩ := (corrFits hp hX hub hSc hY hr j d hjl.le hσ).2
      (hrb Y hY j) (.inl hjl)
    have hlt := fits_exit_tile hp hY hFit (l := l) (by
      show Corr.siteE d.site = _; rw [hl]; rfl)
    have htm' : Thread.tileMap p L (Y / L.block) = some t := htm
    rw [htm'] at hlt
    simp only [Option.isSome_some] at hlt
    have hcj := (st_bars_le X Y j _).trans hcY
    have h1 := (tab hjl.le hσ).1 (by omega)
    have hns : stSync d.site ≠ some st.val := by rw [hl]; simp [stSync]
    have h2 := h1.2 hns
    have h3 : Cr.time p L Y d (cnt X Y j) = endT p true 6 := by
      simp [Cr.time, Cr.part, Cr.endOff, hl, hlt]
    have h4 := stT_le p st.val t.n (Iface.bars X Y j (Iface.statId st.val (Iface.warp L Y - 8)))
    have h5 := st_end_lt p hnb 6 st.val st.isLt
    omega
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
  · rw [htt]
    rcases σ with s | ⟨i, d⟩
    · have := st_startTime hσ; have := stT_ge p st.val t.n n; omega
    have hi := Thread.no_stub hp hX hY hσ
    have hi' : i = .correction := by rw [hi, hr]
    subst hi'
    have hc := st_bars_len X Y (Iface.statId st.val (Iface.warp L Y - 8))
    have h1 := (tab le_rfl hσ).1 (by omega)
    show Cr.time p L Y d _ ≤ _
    have h2 := stT_mono p st.val (N := t.n)
      (a := Iface.bars X Y (X.tr Y).length (Iface.statId st.val (Iface.warp L Y - 8))) (b := n)
      (by omega)
    by_cases hs : stSync d.site = some st.val
    · rw [h1.1 hs]; exact h2
    · have := h1.2 hs; omega
  · rw [htt]
    have hl0 : 0 < (X.tr Y).length := by
      rcases Nat.eq_zero_or_pos (X.tr Y).length with h | h
      · rw [h] at hσ hnone; rw [hσ] at hnone; cases hnone
      · exact h
    rcases σ with s | ⟨i, d⟩
    · have := st_startTime hσ; have := stT_ge p st.val t.n n; omega
    have hi := Thread.no_stub hp hX hY hσ
    have hi' : i = .correction := by rw [hi, hr]
    subst hi'
    have hc1 := st_bars_le X Y ((X.tr Y).length - 1) (Iface.statId st.val (Iface.warp L Y - 8))
    have h1 := (tab (Nat.sub_le _ _) hσ).1 (by omega)
    show Cr.time p L Y d _ + 1 ≤ _
    by_cases hs : stSync d.site = some st.val
    · obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := Y) (k := (X.tr Y).length - 1)
        (by omega)
      have hu := noUb_get hub he
      obtain ⟨t', ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hu hσ
      obtain ⟨st', hst', hk⟩ := st_syncEv (Correction.Control.shape hp hat hinv hc hf hu) hs
      have hsucc := Thread.countP_succ he
        (Execution.isBarId (Iface.statId st.val (Iface.warp L Y - 8)))
      rw [Nat.sub_add_cancel hl0, List.take_length] at hsucc
      have hst'' : st' = st := Fin.ext hst'
      subst hst''
      have hb : Execution.isBarId (Iface.statId st'.val (Iface.warp L Y - 8)) e = true := by
        obtain ⟨pc, kd⟩ := e
        simp only at hk; subst hk
        simp [Execution.isBarId, TraceCorr.nbW_toNat hw.1 hw.2]
      rw [hb] at hsucc
      simp only [↓reduceIte] at hsucc
      rw [h1.1 hs]
      have hlt : Iface.bars X Y ((X.tr Y).length - 1)
          (Iface.statId st'.val (Iface.warp L Y - 8)) < n := by
        show ((X.tr Y).take ((X.tr Y).length - 1)).countP
          (Execution.isBarId (Iface.statId st'.val (Iface.warp L Y - 8))) < n
        omega
      have := stT_smono p st'.val (N := t.n) hlt hn
      omega
    · have := h1.2 hs
      have h2 := stT_mono p st.val (N := t.n)
        (a := Iface.bars X Y ((X.tr Y).length - 1) (Iface.statId st.val (Iface.warp L Y - 8)))
        (b := n) (by omega)
      omega
  · rw [htt]; omega

/-- **A softmax participant of a statistics barrier** that has made at most `n ≤ t.n` of its
arrivals has not exited and is earlier than the correction lanes' `n`-th sync. -/
theorem st_partSoft (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hSs : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {Y : Nat} (hY : Y < L.threads) (hw : Iface.warp L Y < 8) {t : Iface.Tile}
    (htm : Thread.tileMap p L (Iface.cta L Y) = some t) {n : Nat} (hn : n ≤ t.n)
    (hcY : (X.tr Y).countP (Execution.isBarId
      (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))) ≤ n) :
    (∀ j pc, X.get (Y, j) ≠ some ⟨pc, .exit⟩) ∧
      threadTime (timed p L) X Y ≤ stT p (Iface.softStage L Y) t.n n := by
  have hr : Role.ofWarp (Thread.warp L Y) = .softmax := TraceCross.role_soft hw
  refine ⟨fun j pc hj => ?_, ?_⟩
  · have := TraceCross.soft_exit_bars hp hX ht hSs (hrb Y hY) hY hw htm hj
    have := st_bars_le X Y j (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))
    omega
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
  · rw [htt]
    rcases σ with s | ⟨i, d⟩
    · have := st_startTime hσ; have := stT_ge p (Iface.softStage L Y) t.n n; omega
    have hi := Thread.no_stub hp hX hY hσ
    have hi' : i = .softmax := by rw [hi, hr]
    subst hi'
    have hc := st_bars_len X Y (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))
    have h1 := st_sm hp hX hub hSs hrb hY hw le_rfl hσ htm (by omega)
    have h2 := stT_mono p (Iface.softStage L Y) (N := t.n)
      (a := Iface.bars X Y (X.tr Y).length
        (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))) (b := n) (by omega)
    show Sm.time p L Y d _ ≤ _
    omega
  · rw [htt]
    rcases σ with s | ⟨i, d⟩
    · have := st_startTime hσ; have := stT_ge p (Iface.softStage L Y) t.n n; omega
    have hi := Thread.no_stub hp hX hY hσ
    have hi' : i = .softmax := by rw [hi, hr]
    subst hi'
    have hc := st_bars_le X Y ((X.tr Y).length - 1)
      (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))
    have h1 := st_sm hp hX hub hSs hrb hY hw (Nat.sub_le _ _) hσ htm (by omega)
    have h2 := stT_mono p (Iface.softStage L Y) (N := t.n)
      (a := Iface.bars X Y ((X.tr Y).length - 1)
        (Iface.statId (Iface.softStage L Y) (Iface.warp L Y % 4))) (b := n) (by omega)
    show Sm.time p L Y d _ + 1 ≤ _
    omega
  · rw [htt]; omega

private theorem st_syncK {s : Correction.Site}
    (h : (∃ k, s = .nb k) ∨ (∃ k, s = .rbar k) ∨ ∃ k, s = .fbar k) :
    stSync s = some (Correction.barK s).val ∧ Out.tail (Corr.siteE s) = true := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **The lag of a statistics barrier** (ids 3 to 10): the waiter is a correction lane at its
`n + 1`-st sync of the barrier, past the correction lanes' `n`-th sync time; a participant
that has not made `n + 1` events of the barrier (its correction warp partner lanes or its
softmax warp) has not exited and is no later than that time. -/
theorem statLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ id, 3 ≤ id → id < 11 → BarIdLag p L X id := by
  intro id h3 h11 g pc cnt hub hg hpd hnr hlen hlast y hy hyG hc
  have hK : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar id cnt .sync⟩ := hlast
  have hKl : (X.tr g).length - 1 < (X.tr g).length := by omega
  have hst : (id - 3) / 4 < 2 := by omega
  have hq : (id - 3) % 4 < 4 := Nat.mod_lt _ (by omega)
  have hid : id = Iface.statId ((id - 3) / 4) ((id - 3) % 4) := by unfold Iface.statId; omega
  have hmode := hf.sched.stat_mode hg hst hq (by rw [← hid]; exact hK)
  have hwg : Iface.warp L g = 8 + (id - 3) % 4 := by
    rcases hmode with ⟨-, h⟩ | ⟨h, -⟩
    · cases h
    · exact h
  have hcg : Iface.IsCorr L g := by unfold Iface.IsCorr; omega
  have hr := TraceCorr.role_corr hcg
  have hu : ∀ f, (Event.mk pc (.bar id cnt .sync)).kind ≠ .ub f := fun f h => by cases h
  rcases Thread.role_at hp hX ht hK hu hr with ⟨s, hs⟩ | ⟨dK, hσK⟩
  · rcases TraceStart.start_kind hp hX hg hK hu ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only [reduceCtorEq] at h
    simp only [Kind.bar.injEq] at h
    simp only [Iface.barStart] at h
    omega
  obtain ⟨t0, ins, o, hat, hinv, hcc, hff⟩ := Thread.fires hp hX hK hu hσK
  have hev := Correction.Control.shape hp hat hinv hcc hff hu
  rcases TraceCorr.bar_site hev with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨hsite, hid2, -, -⟩
  · omega
  · omega
  obtain ⟨hsync, htail⟩ := st_syncK hsite
  set stF := Correction.barK dK.site with hstF
  rw [TraceCorr.nbW_toNat hcg.1 hcg.2] at hid2
  have hstv : stF.val = (id - 3) / 4 := by unfold Iface.statId at hid2; omega
  have hidF : Iface.statId stF.val (Iface.warp L g - 8) = id := by rw [← hid2]
  -- the tile
  obtain ⟨r2, nv', hFit, -⟩ := (corrFits hp hX hub hSc hg hr _ dK hKl.le hσK).2
    (hrb g hg _) (.inl hKl)
  have htile := fits_tail hp hg hFit htail
  obtain ⟨t, htm'⟩ := Option.isSome_iff_exists.mp htile
  have htm : Thread.tileMap p L (Iface.cta L g) = some t := htm'
  obtain ⟨hn1, hnb, -⟩ := st_tn hp htm
  -- the waiter's count
  set n := Iface.bars X g ((X.tr g).length - 1) (Iface.statId stF.val (Iface.warp L g - 8))
    with hn
  have hsucc := Thread.countP_succ hK (Execution.isBarId id)
  rw [Nat.sub_add_cancel hlen, List.take_length] at hsucc
  have hb1 : Execution.isBarId id ⟨pc, .bar id cnt .sync⟩ = true := by
    simp [Execution.isBarId]
  rw [hb1] at hsucc
  simp only [↓reduceIte] at hsucc
  have hnid : n = ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) := by
    rw [hn, hidF]; rfl
  have hcap := TraceCross.corr_stat hp hX ht hSc (hrb g hg) hg hcg hst _ le_rfl
  have hcap2 := TraceCross.statCap_le (picks p (Iface.cta L g))
    (Corr.nR p L (Iface.cta L g * L.block)) ((id - 3) / 4)
    ((Iface.pre X g (X.tr g).length).countP Iface.isBarEv) hst
  have hnR : Corr.nR p L (Iface.cta L g * L.block) = t.n - 1 := by
    show Corr.nR p L (g / L.block * L.block) = _
    rw [← Corr.nR_block hp g]; exact Corr.corr_rounds hp hg htm'
  have hw4 : Thread.warp L g % 4 = (id - 3) % 4 := by
    have : Thread.warp L g = Iface.warp L g := rfl
    omega
  rw [hw4, ← hid, st_bars_len] at hcap
  have hnt : n ≤ t.n := by
    rw [hnR] at hcap hcap2
    split at hcap2 <;> omega
  -- the waiter is past the `n`-th sync
  have hW : stT p stF.val t.n n < threadTime (timed p L) X g := by
    rcases hσ' : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length with _ | _ | σ'
    · rw [threadTime_stop hσK hσ']
      have h1 := (st_cr hp hX hub hSc hrb hg hcg hKl.le hσK htm stF).1 hnt
      rw [← hn] at h1
      show stT p stF.val t.n n < Cr.time p L g dK _ + 1
      rw [h1.1 hsync]
      omega
    · exact (ht g _ hpd.1 hσ').elim
    · rw [threadTime_of hσ']
      have h' : Frame.stateAt (Thread.ctl p L) X g ((X.tr g).length - 1 + 1) =
          some (some σ') := by rw [Nat.sub_add_cancel hlen]; exact hσ'
      rcases Thread.step_of h' with ⟨hl, -⟩ | ⟨d0, e, h0, he, hnx⟩
      · omega
      rw [hσK] at h0
      cases h0
      rw [hK] at he
      cases he
      rcases σ' with s' | ⟨j, d'⟩
      · exact (Thread.br_next_inr_inl hnx).elim
      obtain ⟨hij, -⟩ := Thread.br_next_inr_some hnx
      subst hij
      have h2 := (st_cr hp hX hub hSc hrb hg hcg le_rfl hσ' htm stF).2
      rw [st_bars_len, hidF] at h2
      show _ < Cr.time p L g d' _
      have h3 := h2 (by omega) (by omega)
      rw [show (X.tr g).countP (Execution.isBarId id) - 1 = n by omega] at h3
      exact h3
  -- the participant
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  have hwY : Iface.warp L (g / L.block * L.block + y) = y / 32 := by
    unfold Iface.warp; rw [hmod]
  have hctaY : Iface.cta L (g / L.block * L.block + y) = Iface.cta L g := by
    unfold Iface.cta; rw [hdiv]
  have htmY : Thread.tileMap p L (Iface.cta L (g / L.block * L.block + y)) = some t := by
    rw [hctaY]; exact htm
  have hgrp : y / 32 = (id - 3) % 4 + 4 * ((id - 3) / 4) ∨ y / 32 = 8 + (id - 3) % 4 := by
    have hG : Iface.barGroup id = {(id - 3) % 4 + 4 * ((id - 3) / 4), 8 + (id - 3) % 4} := by
      have e0 : id ≠ 0 := by omega
      have e2 : id ≠ 2 := by omega
      have e11 : id ≠ 11 + 0 := by omega
      have e12 : id ≠ 11 + 1 := by omega
      simp only [Iface.barGroup, Iface.barStart, Iface.barTmem, Iface.barSoft, e0, e2, e11, e12,
        and_self, h3, h11, ↓reduceIte]
    rw [hG] at hyG
    simpa using hyG
  have hcn : (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤ n := by
    rw [hnid]; exact hc
  rcases hgrp with hg1 | hg2
  · have hw8 : Iface.warp L (g / L.block * L.block + y) < 8 := by omega
    have hsY : Iface.softStage L (g / L.block * L.block + y) = stF.val := by
      unfold Iface.softStage; omega
    have hidY : Iface.statId (Iface.softStage L (g / L.block * L.block + y))
        (Iface.warp L (g / L.block * L.block + y) % 4) = id := by
      rw [hid]; unfold Iface.softStage Iface.statId; omega
    obtain ⟨hx, htY⟩ := st_partSoft hp hX ht hub hSs hrb hY hw8 htmY hnt (by rw [hidY]; exact hcn)
    rw [hsY] at htY
    exact ⟨hx, by omega⟩
  · have hcY : Iface.IsCorr L (g / L.block * L.block + y) := by unfold Iface.IsCorr; omega
    have hidY : Iface.statId stF.val (Iface.warp L (g / L.block * L.block + y) - 8) = id := by
      rw [hid]; unfold Iface.statId; omega
    obtain ⟨hx, htY⟩ := st_partCorr hp hX ht hub hSc hrb hY hcY htmY stF hnt
      (by rw [hidY]; exact hcn)
    exact ⟨hx, by omega⟩

end StatBars

/-! ## The softmax stage barriers (ids 11, 12) -/

section SoftBars
open Time PTX.V5.Progress

/-- A softmax state of the second pass or the end after it has made `t.n + 1` credit polls. -/
private theorem st_lateC (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : TraceSoft.SoftSched p L S) {h : Nat}
    (hrb : ∀ k, RecvBefore L X S h k) (hh : h < L.threads) (hw : Iface.warp L h < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L h) = some t) {i : Nat}
    {di : Softmax.Control.D} (hi : i ≤ (X.tr h).length)
    (hσi : Frame.stateAt (Thread.ctl p L) X h i = some (some (.inr ⟨.softmax, di⟩)))
    (hli : TraceCross.lateOf di.site = true) :
    1 ≤ t.n ∧ t.n + 1 ≤ (TraceSoft.ctOf L X h i).C := by
  obtain ⟨j, hj, d0, hσ0, hs0⟩ := TraceCross.late_fin i di hi hσi hli
  obtain ⟨e0, he0⟩ := Thread.get_of_lt (X := X) (g := h) (k := j) (by omega)
  have hF := TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS hrb
    hh hw hT (by omega) hσ0 (TraceSoft.noUb_of hX he0) (by rw [hs0]; trivial)
  have hm := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 192)) (X.tr h)
    (show j ≤ i by omega)
  have h1 := hF.1
  have h2 := hF.2.2.1
  simp only [TraceSoft.ctOf, TraceSoft.ctL] at h2 hm ⊢
  omega

/-- A softmax lane whose credit polls reach the `u + 1`-st, `u` a Bias round of its tile, has
made `u + 1` Bias-full polls (the generalisation of `TraceCross.exit_bf` to every state). -/
theorem st_bfC (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceSoft.SoftSched p L S) {h : Nat} (hrb : ∀ k, RecvBefore L X S h k)
    (hh : h < L.threads) (hw : Iface.warp L h < 8) {t : Iface.Tile}
    (hT : Thread.tileMap p L (Iface.cta L h) = some t) {k : Nat}
    {u : Nat} (hu : u ≤ TraceSoft.biasRounds p L h t)
    (hC : u + 2 ≤ (TraceSoft.ctOf L X h k).C) : u + 1 ≤ (TraceSoft.ctOf L X h k).Bf := by
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  have hFin := fun i di (hi : i ≤ (X.tr h).length) hσi hli =>
    st_lateC (i := i) (di := di) hp hX hS hrb hh hw hT hi hσi hli
  have hbr : TraceSoft.biasRounds p L h t ≤ t.n - 1 := by unfold TraceSoft.biasRounds; omega
  obtain ⟨i, e, hi, he, hpe, hci⟩ := V5.Core.exists_nthEv (X := X) (g := h)
    (p := okPoll (Softmax.bl L h 192)) (k := k) (n := u + 1) (by
      simp only [TraceSoft.ctOf, TraceSoft.ctL] at hC; omega)
  have hub' : ∀ f, e.kind ≠ .ub f := by
    intro f hf
    obtain ⟨pc', kd⟩ := e
    simp only at hf; subst hf
    simp [okPoll, sourceWaitSuccess] at hpe
  have hns : ¬ ((∃ md a b c r o, e.kind = .shfl md a b c r o) ∨
      (∃ msk inst ld, e.kind = .elect msk inst ld) ∨ (∃ ml c, e.kind = .mbInit ml c) ∨
      e.kind = .fenceMbarInit ∨ e.kind = .bar 0 none .sync) := by
    obtain ⟨pc', kd⟩ := e
    cases kd <;> simp_all [okPoll, sourceWaitSuccess]
  obtain ⟨di, hσi⟩ := TraceSoft.soft_state hp hX ht hw he hub' hns
  obtain ⟨hEi, -⟩ := TraceSoft.ev_at hp hX hh he hub' hσi
  have hLi := TraceSoft.led_at hp hX hh hw hσi he
  have hCi : (TraceSoft.ctOf L X h i).C = u + 1 := hci
  have hBf : u + 1 ≤ (TraceSoft.ctOf L X h i).Bf := by
    rcases TraceCross.credit_site hEi hpe with hs | ⟨r, hs⟩ | ⟨l, hs⟩
    · simp only [TraceSoft.Led, hs] at hLi
      have := hLi.2.1; omega
    · simp only [TraceSoft.Led, hs] at hLi
      obtain ⟨u', hR, hK⟩ := hLi
      have hu' : u' = u := by have := hR.2.1; omega
      subst hu'
      obtain ⟨u'', hc'', -, -, -, hpl⟩ := TraceSoft.round_of hp hX hI hU hS hrb hh hw hT
        (k := i) (List.getElem?_eq_some_iff.mp he).1.le hσi (TraceSoft.noUb_of hX he)
        (r := r) (by rw [hs]; rfl)
      have hu'' : u'' = u' := by have := hR.2.1; omega
      subst hu''
      cases r with
      | first => simp only [TraceSoft.Kd, TraceSoft.jOf] at hK; omega
      | bias => simp only [TraceSoft.Kd, TraceSoft.jOf] at hK; omega
      | plain => exact absurd (hpl.mp rfl) (by omega)
    · cases l
      · simp only [TraceSoft.Led, hs] at hLi
        have := hLi.1.2.1; omega
      · have := hFin i di (List.getElem?_eq_some_iff.mp he).1.le hσi (by rw [hs]; rfl)
        omega
  have hm := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 320)) (X.tr h)
    (show i ≤ k by omega)
  simp only [TraceSoft.ctOf, TraceSoft.ctL] at hBf hm ⊢
  omega

/-- The stage-barrier site of a softmax lane. -/
@[expose] def sbSync : Softmax.Site → Bool
  | .bsync _ => true
  | _ => false

/-- **The stage-barrier table of a softmax site of a first or Bias round**: with `n`
stage-barrier events before it, it is at round `n`'s stage barrier (`bandS + 36` of slot `n`)
if it is that barrier's site, and earlier otherwise. -/
private theorem st_sbPlace {z ldr : Bool} {d : Softmax.Control.D} {c : TraceSoft.Ct}
    (hL : TraceSoft.Led z ldr d c) {st : Nat} (hst : st < 2) {b o : Nat} {past : Bool}
    (hpl : Sm.place st d.site = some (b, past, o)) {r : Softmax.Rd}
    (hr : TraceSoft.rk d.site = some r) (hrp : r ≠ .plain) {N : Nat} (hNb : N ≤ bmax p)
    (hCN : c.C ≤ N) (hsub : Sm.subOff d ≤ 1) {n : Nat}
    (hsb : n + TraceCross.dl d.site = c.Bf) :
    (sbSync d.site = true →
      clk p (slotOf p (c.S - if past then 1 else 0)) (b + o + Sm.subOff d) =
        clk p n (bandS st + 36)) ∧
    (sbSync d.site = false →
      clk p (slotOf p (c.S - if past then 1 else 0)) (b + o + Sm.subOff d) <
        clk p n (bandS st + 36)) := by
  rcases d with ⟨site, v, kk, acc⟩
  have hst2 : st = 0 ∨ st = 1 := by omega
  rcases hst2 with rfl | rfl <;> cases site <;>
    simp only [Sm.place, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, ↓reduceIte,
      one_ne_zero] at hpl
  all_goals (obtain ⟨rfl, rfl, rfl⟩ := hpl)
  all_goals (try (rename_i a; cases (a : Softmax.Rd)))
  all_goals (try (rename_i a b; cases (a : Softmax.Rd)))
  all_goals (try (rename_i a; cases (a : Bool)))
  all_goals (try (rename_i a b; cases (a : Bool)))
  all_goals (simp only [TraceSoft.rk, Softmax.rdOf, Option.some.injEq, reduceCtorEq,
    ↓reduceIte, Bool.false_eq_true] at hr)
  all_goals (try (subst hr))
  all_goals (try (exact absurd rfl hrp))
  all_goals (simp only [TraceSoft.Led, Softmax.rdOf, ↓reduceIte, Bool.false_eq_true] at hL)
  all_goals first
    | (obtain ⟨u, hR, hK⟩ := hL
       have e1 : c.S = _ := hR.1
       have e2 : c.C = _ := hR.2.1)
    | (obtain ⟨-, u, hR, hK⟩ := hL
       have e1 : c.S = _ := hR.1
       have e2 : c.C = _ := hR.2.1)
  all_goals (simp only [TraceSoft.Kd, TraceSoft.jOf] at hK)
  all_goals first
    | (have e4 : c.Bf = _ := hK.2
       have e5 : u = 0 := hK.1)
    | (have e4 : c.Bf = _ := hK.2.2.2.2)
  all_goals (simp only [TraceCross.dl, sbSync, slotOf, clk, span, bandS, bandP, ↓reduceIte,
    Bool.false_eq_true, reduceCtorEq, true_implies, false_implies, and_true, true_and]
    at hsb ⊢)
  all_goals (first | omega | (split <;> omega) | (simp only [Sm.subOff] at *; omega))

private theorem st_plainDl {s : Softmax.Site} (h : TraceSoft.rk s = some .plain) :
    TraceCross.dl s = 0 := by
  cases s <;> simp only [TraceSoft.rk, Option.some.injEq, reduceCtorEq] at h <;>
    (try rfl) <;> (simp only [Softmax.rdOf] at h; split at h <;> cases h)

private theorem st_placeCases {st : Nat} {s : Softmax.Site} {x : Nat × Bool × Nat}
    (h : Sm.place st s = some x) : TraceSoft.FinS s ∨ ∃ r, TraceSoft.rk s = some r := by
  cases s <;> simp only [Sm.place, reduceCtorEq] at h <;>
    first | exact .inl trivial | exact .inr ⟨_, rfl⟩

private theorem st_placeNone {st : Nat} {s : Softmax.Site} (h : Sm.place st s = none) :
    sbSync s = false := by
  cases s <;> simp_all [Sm.place, sbSync]

private theorem st_finDl {s : Softmax.Site} (h : TraceSoft.FinS s) : TraceCross.dl s = 0 := by
  cases s <;> simp_all [TraceSoft.FinS, TraceCross.dl]

private theorem st_lateDl {s : Softmax.Site} (h : TraceCross.lateOf s = true) :
    TraceCross.dl s = 0 := by
  cases s <;> simp_all [TraceCross.lateOf, TraceCross.dl]

/-- **The stage-barrier table of a softmax state** of a CTA with tile `t`: with `n` stage
barriers before it, `n` at most the tile's Bias rounds, it is at the `n`-th stage barrier's
time if it is at that barrier's site, and earlier otherwise. -/
theorem st_sbTab (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {y k : Nat} (hy : y < L.threads) (hw : Iface.warp L y < 8) (hk : k ≤ (X.tr y).length)
    {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.softmax, d⟩)))
    {t : Iface.Tile} (htm : Thread.tileMap p L (Iface.cta L y) = some t)
    (hc : Iface.bars X y k (TraceCross.sbId L y) ≤ TraceSoft.biasRounds p L y t) :
    (sbSync d.site = true → Sm.time p L y d (cnt X y k) =
      clk p (Iface.bars X y k (TraceCross.sbId L y)) (bandS (Sm.stage L y) + 36)) ∧
    (sbSync d.site = false → Sm.time p L y d (cnt X y k) <
      clk p (Iface.bars X y k (TraceCross.sbId L y)) (bandS (Sm.stage L y) + 36)) := by
  have hno : TraceSoft.NoUb X y k := fun _ _ _ he => noUb_get hub he
  have hL := TraceSoft.ledger hp hX hy hw hk hσ hno
  have hsb := TraceCross.sb_inv hp hX hy hw hk hσ hno
  obtain ⟨hn1, hnb, -⟩ := st_tn hp htm
  have hbr : TraceSoft.biasRounds p L y t ≤ t.n - 1 := by unfold TraceSoft.biasRounds; omega
  have hT0 : pipeBase p ≤
      clk p (Iface.bars X y k (TraceCross.sbId L y)) (bandS (Sm.stage L y) + 36) := by
    unfold clk; omega
  have hr : Role.ofWarp (Thread.warp L y) = .softmax := TraceCross.role_soft hw
  have hbf : TraceSoft.biasRounds p L y t + 2 ≤ (TraceSoft.ctOf L X y k).C →
      TraceCross.dl d.site = 0 → False := fun hC hd => by
    have := st_bfC hp hX ht hS (hrb y hy) hy hw htm le_rfl hC
    omega
  have hlate : TraceCross.lateOf d.site = true → False := fun h => by
    have := st_lateC hp hX hS (hrb y hy) hy hw htm hk hσ h
    exact hbf (by omega) (st_lateDl h)
  have hS80 : cnt X y k (Softmax.cls L y (.acquire 80)) = (TraceSoft.ctOf L X y k).S := by
    simp only [cnt, st_cls80]; rfl
  unfold Sm.time
  rcases hpl : Sm.place (Sm.stage L y) d.site with _ | ⟨b, past, o⟩
  · have hs0 := st_placeNone hpl
    refine ⟨fun h => (by rw [hs0] at h; cases h), fun _ => ?_⟩
    rcases hpre : Sm.pre d.site with _ | o
    · rcases hend : Sm.endOff d.site with _ | ⟨l, o⟩
      · simp only
        by_cases h1 : d.site = .setmax
        · simp only [h1, ↓reduceIte]; unfold pipeBase primeBase at hT0; omega
        by_cases h2 : d.site = .bar1
        · simp only [h2, ↓reduceIte, reduceCtorEq]; unfold pipeBase primeBase at hT0; omega
        simp only [h1, h2, ↓reduceIte]
        cases hl : Sm.late d.site
        · have hF := smFits hp hX hub hS hy hr k d hk hσ (hrb y hy k)
          have hsite : (TraceSoft.toE d).site = TraceSoft.siteE d.site := rfl
          have hle := fits_early hp hF (by rw [hsite, st_smOutLate, hl])
          have hbal : Sm.ballots d.site ≤ 1 := by unfold Sm.ballots; split <;> omega
          have hns : cnt X y k Execution.isShfl = shc X y k := rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          have := st_firstPipe p (n := cnt X y k Execution.isShfl + Sm.ballots d.site)
            (by omega) (Sm.coll d.site)
          omega
        · exact (hlate (by rw [← st_smLateEq, hl])).elim
      · obtain ⟨ho, hl⟩ := st_smEnd hend
        cases l
        · simp only; unfold endT; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold pipeBase at hT0; omega
        · exact (hlate hl).elim
    · simp only
      have := st_smPre hpre
      unfold pipeBase at hT0; omega
  · simp only
    rw [hS80]
    rcases st_placeCases hpl with hf | ⟨r, hrk⟩
    · have hF := TraceSoft.fin_of hp hX (Local.inputWords hp hX) (Local.usedKWords' hp hX) hS
        (hrb y hy) hy hw htm hk hσ hno hf
      exact (hbf (by have := hF.2.2.1; omega) (st_finDl hf)).elim
    obtain ⟨u, hC, hu, -, -, hpl'⟩ := TraceSoft.round_of hp hX (Local.inputWords hp hX)
      (Local.usedKWords' hp hX) hS (hrb y hy) hy hw htm hk hσ hno hrk
    have hrp : r ≠ .plain := fun h => by
      subst h
      exact hbf (by have := hpl'.mp rfl; omega) (st_plainDl hrk)
    have hst : Sm.stage L y < 2 := by unfold Sm.stage; split <;> omega
    exact st_sbPlace hL hst hpl hrk hrp hnb (by omega) (by unfold Sm.subOff; split <;> omega)
      hsb

private theorem st_sbId {g : Nat} (hw : Iface.warp L g < 8) :
    TraceCross.sbId L g = Iface.barSoft (Iface.softStage L g) := by
  unfold TraceCross.sbId Iface.barSoft Iface.softStage
  rw [TraceSoft.stg_eq hw]
  by_cases h : 3 < Iface.warp L g
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem st_stage {g : Nat} (hw : Iface.warp L g < 8) :
    Sm.stage L g = Iface.softStage L g := by
  have hw' : g % L.block / 32 < 8 := hw
  simp only [Sm.stage, Iface.softStage, Iface.warp, Thread.warp]
  by_cases h4 : g % L.block / 32 < 4
  · simp only [h4, ↓reduceIte]; omega
  · simp only [h4, ↓reduceIte]; omega

private theorem st_bias_eq {g h : Nat} (hg : Iface.warp L g < 8) (hh : Iface.warp L h < 8)
    (hs : Iface.softStage L g = Iface.softStage L h) (t : Iface.Tile) :
    TraceSoft.biasRounds p L g t = TraceSoft.biasRounds p L h t := by
  have e : Softmax.stg L g = Softmax.stg L h := by
    rw [TraceSoft.stg_eq hg, TraceSoft.stg_eq hh]
    unfold Iface.softStage at hs
    by_cases h1 : 3 < Iface.warp L g <;> by_cases h2 : 3 < Iface.warp L h <;> simp [h1, h2] <;>
      omega
  simp only [TraceSoft.biasRounds, TraceSoft.sbOf, e]

/-- A softmax lane's stage barrier is its bsync site's event. -/
private theorem st_bsyncEv {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (hs : sbSync d.site = true) :
    Execution.isBarId (TraceCross.sbId L g) e = true := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [sbSync, Bool.false_eq_true] at hs
  simp only [Softmax.Control.Ev] at hev
  obtain ⟨pc, kd⟩ := e
  simp only at hev; subst hev
  simp [Execution.isBarId, TraceCross.sbId]

/-- **A softmax participant of a stage barrier** that has made at most `n` of its events, `n`
at most its tile's Bias rounds, has not exited and is no later than the `n`-th barrier's time. -/
theorem st_partSb (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {Y : Nat} (hY : Y < L.threads) (hw : Iface.warp L Y < 8) {t : Iface.Tile}
    (htm : Thread.tileMap p L (Iface.cta L Y) = some t) {n : Nat}
    (hn : n ≤ TraceSoft.biasRounds p L Y t)
    (hcY : (X.tr Y).countP (Execution.isBarId (TraceCross.sbId L Y)) ≤ n) :
    (∀ j pc, X.get (Y, j) ≠ some ⟨pc, .exit⟩) ∧
      threadTime (timed p L) X Y ≤ clk p n (bandS (Sm.stage L Y) + 36) := by
  have hr : Role.ofWarp (Thread.warp L Y) = .softmax := TraceCross.role_soft hw
  have hT := fun (k : Nat) (c : Nat) => (show pipeBase p ≤ clk p c k by unfold clk; omega)
  refine ⟨fun j pc hj => ?_, ?_⟩
  · have hu : ∀ f, (Event.mk pc .exit).kind ≠ .ub f := fun f h => by cases h
    have hjl : j < (X.tr Y).length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨dy, hσy⟩ := TraceSoft.soft_state hp hX ht hw hj hu (by simp)
    obtain ⟨hEy, -⟩ := TraceSoft.ev_at hp hX hY hj hu hσy
    have hsy : ∃ l, dy.site = .exit l := by
      rcases dy with ⟨site, v, kk, acc⟩
      cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
        Softmax.tcLdOrUb] at hEy
      simp_all
    obtain ⟨l, hl⟩ := hsy
    cases l
    · exact TraceCross.exit_late hp hX hS (hrb Y hY) hY hw hjl hσy htm hl
    have hno : TraceSoft.NoUb X Y j := fun _ _ _ he => noUb_get hub he
    have hsb := TraceCross.sb_inv hp hX hY hw hjl.le hσy hno
    have hlt : TraceCross.lateOf dy.site = true := by rw [hl]; rfl
    have hC := st_lateC hp hX hS (hrb Y hY) hY hw htm hjl.le hσy hlt
    have hbr : TraceSoft.biasRounds p L Y t ≤ t.n - 1 := by unfold TraceSoft.biasRounds; omega
    have hB := st_bfC hp hX ht hS (hrb Y hY) hY hw htm (k := j) le_rfl (by omega)
    rw [st_lateDl hlt] at hsb
    have := st_bars_le X Y j (TraceCross.sbId L Y)
    simp only [Iface.bars, Iface.pre] at hsb this
    omega
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := Y) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, hnone, htt⟩ | htt
  · rw [htt]
    rcases σ with s | ⟨i, d⟩
    · have := st_startTime hσ; have := hT (bandS (Sm.stage L Y) + 36) n; omega
    have hi := Thread.no_stub hp hX hY hσ
    have hi' : i = .softmax := by rw [hi, hr]
    subst hi'
    have hc := st_bars_len X Y (TraceCross.sbId L Y)
    have h1 := st_sbTab hp hX ht hub hS hrb hY hw le_rfl hσ htm (by omega)
    show Sm.time p L Y d _ ≤ _
    have h2 : clk p (Iface.bars X Y (X.tr Y).length (TraceCross.sbId L Y))
        (bandS (Sm.stage L Y) + 36) ≤ clk p n (bandS (Sm.stage L Y) + 36) := by
      unfold clk span; have : Iface.bars X Y (X.tr Y).length (TraceCross.sbId L Y) ≤ n := by
        omega
      have := Nat.mul_le_mul_left 4096 this; omega
    cases hs : sbSync d.site
    · have := h1.2 hs; omega
    · rw [h1.1 hs]; exact h2
  · rw [htt]
    have hl0 : 0 < (X.tr Y).length := by
      rcases Nat.eq_zero_or_pos (X.tr Y).length with h | h
      · rw [h] at hσ hnone; rw [hσ] at hnone; cases hnone
      · exact h
    rcases σ with s | ⟨i, d⟩
    · have := st_startTime hσ; have := hT (bandS (Sm.stage L Y) + 36) n; omega
    have hi := Thread.no_stub hp hX hY hσ
    have hi' : i = .softmax := by rw [hi, hr]
    subst hi'
    have hc1 := st_bars_le X Y ((X.tr Y).length - 1) (TraceCross.sbId L Y)
    have h1 := st_sbTab hp hX ht hub hS hrb hY hw (Nat.sub_le _ _) hσ htm (by omega)
    show Sm.time p L Y d _ + 1 ≤ _
    cases hs : sbSync d.site
    · have := h1.2 hs
      have h2 : clk p (Iface.bars X Y ((X.tr Y).length - 1) (TraceCross.sbId L Y))
          (bandS (Sm.stage L Y) + 36) ≤ clk p n (bandS (Sm.stage L Y) + 36) := by
        unfold clk span
        have := Nat.mul_le_mul_left 4096 (show Iface.bars X Y ((X.tr Y).length - 1)
          (TraceCross.sbId L Y) ≤ n by omega)
        omega
      omega
    · obtain ⟨e, he⟩ := Thread.get_of_lt (X := X) (g := Y) (k := (X.tr Y).length - 1)
        (by omega)
      have hu := noUb_get hub he
      obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hY he hu hσ
      have hb := st_bsyncEv hE hs
      have hsucc := Thread.countP_succ he (Execution.isBarId (TraceCross.sbId L Y))
      rw [Nat.sub_add_cancel hl0, List.take_length, hb] at hsucc
      simp only [↓reduceIte] at hsucc
      rw [h1.1 hs]
      have hlt : Iface.bars X Y ((X.tr Y).length - 1) (TraceCross.sbId L Y) < n := by
        show ((X.tr Y).take ((X.tr Y).length - 1)).countP
          (Execution.isBarId (TraceCross.sbId L Y)) < n
        omega
      unfold clk span
      have := Nat.mul_le_mul_left 4096 (show Iface.bars X Y ((X.tr Y).length - 1)
        (TraceCross.sbId L Y) + 1 ≤ n by omega)
      omega
  · rw [htt]; omega

/-- A softmax `bar.sync` on a barrier other than barrier 2 is its stage barrier. -/
private theorem st_smSyncSite {g : Nat} {d : Softmax.Control.D} {pc id : Nat}
    {cnt : Option Nat} (hev : Softmax.Control.Ev p L g d ⟨pc, .bar id cnt .sync⟩)
    (h : 3 ≤ id) : sbSync d.site = true := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb, sbSync] at hev ⊢
  omega

/-- **The lag of a softmax stage barrier** (ids 11, 12): the waiter is a softmax lane at its
`n + 1`-st stage barrier, the barrier of its round `n` (a first or Bias round), past that
barrier's site (`bandS + 36` of slot `n`); a lane of the stage that has not made `n + 1`
events of the barrier has not exited and is no later than it. -/
theorem softLag (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    (hSs : TraceSoft.SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) :
    ∀ st < 2, BarIdLag p L X (Iface.barSoft st) := by
  intro st' hst' g pc cnt hub hg hpd hnr hlen hlast y hy hyG hc
  have hK : X.get (g, (X.tr g).length - 1) = some ⟨pc, .bar (Iface.barSoft st') cnt .sync⟩ :=
    hlast
  have hKl : (X.tr g).length - 1 < (X.tr g).length := by omega
  have hG : ∀ w, w ∈ Iface.barGroup (Iface.barSoft st') ↔ 4 * st' ≤ w ∧ w < 4 * st' + 4 := by
    intro w
    have hs01 : st' = 0 ∨ st' = 1 := by omega
    rcases hs01 with rfl | rfl
    · simp [Iface.barGroup, Iface.barStart, Iface.barTmem, Iface.barSoft]
    · simp only [Iface.barGroup, Iface.barStart, Iface.barTmem, Iface.barSoft]
      simp only [show (11 + 1 : Nat) ≠ 0 by omega, show (11 + 1 : Nat) ≠ 2 by omega,
        show (11 + 1 : Nat) ≠ 11 + 0 by omega, ↓reduceIte, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro h; exact ⟨w - 4, by omega, by omega⟩
  have hwg := (hG _).mp (hf.sched.bar_group hg hK)
  have hw : Iface.warp L g < 8 := by omega
  have hsg : Iface.softStage L g = st' := by unfold Iface.softStage; omega
  have hr : Role.ofWarp (Thread.warp L g) = .softmax := TraceCross.role_soft hw
  have hu : ∀ f, (Event.mk pc (.bar (Iface.barSoft st') cnt .sync)).kind ≠ .ub f :=
    fun f h => by cases h
  rcases Thread.role_at hp hX ht hK hu hr with ⟨s, hs⟩ | ⟨dK, hσK⟩
  · rcases TraceStart.start_kind hp hX hg hK hu ⟨s, hs⟩ with
      ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> simp only [reduceCtorEq] at h
    simp only [Kind.bar.injEq, Iface.barSoft, Iface.barStart] at h
    omega
  obtain ⟨hE, -⟩ := TraceSoft.ev_at hp hX hg hK hu hσK
  have hsync := st_smSyncSite hE (by unfold Iface.barSoft; omega)
  -- the tile, the waiter's round and count
  have hno : TraceSoft.NoUb X g ((X.tr g).length - 1) := fun _ _ _ he => noUb_get hub he
  have hL := TraceSoft.ledger hp hX hg hw hKl.le hσK hno
  have hsb := TraceCross.sb_inv hp hX hg hw hKl.le hσK hno
  obtain ⟨b, hbs⟩ : ∃ b, dK.site = .bsync b := by
    rcases dK with ⟨site, v, kk, acc⟩
    cases site <;> simp only [sbSync, Bool.false_eq_true] at hsync
    exact ⟨_, rfl⟩
  have hpost : TraceSoft.Post dK.site := by rw [hbs]; trivial
  obtain ⟨t, htm⟩ := TraceCross.soft_tile hp hX hSs (hrb g hg) hg hw hKl hσK hpost
  obtain ⟨hn1, hnb, -⟩ := st_tn hp htm
  have hrk : TraceSoft.rk dK.site = some (Softmax.rdOf b) := by rw [hbs]; rfl
  obtain ⟨u, hC, hut, h1st, hbias, -⟩ := TraceSoft.round_of hp hX (Local.inputWords hp hX)
    (Local.usedKWords' hp hX) hSs (hrb g hg) hg hw htm hKl.le hσK hno hrk
  simp only [TraceSoft.Led, hbs] at hL
  obtain ⟨u', hR, hKd⟩ := hL
  have hu' : u' = u := by have := hR.2.1; omega
  subst hu'
  rw [hbs] at hsb
  simp only [TraceCross.dl] at hsb
  set n := Iface.bars X g ((X.tr g).length - 1) (TraceCross.sbId L g) with hn
  have hnu : n = u' ∧ n ≤ TraceSoft.biasRounds p L g t := by
    cases b
    · simp only [Softmax.rdOf, Bool.false_eq_true, ↓reduceIte, TraceSoft.Kd] at hKd h1st
      have := h1st.mp trivial
      omega
    · simp only [Softmax.rdOf, ↓reduceIte, TraceSoft.Kd] at hKd hbias
      have := hbias.mp trivial
      have := hKd.2.2.2.2
      omega
  -- the waiter is past the `n`-th stage barrier
  have hW : clk p n (bandS (Sm.stage L g) + 36) < threadTime (timed p L) X g := by
    have h1 := (st_sbTab hp hX ht hub hSs hrb hg hw hKl.le hσK htm (by omega)).1 hsync
    rw [← hn] at h1
    rcases hσ' : Frame.stateAt (Thread.ctl p L) X g (X.tr g).length with _ | _ | σ'
    · rw [threadTime_stop hσK hσ']
      show _ < Sm.time p L g dK _ + 1
      omega
    · exact (ht g _ hpd.1 hσ').elim
    · rw [threadTime_of hσ']
      have h' : Frame.stateAt (Thread.ctl p L) X g ((X.tr g).length - 1 + 1) =
          some (some σ') := by rw [Nat.sub_add_cancel hlen]; exact hσ'
      rcases Thread.step_of h' with ⟨hl, -⟩ | ⟨d0, e, h0, he, hnx⟩
      · omega
      rw [hσK] at h0
      cases h0
      rw [hK] at he
      cases he
      have hnx' : (Softmax.Control.succ p L g dK ⟨pc, .bar (Iface.barSoft st') cnt .sync⟩).map
          (Option.map fun d' => (Sum.inr ⟨.softmax, d'⟩ : (Thread.ctl p L g).D)) =
          some (some σ') := hnx
      rcases hn' : Softmax.Control.succ p L g dK ⟨pc, .bar (Iface.barSoft st') cnt .sync⟩
        with _ | _ | d'
      · rw [hn'] at hnx'; cases hnx'
      · rw [hn'] at hnx'; cases hnx'
      rw [hn'] at hnx'
      simp only [Option.map, Option.some.injEq] at hnx'
      subst hnx'
      have hS1 : Time.cnt X g (X.tr g).length (Softmax.cls L g (.acquire 80)) =
          (TraceSoft.ctOf L X g ((X.tr g).length - 1)).S := by
        have e1 := TraceSoft.ctOf_succ (L := L) hK
        rw [Nat.sub_add_cancel hlen] at e1
        simp only [Time.cnt, st_cls80]
        show (TraceSoft.ctOf L X g (X.tr g).length).S = _
        rw [e1, TraceSoft.tick_bar]
      have hS := hR.1
      have hsl : slotOf p (u' + 1 - 1) = n := by unfold slotOf; omega
      rcases dK with ⟨site, v, kk, acc⟩
      simp only at hbs
      subst hbs
      simp only [Softmax.Control.succ, Softmax.Control.D.ite] at hn'
      show _ < Sm.time p L g d' _
      have hpl : ∀ o, Sm.place (Sm.stage L g) d'.site = some (bandS (Sm.stage L g), true, o) →
          38 ≤ o → clk p n (bandS (Sm.stage L g) + 36) < Sm.time p L g d'
            (Time.cnt X g (X.tr g).length) := by
        intro o ho ho38
        unfold Sm.time
        rw [ho]
        simp only [↓reduceIte]
        rw [hS1, hS, hsl]
        unfold clk; omega
      split at hn' <;> simp only [Option.some.injEq] at hn' <;> subst hn' <;> cases b <;>
        first
        | exact hpl 38 rfl (by omega)
        | exact hpl 40 rfl (by omega)
        | exact hpl 42 rfl (by omega)
  -- the participant
  have hb0 : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hY : g / L.block * L.block + y < L.threads :=
    NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb0 hy
  have hwY : Iface.warp L (g / L.block * L.block + y) = y / 32 := by
    unfold Iface.warp; rw [hmod]
  have hctaY : Iface.cta L (g / L.block * L.block + y) = Iface.cta L g := by
    unfold Iface.cta; rw [hdiv]
  have htmY : Thread.tileMap p L (Iface.cta L (g / L.block * L.block + y)) = some t := by
    rw [hctaY]; exact htm
  have hyw := (hG _).mp hyG
  have hw8 : Iface.warp L (g / L.block * L.block + y) < 8 := by omega
  have hsY : Iface.softStage L (g / L.block * L.block + y) = Iface.softStage L g := by
    unfold Iface.softStage; omega
  have hbiasY := st_bias_eq (p := p) hw8 hw hsY t
  have hsbY : TraceCross.sbId L (g / L.block * L.block + y) = Iface.barSoft st' := by
    rw [st_sbId hw8, hsY, hsg]
  have hcn : (X.tr (g / L.block * L.block + y)).countP
      (Execution.isBarId (TraceCross.sbId L (g / L.block * L.block + y))) ≤ n := by
    rw [hsbY, hn, st_sbId hw, hsg]; exact hc
  obtain ⟨hx, htY⟩ := st_partSb hp hX ht hub hSs hrb hY hw8 htmY (n := n)
    (by rw [hbiasY]; exact hnu.2) hcn
  rw [st_stage hw8, hsY, ← st_stage hw] at htY
  exact ⟨hx, by omega⟩

end SoftBars

end StatAll

/-! ## `Time.LagRest` with every non-loader lag proved -/

section LagRestFinal
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

/-- **The lag premises of the progress contract** (`Time.LagRest`) from the schedule and the
loader-scan premises alone (`LdScanPrem` and the loader-side lags `LdLags`). -/
theorem lagRest_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hf : Iface.ThreadFacts L X) {S : CollSched L}
    {pr : Nat → Nat → Bool} (hSe : EpiSched p L S) (hSm : TraceScanMma.MmaSched p L S)
    (hSs : TraceSoft.SoftSched p L S)
    (hSc : Follows L S .correction (Corr.corrColl p L pr) (Corr.corrTotal p L))
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (hL : LdScanPrem p L X)
    (hld : LdLags p L X) : Time.LagRest p L X :=
  lagRest hp hX ht hf hSe hSm hSs hSc hrb hL hld (lag_p2Full hp hX ht hf hSm hSs hrb)
    (statLag hp hX ht hf hSs hSc hrb) (softLag hp hX ht hf hSs hrb)

end LagRestFinal

/-! ## The loader-side lags (`LdLags`) -/

section LdLagsAll
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## The loader's poll sites -/

/-- The object a loader poll site waits on (`j`: the K packet of the block, `A`: the packets). -/
@[expose] def ll_pobj (s : Loader.Site) (j A : Nat) : Option Iface.Mb :=
  match s with
  | .slot per v => some (.kvEmpty ⟨TraceLoader.pkt per v j % 3, Nat.mod_lt _ (by decide)⟩)
  | .tw t => some (if t.val = 0 then .qEmpty 0 else if t.val = 2 then .qEmpty 1
      else if t.val = 1 ∨ t.val = 4 ∨ t.val = 6 then .biasEmpty 0 else .biasEmpty 1)
  | .dw i => some (.kvEmpty ⟨(A + i.val) % 3, Nat.mod_lt _ (by decide)⟩)
  | .dq => some (.qEmpty 1)
  | _ => none

/-- **The object a loader wait polls**, from the state's site and register words. -/
theorem ll_wait_obj (hp : Pre p L m) {g w : Nat} {b W : Bool} {s : Loader.Site} {v : Loader.V}
    {kk : Fin 2} {j A R : Nat} (hw : TraceLoader.Words b W s v j A R) {e : Event}
    (hE : Loader.Ev p L g w ⟨s, v, kk⟩ e) {ml : Loc} {par : Nat} {ok acq : Bool}
    {sc : MbarScope} (hk : e.kind = .wait ml par ok acq sc) :
    ∃ c, ll_pobj s j A = some c ∧ ml = c.loc L (Iface.cta L g) := by
  cases s
  case slot per v' =>
    obtain ⟨ok', hk'⟩ := hE
    rw [hk] at hk'
    simp only [Kind.wait.injEq] at hk'
    refine ⟨_, rfl, ?_⟩
    rw [hk'.1]
    have hS := hw.2.2.1
    cases per <;> cases v' <;> simp only [Loader.waitWords, TraceLoader.pkt, TraceLoader.pbase]
    · exact TraceLoader.loc_addi' hp (.kvEmpty 0) (o := 56) rfl
    · exact TraceLoader.loc_addi' hp (.kvEmpty 1) (o := 64) rfl
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hS
      rw [hS.1.1, TraceLoader.loc_kvE hp]; simp
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hS
      rw [hS.1.next.1, TraceLoader.loc_kvE hp]; rfl
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hS
      rw [hS.1.1, TraceLoader.loc_kvE hp]; simp
    · simp only [TraceLoader.ph, TraceLoader.blkPh] at hS
      rw [hS.1.next.1, TraceLoader.loc_kvE hp]; rfl
  case tw t =>
    obtain ⟨ok', hk'⟩ := hE
    rw [hk] at hk'
    simp only [Kind.wait.injEq] at hk'
    refine ⟨_, rfl, ?_⟩
    rw [hk'.1]
    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩
    · exact TraceLoader.loc_addi' hp (.qEmpty 0) (o := 16) rfl
    · exact TraceLoader.loc_addi' hp (.biasEmpty 0) (o := 336) rfl
    · exact TraceLoader.loc_addi' hp (.qEmpty 1) (o := 24) rfl
    · exact TraceLoader.loc_addi' hp (.biasEmpty 1) (o := 344) rfl
    · exact TraceLoader.loc_addi' hp (.biasEmpty 0) (o := 336) rfl
    · exact TraceLoader.loc_addi' hp (.biasEmpty 1) (o := 344) rfl
    · exact TraceLoader.loc_addi' hp (.biasEmpty 0) (o := 336) rfl
    · omega
  case dw i =>
    obtain ⟨ok', hk'⟩ := hE
    rw [hk] at hk'
    simp only [Kind.wait.injEq] at hk'
    refine ⟨_, rfl, ?_⟩
    rw [hk'.1]
    have hS : TraceLoader.SlotIs v A := hw.2.2.1
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · change Loader.smLoc L g (Loader.emptyAt L v.slot) 0 = _
      rw [hS.1, TraceLoader.emptyAt_loc hp]; rfl
    · change Loader.smLoc L g (Loader.emptyAt L (Loader.nslot v.slot)) 0 = _
      rw [hS.next.1, TraceLoader.emptyAt_loc hp]; rfl
    · change Loader.smLoc L g (Loader.emptyAt L (Loader.nslot (Loader.nslot v.slot))) 0 = _
      rw [TraceLoader.nslot2 hS, TraceLoader.emptyAt_loc hp]; rfl
    · omega
  case dq =>
    obtain ⟨ok', hk'⟩ := hE
    rw [hk] at hk'
    simp only [Kind.wait.injEq] at hk'
    exact ⟨_, rfl, hk'.1.trans (TraceLoader.loc_addi' hp (.qEmpty 1) (o := 24) rfl)⟩
  case word k => exfalso; cases k <;> simp [Loader.Ev, hk] at hE
  all_goals exfalso; simp [Loader.Ev, hk] at hE

section Poller
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem ll_noUb (hub : ¬ HasUb X) {g k : Nat} :
    ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f :=
  fun _ _ _ he f => noUb_get hub he f

/-- **A pending loader poller**: its end state is a loader state with its ledger, polling the
object of its site, at the state's time. -/
theorem ll_ld_poller (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {g : Nat} {b : Iface.Mb}
    (hld : Iface.IsLd L g) (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g (b.loc L (Iface.cta L g)) b.pollOffset) :
    ∃ (bb : Bool) (d : Loader.D) (j A R : Nat) (t6 : Bool),
      Frame.stateAt (ctl p L) X g (X.tr g).length = some (some (.inr ⟨.loader bb, d⟩)) ∧
      TraceLoader.Words bb (TraceLoader.Won L X g) d.site d.v j A R ∧
      TraceLoader.Counts L X g (X.tr g).length (TraceLoader.Won L X g)
        (TraceLoader.snap bb (TraceLoader.Won L X g) d.site j A R t6) ∧
      ll_pobj d.site j A = some b ∧
      threadTime (timed p L) X g = Ld.time p d (cnt X g (X.tr g).length) := by
  have hg := hpd.1
  obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub hpd hpoll
  obtain ⟨t', ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    pending_fires hp hX hub hpd hσ hpoll
  rcases σ with s | ⟨i, dd⟩
  · exfalso
    have hE := Startup.shape hp hat hc hf
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    rw [he] at hE
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [exit] at hx
  have hi := no_stub hp hX hg hσ
  obtain ⟨bb, rfl⟩ : ∃ bb, i = .loader bb := by
    have hw : Thread.warp L g = 14 ∨ Thread.warp L g = 15 := hld
    rcases hw with hw | hw <;> rw [hi, hw]
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hE := Loader.shape hp hinv hat hc hf
  obtain ⟨j, A, R, t6, hW, hC, -, -⟩ :=
    TraceLoader.led_le hp hX hg hσ le_rfl (ll_noUb hub)
  rcases dd with ⟨s, v, kk⟩
  have hk : e.kind = .wait (b.loc L (Iface.cta L g)) par ok true sc := by rw [he]
  obtain ⟨c, hc1, hc2⟩ := ll_wait_obj hp hW hE hk
  obtain rfl := (TraceLoader.Mb.loc_inj).mp hc2
  exact ⟨bb, ⟨s, v, kk⟩, j, A, R, t6, hσ, hW, hC, hc1, threadTime_of hσ⟩

end Poller

/-! ## The MMA warp's early table -/

section MmaEarly
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem ll_pipe_ord {s : Mma.Site} (h : s.pipe = true) : s.ord < 86 := by
  cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at h <;> rename_i a <;>
    first
    | (fin_cases a <;> decide)
    | (rename_i b; fin_cases a <;> fin_cases b <;> decide)

private theorem ll_late_ord {s : Mma.Site} (h : s.late = true) : s.ord = 100 := by
  cases s <;> simp_all [Mma.Site.late, Mma.Site.ord]

private theorem ll_endT_ord {s : Mma.Site} {o : Nat} (h : Mm.endOff s = some (true, o)) :
    s.ord = 100 := by
  cases s <;> simp_all [Mm.endOff, Mma.Site.ord]

private theorem ll_endOff_le {s : Mma.Site} {l : Bool} {o : Nat}
    (h : Mm.endOff s = some (l, o)) : o ≤ 8 := by
  cases s <;> simp only [Mm.endOff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    omega

private theorem ll_piS_late {s : Mma.Site} (hp : s.pipe = false) (h : s.late = false) :
    Out.late (piS s) = false := by
  cases s <;> simp_all [piS, Out.late, Mma.Site.late, scanLate_eq]

private theorem ll_passTime_le (b c : Nat) (co : Bool) : passTime b c co ≤ b + 2 * c := by
  unfold passTime; split <;> omega

/-- **The MMA warp's early table**: a followed MMA state of a CTA with tile `t` whose ledger
place is not the end (`100`), and whose loop rounds `r` (past the first block) satisfy
`r + 1 ≤ s` whenever `r + 1 ≤ t.n`, is more than one before `clk p s bandL`. -/
theorem ll_mma_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat}
    {σ : (Thread.ctl p L y).D} (hy : y < L.threads) (hm : Iface.IsMma L y)
    (hk : k ≤ (X.tr y).length) (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some σ))
    {t : Iface.Tile} (ht : Thread.tileMap p L (y / L.block) = some t) {s : Nat}
    (hQ : ∀ {d : Mma.D} {r : Nat} {w : Bool}, σ = .inr ⟨.mma, .inr ⟨(), d⟩⟩ →
      TraceMma.RefQ p L y d.site.ord d.v (fun c => ((X.tr y).take k).countP (Mma.cls L y c))
        r w →
      d.site.ord ≠ 100 ∧ (20 ≤ d.site.ord → r + 1 ≤ t.n → r + 1 ≤ s)) :
    time p L y (σ, cnt X y k) + 1 < clk p s bandL := by
  have hc1 := primeBase_le_clk p s bandL
  have hsp := scanBase_le_primeBase p
  rcases σ with s0 | ⟨i, dd⟩
  · have := startTime_le hσ
    simp only [time]
    unfold scanBase at hsp; omega
  have hi := Thread.no_stub hp hX hy hσ
  have hw : Thread.warp L y = 12 := hm
  have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
  rw [hr] at hi
  subst hi
  rcases dd with s0 | ⟨⟨⟩, d⟩
  · show Mm.startT s0 + 1 < _
    cases s0 <;> simp only [Mm.startT, scanBase] at hsp ⊢ <;> omega
  have hno : TraceMma.NoUb X y k := fun _ _ _ he => noUb_get hub he
  obtain ⟨r, w, hRQ⟩ := TraceMma.ledger hp hX hy hk hσ hno
  have hQ' := hRQ.1
  obtain ⟨hnot, hsl⟩ := hQ rfl hQ'
  have hF := (mmaFits hp hX hub hS hy hr hk hσ (hrb y hy k)).1
  show Mm.time p d (cnt X y k) + 1 < _
  by_cases hpipe : d.site.pipe = true
  · simp only [Mm.time, hpipe, ↓reduceIte]
    have ho := ll_pipe_ord hpipe
    have hslot : (if d.site.ord < 20 then 0 else Mm.round d.site.ord d.v + 1) ≤ s := by
      split_ifs with h20
      · exact Nat.zero_le _
      · rw [Mm.round_eq (by omega) ho hQ'.ps]
        obtain ⟨ns', -, hF', hu⟩ := mfits_elim (pipe_early hpipe).1 hF
        obtain ⟨hB, -⟩ := blocks_eq hp hF' (piS_pipe hpipe) (hu hpipe)
        have hBs : Mma.Bs p L y d.v = t.n := by
          rw [← mma_blocks hp hy ht]; simp only [Mma.Bs, mmaBlocks, hB]
        have hpos := tile_n_pos hp ht
        apply hsl (by omega)
        by_cases h60 : d.site.ord < 60
        · have := (hQ'.loop ⟨by omega, h60⟩).1; rw [hBs] at this; omega
        · have := hQ'.tail ⟨by omega, by omega⟩; rw [hBs] at this; omega
    have hmul := Nat.mul_le_mul_left span hslot
    unfold Mm.pipeT clk
    unfold clk at hc1
    simp only [span, bandL] at hmul hc1 ⊢
    split_ifs at hmul ⊢ <;> omega
  · simp only [Mm.time, hpipe, Bool.false_eq_true, ↓reduceIte]
    rcases he : Mm.endOff d.site with _ | ⟨l, o⟩
    · simp only
      have hlate : d.site.late = false := by
        cases h : d.site.late
        · rfl
        · exact absurd (ll_late_ord h) hnot
      simp only [hlate, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hb1
      · unfold scanBase at hsp ⊢; omega
      · have hscan : Mm.scans d (cnt X y k) ≤ 7 * p.batch + 15 := by
          unfold Mm.scans
          have hb : Mm.ballots d.site ≤ 1 := by
            unfold Mm.ballots; split <;> omega
          by_cases hea : d.site.early = true
          · simp only [MFits, hea, ↓reduceIte] at hF
            have : cnt X y k Execution.isShfl = 3 := hF.1
            omega
          · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by simpa using hea) hF
            have hpl := ll_piS_late (by simpa using hpipe) hlate
            have := fits_early hp hF' (by rw [pi_site]; exact hpl)
            have hoff : off p L y d = 1 := by
              simp only [off, hlate, Bool.false_eq_true, ↓reduceIte, hpipe]
            have : cnt X y k Execution.isShfl = ns' + 1 := by rw [← hoff]; exact hns
            omega
        have := ll_passTime_le scanBase (Mm.scans d (cnt X y k)) (Mm.coll d.site)
        unfold primeBase cmax at hc1
        omega
    · cases l
      · have := ll_endOff_le he
        simp only [endT, Bool.false_eq_true, ↓reduceIte]
        unfold clk pipeBase at hc1 ⊢
        omega
      · exact absurd (ll_endT_ord he) hnot

private theorem ll_shAt100 (r : Nat) : Mma.shAt 100 r = 8 + 6 * r := by
  simp [Mma.shAt, Mma.pq]; omega

private theorem ll_electAll100 (r : Nat) : 1 ≤ Mma.electAll 100 r := by
  simp [Mma.electAll, Mma.pq]

/-- **The commits of a late MMA state** (second pass or end, of a lane that lost no election):
those of the pipeline's place `100` after the tile's `t.n - 1` loop rounds. -/
theorem ll_mma_done (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat} {d : Mma.D}
    (hy : y < L.threads) (hm : Iface.IsMma L y) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hlate : d.site.late = true)
    (hlost : ((X.tr y).take k).countP (Mma.cls L y .lost) = 0)
    {t : Iface.Tile} (ht : Thread.tileMap p L (y / L.block) = some t) (b : Iface.Mb) :
    Iface.commits L X y k b = Mma.commitAt 100 (t.n - 1) b.off := by
  have hw : Thread.warp L y = 12 := hm
  have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
  have hno : TraceMma.NoUb X y k := fun _ _ _ he => noUb_get hub he
  obtain ⟨r, w, hRQ⟩ := TraceMma.ledger hp hX hy hk hσ hno
  have hQ := hRQ.1
  have hq := ll_late_ord hlate
  rw [hq] at hQ
  have hwt : w = true := by
    have h := hQ.lost
    have := ll_electAll100 r
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
    · rfl
  subst hwt
  have hps := (mmaFits hp hX hub hS hy hr hk hσ (hrb y hy k)).2.1 hlate
  have h1 := hQ.ps
  rw [ll_shAt100] at h1
  have hn := mma_nLoop hp hy ht
  have hr' : r = t.n - 1 := by
    simp only [pipeLen] at hps; omega
  rw [TraceMma.commits_cnt, hQ.com, hr']
  rfl

/-- **An exited MMA lane of a CTA with a tile** exits from a late state. -/
theorem ll_mma_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {y jx pc : Nat}
    (hy : y < L.threads) (hm : Iface.IsMma L y) (hex : X.get (y, jx) = some ⟨pc, .exit⟩)
    {t : Iface.Tile} (htl : Thread.tileMap p L (y / L.block) = some t) :
    ∃ d : Mma.D, jx ≤ (X.tr y).length ∧
      Frame.stateAt (Thread.ctl p L) X y jx = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      d.site.late = true := by
  have hw : Thread.warp L y = 12 := hm
  have hr : Role.ofWarp (Thread.warp L y) = .mma := by rw [hw]; rfl
  have hq := TraceMma.in_mma hp hX ht hy hm hex (fun _ h => by cases h) rfl
  obtain ⟨d, hσ, hev, -⟩ := TraceMma.pipe_at hp hX hq hex (fun _ h => by cases h) rfl
  obtain ⟨l, hs⟩ := TraceMma.ev_exit hev rfl
  have hl : jx ≤ (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1.le
  have hF := (mmaFits hp hX hub hS hy hr hl hσ (hrb y hy jx)).1
  obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
  have hl' := fits_exit_tile hp hy hF' (show (pi d).site = .exit l by simp [hs, piS])
  rw [htl] at hl'
  refine ⟨d, hl, hσ, ?_⟩
  rw [hs]; simp only [Option.isSome_some] at hl'; subst hl'; rfl

end MmaEarly

/-! ## Q-empty: the MMA lane's commit at the pipeline's tail, polled in warp 14's drain -/

section QEmpty
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem ll_ord100 {s : Mma.Site} (h : s.ord = 100) : s.late = true := by
  cases hp : s.pipe
  · cases s <;> simp_all [Mma.Site.ord, Mma.Site.late, Mma.Site.pipe]
  · have := ll_pipe_ord hp; omega

/-- A maker of an MMA-committed object is an MMA lane that lost no election. -/
theorem ll_mma_maker {y k : Nat} {b : Iface.Mb} (h : b.Maker L X y)
    (hA : ¬ b.Arriver L y) (hO : ¬ b.ArriverOn L y) (hC : b.Committer L y → Iface.IsMma L y)
    (hel : b.elected = true) :
    Iface.IsMma L y ∧ ((X.tr y).take k).countP (Mma.cls L y .lost) = 0 := by
  obtain ⟨hP, -, hle⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hP with h | h | h
    · exact (hA h).elim
    · exact hC h
    · exact (hO h).elim
  · rw [List.countP_eq_zero]
    intro e he hc
    obtain ⟨j, hj⟩ := Protocol.at_of_mem (List.mem_of_mem_take he)
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [Mma.cls] at hc
    rename_i mk inst ld
    obtain ⟨hmk, hne⟩ := hc
    subst hmk
    exact hne (hle hel j pc inst ld hj)

private theorem ll_qE_site {s : Loader.Site} {j A : Nat} {st : Fin 2}
    (h : ll_pobj s j A = some (.qEmpty st)) :
    (s = .tw 0 ∧ st = 0) ∨ (s = .tw 2 ∧ st = 1) ∨ (s = .dq ∧ st = 1) := by
  cases s <;> simp only [ll_pobj, Option.some.injEq, reduceCtorEq] at h
  case tw t =>
    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | n, ht⟩ <;> simp_all
  case dq => exact .inr (.inr ⟨rfl, (Iface.Mb.qEmpty.inj h).symm⟩)

theorem ll_commits_le {y k : Nat} {b : Iface.Mb} (hk : k ≤ (X.tr y).length) :
    Iface.commits L X y k b ≤ b.produced L X y := by
  have h := take_countP_mono (X := X) (y := y)
    (V5.Domain.commitsTo (b.loc L (Iface.cta L y))) hk
  have h2 : Iface.commits L X y (X.tr y).length b ≤ b.produced L X y := by
    unfold Iface.Mb.produced; omega
  exact le_trans h h2

private theorem ll_cta_lt {g : Nat} (hg : g < L.threads) : g / L.block < L.grid := by
  have hth : g < L.grid * L.block := hg
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)

private theorem ll_clk_done (p : Params) {s : Nat} (hs : s ≤ bmax p) :
    clk p s bandL < doneBase p := by
  have h := clk_lt_of_slot (p := p) (s := s) (s' := bmax p + 1) (o := bandL) (o' := 0)
    (by omega) (by simp [bandL, span])
  unfold doneBase endBase tailBase
  omega

/-- **An MMA maker's thread time below a slot**: an MMA lane of a CTA with tile `t` that lost no
election, whose followed states are not at the end (`100`) and in loop round `r ≤ t.n - 1` have
`r + 1 ≤ s`, is before `clk p s bandL`. -/
theorem ll_mma_thread (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y : Nat} (hy : y < L.threads)
    (hm : Iface.IsMma L y) {t : Iface.Tile} (htl : Thread.tileMap p L (y / L.block) = some t)
    {s : Nat}
    (hQ : ∀ {k : Nat} {d : Mma.D} {r : Nat} {w : Bool}, k ≤ (X.tr y).length →
      Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) →
      TraceMma.RefQ p L y d.site.ord d.v (fun c => ((X.tr y).take k).countP (Mma.cls L y c))
        r w →
      d.site.ord ≠ 100 ∧ (20 ≤ d.site.ord → r + 1 ≤ t.n → r + 1 ≤ s)) :
    threadTime (timed p L) X y < clk p s bandL := by
  rcases threadTime_cases (p := p) (L := L) (X := X) (g := y) with
    ⟨σ, hσ, htt⟩ | ⟨σ, hσ, -, htt⟩ | htt
  · rw [htt]
    have := ll_mma_early hp hX hub hS hrb hy hm le_rfl hσ htl
      (fun he hR => hQ le_rfl (he ▸ hσ) hR)
    omega
  · rw [htt]
    exact ll_mma_early hp hX hub hS hrb hy hm (Nat.sub_le _ _) hσ htl
      (fun he hR => hQ (Nat.sub_le _ _) (he ▸ hσ) hR)
  · rw [htt]; unfold clk pipeBase; omega

private theorem ll_qE_need {bb W : Bool} {s : Loader.Site} {j A R : Nat} {t6 : Bool}
    {st : Fin 2} (h : ll_pobj s j A = some (.qEmpty st)) (hb : s = .dq → bb = false) :
    TraceLoader.FP (TraceLoader.snap bb W s j A R t6) (.qEmpty st) =
      if s = .dq ∧ A ≠ 0 then 1 else 0 := by
  rcases ll_qE_site h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases bb <;> simp [TraceLoader.FP, TraceLoader.snap, TraceLoader.prog, TraceLoader.ph]
  · cases bb <;> simp [TraceLoader.FP, TraceLoader.snap, TraceLoader.prog, TraceLoader.ph,
      TraceLoader.dqDone]
  · obtain rfl := hb rfl
    by_cases hA : A = 0 <;> simp [TraceLoader.FP, TraceLoader.snap, TraceLoader.prog,
      TraceLoader.ph, TraceLoader.dqDone, TraceLoader.late4, hA]

private theorem ll_kvPackets {g k : Nat} {W : Bool} {σ : TraceLoader.Snap}
    (hC : TraceLoader.Counts L X g k W σ) : Iface.kvPackets L X g k = σ.np := by
  unfold Iface.kvPackets
  rw [(hC.1 (.kvFull 0)).2.2.2, (hC.1 (.kvFull 1)).2.2.2, (hC.1 (.kvFull 2)).2.2.2]
  simp only [TraceLoader.FO, TraceLoader.cnt, Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

/-- **The pairwise lag of Q-empty stage `st`** from the loader-scan premises: warp 14's only
poll needing a production is its drain's (stage 1, a CTA with a tile), at `doneBase + 6`,
after the MMA lane's commit at its pipeline's tail. -/
theorem ll_pairs_qEmpty (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H : LdScanPrem p L X) (st : Fin 2) :
    MbarPairs p L X (.qEmpty st) where
  lag := by
    intro g y hub hg hb hpd hpoll hy hc hm _ hlt
    obtain ⟨bb, d, j, A, R, t6, hσ, hW, hC, hobj, htime⟩ :=
      ll_ld_poller hp hX ht hub (Or.inl hb) hpd hpoll
    have hpl := (hC.1 (.qEmpty st)).1
    rw [ll_qE_need hobj (fun h => hW.1 (by rw [h]; rfl))] at hpl
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl] at hlt
    split_ifs at hlt with hdq
    · obtain ⟨hs, hA⟩ := hdq
      obtain ⟨hpk, -⟩ := H.past_pos hub hg le_rfl hσ (.inr ⟨3, by rw [hs]; rfl⟩)
        (by rw [ll_kvPackets hC, hs]; simpa [TraceLoader.snap, TraceLoader.kvPos] using hA)
      obtain ⟨t, htl⟩ := (picks_iff hp (ll_cta_lt hg)).1 hpk
      have htl' : Thread.tileMap p L (y / L.block) = some t := by
        have : y / L.block = g / L.block := hc
        rw [this]; exact htl
      have hmk := fun k => ll_mma_maker (k := k) hm (by simp [Iface.Mb.Arriver])
        (by simp [Iface.Mb.ArriverOn]) id rfl
      have hy0 : (Iface.Mb.qEmpty st).produced L X y = 0 := by omega
      have hT : Ld.time p d (cnt X g (X.tr g).length) = doneBase p + 6 := by
        rcases d with ⟨s0, v, kk⟩; simp only at hs; subst hs; rfl
      rw [htime, hT]
      refine lt_trans (ll_mma_thread hp hX hub hS hrb hy (hmk 0).1 htl' (s := t.n) ?_)
        (by have := ll_clk_done p (tile_n_le_bmax htl'); omega)
      intro k d r w hk hσy hR
      refine ⟨fun h100 => ?_, fun _ h => h⟩
      have hd := ll_mma_done hp hX hub hS hrb hy (hmk 0).1 hk hσy (ll_ord100 h100)
        (hmk k).2 htl' (.qEmpty st)
      have hle := ll_commits_le (L := L) (X := X) (b := .qEmpty st) hk
      rw [hd, hy0] at hle
      rcases TraceCorr.fin2 st with rfl | rfl <;>
        simp [Mma.commitAt, Mma.pq, Iface.Mb.off] at hle
    · omega
  exit := by
    intro g y jx pc hub hg hb hpd hpoll hy hc hm hex
    obtain ⟨bb, d, j, A, R, t6, hσ, hW, hC, hobj, -⟩ :=
      ll_ld_poller hp hX ht hub (Or.inl hb) hpd hpoll
    have hpl := (hC.1 (.qEmpty st)).1
    rw [ll_qE_need hobj (fun h => hW.1 (by rw [h]; rfl))] at hpl
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl]
    split_ifs with hdq
    · obtain ⟨hs, hA⟩ := hdq
      obtain ⟨hpk, -⟩ := H.past_pos hub hg le_rfl hσ (.inr ⟨3, by rw [hs]; rfl⟩)
        (by rw [ll_kvPackets hC, hs]; simpa [TraceLoader.snap, TraceLoader.kvPos] using hA)
      obtain ⟨t, htl⟩ := (picks_iff hp (ll_cta_lt hg)).1 hpk
      have htl' : Thread.tileMap p L (y / L.block) = some t := by
        have : y / L.block = g / L.block := hc
        rw [this]; exact htl
      have hmk := fun k => ll_mma_maker (k := k) hm (by simp [Iface.Mb.Arriver])
        (by simp [Iface.Mb.ArriverOn]) id rfl
      obtain ⟨dy, hl, hσy, hlate⟩ := ll_mma_exit hp hX ht hub hS hrb hy (hmk 0).1 hex htl'
      have hd := ll_mma_done hp hX hub hS hrb hy (hmk 0).1 hl hσy hlate (hmk jx).2 htl'
        (.qEmpty st)
      have hle := ll_commits_le (L := L) (X := X) (b := .qEmpty st) hl
      rw [hd] at hle
      rcases TraceCorr.fin2 st with rfl | rfl <;>
        simp [Mma.commitAt, Mma.pq, Iface.Mb.off] at hle <;> omega
    · omega

end QEmpty

/-! ## The loader-scan premises the remaining loader-side lags need -/

/-- **The further loader-scan premises** of the loader-side lags (beyond `LdScanPrem`), each a
per-state fact of the loader machine that its scheduler-scan reference values give:

* `slot`: a loader state at the slot wait of a warm or steady block is of a CTA whose first
  pass picked a request, and the packet it acquires (its published packets) is one of the
  tile's (`TraceScanLd.ldPk`). -/
structure LdScanPrem2 (p : Params) (L : Launch) (X : Execution) : Prop where
  slot : ∀ {y k : Nat} {b : Bool} {d : Loader.D} {per : Loader.Per} {v : Bool}, ¬ HasUb X →
    y < L.threads → k ≤ (X.tr y).length →
    Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)) →
    d.site = .slot per v → per ≠ .prime →
    picks p (y / L.block) = true ∧ Iface.kvPackets L X y k < TraceScanLd.ldPk p L y

/-! ## K/V-empty: the MMA lane's releases, polled at the loader's slot waits and drain -/

section KvEmpty
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem ll_kvE_site {s : Loader.Site} {J A : Nat} {j : Fin 3}
    (h : ll_pobj s J A = some (.kvEmpty j)) :
    (∃ per v, s = .slot per v ∧ j.val = TraceLoader.pkt per v J % 3) ∨
      (∃ i : Fin 3, s = .dw i ∧ j.val = (A + i.val) % 3) := by
  cases s <;> simp only [ll_pobj, Option.some.injEq, reduceCtorEq] at h
  case slot per v => exact .inl ⟨per, v, rfl, (congrArg Fin.val (Iface.Mb.kvEmpty.inj h)).symm⟩
  case tw t => split_ifs at h
  case dw i => exact .inr ⟨i, rfl, (congrArg Fin.val (Iface.Mb.kvEmpty.inj h)).symm⟩

private theorem ll_isCom : isCommitGroup = TraceLoader.isACom := by
  funext e; obtain ⟨pc, k⟩ := e; cases k <;> rfl

/-- The MMA lane's K/V-empty commits of slot `j` at a ledger place. -/
private theorem ll_kvE_com {q r : Nat} (j : Fin 3) :
    Mma.commitAt q r (Iface.Mb.kvEmpty j).off = Mma.ringCount (Mma.ringRel q r) j.val := by
  fin_cases j <;> simp [Mma.commitAt, Iface.Mb.off]

/-- A loop or tail place has released `2 r + 1` packets. -/
private theorem ll_ringRel_ge {q r : Nat} (h : 20 ≤ q) : 1 + 2 * r ≤ Mma.ringRel q r := by
  simp only [Mma.ringRel, Mma.pq]; split_ifs <;> omega

private theorem ll_ringRel_100 (r : Nat) : Mma.ringRel 100 r = 2 * r + 2 := by
  simp [Mma.ringRel, Mma.pq]; omega

/-- **The MMA lane's K/V-empty bound**: an MMA maker of a CTA with tile `t` whose K/V-empty
commits of slot `j` are fewer than `N ≤ ringCount (2 t.n) j` over its trace is before
`clk p s bandL` for every `s ≤ t.n` with `3 N + j ≤ 2 s + 2 + 3` (its releases bound its loop
round). -/
theorem ll_mma_kvE (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hub : ¬ HasUb X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y : Nat} (hy : y < L.threads)
    {j : Fin 3} (hm : (Iface.Mb.kvEmpty j).Maker L X y) {t : Iface.Tile}
    (htl : Thread.tileMap p L (y / L.block) = some t) {N : Nat}
    (hN : (Iface.Mb.kvEmpty j).produced L X y < N)
    (hNt : N ≤ Mma.ringCount (2 * t.n) j.val) {s : Nat}
    (hs : ∀ r, 1 + 2 * r + 3 ≤ 3 * N + j.val → r + 1 ≤ t.n → r + 1 ≤ s) :
    threadTime (timed p L) X y < clk p s bandL := by
  have hmk := fun k => ll_mma_maker (k := k) hm (by simp [Iface.Mb.Arriver])
    (by simp [Iface.Mb.ArriverOn]) id rfl
  refine ll_mma_thread hp hX hub hS hrb hy (hmk 0).1 htl ?_
  intro k d r w hk hσy hR
  have hle := ll_commits_le (L := L) (X := X) (b := .kvEmpty j) hk
  have hpos := tile_n_pos hp htl
  refine ⟨fun h100 => ?_, fun h20 hr => hs r ?_ hr⟩
  · have hd := ll_mma_done hp hX hub hS hrb hy (hmk 0).1 hk hσy (ll_ord100 h100)
      (hmk k).2 htl (.kvEmpty j)
    rw [hd, ll_kvE_com, ll_ringRel_100, show 2 * (t.n - 1) + 2 = 2 * t.n by omega] at hle
    omega
  · have hw : w = true := by
      cases w
      · have h := hR.lost
        have h0 := (hmk k).2
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have h5 : Mma.pq 5 d.site.ord r = 1 := by
          simp only [Mma.pq]; split_ifs <;> omega
        have : 1 ≤ Mma.electAll d.site.ord r := by unfold Mma.electAll; omega
        omega
      · rfl
    subst hw
    have hc := hR.com (Iface.Mb.kvEmpty j).off
    simp only [↓reduceIte] at hc
    rw [← TraceMma.commits_cnt, ll_kvE_com] at hc
    rw [hc] at hle
    have := ll_ringRel_ge (r := r) h20
    have := j.isLt
    simp only [Mma.ringCount] at hle hNt
    omega

/-- **The pairwise lag of K/V-empty slot `j`** from the loader-scan premises: a loader lane's
slot wait for packet `P` of the tile is in slot `(P - 2) / 2`, after the MMA lane's release of
packet `P - 3` (in loop round `(P - 3) / 2` at the latest), and its drain waits follow the
pipeline. -/
theorem ll_pairs_kvEmpty (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (H : LdScanPrem p L X) (H2 : LdScanPrem2 p L X) (j : Fin 3) :
    MbarPairs p L X (.kvEmpty j) where
  lag := by
    intro g y hub hg hb hpd hpoll hy hc hm _ hlt
    obtain ⟨bb, d, J, A, R, t6, hσ, hW, hC, hobj, htime⟩ :=
      ll_ld_poller hp hX ht hub hb hpd hpoll
    have hpl := (hC.1 (.kvEmpty j)).1
    have hkv := ll_kvPackets hC
    have hco := hC.2.2.1
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl, TraceLoader.FP] at hlt
    have hcy : y / L.block = g / L.block := hc
    rcases ll_kvE_site hobj with ⟨per, v, hs, hj⟩ | ⟨i, hs, hj⟩
    · rcases d with ⟨s0, dv, kk⟩
      simp only at hs; subst hs
      cases hper : per
      · subst hper
        simp only [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.pkt, TraceLoader.pbase,
          TraceLoader.cnt] at hlt hj
        have := j.isLt
        split_ifs at hlt hj <;> omega
      all_goals
        obtain ⟨hpk, hlt2⟩ := H2.slot hub hg le_rfl hσ rfl (by rw [hper]; simp)
        obtain ⟨t, htl⟩ := (picks_iff hp (ll_cta_lt hg)).1 hpk
        have htl' : Thread.tileMap p L (y / L.block) = some t := by rw [hcy]; exact htl
        rw [hkv, ld_pk hp hg htl] at hlt2
        simp only [TraceLoader.snap, TraceLoader.kvPos] at hlt2 hlt hco
        rw [htime]
        refine lt_of_lt_of_le (ll_mma_kvE hp hX hub hS hrb hy hm htl' hlt (N := _)
          (s := slotOf p ((TraceLoader.pkt per v J - 2) / 2)) ?_ ?_) ?_
        · simp only [Mma.ringCount, TraceLoader.cnt]; have := j.isLt; omega
        · intro r hr1 hr2
          have := tile_n_le_bmax htl'
          simp only [TraceLoader.cnt] at hr1
          have := j.isLt
          unfold slotOf; omega
        · have hidx : cnt X g (X.tr g).length isCommitGroup = TraceLoader.pkt per v J := by
            rw [ll_isCom]
            show TraceLoader.acoms X g _ = _
            rw [hco]; simp [TraceLoader.isArr]
          subst hper
          simp only [Ld.time, Ld.slot, Ld.idx, hidx, Ld.pkOff, Nat.sub_zero]
          unfold clk; split <;> omega
    · rcases d with ⟨s0, dv, kk⟩
      simp only at hs; subst hs
      simp only [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.cnt] at hlt hkv
      by_cases hA : A = 0
      · subst hA; have := i.isLt; have := j.isLt; omega
      obtain ⟨hpk, hkv2⟩ := H.past_pos hub hg le_rfl hσ (.inr ⟨i.val, rfl⟩) (by omega)
      obtain ⟨t, htl⟩ := (picks_iff hp (ll_cta_lt hg)).1 hpk
      have htl' : Thread.tileMap p L (y / L.block) = some t := by rw [hcy]; exact htl
      rw [hkv, ld_pk hp hg htl] at hkv2
      rw [htime]
      refine lt_of_lt_of_le (ll_mma_kvE hp hX hub hS hrb hy hm htl' hlt (s := t.n) ?_
        (fun _ _ h => h)) ?_
      · simp only [Mma.ringCount]; have := j.isLt; have := i.isLt; omega
      · have := ll_clk_done p (tile_n_le_bmax htl')
        show _ ≤ Ld.time p ⟨.dw i, dv, kk⟩ _
        simp only [Ld.time]; omega
  exit := by
    intro g y jx pc hub hg hb hpd hpoll hy hc hm hex
    obtain ⟨bb, d, J, A, R, t6, hσ, hW, hC, hobj, -⟩ :=
      ll_ld_poller hp hX ht hub hb hpd hpoll
    have hpl := (hC.1 (.kvEmpty j)).1
    have hkv := ll_kvPackets hC
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl, TraceLoader.FP]
    have hcy : y / L.block = g / L.block := hc
    have hmk := fun k => ll_mma_maker (k := k) hm (by simp [Iface.Mb.Arriver])
      (by simp [Iface.Mb.ArriverOn]) id rfl
    have key : ∀ t : Iface.Tile, Thread.tileMap p L (g / L.block) = some t →
        Mma.ringCount (2 * t.n) j.val ≤ (Iface.Mb.kvEmpty j).produced L X y := by
      intro t htl
      have htl' : Thread.tileMap p L (y / L.block) = some t := by rw [hcy]; exact htl
      obtain ⟨dy, hl, hσy, hlate⟩ := ll_mma_exit hp hX ht hub hS hrb hy (hmk 0).1 hex htl'
      have hd := ll_mma_done hp hX hub hS hrb hy (hmk 0).1 hl hσy hlate (hmk jx).2 htl'
        (.kvEmpty j)
      have hle := ll_commits_le (L := L) (X := X) (b := .kvEmpty j) hl
      have hpos := tile_n_pos hp htl
      rw [hd, ll_kvE_com, ll_ringRel_100, show 2 * (t.n - 1) + 2 = 2 * t.n by omega] at hle
      exact hle
    rcases ll_kvE_site hobj with ⟨per, v, hs, hj⟩ | ⟨i, hs, hj⟩
    · rcases d with ⟨s0, dv, kk⟩
      simp only at hs; subst hs
      cases hper : per
      · subst hper
        simp only [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.pkt, TraceLoader.pbase,
          TraceLoader.cnt] at hj ⊢
        have := j.isLt
        split_ifs at hj ⊢ <;> omega
      all_goals
        obtain ⟨hpk, hlt2⟩ := H2.slot hub hg le_rfl hσ rfl (by rw [hper]; simp)
        obtain ⟨t, htl⟩ := (picks_iff hp (ll_cta_lt hg)).1 hpk
        subst hper
        rw [hkv, ld_pk hp hg htl] at hlt2
        refine le_trans ?_ (key t htl)
        simp only [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.cnt, Mma.ringCount] at hlt2 ⊢
        have := j.isLt
        omega
    · rcases d with ⟨s0, dv, kk⟩
      simp only at hs; subst hs
      simp only [TraceLoader.snap, TraceLoader.kvPos, TraceLoader.cnt] at hkv ⊢
      by_cases hA : A = 0
      · subst hA; have := i.isLt; have := j.isLt; omega
      obtain ⟨hpk, hkv2⟩ := H.past_pos hub hg le_rfl hσ (.inr ⟨i.val, rfl⟩) (by omega)
      obtain ⟨t, htl⟩ := (picks_iff hp (ll_cta_lt hg)).1 hpk
      rw [hkv, ld_pk hp hg htl] at hkv2
      refine le_trans ?_ (key t htl)
      simp only [Mma.ringCount]; have := j.isLt; have := i.isLt; omega

end KvEmpty

/-! ## Q-full: warp 14's arrival in the first block, polled by the MMA lane before its first
MMA -/

section QFull
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Time

private theorem ll_mma_start_noWait : ∀ s : Mma.Start,
    (kernel.code[s.pc]?.map fun i => decide (opEventClass i.op = .wait)) = some false := by
  intro s; cases s <;> decide +kernel

private theorem ll_q_site {r st : Nat} {s : Mma.Site} (hs : Mma.isPoll s = true)
    (ho : Mma.pollO r s = 8 * st) (hst : st < 2) :
    (s = .wt 0 ∧ st = 0) ∨ (s = .wt 2 ∧ st = 1) := by
  cases s <;> simp [Mma.isPoll] at hs
  case wt k =>
    fin_cases k <;> simp [Mma.pollO] at ho ⊢ <;> omega
  case mw b ld =>
    simp only [Mma.pollO] at ho; split_ifs at ho <;> omega

/-- **A pending MMA poller of Q-full stage `st`** has made no successful poll of it and is in
the pipeline's first block (from `pipeBase` on). -/
theorem ll_mma_qPoll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {g : Nat} {st : Fin 2}
    (hm : Iface.IsMma L g) (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.qFull st).loc L (Iface.cta L g))
      (Iface.Mb.qFull st).pollOffset) :
    (Iface.polls L X g (X.tr g).length (.qFull st) = 0 ∧
      pipeBase p ≤ threadTime (timed p L) X g) ∧ picks p (g / L.block) = true := by
  have hg := hpd.1
  obtain ⟨σ, hσ⟩ := followed_of_pollsOn hp hX ht hub hpd hpoll
  obtain ⟨t, ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    pending_fires hp hX hub hpd hσ hpoll
  rw [threadTime_of hσ]
  rcases σ with s | ⟨i, dd⟩
  · exfalso
    have hE := Startup.shape hp hat hc hf
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    rw [he] at hE
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [exit] at hx
  have hi : i = .mma := by
    have h := no_stub hp hX hg hσ
    have hw : Thread.warp L g = 12 := hm
    rw [h, hw]; rfl
  subst hi
  rcases dd with s | ⟨⟨⟩, d⟩
  · exfalso
    have hcl := fires_eventClass hf
    have hs := ll_mma_start_noWait s
    change kernel.code[s.pc]? = some ins at hc
    rw [hc] at hs
    simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hs
    rw [he] at hcl
    revert hs hcl
    generalize opEventClass ins.op = cl
    cases cl <;> simp [EventInClass]
  have hE : Mma.Ev p L g d e := Mma.shape hp hat hc hf
  have hno : TraceMma.NoUb X g (X.tr g).length := fun _ _ _ he' => noUb_get hub he'
  have hk : e.kind = .wait ((Iface.Mb.qFull st).loc L (Iface.cta L g)) par ok true sc := by
    rw [he]
  have hs := TraceMma.ev_wait hE hk
  obtain ⟨r', w, hQ⟩ := TraceMma.ledger hp hX hg le_rfl hσ hno
  have hl : Mma.pollLoc L g d = Mma.bl L g (Mma.pollO r' d.site) := by
    obtain ⟨site, v⟩ := d
    cases site <;> simp [Mma.isPoll] at hs
    case wt k => exact (TraceMma.poll_wt hp k hQ).1
    case mw b ld => exact (TraceMma.poll_mw hp b ld hQ).1
  replace hQ := hQ.1
  have hoff : Mma.pollO r' d.site = 8 * st.val := by
    rcases TraceMma.ev_poll hs hE with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;>
      simp only [Kind.wait.injEq, reduceCtorEq] at h
    have h2 := h.1
    rw [hl] at h2
    rcases TraceCorr.fin2 st with rfl | rfl <;>
      simp only [Iface.Mb.loc, Tm.bar, Mma.bl, Iface.Mb.off, Iface.cta, Loc.mk.injEq] at h2 <;>
      simp <;> omega
  have hr : Role.ofWarp (Thread.warp L g) = .mma := by
    have hw : Thread.warp L g = 12 := hm
    rw [hw]; rfl
  have hpk : picks p (g / L.block) = true := by
    refine mma_pipe_picks hp hX hS (hrb g hg) hg hr le_rfl hσ ?_
    rcases ll_q_site hs hoff st.isLt with ⟨hs0, -⟩ | ⟨hs0, -⟩ <;> rw [hs0] <;> rfl
  refine ⟨?_, hpk⟩
  rcases ll_q_site hs hoff st.isLt with ⟨hs0, hst⟩ | ⟨hs0, hst⟩
  all_goals
    refine ⟨?_, ?_⟩
    · rw [TraceMma.polls_cnt, hQ.acq, hs0]
      have hof : Iface.Mb.off (.qFull st) = 8 * st.val := by
        rcases TraceCorr.fin2 st with rfl | rfl <;> rfl
      rw [hof, hst]; simp [Mma.acqAt, Mma.pq, Mma.Site.ord]
    · show _ ≤ Mm.time p d _
      simp only [Mm.time, hs0, Mma.Site.pipe, ↓reduceIte, Mm.pipeT, Mma.Site.ord]
      simp [clk]

/-- Past the scheduler scan and the first block, warp 14 has completed TMA groups 0 to 3
(a drain of a CTA with packets). -/
theorem ll_prog7 {s : Loader.Site} {R A : Nat} {t6 : Bool}
    (hs : TraceLoader.ph s ≠ .sched) (hpr : Ld.prime s = false)
    (hA : ∀ i, TraceLoader.ph s = .drain i → A ≠ 0) (t : Fin 7) (ht : t.val < 4) :
    TraceLoader.prog false (TraceLoader.ph s) R t6 A t = 7 := by
  cases s
  case word sk | down sk | up sk _ | total sk =>
    simp only [TraceLoader.ph] at hs ⊢
    split_ifs at hs ⊢ <;> simp_all [TraceLoader.prog, TraceLoader.late4]
  case vote l | pre l | tiles l =>
    simp only [TraceLoader.ph] at hs ⊢
    split_ifs at hs ⊢ <;> simp_all [TraceLoader.prog, TraceLoader.late4]
  case pgLd per _ | pgSt per _ | rwSt per _ =>
    cases per <;> simp_all [Ld.prime, TraceLoader.ph, TraceLoader.blkPh, TraceLoader.prog,
      TraceLoader.late4]
  case slot per v | commit per v | arrive per v | ptP per v _ | ptR per v _ | ptS per v _
    | lw per v _ | xl per v _ | xh per v _ | cp per v _ _ =>
    cases per <;> cases v <;> simp_all [Ld.prime, TraceLoader.ph, TraceLoader.blkPh,
      TraceLoader.prog, TraceLoader.late4]
  case tw t' | ta t' | te t' _ | tc t' _ =>
    simp only [Ld.prime, decide_eq_false_iff_not, not_lt] at hpr
    simp only [TraceLoader.ph, TraceLoader.prog, TraceLoader.late4, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> omega
  case dw i => have := hA _ rfl; simp_all [TraceLoader.ph, TraceLoader.prog, TraceLoader.late4]
  case dq | de | da | exit =>
    have := hA _ rfl; simp_all [TraceLoader.ph, TraceLoader.prog, TraceLoader.late4]
  all_goals simp_all [TraceLoader.ph]

/-- **Every election of warp 14 has the full mask.** -/
theorem ll_elect_full (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {y i : Nat} (hy : y < L.threads)
    (hw : Iface.warp L y = 14) {e : Event} (he : X.get (y, i) = some e) {mask inst ld : Nat}
    (hk : e.kind = .elect mask inst ld) : mask = 4294967295 := by
  have hnu : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨σ, hσ⟩ := followed hp hX ht he hnu
  rcases σ with s | ⟨r, dd⟩
  · have hE := start_ev hp hX he hnu hσ
    have hx := inl_exit (R := roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; rw [hk] at h; cases h) | omega
    | elect jj =>
      rcases hE with ⟨inst', ld', -, h⟩ | ⟨f, h⟩ <;> rw [hk] at h
      · simp only [Kind.elect.injEq] at h
        exact h.1
      · cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
    | fence => have h : e.kind = .fenceMbarInit := hE; rw [hk] at h; cases h
    | bar => have h : e.kind = .bar 0 none .sync := hE; rw [hk] at h; cases h
    | enter r => simp [exit] at hx
  · have hr := no_stub hp hX hy hσ
    have hw' : Thread.warp L y = 14 := hw
    rw [hw'] at hr
    subst hr
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := fires hp hX he hnu hσ
    exact TraceLoader.elect_mask (Loader.shape hp hinv hat hc hf) hk

/-- **A maker lane of warp 14 that has made an election of a family has won.** -/
theorem ll_won (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {y k : Nat} {b : Iface.Mb}
    (hy : y < L.threads) (hw : Iface.warp L y = 14) (hm : b.Maker L X y)
    (hel : b.elected = true) {f : Fin 4}
    (hs : 1 ≤ ElectOrd.siteOrdinal (TraceLoader.famS f) X y k) :
    TraceLoader.Won L X y = true := by
  unfold ElectOrd.siteOrdinal at hs
  obtain ⟨a, ha, hat⟩ := List.countP_pos_iff.mp hs
  obtain ⟨i, hi⟩ := Protocol.at_of_mem (List.mem_of_mem_take ha)
  simp only [ElectOrd.atSites, Bool.and_eq_true] at hat
  obtain ⟨pc, kd⟩ := a
  cases kd <;> simp [PTX.isElectEv] at hat
  rename_i mask inst ld
  have hmask := ll_elect_full hp hX ht hy hw hi rfl
  subst hmask
  have hld := hm.2.2 hel i pc inst ld hi
  subst hld
  simp only [TraceLoader.Won, decide_eq_true_eq]
  exact ⟨i, pc, inst, hi⟩

private theorem ll_ldPk_ge (p : Params) (L : Launch) (y : Nat) : 2 ≤ TraceScanLd.ldPk p L y := by
  unfold TraceScanLd.ldPk; split_ifs <;> omega

/-- A loader state past its scheduler scan has the packets the scan picked: in its drain, at
least two (`LdScanPrem.past`). -/
private theorem ll_drainA (hub : ¬ HasUb X) (H : LdScanPrem p L X) {y k : Nat} {b : Bool}
    {d : Loader.D} {j A R : Nat} {W t6 : Bool} (hy : y < L.threads) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)))
    (hC : TraceLoader.Counts L X y k W (TraceLoader.snap b W d.site j A R t6))
    (hpk : picks p (y / L.block) = true) :
    ∀ i, TraceLoader.ph d.site = .drain i → A ≠ 0 := by
  intro i hi
  obtain hkv : Iface.kvPackets L X y k = TraceScanLd.ldPk p L y := by
    rcases H.past hub hy hk hσ (.inr ⟨i, hi⟩) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hpk] at h; cases h
  have h1 := ll_kvPackets hC
  have h2 := ll_ldPk_ge p L y
  have hA : (TraceLoader.snap b W d.site j A R t6).np = A := by
    clear hσ hC hkv h1
    rcases d with ⟨s, v, kk⟩
    cases s <;> simp only [TraceLoader.ph] at hi <;> (try split_ifs at hi) <;>
      first
        | (simp [TraceLoader.snap, TraceLoader.kvPos]; done)
        | cases hi
        | (simp only [TraceLoader.blkPh] at hi; split at hi <;> cases hi)
  omega

/-- **A warp-14 maker of Q-full stage `st` past its first block has produced on it.** -/
theorem ll_q_made (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (H : LdScanPrem p L X) {y k : Nat}
    {st : Fin 2} {d : Loader.D} (hy : y < L.threads) (hw : Iface.warp L y = 14)
    (hm : (Iface.Mb.qFull st).Maker L X y) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (ctl p L) X y k = some (some (.inr ⟨.loader false, d⟩)))
    (hs : TraceLoader.ph d.site ≠ .sched) (hpr : Ld.prime d.site = false)
    (hpk : picks p (y / L.block) = true) :
    1 ≤ prodAt L X y k (.qFull st) := by
  obtain ⟨j, A, R, t6, hW, hC, -, -⟩ := TraceLoader.led_le hp hX hy hσ hk (ll_noUb hub)
  have hA := ll_drainA hub H hy hk hσ hC hpk
  have h7 := ll_prog7 (R := R) (t6 := t6) hs hpr hA
  have hf : ∃ f : Fin 4, 1 ≤ ElectOrd.siteOrdinal (TraceLoader.famS f) X y k := by
    rcases TraceCorr.fin2 st with rfl | rfl
    · refine ⟨0, ?_⟩
      rw [hC.2.2.2 0]
      simp [TraceLoader.snap, TraceLoader.esOf, TraceLoader.elOf, h7 0 (by decide)]
    · refine ⟨1, ?_⟩
      rw [hC.2.2.2 1]
      simp [TraceLoader.snap, TraceLoader.esOf, TraceLoader.elOf, h7 2 (by decide)]
  obtain ⟨f, hf⟩ := hf
  have hW1 := ll_won hp hX ht hy hw hm rfl hf
  rw [hW1] at hC
  obtain ⟨-, ha, hi, -⟩ := hC.1 (.qFull st)
  unfold prodAt
  rw [ha, hi]
  rcases TraceCorr.fin2 st with rfl | rfl <;>
    simp [TraceLoader.FA, TraceLoader.FI, TraceLoader.snap, h7 0 (by decide), h7 2 (by decide),
      Iface.Mb.copiesPerArrive, TraceLoader.wb, TraceLoader.issOf, TraceLoader.arrsOf] <;> omega

/-- **A warp-14 maker of Q-full stage `st` that has not produced on it** is before the
pipeline: in its scheduler scan or its first block. -/
theorem ll_q_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hub : ¬ HasUb X) (H : LdScanPrem p L X) {y k : Nat}
    {st : Fin 2} {σ : (ctl p L y).D} (hy : y < L.threads)
    (hm : (Iface.Mb.qFull st).Maker L X y) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (ctl p L) X y k = some (some σ))
    (h0 : (Iface.Mb.qFull st).produced L X y = 0) (hpk : picks p (y / L.block) = true) :
    time p L y (σ, cnt X y k) + 1 < pipeBase p := by
  have hw : Iface.warp L y = 14 := by
    rcases hm.1 with h | h | h
    · exact h
    · exact h.elim
    · exact h.elim
  rcases σ with s | ⟨r, dd⟩
  · have := startTime_le hσ
    show startTime s + 1 < _
    simp only [pipeBase, primeBase, scanBase]; omega
  have hr := no_stub hp hX hy hσ
  have hw' : Thread.warp L y = 14 := hw
  rw [hw'] at hr
  subst hr
  by_cases hsch : TraceLoader.ph dd.site = .sched
  · exact ld_first_time hsch (H.first hy hk hσ hsch)
  by_cases hpr : Ld.prime dd.site = true
  · exact Ld.time_prime hpr
  · exfalso
    have h1 := ll_q_made hp hX ht hub H hy hw hm hk hσ hsch (by simpa using hpr) hpk
    have h2 := prodAt_mono (L := L) (X := X) (y := y) (b := .qFull st) hk
    rw [prodAt_length] at h2
    omega

/-- **The pairwise lag of Q-full stage `st`** from the loader-scan premises: warp 14's elected
lane arrives in its first block (before the pipeline), and the MMA lane's one poll is in its
pipeline's first block. -/
theorem ll_pairs_qFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H : LdScanPrem p L X) (st : Fin 2) :
    MbarPairs p L X (.qFull st) where
  lag := by
    intro g y hub hg hb hpd hpoll hy hc hm _ hlt
    obtain ⟨⟨hpl, hT⟩, hpk⟩ := ll_mma_qPoll hp hX ht hub hS hrb hb hpd hpoll
    have hcy : y / L.block = g / L.block := hc
    rw [← hcy] at hpk
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl] at hlt
    have h0 : (Iface.Mb.qFull st).produced L X y = 0 := by omega
    refine lt_of_lt_of_le ?_ hT
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := y) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, -, htt⟩ | htt
    · rw [htt]; have := ll_q_early hp hX ht hub H hy hm le_rfl hσ h0 hpk; omega
    · rw [htt]; exact ll_q_early hp hX ht hub H hy hm (Nat.sub_le _ _) hσ h0 hpk
    · rw [htt]; unfold pipeBase; omega
  exit := by
    intro g y jx pc hub hg hb hpd hpoll hy hc hm hex
    obtain ⟨⟨hpl, -⟩, hpk⟩ := ll_mma_qPoll hp hX ht hub hS hrb hb hpd hpoll
    have hcy : y / L.block = g / L.block := hc
    rw [← hcy] at hpk
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl]
    have hw : Iface.warp L y = 14 := by
      rcases hm.1 with h | h | h
      · exact h
      · exact h.elim
      · exact h.elim
    have hnu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
    obtain ⟨σ, hσ⟩ := followed hp hX ht hex hnu
    have hjx : jx < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
    rcases σ with s | ⟨r, dd⟩
    · exact (start_not_exit (start_ev hp hX hex hnu hσ) (inl_exit (R := roleCtl p L) hσ)
        rfl).elim
    have hr := no_stub hp hX hy hσ
    have hw' : Thread.warp L y = 14 := hw
    rw [hw'] at hr
    subst hr
    obtain ⟨t, ins, o, hat, hinv, hc', hf⟩ := fires hp hX hex hnu hσ
    have hs := TraceLoader.exit_site (Loader.shape hp hinv hat hc' hf) rfl
    have h1 := ll_q_made hp hX ht hub H hy hw hm hjx.le hσ (by rw [hs]; simp [TraceLoader.ph])
      (by rw [hs]; rfl) hpk
    have h2 := prodAt_mono (L := L) (X := X) (y := y) (b := .qFull st) hjx.le
    rw [prodAt_length] at h2
    omega

end QFull

/-! ## The loader-side lags -/

section LdLagsAll
open PTX.Kernels.TmlFa4Fwd.Proof.Time

/-- **The lag of Q-full stage `st`** from the loader-scan premises. -/
theorem lag_qFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : TraceScanMma.MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H : LdScanPrem p L X) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.qFull st) τ total :=
  ⟨_, _, mbarLag_pairs hp hX ht (ll_pairs_qFull hp hX ht hS hrb H st)⟩

/-- **The lag of Q-empty stage `st`** from the loader-scan premises. -/
theorem lag_qEmpty (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (H : LdScanPrem p L X) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.qEmpty st) τ total :=
  ⟨_, _, mbarLag_pairs hp hX ht (ll_pairs_qEmpty hp hX ht hS hrb H st)⟩

/-- **The lag of K/V-empty slot `j`** from the loader-scan premises. -/
theorem lag_kvEmpty (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (H : LdScanPrem p L X) (H2 : LdScanPrem2 p L X) (j : Fin 3) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.kvEmpty j) τ total :=
  ⟨_, _, mbarLag_pairs hp hX ht (ll_pairs_kvEmpty hp hX ht hS hrb H H2 j)⟩

/-- **The loader-side lags** (`LdLags`) from the loader-scan premises and the Bias objects'
lags (still open). -/
theorem ldLags (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : TraceScanMma.MmaSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    (H : LdScanPrem p L X) (H2 : LdScanPrem2 p L X)
    (hbf : ∀ st : Fin 2, ∃ τ total, Iface.MbarLag L (timed p L) X (.biasFull st) τ total)
    (hbe : ∀ st : Fin 2, ∃ τ total, Iface.MbarLag L (timed p L) X (.biasEmpty st) τ total) :
    LdLags p L X := by
  intro b hb
  cases b with
  | qFull st => exact lag_qFull hp hX ht hS hrb H st
  | qEmpty st => exact lag_qEmpty hp hX ht hS hrb H st
  | kvEmpty j => exact lag_kvEmpty hp hX ht hS hrb H H2 j
  | biasFull st => exact hbf st
  | biasEmpty st => exact hbe st
  | _ => simp [ldObj] at hb

end LdLagsAll

end LdLagsAll

/-! ## The Bias lags and the loader's Bias total -/

section BiasAll
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched


/-! ## The softmax lanes' Bias counts after their Bias rounds -/

section SoftLow
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft PTX.Kernels.TmlFa4Fwd.Proof.TraceCross
open PTX.V5.Progress

/-- The credit polls of a lane after the rounds (the final statistics and the second pass). -/
theorem lb_late_C (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} (hS : SoftSched p L S) {h : Nat} (hrb : ∀ k, RecvBefore L X S h k)
    (hh : h < L.threads) (hw : Iface.warp L h < 8) {t : Iface.Tile}
    (hT : Thread.tileMap p L (Iface.cta L h) = some t) {i : Nat} {di : Softmax.Control.D}
    (hi : i ≤ (X.tr h).length)
    (hσi : Frame.stateAt (Thread.ctl p L) X h i = some (some (.inr ⟨.softmax, di⟩)))
    (hli : lateOf di.site = true) : 1 ≤ t.n ∧ t.n + 1 ≤ (ctOf L X h i).C := by
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  obtain ⟨j, hj, d0, hσ0, hs0⟩ := late_fin i di hi hσi hli
  obtain ⟨e0, he0⟩ := Thread.get_of_lt (X := X) (g := h) (k := j) (by omega)
  have hF := fin_of hp hX hI hU hS hrb hh hw hT (by omega) hσ0 (noUb_of hX he0)
    (by rw [hs0]; trivial)
  have hm := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 192)) (X.tr h)
    (show j ≤ i by omega)
  have h1 := hF.1
  have h2 := hF.2.2.1
  simp only [ctOf, ctL] at h2 hm ⊢
  omega

/-- **A softmax lane past the credit poll of its Bias round `u`** (first or Bias) has made the
Bias-full poll of round `u`, and its Bias-empty arrival if it takes them (`zOf`). -/
theorem lb_soft_low (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SoftSched p L S) {h : Nat}
    (hrb : ∀ k, RecvBefore L X S h k) (hh : h < L.threads) (hw : Iface.warp L h < 8)
    {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L h) = some t) {k : Nat}
    {u : Nat} (hu : u ≤ biasRounds p L h t)
    (hC : u + 2 ≤ (ctOf L X h k).C) :
    u + 1 ≤ (ctOf L X h k).Bf ∧ (zOf L h = true → u + 1 ≤ (ctOf L X h k).E) := by
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  have hbr : biasRounds p L h t ≤ t.n - 1 := by unfold biasRounds; omega
  obtain ⟨i, e, hi, he, hpe, hci⟩ := V5.Core.exists_nthEv (X := X) (g := h)
    (p := okPoll (Softmax.bl L h 192)) (k := k) (n := u + 1) (by
      simp only [ctOf, ctL] at hC; omega)
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hf
    obtain ⟨pc', kd⟩ := e
    simp only at hf; subst hf
    simp [okPoll, sourceWaitSuccess] at hpe
  have hns : ¬ ((∃ md a b c r o, e.kind = .shfl md a b c r o) ∨
      (∃ msk inst ld, e.kind = .elect msk inst ld) ∨ (∃ ml c, e.kind = .mbInit ml c) ∨
      e.kind = .fenceMbarInit ∨ e.kind = .bar 0 none .sync) := by
    obtain ⟨pc', kd⟩ := e
    cases kd <;> simp_all [okPoll, sourceWaitSuccess]
  obtain ⟨di, hσi⟩ := soft_state hp hX ht hw he hub hns
  obtain ⟨hEi, -⟩ := ev_at hp hX hh he hub hσi
  have hLi := led_at hp hX hh hw hσi he
  have hCi : (ctOf L X h i).C = u + 1 := hci
  have hil : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have key : u + 1 ≤ (ctOf L X h i).Bf ∧
      (zOf L h = true → u + 1 ≤ (ctOf L X h i).E) := by
    rcases credit_site hEi hpe with hs | ⟨r, hs⟩ | ⟨l, hs⟩
    · simp only [Led, hs] at hLi
      have := hLi.2.1; omega
    · simp only [Led, hs] at hLi
      obtain ⟨u', hR, hK⟩ := hLi
      have hu' : u' = u := by have := hR.2.1; omega
      subst hu'
      obtain ⟨u'', hc'', -, -, -, hpl⟩ := round_of hp hX hI hU hS hrb hh hw hT hil.le hσi
        (noUb_of hX he) (r := r) (by rw [hs]; rfl)
      have hu'' : u'' = u' := by have := hR.2.1; omega
      subst hu''
      have hE := hR.2.2.2.2.2.2.2.1
      have hBf : u'' + 1 ≤ (ctOf L X h i).Bf := by
        cases r with
        | first => simp only [Kd, jOf] at hK; omega
        | bias => simp only [Kd, jOf] at hK; omega
        | plain => exact absurd (hpl.mp rfl) (by omega)
      refine ⟨hBf, fun hz => ?_⟩
      simp only [hz, ↓reduceIte] at hE
      omega
    · cases l
      · simp only [Led, hs] at hLi
        have := hLi.1.2.1; omega
      · have := lb_late_C hp hX hS hrb hh hw hT hil.le hσi (by rw [hs]; rfl)
        omega
  have hm1 := V5.Core.countP_take_mono (okPoll (Softmax.bl L h 320)) (X.tr h)
    (show i ≤ k by omega)
  have hm2 := V5.Core.countP_take_mono (arrivesOn (Softmax.bl L h 336)) (X.tr h)
    (show i ≤ k by omega)
  simp only [ctOf, ctL] at key hm1 hm2 ⊢
  exact ⟨by omega, fun hz => by have := key.2 hz; omega⟩

theorem lb_acq80 {g : Nat} :
    Softmax.cls L g (.acquire 80) = okPoll (Softmax.bl L g 80) := by
  funext e
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Softmax.cls, okPoll, sourceWaitSuccess]
  rename_i a b c d e
  cases c <;> simp

/-- A softmax wait on the Bias-full object is the round's Bias wait. -/
theorem lb_bf_site {g : Nat} {d : Softmax.Control.D} {e : Event} {par : Nat} {ok acq : Bool}
    {sc : MbarScope} (hE : Softmax.Control.Ev p L g d e)
    (hk : e.kind = .wait (Softmax.bl L g 320) par ok acq sc) : ∃ b, d.site = .wb b := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.pollOff, Softmax.rdOrUb,
    Softmax.tcLdOrUb] at hE <;> (try split at hE) <;> simp_all [TraceSoft.bl_eq]

theorem lb_soft_w {g : Nat} (hw : Iface.IsSoft L g) : Iface.warp L g < 8 := hw

/-- **A pending softmax poller of Bias-full stage `st`** waits in its round `u` (the first or a
Bias round, `u ≤ biasRounds`) with `u` successful polls, in slot `u` (from `clk p u 1024`). -/
theorem lb_soft_bfPoll (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {g : Nat}
    {st : Fin 2} (hb : (Iface.Mb.biasFull st).Poller L g) (hpd : Frame.Pending L X g)
    (hpoll : PollsOn kernel Assumptions.all L X g ((Iface.Mb.biasFull st).loc L (Iface.cta L g))
      (Iface.Mb.biasFull st).pollOffset) :
    ∃ t, Thread.tileMap p L (Iface.cta L g) = some t ∧
      Iface.polls L X g (X.tr g).length (.biasFull st) ≤ biasRounds p L g t ∧
      Time.clk p (Iface.polls L X g (X.tr g).length (.biasFull st)) 1024 ≤
        threadTime (Time.timed p L) X g := by
  have hg := hpd.1
  have hw : Iface.warp L g < 8 := hb.1
  have hst : sfOf L g = st := by
    apply Fin.ext; have := hb.2; show Iface.softStage L g % 2 = _; omega
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  obtain ⟨σ, hσ⟩ := Time.followed_of_pollsOn hp hX ht hub hpd hpoll
  obtain ⟨t0, ins, e, o, hat, hinv, hc, hf, par, ok, sc, he⟩ :=
    Time.pending_fires hp hX hub hpd hσ hpoll
  rw [Time.threadTime_of hσ]
  rcases σ with s | ⟨i, dd⟩
  · exfalso
    have hE := Startup.shape hp hat hc hf
    have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s
    rw [he] at hE
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r, ok', h⟩ := hE; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> cases h
    | fence => cases hE
    | bar => cases hE
    | enter r => simp [Thread.exit] at hx
  have hi := Thread.no_stub hp hX hg hσ
  rw [role_soft hw] at hi
  subst hi
  have hE := Softmax.Control.shape hp hg hat hinv.1 hc hf
  have hk : e.kind = .wait (Softmax.bl L g 320) par ok true sc := by
    rw [he, ← hst, TraceSoft.bl_obj hw (o := 320) (by omega)]; rfl
  obtain ⟨b, hs⟩ := lb_bf_site hE hk
  have hno : NoUb X g (X.tr g).length := fun _ _ _ he' => Time.noUb_get hub he'
  have hL := TraceSoft.ledger hp hX hg hw le_rfl hσ hno
  have hF := smFits hp hX hub hS hg (role_soft hw) _ dd le_rfl hσ (hrb g hg _)
  obtain ⟨R, bal, hCh, -, -⟩ := fits_post hF (by rw [hs]; trivial)
  have hc' : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  obtain ⟨bb, hW, -⟩ := pick_vals hp hc' hCh.1.1.pre
  have hT : Thread.tileMap p L (Iface.cta L g) = some (Thread.workTile p (g / L.block) bb) :=
    Thread.tileMap_eq hc' hW
  generalize Thread.workTile p (g / L.block) bb = tt at hT
  refine ⟨tt, hT, ?_⟩
  obtain ⟨u, hCu, hun, hf0, hb0, -⟩ := round_of hp hX hI hU hS (hrb g hg) hg hw hT le_rfl hσ hno
    (r := Softmax.rdOf b) (by rw [hs]; rfl)
  rcases dd with ⟨site, v, kk, acc⟩
  simp only at hs; subst hs
  simp only [Led] at hL
  obtain ⟨u', hR, hK⟩ := hL
  have hu' : u' = u := by have := hR.2.1; omega
  subst hu'
  have hpolls : Iface.polls L X g (X.tr g).length (.biasFull st) = u' := by
    rw [← hst, ← ct_Bf hw]
    cases b <;> simp [Softmax.rdOf, Kd] at hK <;> omega
  rw [hpolls]
  have hbu : u' ≤ biasRounds p L g tt := by
    cases b
    · have := hf0.mp (by simp [Softmax.rdOf]); omega
    · have := hb0.mp (by simp [Softmax.rdOf]); omega
  refine ⟨hbu, ?_⟩
  have hbr : biasRounds p L g tt ≤ tt.n - 1 := by unfold biasRounds; omega
  have hbm := tile_n_le_bmax hT
  have hS1 : Time.cnt X g (X.tr g).length (Softmax.cls L g (.acquire 80)) = u' + 1 := by
    rw [lb_acq80]
    have := hR.1
    simp only [ctOf, ctL] at this
    exact this
  have hsl : Time.slotOf p (u' + 1 - 1) = u' := by unfold Time.slotOf; omega
  show _ ≤ Time.Sm.time p L g ⟨.wb b, v, kk, acc⟩ (Time.cnt X g (X.tr g).length)
  simp only [Time.Sm.time, Time.Sm.place, Time.Sm.subOff, hS1, ↓reduceIte, hsl]
  unfold Time.clk Time.bandS; omega

theorem lb_kd_bf {r : Softmax.Rd} {u : Nat} {v : Softmax.Control.V} {c : Ct} {j : Nat}
    (hK : Kd r u v c j) (hr : r ≠ .plain) : c.Bf = u + j := by
  cases r <;> simp_all [Kd]

theorem lb_jOf {r : Softmax.Rd} (hr : r ≠ .plain) : jOf r = 1 := by
  cases r <;> simp_all [jOf]

/-- **The Bias-empty arrivals of a lane taking them in a first or Bias round `u`**: at least
`u`, and `u + 1` at the round's closing poll. -/
theorem lb_led_E {ldr : Bool} {d : Softmax.Control.D} {c : Ct} (hL : Led true ldr d c)
    {r : Softmax.Rd} (hrk : rk d.site = some r) (hr : r ≠ .plain) {u : Nat} (hC : c.C = u + 1) :
    u ≤ c.E ∧ (∀ r', d.site = .pwend r' → u + 1 ≤ c.E) := by
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [rk, Option.some.injEq, reduceCtorEq] at hrk
  case sldw => exact absurd hrk.symm hr
  case stat pl =>
    cases pl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrk
      subst hrk
      simp only [Led] at hL
      obtain ⟨u', hR, hK⟩ := hL
      simp only [Rnd, ↓reduceIte, Bool.false_eq_true] at hR hK
      have hB := lb_kd_bf hK hr
      refine ⟨by omega, fun r' h => by cases h⟩
    · simp only [↓reduceIte] at hrk; exact absurd hrk.symm hr
  all_goals simp only [Led] at hL
  all_goals first
    | obtain ⟨u', hR, hK⟩ : ∃ u' : Nat, _ ∧ _ := hL
    | obtain ⟨-, u', hR, hK⟩ := hL
  all_goals simp only [Rnd, ↓reduceIte] at hR
  all_goals have hu : u' = u := by omega
  all_goals subst hu
  all_goals rw [hrk] at hK
  all_goals have hB := lb_kd_bf hK hr
  all_goals have hj := lb_jOf hr
  all_goals refine ⟨by omega, fun r' h => ?_⟩
  all_goals first | omega | cases h

/-- A round's closing poll. -/
@[expose] def lb_isPw : Softmax.Site → Bool
  | .pwend _ => true
  | _ => false

/-- **The slot of a round site** against the round (`u`: the credit polls less one): `u`, or
`u + 1` at the second stage's closing poll (placed at the next slot's start). -/
theorem lb_led_slot {z ldr : Bool} {d : Softmax.Control.D} {c : Ct} (hL : Led z ldr d c)
    {st b o : Nat} (hst : st < 2) {past : Bool} (hpl : Time.Sm.place st d.site = some (b, past, o))
    {r : Softmax.Rd} (hrk : rk d.site = some r) {u : Nat} (hC : c.C = u + 1) :
    c.S - (if past then 1 else 0) ≤ u + (if lb_isPw d.site then 1 else 0) ∧
      b + o + Time.Sm.subOff d + 1 < Time.bandL := by
  have hsub : Time.Sm.subOff d ≤ 1 := by
    unfold Time.Sm.subOff; split <;> omega
  rcases d with ⟨site, v, kk, acc⟩
  cases site <;> simp only [rk, reduceCtorEq] at hrk <;>
    simp only [Time.Sm.place] at hpl
  all_goals (try split at hpl)
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at hpl
  all_goals obtain ⟨rfl, rfl, rfl⟩ := hpl
  all_goals simp only [Led] at hL
  all_goals first
    | obtain ⟨u', hR, -⟩ : ∃ u : Nat, _ ∧ _ := hL
    | obtain ⟨-, u', hR, -⟩ := hL
  all_goals simp only [Rnd] at hR
  all_goals simp only [lb_isPw, ↓reduceIte, Bool.false_eq_true]
  all_goals simp only [Time.bandL, Time.bandS, Time.bandP] at hsub ⊢
  all_goals omega

private theorem lb_out_late (s : Softmax.Site) : Time.Out.late (siteE s) = Time.Sm.late s := by
  cases s <;> rfl

private theorem lb_late_eq (s : Softmax.Site) : Time.Sm.late s = lateOf s := by
  cases s <;> rfl

private theorem lb_passTime_le (b c : Nat) (co : Bool) :
    Time.passTime b c co ≤ b + 2 * c := by
  unfold Time.passTime; split <;> omega

/-- **A Bias-empty arriver short of `R + 1` arrivals** (`R + 1 ≤ biasRounds`) is before its
round `R`'s end: a softmax state in round `u ≤ R` (slot at most `R`), or before the rounds;
more than one before `clk p (slotOf p R) bandL`. -/
theorem lb_soft_E_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) {S : CollSched L}
    (hS : SoftSched p L S) (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) {y k : Nat}
    {σ : (Thread.ctl p L y).D} (hy : y < L.threads) (hw : Iface.warp L y < 8)
    (hz : zOf L y = true) {t : Iface.Tile} (hT : Thread.tileMap p L (Iface.cta L y) = some t)
    (hk : k ≤ (X.tr y).length) (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some σ))
    {R : Nat} (hR : R + 1 ≤ biasRounds p L y t) (hE : (ctOf L X y k).E ≤ R) :
    Time.time p L y (σ, Time.cnt X y k) + 1 < Time.clk p (Time.slotOf p R) Time.bandL := by
  have hI := Local.inputWords hp hX
  have hU := Local.usedKWords' hp hX
  have hbr : biasRounds p L y t ≤ t.n - 1 := by unfold biasRounds; omega
  have hlow : ¬ biasRounds p L y t + 2 ≤ (ctOf L X y k).C := fun h => by
    have := (lb_soft_low hp hX ht hS (hrb y hy) hy hw hT le_rfl h).2 hz; omega
  have hpb : Time.primeBase p + 1024 ≤ Time.clk p (Time.slotOf p R) Time.bandL := by
    unfold Time.clk Time.pipeBase; omega
  rcases σ with s | ⟨i, dd⟩
  · have := Time.startTime_le hσ
    show Time.startTime s + 1 < _
    simp only [Time.primeBase, Time.scanBase] at hpb; omega
  have hi := Thread.no_stub hp hX hy hσ
  rw [role_soft hw] at hi
  subst hi
  have hno : NoUb X y k := fun _ _ _ he' => Time.noUb_get hub he'
  have hL := TraceSoft.ledger hp hX hy hw hk hσ hno
  rw [hz] at hL
  have hlateC : lateOf dd.site = true → False := fun hl => by
    have := lb_late_C hp hX hS (hrb y hy) hy hw hT hk hσ hl
    apply hlow; omega
  have hS80 : Time.cnt X y k (Softmax.cls L y (.acquire 80)) = (ctOf L X y k).S := by
    rw [lb_acq80]; rfl
  show Time.Sm.time p L y dd (Time.cnt X y k) + 1 < _
  unfold Time.Sm.time
  split
  · rename_i b past o hpl
    cases hrk : rk dd.site with
    | none =>
      exfalso
      have hfin : FinS dd.site := by
        rcases dd with ⟨site, v, kk, acc⟩
        cases site <;> simp only [rk, reduceCtorEq] at hrk <;>
          simp only [Time.Sm.place, reduceCtorEq] at hpl <;> trivial
      have hF := fin_of hp hX hI hU hS (hrb y hy) hy hw hT hk hσ hno hfin
      have := hF.2.2.1; have := hF.1; apply hlow; omega
    | some r =>
      obtain ⟨u, hCu, hun, -, -, hpl'⟩ :=
        round_of hp hX hI hU hS (hrb y hy) hy hw hT hk hσ hno hrk
      by_cases hr : r = .plain
      · exfalso; apply hlow; have := hpl'.mp hr; omega
      obtain ⟨hE1, hE2⟩ := lb_led_E hL hrk hr hCu
      obtain ⟨hs1, ho⟩ := lb_led_slot hL (by unfold Time.Sm.stage; split <;> omega) hpl hrk hCu
      rw [hS80]
      have hslot : (ctOf L X y k).S - (if past then 1 else 0) ≤ R := by
        cases hpw : lb_isPw dd.site
        · simp only [hpw, Bool.false_eq_true, ↓reduceIte] at hs1; omega
        · have : ∃ r', dd.site = .pwend r' := by
            rcases dd with ⟨site, v, kk, acc⟩; cases site <;> simp_all [lb_isPw]
          obtain ⟨r', h⟩ := this
          have := hE2 r' h
          simp only [hpw, ↓reduceIte] at hs1; omega
      have hm := Time.slotOf_le (p := p) hslot
      have hmul := Nat.mul_le_mul_left Time.span hm
      unfold Time.clk; omega
  · split
    · rename_i o hpre
      have : o ≤ 3 := by
        rcases dd with ⟨site, v, kk, acc⟩
        cases site <;> simp only [Time.Sm.pre, reduceCtorEq, Option.some.injEq] at hpre <;> omega
      omega
    · split
      · rename_i l o hend
        cases l
        · have : o ≤ 6 := by
            rcases dd with ⟨site, v, kk, acc⟩
            cases site <;> simp only [Time.Sm.endOff, reduceCtorEq, Option.some.injEq,
              Prod.mk.injEq] at hend <;> omega
          simp only [Time.endT, Bool.false_eq_true, ↓reduceIte]
          omega
        · exfalso
          apply hlateC
          rcases dd with ⟨site, v, kk, acc⟩
          cases site <;> simp only [Time.Sm.endOff, reduceCtorEq, Option.some.injEq,
            Prod.mk.injEq] at hend <;> simp [lateOf, hend]
      · have hsp := Time.scanBase_le_primeBase p
        split_ifs with h1 h2 hl
        · unfold Time.scanBase at hsp ⊢; omega
        · unfold Time.scanBase at hsp ⊢; omega
        · exact (hlateC (by rw [← lb_late_eq]; exact hl)).elim
        · have hl' : Time.Sm.late dd.site = false := by simpa using hl
          have hF := smFits hp hX hub hS hy (role_soft hw) k dd hk hσ (hrb y hy k)
          have hle := fits_early hp hF (by rw [show (toE dd).site = siteE dd.site from rfl,
            lb_out_late, hl'])
          have hb : Time.Sm.ballots dd.site ≤ 1 := by
            unfold Time.Sm.ballots; split <;> omega
          have := lb_passTime_le Time.scanBase
            (Time.cnt X y k Execution.isShfl + Time.Sm.ballots dd.site) (Time.Sm.coll dd.site)
          have hsh : Time.cnt X y k Execution.isShfl = shc X y k := rfl
          unfold Time.primeBase Time.cmax at hpb
          omega

end SoftLow

/-! ## The loader-scan premises of the Bias lags -/

section LdBias
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-- The softmax lanes of stage `st` of CTA `c`. -/
abbrev lb_SL (L : Launch) (c st g : Nat) : Prop :=
  g < L.threads ∧ Iface.IsSoft L g ∧ Iface.cta L g = c ∧ Iface.softStage L g = st

/-- **The Bias facts of warp 14 in a phase** (CTA `c` with tile `t`; ledger ghosts `j`: the
block's K packet, `R`: the warm rounds done, `t6`: the tail Bias group done): a warm round `R`
loads block `R + 1` (`j = 2 R + 2`) and precedes a Bias round of both stages; the tail group
(stage 0) loads at the first steady block and precedes a Bias round of stage 0; after the warm
rounds the stages' Bias rounds are the warm rounds (stage 1) and the warm rounds plus the tail
group (stage 0). -/
@[expose] def LdBiasPh (p : Params) (L : Launch) (c : Nat) (t : Iface.Tile) :
    TraceLoader.Ph → Nat → Nat → Bool → Prop
  | .warmK, j, R, _ | .warmV, j, R, _ =>
    j = 2 * R + 2 ∧ ∀ st g, lb_SL L c st g → R + 1 ≤ biasRounds p L g t
  | .grp tg _, j, R, _ =>
    (4 ≤ tg.val → j = 2 * R + 2) ∧
    (tg.val = 4 ∨ tg.val = 5 → ∀ st g, lb_SL L c st g → R + 1 ≤ biasRounds p L g t) ∧
    (tg.val = 6 → (∀ g, lb_SL L c 0 g → R + 1 ≤ biasRounds p L g t) ∧
      ∀ g, lb_SL L c 1 g → biasRounds p L g t = R)
  | .steady, j, R, t6 =>
    (∀ g, lb_SL L c 1 g → biasRounds p L g t = R) ∧
    (∀ g, lb_SL L c 0 g → (biasRounds p L g t = R ∨ biasRounds p L g t = R + 1) ∧
      (t6 = true → biasRounds p L g t = R + 1) ∧
      (t6 = false → biasRounds p L g t = R + 1 → j = 2 * R + 2))
  | .late, _, R, t6 | .drain _, _, R, t6 =>
    (∀ g, lb_SL L c 1 g → biasRounds p L g t = R) ∧
    (∀ g, lb_SL L c 0 g → biasRounds p L g t = R + (if t6 then 1 else 0))
  | _, _, _, _ => True

/-- **The loader-scan premises of the Bias lags**: at a state of warp 14 (no undefined behaviour
before it), with any ledger witness (`Led`'s `Words` and `Counts`): past its scheduler scan
(a drain with packets) the CTA picked a tile (`pick`), and the phase's Bias facts hold for the
CTA's tile (`ph`). -/
structure LdScanPrem3 (p : Params) (L : Launch) (X : Execution) : Prop where
  pick : ∀ {y k : Nat} {d : Loader.D} {j A R : Nat} {t6 : Bool}, y < L.threads →
    Iface.warp L y = 14 → k ≤ (X.tr y).length →
    (∀ i < k, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f) →
    Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader false, d⟩)) →
    TraceLoader.Words false (TraceLoader.Won L X y) d.site d.v j A R →
    TraceLoader.Counts L X y k (TraceLoader.Won L X y)
      (TraceLoader.snap false (TraceLoader.Won L X y) d.site j A R t6) →
    TraceLoader.ph d.site ≠ .sched → (∀ i, TraceLoader.ph d.site = .drain i → A ≠ 0) →
    picks p (y / L.block) = true
  ph : ∀ {y k : Nat} {d : Loader.D} {j A R : Nat} {t6 : Bool} {t : Iface.Tile},
    y < L.threads → Iface.warp L y = 14 → k ≤ (X.tr y).length →
    (∀ i < k, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f) →
    Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader false, d⟩)) →
    TraceLoader.Words false (TraceLoader.Won L X y) d.site d.v j A R →
    TraceLoader.Counts L X y k (TraceLoader.Won L X y)
      (TraceLoader.snap false (TraceLoader.Won L X y) d.site j A R t6) →
    Thread.tileMap p L (y / L.block) = some t →
    LdBiasPh p L (y / L.block) t (TraceLoader.ph d.site) j R t6

theorem lb_isCom : isCommitGroup = TraceLoader.isACom := by
  funext e; obtain ⟨pc, k⟩ := e; cases k <;> rfl

/-- A pipeline site of the loader has published between two packets and its block's V packet. -/
theorem lb_np {W : Bool} {s : Loader.Site} {v : Loader.V} {j A R : Nat}
    (hs : Ld.pipe s = true) (hw : TraceLoader.Words false W s v j A R) :
    2 ≤ (TraceLoader.kvPos s j A).2 ∧ (TraceLoader.kvPos s j A).2 ≤ j + 1 := by
  have h := hw.2.2.1
  cases s with
  | pgLd per _ | pgSt per _ | rwSt per _ =>
    cases per <;> simp_all [Ld.pipe, TraceLoader.ph, TraceLoader.blkPh, TraceLoader.kvPos,
      TraceLoader.pbase]
  | slot per v | commit per v | arrive per v | ptP per v _ | ptR per v _ | ptS per v _
  | lw per v _ | xl per v _ | xh per v _ | cp per v _ _ =>
    cases per <;> cases v <;>
      simp_all [Ld.pipe, TraceLoader.ph, TraceLoader.blkPh, TraceLoader.kvPos, TraceLoader.pkt,
        TraceLoader.pbase] <;> omega
  | tw t | ta t | te t _ | tc t _ =>
    simp only [Ld.pipe, decide_eq_true_eq] at hs
    simp only [TraceLoader.ph] at h
    have := (h hs).2
    simp only [TraceLoader.kvPos]
    split_ifs <;> omega
  | _ => simp [Ld.pipe] at hs

/-- The warm and tail Bias groups' progress past the first block. -/
theorem lb_P456 {s : Loader.Site} {R A : Nat} {t6 : Bool}
    (hs : TraceLoader.ph s ≠ .sched) (hpr : Ld.prime s = false)
    (hA : ∀ i, TraceLoader.ph s = .drain i → A ≠ 0) :
    7 * R ≤ TraceLoader.prog false (TraceLoader.ph s) R t6 A 4 ∧
      7 * R ≤ TraceLoader.prog false (TraceLoader.ph s) R t6 A 5 ∧
      ((TraceLoader.ph s = .steady ∨ TraceLoader.ph s = .late ∨
        ∃ i, TraceLoader.ph s = .drain i) →
        TraceLoader.prog false (TraceLoader.ph s) R t6 A 6 = if t6 then 7 else 0) := by
  cases s
  case word sk | down sk | up sk _ | total sk =>
    simp only [TraceLoader.ph] at hs ⊢
    split_ifs at hs ⊢ <;> simp_all [TraceLoader.prog, TraceLoader.late4]
  case vote l | pre l | tiles l =>
    simp only [TraceLoader.ph] at hs ⊢
    split_ifs at hs ⊢ <;> simp_all [TraceLoader.prog, TraceLoader.late4]
  case pgLd per _ | pgSt per _ | rwSt per _ =>
    cases per <;> simp_all [Ld.prime, TraceLoader.ph, TraceLoader.blkPh, TraceLoader.prog,
      TraceLoader.late4]
  case slot per v | commit per v | arrive per v | ptP per v _ | ptR per v _ | ptS per v _
    | lw per v _ | xl per v _ | xh per v _ | cp per v _ _ =>
    cases per <;> cases v <;> simp_all [Ld.prime, TraceLoader.ph, TraceLoader.blkPh,
      TraceLoader.prog, TraceLoader.late4]
  case tw t' | ta t' | te t' _ | tc t' _ =>
    simp only [Ld.prime, decide_eq_false_iff_not, not_lt] at hpr
    simp only [TraceLoader.ph, TraceLoader.prog, TraceLoader.late4, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨?_, ?_, fun h => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · simp at h
  case dw i => have := hA _ rfl; simp_all [TraceLoader.ph, TraceLoader.prog, TraceLoader.late4]
  case dq | de | da | exit =>
    have := hA _ rfl; simp_all [TraceLoader.ph, TraceLoader.prog, TraceLoader.late4]
  all_goals simp_all [TraceLoader.ph]

/-- A loader state's phase past the scan and first block: a pipeline phase, or the end. -/
theorem lb_phase {s : Loader.Site} (hs : TraceLoader.ph s ≠ .sched) (hpr : Ld.prime s = false) :
    ((TraceLoader.ph s = .warmK ∨ TraceLoader.ph s = .warmV ∨ TraceLoader.ph s = .steady ∨
      ∃ tg σ, TraceLoader.ph s = .grp tg σ ∧ 4 ≤ tg.val) ∧ Ld.pipe s = true) ∨
      TraceLoader.ph s = .late ∨ ∃ i, TraceLoader.ph s = .drain i := by
  cases s
  case word sk | down sk | up sk _ | total sk =>
    simp only [TraceLoader.ph] at hs ⊢; split_ifs at hs ⊢ <;> simp_all
  case vote l | pre l | tiles l =>
    simp only [TraceLoader.ph] at hs ⊢; split_ifs at hs ⊢ <;> simp_all
  case pgLd per _ | pgSt per _ | rwSt per _ =>
    cases per <;> simp_all [Ld.prime, Ld.pipe, TraceLoader.ph, TraceLoader.blkPh]
  case slot per v | commit per v | arrive per v | ptP per v _ | ptR per v _ | ptS per v _
    | lw per v _ | xl per v _ | xh per v _ | cp per v _ _ =>
    cases per <;> cases v <;> simp_all [Ld.prime, Ld.pipe, TraceLoader.ph, TraceLoader.blkPh]
  case tw t' | ta t' | te t' _ | tc t' _ =>
    left; simp only [Ld.prime, decide_eq_false_iff_not, not_lt] at hpr
    simp only [Ld.pipe, decide_eq_true_eq, TraceLoader.ph]
    exact ⟨.inr (.inr (.inr ⟨t', _, rfl, hpr⟩)), hpr⟩
  case dw i => exact .inr (.inr ⟨_, rfl⟩)
  case dq | de | da | exit => exact .inr (.inr ⟨_, rfl⟩)
  all_goals simp_all [TraceLoader.ph]

private theorem lb_ldPk_ge (p : Params) (L : Launch) (y : Nat) :
    2 ≤ TraceScanLd.ldPk p L y := by
  unfold TraceScanLd.ldPk; split_ifs <;> omega

/-- A drain state of a loader past its scan has packets (`LdScanPrem.past`). -/
theorem lb_drainA (hub : ¬ HasUb X) (H : LdScanPrem p L X) {y k : Nat} {b : Bool}
    {d : Loader.D} {j A R : Nat} {W t6 : Bool} (hy : y < L.threads) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some (.inr ⟨.loader b, d⟩)))
    (hC : TraceLoader.Counts L X y k W (TraceLoader.snap b W d.site j A R t6))
    (hpk : picks p (y / L.block) = true) :
    ∀ i, TraceLoader.ph d.site = .drain i → A ≠ 0 := by
  intro i hi
  obtain hkv : Iface.kvPackets L X y k = TraceScanLd.ldPk p L y := by
    rcases H.past hub hy hk hσ (.inr ⟨i, hi⟩) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hpk] at h; cases h
  have h2 := lb_ldPk_ge p L y
  have h1 : Iface.kvPackets L X y k = (TraceLoader.snap b W d.site j A R t6).np := by
    unfold Iface.kvPackets
    rw [(hC.1 (.kvFull 0)).2.2.2, (hC.1 (.kvFull 1)).2.2.2, (hC.1 (.kvFull 2)).2.2.2]
    simp only [TraceLoader.FO, TraceLoader.cnt, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have hA : (TraceLoader.snap b W d.site j A R t6).np = A := by
    clear hσ hC hkv h1
    rcases d with ⟨s, v, kk⟩
    cases s <;> simp only [TraceLoader.ph] at hi <;> (try split_ifs at hi) <;>
      first
        | (simp [TraceLoader.snap, TraceLoader.kvPos]; done)
        | cases hi
        | (simp only [TraceLoader.blkPh] at hi; split at hi <;> cases hi)
  omega

private theorem lb_w14 {y : Nat} {st : Fin 2} (hm : (Iface.Mb.biasFull st).Maker L X y) :
    Iface.warp L y = 14 := by
  rcases hm.1 with h | h | h
  · exact h
  · exact h.elim
  · exact h.elim

/-- **Warp 14's Bias-full productions past its first block** (a maker, which has then won its
elections): at least `1 + R` with `R` warm rounds, and `2 + R` on stage 0 at the end after
the tail group. -/
theorem lb_bf_made (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {y k : Nat} {st : Fin 2} {s : Loader.Site}
    {j A R : Nat} {t6 : Bool} (hy : y < L.threads) (hm : (Iface.Mb.biasFull st).Maker L X y)
    (hC : TraceLoader.Counts L X y k (TraceLoader.Won L X y)
      (TraceLoader.snap false (TraceLoader.Won L X y) s j A R t6))
    (hs : TraceLoader.ph s ≠ .sched) (hpr : Ld.prime s = false)
    (hA : ∀ i, TraceLoader.ph s = .drain i → A ≠ 0) :
    1 + R ≤ prodAt L X y k (.biasFull st) ∧
      (st.val = 0 → t6 = true → (TraceLoader.ph s = .steady ∨ TraceLoader.ph s = .late ∨
        ∃ i, TraceLoader.ph s = .drain i) → 2 + R ≤ prodAt L X y k (.biasFull st)) := by
  have h7 := ll_prog7 (R := R) (t6 := t6) hs hpr hA
  obtain ⟨h4, h5, h6⟩ := lb_P456 (R := R) (t6 := t6) hs hpr hA
  have hP1 := h7 1 (by decide)
  have hP3 := h7 3 (by decide)
  have hw := lb_w14 hm
  have hf : ∃ f : Fin 4, 1 ≤ ElectOrd.siteOrdinal (TraceLoader.famS f) X y k := by
    rcases TraceCorr.fin2 st with rfl | rfl
    · refine ⟨2, ?_⟩
      rw [hC.2.2.2 2]
      simp only [TraceLoader.snap, TraceLoader.esOf, TraceLoader.elOf, hP1]
      omega
    · refine ⟨3, ?_⟩
      rw [hC.2.2.2 3]
      simp only [TraceLoader.snap, TraceLoader.esOf, TraceLoader.elOf, hP3]
      omega
  obtain ⟨f, hf⟩ := hf
  have hW1 := ll_won hp hX ht hy hw hm rfl hf
  rw [hW1] at hC
  obtain ⟨-, ha, hi, -⟩ := hC.1 (.biasFull st)
  unfold prodAt
  rw [ha, hi]
  have h2 : Iface.Mb.copiesPerArrive (.biasFull st) = 2 := rfl
  simp only [h2, show ((2 : Nat) = 0) = False from by decide, ite_false]
  rcases TraceCorr.fin2 st with rfl | rfl
  · simp only [TraceLoader.FA, TraceLoader.FI, TraceLoader.snap, TraceLoader.wb,
      TraceLoader.arrsOf, TraceLoader.issOf, hP1, ↓reduceIte, Fin.val_zero]
    refine ⟨by omega, fun _ ht6 hph => ?_⟩
    subst ht6
    have h6' := h6 hph
    simp only [↓reduceIte] at h6'
    omega
  · simp only [TraceLoader.FA, TraceLoader.FI, TraceLoader.snap, TraceLoader.wb,
      TraceLoader.arrsOf, TraceLoader.issOf, hP3, ↓reduceIte, Fin.val_one, one_ne_zero]
    refine ⟨by omega, fun h => absurd h (by decide)⟩

/-- **A Bias-full maker short of `u + 1` productions** (`u ≤ biasRounds` of a stage-`st` lane
of its CTA) is before slot `u`: in its scan, first block, or a warm round `R < u` (or the
tail group's block `R = u - 1`); more than one before `clk p u 1024`. -/
theorem lb_bf_early (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (hub : ¬ HasUb X) (H : LdScanPrem p L X)
    (H3 : LdScanPrem3 p L X) {y k : Nat} {st : Fin 2} {σ : (Thread.ctl p L y).D}
    (hy : y < L.threads) (hm : (Iface.Mb.biasFull st).Maker L X y) (hk : k ≤ (X.tr y).length)
    (hσ : Frame.stateAt (Thread.ctl p L) X y k = some (some σ)) {t : Iface.Tile}
    (htl : Thread.tileMap p L (y / L.block) = some t) {g : Nat}
    (hg : lb_SL L (y / L.block) st.val g) {u : Nat} (hu : u ≤ biasRounds p L g t)
    (hprod : (Iface.Mb.biasFull st).produced L X y ≤ u) :
    time p L y (σ, cnt X y k) + 1 < clk p u 1024 := by
  have hw := lb_w14 hm
  have hpb : pipeBase p ≤ clk p u 1024 := by unfold clk; omega
  rcases σ with s0 | ⟨r, dd⟩
  · have := startTime_le hσ
    show startTime s0 + 1 < _
    simp only [pipeBase, primeBase, scanBase] at hpb; omega
  have hr := Thread.no_stub hp hX hy hσ
  have hw' : Thread.warp L y = 14 := hw
  rw [hw'] at hr
  subst hr
  have hnub : ∀ i < k, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f :=
    fun _ _ _ he => noUb_get hub he
  obtain ⟨j, A, R, t6, hW, hC, -, -⟩ := TraceLoader.led_le hp hX hy hσ hk hnub
  by_cases hsch : TraceLoader.ph dd.site = .sched
  · exact lt_of_lt_of_le (ld_first_time hsch (H.first hy hk hσ hsch)) hpb
  by_cases hpr : Ld.prime dd.site = true
  · exact lt_of_lt_of_le (Ld.time_prime hpr) hpb
  have hpr' : Ld.prime dd.site = false := by simpa using hpr
  have hA := lb_drainA hub H hy hk hσ hC ((picks_iff hp (ll_cta_lt hy)).2 ⟨t, htl⟩)
  obtain ⟨hm1, hm2⟩ := lb_bf_made hp hX ht hy hm hC hsch hpr' hA
  have hpm : prodAt L X y k (.biasFull st) ≤ u := by
    have := prodAt_mono (L := L) (X := X) (y := y) (b := .biasFull st) hk
    rw [prodAt_length] at this; omega
  have hPh := H3.ph hy hw hk hnub hσ hW hC htl
  have hgs := hg.2.2.2
  -- the time of a pipeline state of the block `j = 2 R + 2`
  have hpipeT : Ld.pipe dd.site = true → j = 2 * R + 2 → R + 1 ≤ u →
      time p L y (.inr ⟨.loader false, dd⟩, cnt X y k) + 1 < clk p u 1024 := by
    intro hpipe hj hRu
    obtain ⟨hn1, hn2⟩ := lb_np hpipe hW
    have hidx : Ld.idx dd.site (cnt X y k) = (TraceLoader.kvPos dd.site j A).2 := by
      have h1 : cnt X y k isCommitGroup = TraceLoader.acoms X y k := by
        rw [lb_isCom]; rfl
      simp only [Ld.idx, h1, hC.2.2.1, TraceLoader.snap]
      cases dd.site <;> simp [TraceLoader.isArr]
    have htp := Ld.time_pipe (p := p) (n := cnt X y k) (i := j + 1) hpipe (by rw [hidx]; exact hn1)
      (by rw [hidx]; exact hn2)
    have hb := Ld.bound_le p (j + 1)
    have hs : (j + 1) / 2 ≤ u := by omega
    have hmul := Nat.mul_le_mul_left span hs
    show Ld.time p dd (cnt X y k) + 1 < _
    unfold clk at hb ⊢; omega
  rcases lb_phase hsch hpr' with ⟨hph, hpipe⟩ | hlate | ⟨i, hdr⟩
  · rcases hph with h | h | h | ⟨tg, σ', h, h4⟩ <;> rw [h] at hPh hm2
    · exact hpipeT hpipe hPh.1 (by omega)
    · exact hpipeT hpipe hPh.1 (by omega)
    · obtain ⟨h1, h0⟩ := hPh
      rcases TraceCorr.fin2 st with rfl | rfl
      · obtain ⟨hb0, hb1, hj⟩ := h0 g hg
        cases t6
        · by_cases hB : biasRounds p L g t = R + 1
          · exact hpipeT hpipe (hj rfl hB) (by omega)
          · exfalso; omega
        · exfalso; have := hm2 rfl rfl (.inl rfl); have := hb1 rfl; omega
      · exfalso; have := h1 g hg; omega
    · exact hpipeT hpipe (hPh.1 h4) (by omega)
  · exfalso
    rw [hlate] at hPh hm2
    obtain ⟨h1, h0⟩ := hPh
    rcases TraceCorr.fin2 st with rfl | rfl
    · have h3 := h0 g hg
      cases t6
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3; omega
      · have h2 := hm2 rfl rfl (.inr (.inl rfl)); simp only [↓reduceIte] at h3; omega
    · have := h1 g hg; omega
  · exfalso
    rw [hdr] at hPh hm2
    obtain ⟨h1, h0⟩ := hPh
    rcases TraceCorr.fin2 st with rfl | rfl
    · have h3 := h0 g hg
      cases t6
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3; omega
      · have h2 := hm2 rfl rfl (.inr (.inr ⟨i, rfl⟩)); simp only [↓reduceIte] at h3; omega
    · have := h1 g hg; omega

end LdBias

/-! ## The Bias lags -/

section BiasLags
open PTX.V5.Progress PTX.Kernels.TmlFa4Fwd.Proof.Time PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft PTX.Kernels.TmlFa4Fwd.Proof.TraceCross

/-- Lane 0 of a softmax warp takes the Bias-empty arrivals. -/
theorem lb_zOf (hp : Pre p L m) {g : Nat} (hl : Iface.lane L g = 0) : zOf L g = true := by
  have hb := hp.block
  have ht : (Softmax.tidW L g).toNat = g % L.block := by
    simp only [Softmax.tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, tr32_toNat,
      BitVec.toNat_ofNat]
    have : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    omega
  have ha : andi (Softmax.tidW L g) 31 = 0 := by
    apply BitVec.eq_of_toNat_eq
    have h31 : (i32 31).toNat = 2 ^ 5 - 1 := by decide
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    simp only [andi, BitVec.toNat_and, r32, tr32_toNat, ht, h31, Nat.and_two_pow_sub_one_eq_mod,
      h0]
    have : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
    unfold Iface.lane at hl
    omega
  simp only [zOf, ha]
  decide

/-- **The pairwise lag of Bias-full stage `st`**: a softmax lane's Bias wait of its round `u`
(slot `u`) needs warp 14's production of round `u`, made in its first block (`u = 0`) or in
warm round `u - 1` (or the tail group's block), before slot `u`. -/
theorem lb_pairs_biasFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H : LdScanPrem p L X)
    (H3 : LdScanPrem3 p L X) (st : Fin 2) : MbarPairs p L X (.biasFull st) where
  lag := by
    intro g y hub hg hb hpd hpoll hy hc hm _ hlt
    obtain ⟨t, hT, hu, hclk⟩ := lb_soft_bfPoll hp hX ht hub hS hrb hb hpd hpoll
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.sub_zero] at hlt
    have hcy : y / L.block = g / L.block := hc
    have htl : Thread.tileMap p L (y / L.block) = some t := by rw [hcy]; exact hT
    have hgSL : lb_SL L (y / L.block) st.val g := ⟨hg, hb.1, hcy.symm, hb.2⟩
    have hprod : (Iface.Mb.biasFull st).produced L X y ≤
        Iface.polls L X g (X.tr g).length (.biasFull st) := by omega
    refine lt_of_lt_of_le ?_ hclk
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := y) with
      ⟨σ, hσ, htt⟩ | ⟨σ, hσ, -, htt⟩ | htt
    · rw [htt]
      have := lb_bf_early hp hX ht hub H H3 hy hm le_rfl hσ htl hgSL hu hprod
      omega
    · rw [htt]
      exact lb_bf_early hp hX ht hub H H3 hy hm (Nat.sub_le _ _) hσ htl hgSL hu hprod
    · rw [htt]; unfold clk pipeBase; omega
  exit := by
    intro g y jx pc hub hg hb hpd hpoll hy hc hm hex
    obtain ⟨t, hT, hu, -⟩ := lb_soft_bfPoll hp hX ht hub hS hrb hb hpd hpoll
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, Nat.sub_zero]
    have hcy : y / L.block = g / L.block := hc
    have htl : Thread.tileMap p L (y / L.block) = some t := by rw [hcy]; exact hT
    have hgSL : lb_SL L (y / L.block) st.val g := ⟨hg, hb.1, hcy.symm, hb.2⟩
    have hw := lb_w14 hm
    have hnu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
    obtain ⟨σ, hσ⟩ := Thread.followed hp hX ht hex hnu
    have hjx : jx < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
    rcases σ with s0 | ⟨r, dd⟩
    · exact (start_not_exit (Thread.start_ev hp hX hex hnu hσ)
        (Thread.inl_exit (R := Thread.roleCtl p L) hσ) rfl).elim
    have hr := Thread.no_stub hp hX hy hσ
    have hw' : Thread.warp L y = 14 := hw
    rw [hw'] at hr
    subst hr
    obtain ⟨t0, ins, o, hat, hinv, hc', hf⟩ := Thread.fires hp hX hex hnu hσ
    have hs := TraceLoader.exit_site (Loader.shape hp hinv hat hc' hf) rfl
    have hnub : ∀ i < jx, ∀ e, X.get (y, i) = some e → ∀ f, e.kind ≠ .ub f :=
      fun _ _ _ he => noUb_get hub he
    obtain ⟨j, A, R, t6, hW, hC, -, -⟩ := TraceLoader.led_le hp hX hy hσ hjx.le hnub
    have hsch : TraceLoader.ph dd.site ≠ .sched := by rw [hs]; simp [TraceLoader.ph]
    have hpr : Ld.prime dd.site = false := by rw [hs]; rfl
    have hA := lb_drainA hub H hy hjx.le hσ hC ((picks_iff hp (ll_cta_lt hy)).2 ⟨t, htl⟩)
    obtain ⟨hm1, hm2⟩ := lb_bf_made hp hX ht hy hm hC hsch hpr hA
    have hPh := H3.ph hy hw hjx.le hnub hσ hW hC htl
    have hph : TraceLoader.ph dd.site = .drain 6 := by rw [hs]; rfl
    rw [hph] at hPh
    have h2 := prodAt_mono (L := L) (X := X) (y := y) (b := .biasFull st) hjx.le
    rw [prodAt_length] at h2
    obtain ⟨h1, h0⟩ := hPh
    rcases TraceCorr.fin2 st with rfl | rfl
    · have h3 := h0 g hgSL
      cases t6
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3; omega
      · have := hm2 rfl rfl (.inr (.inr ⟨6, hph⟩)); simp only [↓reduceIte] at h3; omega
    · have := h1 g hgSL; omega

theorem lb_bE_site {s : Loader.Site} {j A : Nat} {st : Fin 2}
    (h : ll_pobj s j A = some (.biasEmpty st)) :
    ∃ tg : Fin 7, s = .tw tg ∧ (tg.val = 1 ∨ tg.val = 3 ∨ tg.val = 4 ∨ tg.val = 5 ∨ tg.val = 6) ∧
      (st.val = if tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6 then 0 else 1) := by
  cases s <;> simp only [ll_pobj, Option.some.injEq, reduceCtorEq] at h
  case tw tg =>
    refine ⟨tg, rfl, ?_⟩
    rcases tg with ⟨_ | _ | _ | _ | _ | _ | _ | n, htg⟩ <;> simp_all <;>
      first | (subst h; simp) | omega

/-- The Bias-empty polls before a TMA group's wait: none for the first block's groups, `1 + R`
for a warm round's or the tail group's. -/
theorem lb_bE_need {W : Bool} {tg : Fin 7} {j A R : Nat} {t6 : Bool}
    {st : Fin 2}
    (hst : st.val = if tg.val = 1 ∨ tg.val = 4 ∨ tg.val = 6 then 0 else 1)
    (htg : tg.val = 1 ∨ tg.val = 3 ∨ tg.val = 4 ∨ tg.val = 5 ∨ tg.val = 6) :
    TraceLoader.FP (TraceLoader.snap false W (.tw tg) j A R t6) (.biasEmpty st) =
      if tg.val < 4 then 0 else 1 + R := by
  rcases tg with ⟨_ | _ | _ | _ | _ | _ | _ | n, htg'⟩ <;> simp at htg <;>
    rcases TraceCorr.fin2 st with rfl | rfl <;> simp at hst <;>
    simp [TraceLoader.FP, TraceLoader.snap, TraceLoader.ph, TraceLoader.prog,
      TraceLoader.late4, TraceLoader.pollsOf] <;> omega

/-- **The pairwise lag of Bias-empty stage `st`**: warp 14's wait of a warm round `R` (or the
tail group) in slot `R` needs the stage's softmax lane-0 arrivals of rounds `0 … R`, made by
the end of their round `R ≤ biasRounds - 1`, before. -/
theorem lb_pairs_biasEmpty (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H3 : LdScanPrem3 p L X)
    (st : Fin 2) : MbarPairs p L X (.biasEmpty st) where
  lag := by
    intro g y hub hg hb hpd hpoll hy hc hm _ hlt
    obtain ⟨bb, d, j, A, R, t6, hσ, hW, hC, hobj, htime⟩ :=
      ll_ld_poller hp hX ht hub (Or.inl hb) hpd hpoll
    have hbb : bb = false := by
      have h := Thread.no_stub hp hX hg hσ
      have hw' : Thread.warp L g = 14 := hb
      rw [hw'] at h
      exact (Role.loader.inj h)
    subst hbb
    obtain ⟨tg, hs, htg, hst⟩ := lb_bE_site hobj
    rcases d with ⟨s0, dv, kk⟩
    simp only at hs; subst hs
    have hpl := (hC.1 (.biasEmpty st)).1
    rw [lb_bE_need hst htg] at hpl
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl] at hlt
    split_ifs at hlt with h4
    · omega
    have hnub : ∀ i < (X.tr g).length, ∀ e, X.get (g, i) = some e → ∀ f, e.kind ≠ .ub f :=
      fun _ _ _ he => noUb_get hub he
    have hpk := H3.pick hg hb le_rfl hnub hσ hW hC (by simp [TraceLoader.ph])
      (by simp [TraceLoader.ph])
    obtain ⟨t, hT⟩ := (picks_iff hp (by
      have hth : g < L.grid * L.block := hg
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth))).1 hpk
    have hPh := H3.ph hg hb le_rfl hnub hσ hW hC hT
    simp only [TraceLoader.ph, LdBiasPh] at hPh
    obtain ⟨hj, h45, h6⟩ := hPh
    have hj' := hj (by omega)
    have hcy : g / L.block = y / L.block := hc.symm
    have hySL : lb_SL L (g / L.block) st.val y := by
      rcases hm.1 with h | h | h
      · exact ⟨hy, h.1, hcy.symm, h.2⟩
      · exact h.elim
      · exact h.elim
    have hRB : R + 1 ≤ biasRounds p L y t := by
      by_cases h6' : tg.val = 6
      · rw [h6'] at hst; simp at hst
        exact (h6 h6').1 y (by rw [hst] at hySL; exact hySL)
      · exact h45 (by omega) _ y hySL
    have hz : zOf L y = true := lb_zOf hp (hm.2.1 st rfl)
    have hwy : Iface.warp L y < 8 := hySL.2.1
    have hTy : Thread.tileMap p L (Iface.cta L y) = some t := by
      show Thread.tileMap p L (y / L.block) = _; rw [← hcy]; exact hT
    have hsf : sfOf L y = st := by
      apply Fin.ext; show Iface.softStage L y % 2 = _
      have := hySL.2.2.2; unfold Iface.softStage at this ⊢; omega
    have hpr : Iface.arrs L X y (X.tr y).length (.biasEmpty st) ≤
        (Iface.Mb.biasEmpty st).produced L X y := by
      unfold Iface.Mb.produced Iface.Mb.arrUses
      simp only [Iface.Mb.copiesPerArrive, ↓reduceIte]
      omega
    have hEl : (ctOf L X y (X.tr y).length).E ≤ R := by
      rw [ct_E hwy, hsf]
      omega
    have hEk : ∀ k ≤ (X.tr y).length, (ctOf L X y k).E ≤ R := fun k hk => by
      have := V5.Core.countP_take_mono (arrivesOn (Softmax.bl L y 336)) (X.tr y) hk
      simp only [ctOf, ctL] at hEl this ⊢; omega
    have hgT : clk p (slotOf p R) bandL ≤ threadTime (timed p L) X g := by
      rw [htime]
      have hidx : cnt X g (X.tr g).length isCommitGroup =
          (TraceLoader.kvPos (.tw tg) j A).2 := by
        rw [lb_isCom]
        show TraceLoader.acoms X g _ = _
        rw [hC.2.2.1]; simp [TraceLoader.snap, TraceLoader.isArr]
      simp only [Ld.time, Ld.idx, hidx, Ld.slot, TraceLoader.kvPos, Ld.gOff]
      rw [hj']
      have e1 : (2 * R + 2 + 1 - 0 - 2) / 2 = R := by omega
      have e2 : (2 * R + 2 - 0 - 2) / 2 = R := by omega
      split_ifs <;> (try simp only [e1, e2]) <;>
        first | omega | (unfold clk; simp only [bandL]; omega)
    refine lt_of_lt_of_le ?_ hgT
    rcases threadTime_cases (p := p) (L := L) (X := X) (g := y) with
      ⟨σ, hσ', htt⟩ | ⟨σ, hσ', -, htt⟩ | htt
    · rw [htt]
      have := lb_soft_E_early hp hX ht hub hS hrb hy hwy hz hTy le_rfl hσ' hRB (hEk _ le_rfl)
      omega
    · rw [htt]
      exact lb_soft_E_early hp hX ht hub hS hrb hy hwy hz hTy (Nat.sub_le _ _) hσ' hRB
        (hEk _ (Nat.sub_le _ _))
    · rw [htt]; unfold clk pipeBase; omega
  exit := by
    intro g y jx pc hub hg hb hpd hpoll hy hc hm hex
    obtain ⟨bb, d, j, A, R, t6, hσ, hW, hC, hobj, -⟩ :=
      ll_ld_poller hp hX ht hub (Or.inl hb) hpd hpoll
    have hbb : bb = false := by
      have h := Thread.no_stub hp hX hg hσ
      have hw' : Thread.warp L g = 14 := hb
      rw [hw'] at h
      exact (Role.loader.inj h)
    subst hbb
    obtain ⟨tg, hs, htg, hst⟩ := lb_bE_site hobj
    rcases d with ⟨s0, dv, kk⟩
    simp only at hs; subst hs
    have hpl := (hC.1 (.biasEmpty st)).1
    rw [lb_bE_need hst htg] at hpl
    simp only [Iface.Mb.need, Iface.Mb.pollOffset, hpl]
    split_ifs with h4
    · omega
    have hnub : ∀ i < (X.tr g).length, ∀ e, X.get (g, i) = some e → ∀ f, e.kind ≠ .ub f :=
      fun _ _ _ he => noUb_get hub he
    have hpk := H3.pick hg hb le_rfl hnub hσ hW hC (by simp [TraceLoader.ph])
      (by simp [TraceLoader.ph])
    obtain ⟨t, hT⟩ := (picks_iff hp (by
      have hth : g < L.grid * L.block := hg
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth))).1 hpk
    have hPh := H3.ph hg hb le_rfl hnub hσ hW hC hT
    simp only [TraceLoader.ph, LdBiasPh] at hPh
    obtain ⟨-, h45, h6⟩ := hPh
    have hcy : g / L.block = y / L.block := hc.symm
    have hySL : lb_SL L (g / L.block) st.val y := by
      rcases hm.1 with h | h | h
      · exact ⟨hy, h.1, hcy.symm, h.2⟩
      · exact h.elim
      · exact h.elim
    have hRB : R + 1 ≤ biasRounds p L y t := by
      by_cases h6' : tg.val = 6
      · rw [h6'] at hst; simp at hst
        exact (h6 h6').1 y (by rw [hst] at hySL; exact hySL)
      · exact h45 (by omega) _ y hySL
    have hz : zOf L y = true := lb_zOf hp (hm.2.1 st rfl)
    have hwy : Iface.warp L y < 8 := hySL.2.1
    have hTy : Thread.tileMap p L (Iface.cta L y) = some t := by
      show Thread.tileMap p L (y / L.block) = _; rw [← hcy]; exact hT
    have hsf : sfOf L y = st := by
      apply Fin.ext; show Iface.softStage L y % 2 = _
      have := hySL.2.2.2; unfold Iface.softStage at this ⊢; omega
    -- the exit is the second pass's
    have hjx : jx < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
    have hnu : ∀ f, (⟨pc, .exit⟩ : Event).kind ≠ .ub f := fun f h => by cases h
    obtain ⟨dy, hσy⟩ := soft_state hp hX ht hwy hex hnu (by simp)
    obtain ⟨hEy, -⟩ := ev_at hp hX hy hex hnu hσy
    have hsy : ∃ l, dy.site = .exit l := by
      rcases dy with ⟨site, v, k, acc⟩
      cases site <;> simp [Softmax.Control.Ev, Softmax.pollOff, Softmax.arrOff, Softmax.rdOrUb,
        Softmax.tcLdOrUb] at hEy
      simp_all
    obtain ⟨l, hl⟩ := hsy
    cases l
    · exact (exit_late hp hX hS (hrb y hy) hy hwy hjx hσy hTy hl).elim
    have hC2 := lb_late_C hp hX hS (hrb y hy) hy hwy hTy hjx.le hσy (by rw [hl]; rfl)
    have hbr : biasRounds p L y t ≤ t.n - 1 := by unfold biasRounds; omega
    have hlow := (lb_soft_low hp hX ht hS (hrb y hy) hy hwy hTy (k := jx)
      (u := biasRounds p L y t) le_rfl
      (by omega)).2 hz
    have hm2 := V5.Core.countP_take_mono (arrivesOn (Softmax.bl L y 336)) (X.tr y)
      (show jx ≤ (X.tr y).length by omega)
    have hEl : (ctOf L X y (X.tr y).length).E = Iface.arrs L X y (X.tr y).length
        (.biasEmpty st) := by rw [ct_E hwy, hsf]
    unfold Iface.Mb.produced Iface.Mb.arrUses
    simp only [Iface.Mb.copiesPerArrive, ↓reduceIte]
    simp only [ctOf, ctL] at hlow hm2 hEl
    omega

private theorem lb_sig6 {s : Loader.Site} {tg : Fin 7} {σ : Nat}
    (h : TraceLoader.ph s = .grp tg σ) : σ ≤ 6 := by
  cases s <;> simp only [TraceLoader.ph] at h <;> (try split_ifs at h) <;>
    (try (simp only [TraceLoader.blkPh] at h; split at h <;> cases h)) <;>
    simp only [TraceLoader.Ph.grp.injEq, reduceCtorEq] at h <;> omega

/-- **Warp 14's Bias-empty polls** of a stage are at most one more than the stage's Bias rounds,
at every state past its scan (a drain with packets). -/
theorem lb_FP_le {W : Bool} {s : Loader.Site} {j A R : Nat} {t6 : Bool} {t : Iface.Tile}
    {c g : Nat} {st : Fin 2} (hPh : LdBiasPh p L c t (TraceLoader.ph s) j R t6)
    (hs : TraceLoader.ph s ≠ .sched) (hA : ∀ i, TraceLoader.ph s = .drain i → A ≠ 0)
    (hg : lb_SL L c st.val g) :
    TraceLoader.FP (TraceLoader.snap false W s j A R t6) (.biasEmpty st) ≤
      1 + biasRounds p L g t := by
  have h6 := fun tg σ (h : TraceLoader.ph s = .grp tg σ) => lb_sig6 h
  simp only [TraceLoader.FP, TraceLoader.snap]
  generalize TraceLoader.ph s = φ at *
  rcases TraceCorr.fin2 st with rfl | rfl <;>
  cases φ with
  | sched => exact absurd rfl hs
  | primeK | primeV =>
    simp [TraceLoader.prog, TraceLoader.pollsOf]
  | warmK | warmV =>
    have := hPh.2 _ g hg
    simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf]; omega
  | steady =>
    obtain ⟨h1, h0⟩ := hPh
    first
      | (have := h1 g hg
         simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf]; omega)
      | (obtain ⟨hb, ht6, -⟩ := h0 g hg
         cases t6 <;> simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf] at ht6 ⊢
           <;> omega)
  | late =>
    obtain ⟨h1, h0⟩ := hPh
    first
      | (have := h1 g hg
         simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf]; omega)
      | (have := h0 g hg
         cases t6 <;> simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf] at this ⊢
           <;> omega)
  | drain i =>
    have hA' := hA i rfl
    obtain ⟨h1, h0⟩ := hPh
    first
      | (have := h1 g hg
         simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf, hA']; omega)
      | (have := h0 g hg
         cases t6 <;> simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf, hA']
           at this ⊢ <;> omega)
  | grp tg σ =>
    have hσ := h6 tg σ rfl
    obtain ⟨hj, h45, h66⟩ := hPh
    have h4 : tg.val = 4 → R + 1 ≤ biasRounds p L g t := fun h => h45 (.inl h) _ g hg
    have h5 : tg.val = 5 → R + 1 ≤ biasRounds p L g t := fun h => h45 (.inr h) _ g hg
    first
      | have h6a : tg.val = 6 → R + 1 ≤ biasRounds p L g t := fun h => (h66 h).1 g hg
      | have h6a : tg.val = 6 → biasRounds p L g t = R := fun h => (h66 h).2 g hg
    clear h45 h66
    fin_cases tg
    all_goals (try have h6' := h6a rfl)
    all_goals (try have h4' := h4 rfl)
    all_goals (try have h5' := h5 rfl)
    all_goals clear h4 h5 h6a
    all_goals simp [TraceLoader.prog, TraceLoader.late4, TraceLoader.pollsOf]
    all_goals omega

/-- **Warp 14's Bias-full arrivals are capped by the tile's Bias rounds** (`LdBiasTotal`) from
the Bias loader-scan premises: each arrival follows a Bias-empty poll of its stage
(`TraceLoader.EvCls`), and those are at most one more than the stage's Bias rounds. -/
theorem ldBiasTotal_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) (H3 : LdScanPrem3 p L X) : LdBiasTotal p L X := by
  intro g y hg hsoft hy hw hcy
  set st : Fin 2 := ⟨Iface.softStage L g % 2, Nat.mod_lt _ (by decide)⟩ with hst
  by_cases h0 : Iface.arrs L X y (X.tr y).length (.biasFull st) = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨i, e, hi, he, hfe, hci⟩ := V5.Core.exists_nthEv (X := X) (g := y)
    (p := arrivesOn ((Iface.Mb.biasFull st).loc L (Iface.cta L y))) (k := (X.tr y).length)
    (n := Iface.arrs L X y (X.tr y).length (.biasFull st) - 1) (by
      simp only [Iface.arrs, arrivals, Iface.pre] at h0 ⊢; omega)
  have hk : ∃ tx cc rel sc, e.kind =
      .arrive ((Iface.Mb.biasFull st).loc L (Iface.cta L y)) tx cc rel sc := by
    obtain ⟨pc, kd⟩ := e
    cases kd <;> simp [arrivesOn, sourceArrive] at hfe
    exact ⟨_, _, _, _, by rw [hfe]⟩
  obtain ⟨tx, cc, rel, sc, hk⟩ := hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hnub : ∀ j < i, ∀ e', X.get (y, j) = some e' → ∀ f, e'.kind ≠ .ub f :=
    fun j hj e' he' => Thread.not_last hX he' (by omega)
  obtain ⟨σ, hσ⟩ := Thread.followed hp hX ht he hub
  rcases σ with s0 | ⟨r, dd⟩
  · exfalso
    have hE := Thread.start_ev hp hX he hub hσ
    have hx := Thread.inl_exit (R := Thread.roleCtl p L) hσ
    obtain ⟨site, x1, x2, x3⟩ := s0
    cases site with
    | sh jj =>
      rcases jj with ⟨_ | _ | _ | jj, hjj⟩ <;>
        first | (obtain ⟨r', ok', h⟩ := hE; rw [hk] at h; cases h) | omega
    | elect jj => rcases hE with ⟨inst, ld, -, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
    | init n => rcases hE with ⟨l, c, h⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
    | fence => have h : e.kind = .fenceMbarInit := hE; rw [hk] at h; cases h
    | bar => have h : e.kind = .bar 0 none .sync := hE; rw [hk] at h; cases h
    | enter r => simp [Thread.exit] at hx
  have hr := Thread.no_stub hp hX hy hσ
  have hw' : Thread.warp L y = 14 := hw
  rw [hw'] at hr
  subst hr
  obtain ⟨j, A, R, t6, hW, hC, hEB, -⟩ := TraceLoader.led_le hp hX hy hσ hi.le hnub
  obtain ⟨t0, ins, o, hat, hinv, hc', hf⟩ := Thread.fires hp hX he hub hσ
  have hE := Loader.shape hp hinv hat hc' hf
  rcases dd with ⟨s, v, kk⟩
  have hcl := TraceLoader.cls hp s v kk e j A R t6 hW hC hEB hE hub (by
    show Iface.warp L y = Loader.wOf false; exact hw)
  unfold TraceLoader.EvCls at hcl
  rw [hk] at hcl
  rcases hcl with h | ⟨_, _, _, h, -⟩ | ⟨c, h, -, -, -, hlt⟩ | ⟨_, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, h, -⟩
  · simp [TraceLoader.QuietK] at h
  · cases h
  · simp only [Kind.arrive.injEq] at h
    obtain rfl := (TraceLoader.Mb.loc_inj).mp h.1.symm
    have hpl := (hC.1 (.biasEmpty st)).1
    simp only [TraceLoader.partner] at hlt
    rw [hpl] at hlt
    have hci' : Iface.arrs L X y i (.biasFull st) =
        Iface.arrs L X y (X.tr y).length (.biasFull st) - 1 := hci
    by_cases hsch : TraceLoader.ph s = .sched
    · exfalso
      simp only [TraceLoader.FP, TraceLoader.snap, hsch, TraceLoader.prog] at hlt
      rcases TraceCorr.fin2 st with h' | h' <;> simp [h', TraceLoader.pollsOf] at hlt
    by_cases hdr : ∃ i', TraceLoader.ph s = .drain i' ∧ A = 0
    · exfalso
      obtain ⟨i', hi', hA0⟩ := hdr
      simp only [TraceLoader.FP, TraceLoader.snap, hi', TraceLoader.prog, hA0] at hlt
      rcases TraceCorr.fin2 st with h' | h' <;> simp [h', TraceLoader.pollsOf] at hlt
    have hA : ∀ i', TraceLoader.ph s = .drain i' → A ≠ 0 := fun i' h' hA => hdr ⟨i', h', hA⟩
    have hpk := H3.pick hy hw hi.le hnub hσ hW hC hsch hA
    obtain ⟨t, hT⟩ := (picks_iff hp (by
      have hth : y < L.grid * L.block := hy
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth))).1 hpk
    have hPh := H3.ph hy hw hi.le hnub hσ hW hC hT
    have hgSL : lb_SL L (y / L.block) st.val g := by
      refine ⟨hg, hsoft, hcy.symm, ?_⟩
      have h8 : Iface.warp L g < 8 := hsoft
      have h2 : Iface.softStage L g < 2 := by unfold Iface.softStage; omega
      rw [hst]
      show Iface.softStage L g = Iface.softStage L g % 2
      omega
    have hFP := lb_FP_le (W := TraceLoader.Won L X y) hPh hsch hA hgSL
    have hcap : biasCap p L g = 1 + biasRounds p L g t := by
      have : Thread.tileMap p L (Iface.cta L g) = some t := by
        show Thread.tileMap p L (g / L.block) = _; rw [← show y / L.block = g / L.block from hcy]
        exact hT
      simp [biasCap, this]
    rw [hcap]
    omega
  · cases h
  · cases h
  · cases h

/-- **The lag of Bias-full stage `st`** from the loader-scan premises. -/
theorem lag_biasFull (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H : LdScanPrem p L X)
    (H3 : LdScanPrem3 p L X) (st : Fin 2) :
    ∃ τ total, Iface.MbarLag L (timed p L) X (.biasFull st) τ total :=
  ⟨_, _, mbarLag_pairs hp hX ht (lb_pairs_biasFull hp hX ht hS hrb H H3 st)⟩

/-- **The lag of Bias-empty stage `st`** from the loader-scan premises. -/
theorem lag_biasEmpty (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H3 : LdScanPrem3 p L X)
    (st : Fin 2) : ∃ τ total, Iface.MbarLag L (timed p L) X (.biasEmpty st) τ total :=
  ⟨_, _, mbarLag_pairs hp hX ht (lb_pairs_biasEmpty hp hX ht hS hrb H3 st)⟩

/-- **The loader-side lags** (`LdLags`) from the loader-scan premises. -/
theorem ldLags_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hSm : TraceScanMma.MmaSched p L S) (hS : SoftSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k) (H : LdScanPrem p L X)
    (H2 : LdScanPrem2 p L X) (H3 : LdScanPrem3 p L X) : LdLags p L X :=
  ldLags hp hX ht hSm hrb H H2 (lag_biasFull hp hX ht hS hrb H H3)
    (lag_biasEmpty hp hX ht hS hrb H3)

end BiasLags

end BiasAll

end
end PTX.Kernels.TmlFa4Fwd.Proof.Agree

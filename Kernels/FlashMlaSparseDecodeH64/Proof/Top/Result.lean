-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Prog.Core
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Operands
import Lemmas.Hw.Tcgen05.AccumulateStored
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Scores
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Inputs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidCore
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
import Lemmas.Arith.Real.BlockSums
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Lemmas.Hw.Tcgen05.TcFence
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
import Lemmas.Exec.Order.OrderWaits
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
public import Lemmas.Kernel.Goals
public import Lemmas.Kernel.Memory
public import Lemmas.Hw.Tcgen05.MemFloat
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Lemmas.Kernel.Correct
public import Lemmas.Exec.Order.OrderBaseCausality
import Lemmas.Hw.Tcgen05.ValuesByTcOrder
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.Reads
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Rows
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Export.All
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Lemmas.V5.Kernel.Descent

section

public section

/-! # What the value chains of the Tensor Memory need, in one place

The facts the PV chain and the loads' sources are proved from (`pv_chain`, `ld_source`): the rows,
the single MMA lane, the orders and the Tensor Memory facts, the mbarrier facts, and `hold`: the
words an accumulator source holds are numbers (`result_float`, the rescale stores' words). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The environment of the value chains** of an execution. -/
structure PvEnv (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  hT : TmemRows P L X
  hO : MmaOne L X
  hPS : TmRace.PvStoreOrder L X
  hG : SyncGuarded L kernel X
  ht : Tmem.One.Tmem1Facts L X 0
  hMb : MbarRows P L X
  hI : InitRows L X
  hB : Bar0Rows L X
  hN : DequantInputs L X
  hBr : BarRows P L X
  hmd : Tmem.AccessCp.AsyncDoneDealloc L X
  hE : MmaElements X
  hS : RescaleStep L X
  hold : ∀ i src old cell, Relation.TransGen (TcMma.TcStep L X) src i →
    ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
      TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r

/-- **The environment of the value chains** (valid rows). -/
theorem pvEnv (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    PvEnv P L mem0 X := by
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hO : MmaOne L X := mmaOne hp hX hFw
  have env := Safe.tmEnv hp hIn hR hX hFw hnu
  have hPS := Safe.pvStore hp hIn hX hFw
  have hG := Safe.guarded hp hIn hX hFw
  have ht := Safe.tmemOne hp hIn hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  have hBr := hIn.bar hp X hX hFw
  have hTV := TmRace.tmem_values hp hX hFw hT hO hPS hG ht env.hmd hMb hI hB hN hBr env.hE
    env.hS
  refine ⟨hT, hO, hPS, hG, ht, hMb, hI, hB, hN, hBr, env.hmd, env.hE, env.hS, ?_⟩
  intro i src old cell _ hh
  rcases hh with ⟨hds, hres⟩ | hst
  · obtain ⟨d, s, ac, mk, pc', hsrc⟩ := hres.mmaIssue
    exact TmRace.result_float hp hX hT hO hG env.hE
      (fun w e hw cell old hst => (hTV w e hw).2 cell old hst) hsrc hds hres
  · obtain ⟨a', vals', sh', j', ⟨pc', hsrc⟩, -⟩ := id hst
    obtain ⟨r, -, hr⟩ := (hTV src _ hsrc).2 cell old hst
    exact ⟨r, hr⟩

/-- **A load register whose source is a done PV MMA reads the end of its chain.** -/
theorem ld_word_pv (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (E : PvEnv P L mem0 X) {h k a j kk i : Nat} {vals : List Value} {src : EvId}
    {sx : TcMma.OperandSpec} {mask : List Nat}
    (hld : X.TLd (h, k) a vals .s32x32b)
    (hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j))
    (hs : TcMma.ReadSource L X .ld src (h, k) (tcDataCell L h .s32x32b a j))
    (hsrc : src = (mmaLane L X (h / L.block), i)) (hk8 : kk < 8)
    (hget : X.get src = some ⟨TmemRow.pvPc kk, .tc (.mma (128 * (kk % 2)) sx true mask)⟩)
    (hdone : X.async.mmaDone src = true)
    (hmc : X.MmaCell src (tcDataCell L h .s32x32b a j)) :
    ∃ x : ℝ, vals[j]? = some (.float .f32 x) ∧
      TmRace.PvChain L X (mmaLane L X (h / L.block)) i kk (tcDataCell L h .s32x32b a j)
        (.float .f32 x) := by
  subst hsrc
  have hTV := TmRace.tmem_values hp hX hFw E.hT E.hO E.hPS E.hG E.ht E.hmd E.hMb E.hI E.hB
    E.hN E.hBr E.hE E.hS
  obtain ⟨d, s, acc, mk, row, col, hi, hpos⟩ := id hmc
  obtain ⟨rr, hres⟩ := (hTV (mmaLane L X (h / L.block), i) _ hget).1 d s acc mk row col _ hi hdone
    hpos
  obtain ⟨word, hwd, hcont⟩ := TcMma.load_word hX.tcRead.1 hld hlc hs (.inl hres)
  have hch := TmRace.pv_chain hp hX hFw E.hMb E.hI E.hB E.hT E.hO E.hPS E.hG E.ht E.hmd
    (mmaLane L X (h / L.block), i) (fun j _ => E.hE j)
    (fun i' src old cell _ hdep hh => E.hold i' src old cell hdep hh)
    (kk / 2) kk rfl hk8 hget (fun _ => rfl) hdone hres (Or.inl rfl)
  rcases hcont with ⟨-, rfl⟩ | ⟨h2, -⟩
  · exact ⟨rr, hwd, hch⟩
  · simp [Value.bytes, FloatFmt.bytes] at h2

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # One block of the accumulator recursion

The chain of PV MMA `6 + p` of block `d` at the cell of lane `g` is its base plus the four slices'
products (`PvChain`). The base of block `d` is zero for the first block; for a later one it is the
chain of block `d - 1` at the cell times `2 ^ (M d - M (d + 1))`, `M n` the maximum lane `g` carries
after `n` blocks: through the rescale store of block `d` (its words are the previous chain ends
times the factor, `rst_store_words`) or, if the block did not rescale, through the MMA itself (the
vote is false, so the maximum is kept: `pv0_mma_noarm`, `w0_max_novote`). -/

/-! # The first PV MMA of a done chain is done

A done PV MMA `k` of a block reads its accumulator from PV MMA `k - 2` (`acc_source_pv`), which is
done (`acc_mma_done`); so the first MMA of the block (`k % 2`) is done (`pv_first_done`). Two PV
MMAs of the lane with the same issue count are the same event (`pv_issue_eq`). -/

/-! # The words a rescale store of warpgroup 0 writes

The two events before chunk `c`'s rescale store `y` of block `r ≥ 1` are its load and the load's
wait: the load has the store's counts of `qkDone` polls and `soReady` arrivals, so it is block
`r`'s load, and each of its 64 registers is the end of the PV chain of block `r - 1` at the cell
(`rs_ld_word`). So the words the store writes are those numbers times the block's factor
`s = 2 ^ (m - m')` (`w0_rst_vals`): `rst_store_words`. -/

/-! # The words a rescale load of warpgroup 0 reads

A register `j` of chunk `c`'s rescale load of block `r ≥ 1` holds the single-precision number
that PV MMA `6 + p` of block `r - 1` (`p = (64 c + j) / 128`) leaves at the cell of its lane and
column `64 c + j` (`ld_pin_rs`, `ld_word_pv`): the end of that block's PV chain. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A rescale load's word is the end of the previous block's PV chain** (valid rows). -/
theorem rs_ld_word (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {h k a j r : Nat} {c : Fin 4} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) (h1r : 1 ≤ r)
    (hr : ∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
        ((X.tr h).take k) = ringUses 2 b.val r) :
    ∃ (i : Nat) (x : ℝ), vals[j]? = some (.float .f32 x) ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) =
        24 * (r - 1) + 16 + (6 + (a + j) / 128) ∧
      X.async.mmaDone (mmaLane L X (h / L.block), i) = true ∧
      TmRace.PvChain L X (mmaLane L X (h / L.block)) i (6 + (a + j) / 128)
        (tcDataCell L h .s32x32b a j) (.float .f32 x) := by
  have E := pvEnv hp hIn hR hX hFw hnu
  have hld : X.TLd (h, k) a vals sh := ⟨_, he⟩
  obtain ⟨hat, hsh, ha', -⟩ := TmRace.ld_class hp hX hFw he
  subst hsh
  obtain ⟨hca, -⟩ := wg0_rld_addr hp hX hFw hat.1 he
  have hlen := ldLen hp hX he rfl
  have hc4 := c.isLt
  have hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j) :=
    ⟨a, vals, .s32x32b, hld, hj, rfl⟩
  obtain ⟨src, hs⟩ := TmRace.ld_source hp hX hFw E.hMb E.hI E.hB E.hN E.hBr E.hPS E.hG E.ht
    hlc (TmRace.ld_write hp hX hFw E.hMb E.hI E.hB E.hN hld hj rfl)
  obtain ⟨i, sx, mask, hsrc, hget, hiss, hdone, hmc⟩ :=
    TmRace.ld_pin_rs hp hX hFw E.hMb E.hI E.hB E.hG he hj rfl h1r hr hs
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha' (j := j)
  rw [hcol] at hget hiss
  have hk6 : (6 + (a + j) / 128) % 2 = (a + j) / 128 := by omega
  obtain ⟨x, hx, hch⟩ := ld_word_pv hp hX hFw E (kk := 6 + (a + j) / 128) hld hlc hs hsrc
    (by omega) (by rw [hk6]; exact hget) hdone hmc
  exact ⟨i, x, hx, hiss, hsrc ▸ hdone, hch⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A rescale store's words are the previous block's chain ends times the factor** (valid
rows). -/
theorem rst_store_words (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {g k a r : Nat} {c : Fin 4} {vals : List Value} {sh : TcShape}
    (hw : warp L g < 4) (hv0 : W0Trace P X g)
    (he : X.get (g, k) = some ⟨[814, 915, 1016, 1117].getD c.val 0, .tc (.st a vals sh)⟩)
    (h1r : 1 ≤ r)
    (hr : ∀ b : Fin 2, okPolls (mbarLoc L (g / L.block) (.qkDone b)) ((X.tr g).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (g / L.block) (.soReady b))
        ((X.tr g).take k) = ringUses 2 b.val r) :
    ∃ (x : Nat → ℝ) (s : ℝ),
      s = (2 : ℝ) ^ ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 -
        w0Max P.scale (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1
          (w0Words (w0Fin ((X.tr g).take k)).2)) ∧
      vals.length = 64 ∧
      (∀ i < 64, vals[i]? = some (.float .f32 (x i * s))) ∧
      ∀ i < 64, ∃ i',
        mmaIssues ((X.tr (mmaLane L X (g / L.block))).take i') =
          24 * (r - 1) + 16 + (6 + (64 * c.val + i) / 128) ∧
        X.async.mmaDone (mmaLane L X (g / L.block), i') = true ∧
        TmRace.PvChain L X (mmaLane L X (g / L.block)) i' (6 + (64 * c.val + i) / 128)
        (tcDataCell L g .s32x32b (64 * c.val) i) (.float .f32 (x i)) := by
  obtain ⟨j, f0, f1, a0, vals0, sh0, hk2, hf0, hpc0, hk0, hf1, hpc1⟩ :=
    Wg0.w0_rst_prev hp hX hFw hw (hv0.take k) he (noUb_kind hnu he) rfl
  obtain ⟨j', f0', a0', vals0', sh0', hk2', hf0', hk0', hlen0, himp⟩ :=
    w0_rst_vals hp hX hFw hw (hv0.take k) he rfl rfl
  have hjj : j = j' := by omega
  subst hjj
  rw [hf0] at hf0'
  obtain rfl := Option.some.inj hf0'
  rw [hk0] at hk0'
  simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk0'
  obtain ⟨rfl, rfl, rfl⟩ := hk0'
  obtain ⟨pc0, kd0⟩ := f0
  obtain ⟨pc1, kd1⟩ := f1
  simp only at hpc0 hk0 hpc1
  subst hk0
  have hkd1 : kd1 = .tc .waitLd := wg0_rldw_kind hp hX hFw hw (c := c) (hpc1 ▸ hf1)
    ((noUbWg0_of_noUb L hnu).kind hw hf1)
  subst hkd1
  have hf0'' : X.get (g, j) = some ⟨[716, 817, 918, 1019].getD c.val 0,
      .tc (.ld a0 vals0 sh0)⟩ := by rw [hf0, hpc0]
  have hlt : j + 2 = k := hk2.symm
  have htake : (X.tr g).take k = (X.tr g).take j ++ [⟨pc0, .tc (.ld a0 vals0 sh0)⟩,
      ⟨pc1, .tc .waitLd⟩] := by
    have h0 : (X.tr g)[j]? = some ⟨pc0, .tc (.ld a0 vals0 sh0)⟩ := hf0
    have h1 : (X.tr g)[j + 1]? = some ⟨pc1, .tc .waitLd⟩ := hf1
    rw [← hlt, show j + 2 = (j + 1) + 1 from rfl, List.take_add_one, List.take_add_one]
    simp [h0, h1]
  have hr' : ∀ b : Fin 2, okPolls (mbarLoc L (g / L.block) (.qkDone b)) ((X.tr g).take j) =
      ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (g / L.block) (.soReady b))
        ((X.tr g).take j) = ringUses 2 b.val r := by
    intro b
    have h := hr b
    rw [htake] at h
    simpa [okPolls, arrivals, List.countP_append, okPoll, sourceWaitSuccess, arrivesOn,
      sourceArrive] using h
  obtain ⟨hca, -⟩ := wg0_rld_addr hp hX hFw hw hf0''
  subst hca
  have hl64 : vals0.length = 64 := hlen0
  have hwords : ∀ i, ∃ x : ℝ, i < 64 → vals0[i]? = some (.float .f32 x) ∧
      ∃ i', mmaIssues ((X.tr (mmaLane L X (g / L.block))).take i') =
          24 * (r - 1) + 16 + (6 + (64 * c.val + i) / 128) ∧
        X.async.mmaDone (mmaLane L X (g / L.block), i') = true ∧
        TmRace.PvChain L X (mmaLane L X (g / L.block)) i' (6 + (64 * c.val + i) / 128)
        (tcDataCell L g .s32x32b (64 * c.val) i) (.float .f32 x) := by
    intro i
    by_cases hi : i < 64
    · obtain ⟨i', x, hx, hiss, hdn, hch⟩ :=
        rs_ld_word hp hIn hR hX hFw hnu hf0'' (j := i) (by omega) h1r hr'
      exact ⟨x, fun _ => ⟨hx, i', hiss, hdn, hch⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hwords
  obtain ⟨y, s, hs, hyo, hvl, hvals⟩ := himp (fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨x i, ?_⟩
    have := (hx i (by omega)).1
    rw [List.getElem?_eq_getElem hi] at this
    rw [Option.some.inj this]
    exact okF_float _)
  refine ⟨x, s, hs, hvl, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := hvals i (by omega)
    have h2 := (hyo i (by omega)).2
    have h3 := (hx i hi).1
    rw [List.getElem?_eq_getElem (by omega)] at h3
    rw [Option.some.inj h3] at h2
    simp only [valFloat] at h2
    have h4 : y i = x i := by
      have := Except.ok.inj h2
      exact this.symm
    rw [List.getElem?_eq_getElem (by omega), h1, h4]
  · exact ⟨(hx i hi).2.choose, (hx i hi).2.choose_spec⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

theorem pvPc_range {k : Nat} (hk : k < 8) : 1853 ≤ TmemRow.pvPc k ∧ TmemRow.pvPc k ≤ 2160 := by
  simp only [TmemRow.pvPc]
  split <;> omega

theorem pvPc_inj_f {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

/-- **Two PV MMAs of one lane with the same issue count are one event.** -/
theorem pv_issue_eq {X : Execution} {g j j' k k' : Nat} {a b : TcMma.OperandSpec} {c d : Bool}
    {mk mk' : List Nat} {x y : Nat}
    (hj : X.get (g, j) = some ⟨TmemRow.pvPc k, .tc (.mma x a c mk)⟩) (hk : k < 8)
    (hj' : X.get (g, j') = some ⟨TmemRow.pvPc k', .tc (.mma y b d mk')⟩) (hk' : k' < 8)
    (hiss : mmaIssues ((X.tr g).take j) = mmaIssues ((X.tr g).take j')) : j = j' := by
  rcases lt_trichotomy j j' with h | h | h
  · have := mmaIssues_lt hj (pvPc_range hk) h
    omega
  · exact h
  · have := mmaIssues_lt hj' (pvPc_range hk') h
    omega

/-- **The first MMA of the block of a done PV MMA is done.** -/
theorem pv_first_done (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (E : PvEnv P L mem0 X) {g : Nat} :
    ∀ n k, k / 2 = n → k < 8 → ∀ {i : Nat} {s : TcMma.OperandSpec} {acc : Bool}
      {mask : List Nat} {cell : TcMma.Cell},
      X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * (k % 2)) s acc mask)⟩ →
      X.async.mmaDone (g, i) = true → (2 ≤ k → X.MmaReadCell (g, i) cell) →
      ∃ j0 s0 a0 m0, X.get (g, j0) =
          some ⟨TmemRow.pvPc (k % 2), .tc (.mma (128 * (k % 2)) s0 a0 m0)⟩ ∧
        mmaIssues ((X.tr g).take j0) + (k - k % 2) = mmaIssues ((X.tr g).take i) ∧
        X.async.mmaDone (g, j0) = true := by
  intro n
  induction n with
  | zero =>
    intro k hkn hk i s acc mask cell he hd _
    have : k % 2 = k := by omega
    exact ⟨i, s, acc, mask, by simpa only [this] using he, by omega, hd⟩
  | succ n ih =>
    intro k hkn hk i s acc mask cell he hd hrd0
    have hk2 : 2 ≤ k := by omega
    have hacc : acc = true := by
      obtain ⟨k1, -, -, -, -, hon, -⟩ := TmRace.pv_pc E.hT hX he (by omega)
      obtain ⟨d1, k1', h1, h2, h3, h4, hiff, -⟩ := mma_pvAt hp hX hFw he hon.1 (by omega)
      obtain rfl := pvPc_inj_f h2
      exact hiff.mpr (Or.inl hk2)
    subst hacc
    have hrd := hrd0 hk2
    obtain ⟨j, hji, ⟨s2, a2, m2, hj⟩, ⟨r, hr1, hr2⟩, hmc, hsrc⟩ :=
      TmRace.acc_source_pv hp hX hFw E.hMb E.hI E.hB E.hT E.hO E.hPS E.hG E.ht E.hmd he hk2 hk hrd
    have hdj := TmRace.acc_mma_done hp hX E.hT E.hO E.hG hd hrd hsrc hmc
    obtain ⟨d, s3, a3, mk3, row, col, hi, hpos⟩ := id hmc
    have hmod : (k - 2) % 2 = k % 2 := by omega
    have hj' : X.get (g, j) =
        some ⟨TmemRow.pvPc (k - 2), .tc (.mma (128 * ((k - 2) % 2)) s2 a2 m2)⟩ := by
      rw [hmod]; exact hj
    have hrd' : 2 ≤ k - 2 → X.MmaReadCell (g, j) cell := by
      intro h2
      obtain ⟨k1, -, -, -, -, hon, -⟩ := TmRace.pv_pc E.hT hX hj' (by omega)
      obtain ⟨d1, k1', h1, h3, h5, h4, hiff, -⟩ := mma_pvAt hp hX hFw hj' hon.1 (by omega)
      obtain rfl := pvPc_inj_f h3
      have ha2 : a2 = true := hiff.mpr (Or.inl h2)
      subst ha2
      obtain ⟨pcx, hx⟩ := id hi
      rw [hj] at hx
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hx
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hx
      exact ⟨_, _, _, row, col, hi, TcMma.writeCell_resultCell hpos⟩
    obtain ⟨j0, s0, a0, m0, h0, hi0, hd0⟩ := ih (k - 2) (by omega) (by omega) hj' hdj hrd'
    refine ⟨j0, s0, a0, m0, by rw [← hmod]; exact h0, ?_, hd0⟩
    rw [hmod] at hi0
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The maximum lane `g` carries after `n` blocks. -/
@[expose]
noncomputable def carryM (P : Params) (X : Execution) (g n : Nat) : ℝ :=
  (w0Carry P.scale ((w0Fin (X.tr g)).1.take n)).1

private theorem pvPc_inj_r {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

/-- **The base of the chain of block `d`** (valid rows): the chain of PV MMA `6 + p` of block `d`
at the cell `(64 c, jj)` of lane `g` is its base plus the four slices' terms, the base being `0`
(`d = 0`) or the chain of block `d - 1` at the cell times `2 ^ (M d - M (d + 1))`. -/
theorem pv_rec (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {g d c jj p i0 K : Nat} {x : ℝ}
    (hw : warp L g < 4) (hv0 : W0Trace P X g)
    (hKn : (w0Fin ((X.tr g).take K)).1.length = blocksOf P L (g / L.block))
    (hd : d < blocksOf P L (g / L.block)) (hc : c < 4) (hjj : jj < 64)
    (hp2 : p = (64 * c + jj) / 128)
    (hch : TmRace.PvChain L X (mmaLane L X (g / L.block)) i0 (6 + p)
      (tcDataCell L g .s32x32b (64 * c) jj) (.float .f32 x))
    (hiss : mmaIssues ((X.tr (mmaLane L X (g / L.block))).take i0) = 24 * d + 16 + (6 + p))
    (hdone : X.async.mmaDone (mmaLane L X (g / L.block), i0) = true) :
    ∃ (j : Nat → Nat) (a : Nat → ℝ) (base : ℝ),
      (∀ m ≤ 3, TmRace.PvTerm X (mmaLane L X (g / L.block)) (j m) (p + 2 * m)
        (tcDataCell L g .s32x32b (64 * c) jj) (a m)) ∧
      (∀ m ≤ 3, mmaIssues ((X.tr (mmaLane L X (g / L.block))).take (j m)) =
        24 * d + 16 + (p + 2 * m)) ∧
      x = base + ∑ m ∈ Finset.range 4, a m ∧
      ((d = 0 ∧ base = 0) ∨ (1 ≤ d ∧ ∃ i' x',
        mmaIssues ((X.tr (mmaLane L X (g / L.block))).take i') = 24 * (d - 1) + 16 + (6 + p) ∧
        X.async.mmaDone (mmaLane L X (g / L.block), i') = true ∧
        TmRace.PvChain L X (mmaLane L X (g / L.block)) i' (6 + p)
          (tcDataCell L g .s32x32b (64 * c) jj) (.float .f32 x') ∧
        base = (2 : ℝ) ^ (carryM P X g d - carryM P X g (d + 1)) * x')) := by
  have E := pvEnv hp hIn hR hX hFw hnu
  obtain ⟨hcta, hlane, hcol⟩ := stCell hp hw hc (j := jj)
  have hp2' : p < 2 := by omega
  obtain ⟨j, a, base, hj3, hbase, hterms, hmono, ⟨r, hr⟩, hv⟩ := hch
  have hk2 : (6 + p) % 2 = p := by omega
  have hk3 : (6 + p) / 2 = 3 := by omega
  simp only [hk2, hk3] at hj3 hbase hterms hr hv
  have hrd : d = r := by
    have := hr 3 le_rfl
    rw [hj3, hiss] at this
    omega
  subst hrd
  have hx : x = base + ∑ m ∈ Finset.range 4, a m := by
    have := Value.float.inj hv
    simpa using this
  refine ⟨j, a, base, hterms, hr, hx, ?_⟩
  obtain ⟨s0, acc0, mask0, hget0, hcases⟩ := hbase
  have hRead : ∀ m ≤ 3, (2 ≤ p + 2 * m ∨ 1 ≤ d) →
      X.MmaReadCell (mmaLane L X (g / L.block), j m) (tcDataCell L g .s32x32b (64 * c) jj) := by
    intro m hm hcond
    obtain ⟨s, acc, ops, row, col, xs, ys, hget, hops, hpos, -⟩ := hterms m hm
    obtain ⟨k0, -, -, -, -, hon, -⟩ := TmRace.pv_pc E.hT hX hget (by omega)
    obtain ⟨d1, k1, -, h2, -, h4, hiff, -⟩ := mma_pvAt hp hX hFw hget hon.1 (by omega)
    obtain rfl := pvPc_inj_r h2
    have hd1 : d = d1 := by have := hr m hm; omega
    subst hd1
    have hacc : acc = true := hiff.mpr hcond
    subst hacc
    exact ⟨_, _, _, row, col, ⟨_, hget⟩, TcMma.writeCell_resultCell hpos⟩
  have hd1 : acc0 = true → 1 ≤ d := by
    intro hacc
    obtain ⟨k0, -, -, -, -, hon, -⟩ := TmRace.pv_pc E.hT hX hget0 (by omega)
    obtain ⟨d1, k1, -, h2, -, h4, hiff, -⟩ := mma_pvAt hp hX hFw hget0 hon.1 (by omega)
    obtain rfl := pvPc_inj_r h2
    have := hr 0 (by omega)
    have h5 := hiff.mp hacc
    omega
  rcases hcases with ⟨hacc0, hb0⟩ | ⟨hacc0, src, old, hsrc, hres, hvf⟩
  · left
    refine ⟨?_, hb0⟩
    by_contra hne
    obtain ⟨k0, -, -, -, -, hon, -⟩ := TmRace.pv_pc E.hT hX hget0 (by omega)
    obtain ⟨d1, k1, -, h2, -, h4, hiff, -⟩ := mma_pvAt hp hX hFw hget0 hon.1 (by omega)
    obtain rfl := pvPc_inj_r h2
    have := hr 0 (by omega)
    have h5 : acc0 = true := hiff.mpr (Or.inr (by omega))
    rw [hacc0] at h5
    cases h5
  · right
    subst hacc0
    have hd1' := hd1 rfl
    refine ⟨hd1', ?_⟩
    have hrd0 := hRead 0 (by omega) (Or.inr hd1')
    have hget0' : X.get (mmaLane L X (g / L.block), j 0) =
        some ⟨TmemRow.pvPc p, .tc (.mma (128 * p) s0 true mask0)⟩ := by
      simpa only [Nat.mod_eq_of_lt hp2'] using hget0
    obtain ⟨d', hd'1, hiss', hbr⟩ := TmRace.acc_source_pv0 hp hX hFw E.hMb E.hI E.hB E.hT E.hO
      E.hG hget0' hp2' hrd0 hsrc
    have hdd : d = d' := by have := hr 0 (by omega); omega
    subst hdd
    have hno := w0_noEarly hp hX hFw hnu hw
    have hKd : d < (w0Fin ((X.tr g).take K)).1.length := by rw [hKn]; exact hd
    rcases hbr with ⟨jS, sS, mS, hsrcEq, hgetS, hissS, hmcS⟩ |
      ⟨h, is, a0, c', vals, hsrcEq, hh1, hh2, hwh, hc4, hgetS, ha0, hlen, hcc, harr, hpoll⟩
    · -- the source is the MMA of the previous block
      subst hsrcEq
      have hresS : TcMma.Result L Assumptions.all X (mmaLane L X (g / L.block), jS)
          (tcDataCell L g .s32x32b (64 * c) jj) old := by
        rcases hres with h1 | ⟨a', vals', sh', j', ⟨pcs, hst⟩, -⟩
        · exact h1
        · cases TmRace.get_tc_inj hgetS hst
      obtain ⟨s3, acc3, ops3, row3, col3, xs3, ys3, hget3, hops3, hpos3, hx3⟩ :=
        hterms 3 le_rfl
      have e63 : p + 2 * 3 = 6 + p := by omega
      rw [hj3, e63] at hget3
      have hrdI : 2 ≤ 6 + p → X.MmaReadCell (mmaLane L X (g / L.block), i0)
          (tcDataCell L g .s32x32b (64 * c) jj) := fun _ => by
        have := hRead 3 le_rfl (Or.inl (by omega))
        rwa [hj3] at this
      obtain ⟨j0, s0', a0', m0', h0get, h0iss, h0done⟩ :=
        pv_first_done hp hX hFw E 3 (6 + p) (by omega) (by omega) hget3 hdone hrdI
      rw [hk2] at h0get
      have hj0 : j0 = j 0 := pv_issue_eq h0get (by omega) hget0 (by omega)
        (by have := hr 0 (by omega); omega)
      rw [hj0] at h0done
      have hdoneS := TmRace.acc_mma_done hp hX E.hT E.hO E.hG h0done hrd0 hsrc hmcS
      have hgetS' : X.get (mmaLane L X (g / L.block), jS) =
          some ⟨TmemRow.pvPc (6 + p), .tc (.mma (128 * ((6 + p) % 2)) sS true mS)⟩ := by
        rw [hk2]; exact hgetS
      have hchS := TmRace.pv_chain hp hX hFw E.hMb E.hI E.hB E.hT E.hO E.hPS E.hG E.ht E.hmd
        (mmaLane L X (g / L.block), jS) (fun j _ => E.hE j)
        (fun i' src old cell _ hdep hh => E.hold i' src old cell hdep hh)
        3 (6 + p) (by omega) (by omega) hgetS' (fun _ => rfl) hdoneS hresS (Or.inl rfl)
      obtain ⟨x', rfl⟩ : ∃ x', old = .float .f32 x' := by
        obtain ⟨_, _, _, _, _, _, _, _, hvS⟩ := hchS
        exact ⟨_, hvS⟩
      have hbx : base = x' := by
        simp only [valFloat] at hvf
        exact (Except.ok.inj hvf).symm
      obtain ⟨ia, l, tx, cnt, rel, sc, hia, hcl, harrb⟩ := w0_block_arrive hp hX hFw hnu hw
        (K := K) (t := d) (by rw [← w0Fin_length (hno K)]; exact hKd)
      obtain ⟨q, mm, a1, h18, hvote, hAr⟩ := TmRace.pv0_mma_noarm hp hX hFw E.hMb E.hI E.hB E.hT
        E.hG hnu hget0' hp2' hrd0 hd1' (by have := hr 0 (by omega); omega) hsrc hgetS hissS
        hcta.symm hlane.symm hw hia harrb
      have hlenv : (w0Fin ((X.tr g).take (ia - 18))).1.length = d := by
        rw [w0Fin_length (hno (ia - 18))]
        have e1 := w0Closed_arrs hp hX hFw hw (k := ia - 18) hnu
        have e2 := w0Closed_arrs hp hX hFw hw (k := ia) hnu
        unfold arrs2 at e1 e2
        have h0 := hAr (loc L g (.soReady 0))
        have h1 := hAr (loc L g (.soReady 1))
        omega
      have hnov := w0_max_novote hp hX hFw hnu hw hv0 hvote hlenv hKd
      refine ⟨jS, x', hissS, hdoneS, hchS, ?_⟩
      rw [hbx]
      unfold carryM
      rw [hnov]
      simp
    · -- the source is the rescale store of the block
      have hb : L.block = 384 := by have := hp.block; omega
      have hhg : g = h := (thread_eq (by rw [hb]; omega) (hh1.trans hcta)).symm
      subst hsrcEq
      subst hhg
      have hcc' : c = c' := by omega
      subst hcc'
      subst ha0
      rcases hres with hr1 | ⟨a', vals', sh', j', ⟨pcs, hst⟩, hvj, hcj⟩
      · obtain ⟨d2, s2, ac2, mk2, pc2, hs2⟩ := hr1.mmaIssue
        cases TmRace.get_tc_inj hgetS hs2
      have hinj := TmRace.get_tc_inj hgetS hst
      simp only [TcKind.st.injEq] at hinj
      obtain ⟨rfl, rfl, rfl⟩ := hinj
      have hcc2 := congrArg TcMma.Cell.column hcj
      rw [(stCell hp hw hc (j := j')).2.2, hcol] at hcc2
      have hjj' : jj = j' := by omega
      subst hjj'
      have hr' : ∀ b : Fin 2, okPolls (mbarLoc L (g / L.block) (.qkDone b)) ((X.tr g).take is) =
          ringUses 2 b.val (d + 1) ∧ arrivals (mbarLoc L (g / L.block) (.soReady b))
            ((X.tr g).take is) = ringUses 2 b.val d := fun b => ⟨hpoll b, harr b⟩
      obtain ⟨xs, sf, hsf, hvl, hvals, hchs⟩ := rst_store_words hp hIn hR hX hFw hnu hw hv0
        (c := ⟨c, hc⟩) hgetS hd1' hr'
      have hold : old = .float .f32 (xs jj * sf) := by
        have := (hvals jj hjj).symm.trans hvj
        exact (Option.some.inj this).symm
      have hbx : base = xs jj * sf := by
        rw [hold] at hvf
        simp only [valFloat] at hvf
        exact (Except.ok.inj hvf).symm
      have hpp : (64 * (⟨c, hc⟩ : Fin 4).val + jj) / 128 = p := by
        show (64 * c + jj) / 128 = p
        omega
      obtain ⟨i', hissc, hdonec, hchc⟩ := hchs jj hjj
      rw [hpp] at hissc hchc
      have hpcs : 579 ≤ [814, 915, 1016, 1117].getD c 0 ∧
          [814, 915, 1016, 1117].getD c 0 < 1122 := by
        interval_cases c <;> simp
      have hlenis : (w0Fin ((X.tr g).take is)).1.length = d := by
        rw [w0Fin_length (hno is)]
        have e1 := w0Closed_arrs hp hX hFw hw (k := is) hnu
        unfold arrs2 at e1
        have h0 := harr 0
        have h1 := harr 1
        unfold ringUses at h0 h1
        simp only [Fin.val_zero, Fin.val_one] at h0 h1
        have l0 : loc L g (.soReady 0) = mbarLoc L (g / L.block) (.soReady 0) := rfl
        have l1 : loc L g (.soReady 1) = mbarLoc L (g / L.block) (.soReady 1) := rfl
        rw [l0, l1, h0, h1] at e1
        omega
      obtain ⟨sB, hsB, hws, htk, hcs⟩ := w0_max_at hp hX hFw hnu hw hv0 hgetS hpcs hlenis
        (K := K) hKd
      rw [hcs, htk] at hsf
      refine ⟨i', xs jj, hissc, hdonec, hchc, ?_⟩
      rw [hbx, hsf]
      unfold carryM
      ring

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The chain of a block is the sum of the blocks' weighted values

By induction on the block `d`: the chain of PV MMA `6 + p` of block `d` at the cell of lane `g`,
times `2 ^ (M (d + 1))`, is the sum over the blocks `t ≤ d` and their 64 slots of weight times
value at the cell's feature (`pv_total`): the base step of `pv_rec` and the sum of the terms
(`pv_sum`). -/

/-! # One product of a PV MMA's chain is a weight times a value

The element `t` of the A row of a PV MMA of block `d` is the probability the lane of the cell's
pair stored for the slot `16 (k / 2) + t` (`pv_a_val`, `pword_val`: the weight times `2 ^ (-M)`),
the B element is the slot's value at the feature of the cell (`pv_b_slot`): their product is
`weight * slotValue * 2 ^ (-M)` (`pv_elem`; for an invalid slot the weight is zero). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The epilogue reads of the lanes of a pair**: each has a read at pc 1157 with all of the
CTA's blocks finished. -/
@[expose]
def PairEpi (P : Params) (L : Launch) (X : Execution) (g : Nat) : Prop :=
  ∀ y, (y = g ∨ y = w0Partner L g) → ∃ K e1, X.get (y, K) = some e1 ∧ e1.pc = 1157 ∧
    (w0Fin ((X.tr y).take K)).1.length = blocksOf P L (g / L.block)

/-- A lane of the CTA of `g` whose thread is `64 hh + row` with the row of `g` is `g` or its
partner. -/
theorem lane_pair (hp : Pre P L mem0) {g h hh row : Nat} (hw : warp L g < 4)
    (hg : g < L.threads) (hdiv : h / L.block = g / L.block) (hth : tidOf L h = 64 * hh + row)
    (hhh : hh < 2) (hrow : row = g % 384 % 64) : h = g ∨ h = w0Partner L g := by
  obtain ⟨-, -, hdiv', hmod⟩ := w0Partner_facts hp hw hg
  have hb : L.block = 384 := by have := hp.block; omega
  have hx := tidOf_x_eq hp h
  have hxg := tidOf_x_eq hp g
  have hlt : g % 384 < 128 := by simp only [warp, tidOf_x_eq hp] at hw; omega
  simp only [tidOf] at hth
  rw [hx] at hth
  have hxor := xor64_of_lt (g % 384) hlt
  by_cases hc : (g % 384) / 64 = hh
  · left
    refine thread_eq ?_ hdiv
    rw [hb]
    omega
  · right
    refine thread_eq ?_ (hdiv.trans hdiv'.symm)
    rw [hb] at hmod ⊢
    rw [hmod, hxor]
    split_ifs <;> omega

private theorem pvPc_inj_t {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

/-- **One product of a PV MMA's chain** (valid rows, complete): element `t` of the A row times
element `t` of the B column of PV MMA `k` of block `d` at the cell of lane `g` is the weight of the
slot `16 (k / 2) + t` times its value at the cell's feature times `2 ^ (-M)`. -/
theorem pv_elem (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hC : Complete L X) (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV)
    {g gm j k d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {ops : AsyncCopy.MmaOperands}
    {row col : Nat} {cell : TcMma.Cell} {xs ys : Nat → ℝ}
    (hw : warp L g < 4) (hg : g < L.threads) (hEp : PairEpi P L X g)
    (hcta : gm / L.block = g / L.block) (hlane : cell.lane = g % 384)
    (hd : d < blocksOf P L (g / L.block))
    (hget : X.get (gm, j) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * (k % 2)) s acc [0, 0, 0, 0])⟩)
    (hops : X.async.mmaOperands (gm, j) = some ops)
    (hpos : TcMma.writeCell s (128 * (k % 2)) [0, 0, 0, 0] row col = some cell)
    (hx : ∀ t < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
      (TcMma.operandRow s.descriptor row col) t = .ok (xs t))
    (hy : ∀ t < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col t = .ok (ys t))
    (hiss : mmaIssues ((X.tr gm).take j) = 24 * d + 16 + k) :
    ∀ t < 16, xs t * ys t =
      weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) d)
          (w0BlockSlot P (w0Batch L g) d (16 * (k / 2) + t)) *
        slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) d)
          (w0BlockSlot P (w0Batch L g) d (16 * (k / 2) + t))
          (128 * (cell.lane / 64) + 128 * (k % 2) + cell.column) *
        (2 : ℝ) ^ (-(w0Carry P.scale ((w0Fin (X.tr g)).1.take (d + 1))).1) := by
  intro t ht
  have env := Safe.tmEnv hp hIn hR hX hFw hnu
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  have hBr := hIn.bar hp X hX hFw
  have hRaw := hIn.raw hp X hX hFw
  have hNc := hIn.coord hp X hX hFw
  have hW : ∀ y, warp L y < 4 → W0Trace P X y := fun y hy => w0Trace_of_rows hV hX hy
  have hSh : ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.IssueShape L i d s mask :=
    fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi
  have hbb : 128 * (k % 2) < 256 := by omega
  obtain ⟨k0, hk0, hpc0, -, -, hon, -⟩ := TmRace.pv_pc hT hX hget hbb
  obtain ⟨d', k1, hk1, hpc1, -, hiss1, -, hD, -⟩ := mma_pvAt hp hX hFw hget hon.1 hbb
  obtain rfl := pvPc_inj_t hpc1
  have hdd : d = d' := by omega
  subst hdd
  obtain ⟨hrow, hcol, hlan, hcolm⟩ := MmaFoot.pv_cell_geom hD (b := k % 2) (by omega) hpos
  have ht' : t < 16 := ht
  obtain ⟨d1, k2, hk2, hpc2, hiss2, h, kst, e, hwh, hdivh, htid, hge, hp1, hp2, hlen, hxv⟩ :=
    TmRace.pv_a_val hp hX hFw hnu hMb hI hB hBr hSh hT hW hget hbb hops hrow hcol ht'
      (hx t ht)
  obtain rfl := pvPc_inj_t hpc2
  have hd1 : d = d1 := by omega
  subst hd1
  obtain ⟨d2, k3, hk3, hpc3, hiss3, yy, hyy, hyv⟩ :=
    pv_b_slot hp hX hFw hMb hI hB hN hRaw hNc env.hv hget hon.1 hbb hops hcol ht'
  obtain rfl := pvPc_inj_t hpc3
  have hd2 : d = d2 := by omega
  subst hd2
  have hlg : cell.lane = g % 384 := hlane
  have hgl : g % 384 < 128 := by
    simp only [warp, tidOf_x_eq hp] at hw
    omega
  have hhlf : (2 * (k / 2) + t / 8) / 4 < 2 := by omega
  have hrowg : row = g % 384 % 64 := by omega
  have hpair := lane_pair hp hw hg (hdivh.trans hcta) htid hhlf hrowg
  have hxh := tidOf_x_eq hp h
  have hbat : w0Batch L h = w0Batch L g := by
    unfold w0Batch; rw [hdivh.trans hcta]
  have hqu : w0Query L h = w0Query L g := by
    unfold w0Query; rw [hdivh.trans hcta]
  have hhd : w0Head L h = w0Head L g := by
    unfold w0Head
    simp only [tidOf] at htid
    rw [htid, tidOf_x_eq hp g]
    omega
  have hhf : w0Half L h = (2 * (k / 2) + t / 8) / 4 := by
    unfold w0Half
    simp only [tidOf] at htid
    rw [htid]
    omega
  obtain ⟨K, e1, hK, hpc1157, hKn⟩ := hEp h hpair
  have hpw := pword_val hp hX hFw hnu hBr hC hV hS hM hw hg hpair hge ⟨hp1, hp2⟩ hK hpc1157 hKn
    hlen hd (n := 8 * ((2 * (k / 2) + t / 8) % 4) + t % 8) (by omega)
  rw [hbat, hqu, hhd, hhf] at hpw
  have hslot : 32 * ((2 * (k / 2) + t / 8) / 4) + (8 * ((2 * (k / 2) + t / 8) % 4) + t % 8) =
      16 * (k / 2) + t := by omega
  rw [hslot] at hpw
  have hy2 : yy = ys t := by
    have := hyy.symm.trans (hy t ht)
    exact Except.ok.inj this
  rw [hxv, hpw, ← hy2]
  have hy3 := hyv
  by_cases hv : slotValid P (ctaidY L gm) (ctaidX L gm) (w0BlockExtra P (ctaidY L gm) d)
      (w0BlockSlot P (ctaidY L gm) d (16 * (k / 2) + t))
  · have hc : ctaidY L gm = w0Batch L g ∧ ctaidX L gm = w0Query L g := by
      exact ⟨by simp only [ctaidY, ctaOf, w0Batch, hcta],
        by simp only [ctaidX, ctaOf, w0Query, hcta]⟩
    rw [hc.1, hc.2] at hv hy3
    have := hy3 hv
    rw [this]
    have hF : 256 * (k % 2) + col = 128 * (cell.lane / 64) + 128 * (k % 2) + cell.column := by
      omega
    rw [hF]
    ring
  · have hc : ctaidY L gm = w0Batch L g ∧ ctaidX L gm = w0Query L g := by
      exact ⟨by simp only [ctaidY, ctaOf, w0Batch, hcta],
        by simp only [ctaidX, ctaOf, w0Query, hcta]⟩
    rw [hc.1, hc.2] at hv
    have hw0 : weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) d)
        (w0BlockSlot P (w0Batch L g) d (16 * (k / 2) + t)) = 0 := by
      unfold weight
      simp only [hv, ↓reduceIte]
    rw [hw0]
    ring

/-- **The terms of a PV chain** (valid rows, complete): the sum of the four slices' products of
the chain of PV MMA `p + 6` of block `d` at the cell of lane `g`, times `2 ^ M`, is the sum over
the 64 slots of block `d` of weight times value at the cell's feature. -/
theorem pv_sum (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hC : Complete L X) (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV)
    {g gm d p : Nat} {cell : TcMma.Cell} {j : Nat → Nat} {a : Nat → ℝ}
    (hw : warp L g < 4) (hg : g < L.threads) (hEp : PairEpi P L X g)
    (hcta : gm / L.block = g / L.block) (hlane : cell.lane = g % 384)
    (hd : d < blocksOf P L (g / L.block)) (hp2 : p < 2)
    (hterm : ∀ m ≤ 3, TmRace.PvTerm X gm (j m) (p + 2 * m) cell (a m))
    (hiss : ∀ m ≤ 3, mmaIssues ((X.tr gm).take (j m)) = 24 * d + 16 + (p + 2 * m)) :
    (∑ m ∈ Finset.range 4, a m) *
        (2 : ℝ) ^ (w0Carry P.scale ((w0Fin (X.tr g)).1.take (d + 1))).1 =
      ∑ j' ∈ Finset.range 64,
        weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) d)
            (w0BlockSlot P (w0Batch L g) d j') *
          slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) d)
            (w0BlockSlot P (w0Batch L g) d j')
            (128 * (cell.lane / 64) + 128 * p + cell.column) := by
  set M := (w0Carry P.scale ((w0Fin (X.tr g)).1.take (d + 1))).1 with hMdef
  have h2M : (2 : ℝ) ^ (-M) * (2 : ℝ) ^ M = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have hm : ∀ m ∈ Finset.range 4, a m * (2 : ℝ) ^ M = ∑ t ∈ Finset.range 16,
      (weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) d)
          (w0BlockSlot P (w0Batch L g) d (16 * m + t)) *
        slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) d)
          (w0BlockSlot P (w0Batch L g) d (16 * m + t))
          (128 * (cell.lane / 64) + 128 * p + cell.column)) := by
    intro m hm4
    have hm3 : m ≤ 3 := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hm4
    obtain ⟨s, acc, ops, row, col, xs, ys, hget, hops, hpos, hx, hy, hsum⟩ := hterm m hm3
    have hk2 : (p + 2 * m) % 2 = p := by omega
    have hk3 : (p + 2 * m) / 2 = m := by omega
    have hel := pv_elem hp hIn hR hX hFw hnu hC hV hS hM hw hg hEp hcta hlane hd hget hops hpos
      hx hy (hiss m hm3)
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := hel t (Finset.mem_range.mp ht)
    rw [hk2, hk3] at this
    rw [this, mul_assoc, h2M, mul_one]
  rw [Finset.sum_mul, Finset.sum_congr rfl hm]
  rw [show (64 : Nat) = 16 * 4 from rfl, PTX.Numeric.sum_range_blocks]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

private theorem rpow_cancel (a b : ℝ) : (2 : ℝ) ^ (a - b) * (2 : ℝ) ^ b = (2 : ℝ) ^ a := by
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- **The chain of block `d` times `2 ^ M`** (valid rows, complete). -/
theorem pv_total (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hC : Complete L X) (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV)
    {g c jj p : Nat} (hw : warp L g < 4) (hg : g < L.threads) (hEp : PairEpi P L X g)
    (hc : c < 4) (hjj : jj < 64) (hp2 : p = (64 * c + jj) / 128) :
    ∀ d, d < blocksOf P L (g / L.block) → ∀ (i : Nat) (x : ℝ),
      TmRace.PvChain L X (mmaLane L X (g / L.block)) i (6 + p)
        (tcDataCell L g .s32x32b (64 * c) jj) (.float .f32 x) →
      mmaIssues ((X.tr (mmaLane L X (g / L.block))).take i) = 24 * d + 16 + (6 + p) →
      X.async.mmaDone (mmaLane L X (g / L.block), i) = true →
      x * (2 : ℝ) ^ carryM P X g (d + 1) = ∑ t ∈ Finset.range (d + 1), ∑ j' ∈ Finset.range 64,
        weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) t)
            (w0BlockSlot P (w0Batch L g) t j') *
          slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) t)
            (w0BlockSlot P (w0Batch L g) t j')
            (128 * (g % 384 / 64) + 128 * p + (64 * c + jj)) := by
  have hv0 : W0Trace P X g := w0Trace_of_rows hV hX hw
  obtain ⟨K, e1, hK, hpc, hKn⟩ := hEp g (Or.inl rfl)
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  obtain ⟨hcta, hlane, hcol⟩ := stCell hp hw hc (j := jj)
  have hp2' : p < 2 := by omega
  have hsum : ∀ d, d < blocksOf P L (g / L.block) → ∀ (j : Nat → Nat) (a : Nat → ℝ),
      (∀ m ≤ 3, TmRace.PvTerm X (mmaLane L X (g / L.block)) (j m) (p + 2 * m)
        (tcDataCell L g .s32x32b (64 * c) jj) (a m)) →
      (∀ m ≤ 3, mmaIssues ((X.tr (mmaLane L X (g / L.block))).take (j m)) =
        24 * d + 16 + (p + 2 * m)) →
      (∑ m ∈ Finset.range 4, a m) * (2 : ℝ) ^ carryM P X g (d + 1) =
        ∑ j' ∈ Finset.range 64,
          weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) d)
              (w0BlockSlot P (w0Batch L g) d j') *
            slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) d)
              (w0BlockSlot P (w0Batch L g) d j')
                (128 * (g % 384 / 64) + 128 * p + (64 * c + jj)) := by
    intro d hd j a hterm hiss
    obtain ⟨s, acc, ops, row, col, xs, ys, hget, hops, hpos, -⟩ := hterm 0 (by omega)
    have hmc : X.MmaCell (mmaLane L X (g / L.block), j 0) (tcDataCell L g .s32x32b (64 * c) jj) :=
      ⟨_, _, _, _, row, col, ⟨_, hget⟩, hpos⟩
    have hgc := (TmRace.writer_cases hp hX hT (.inl hmc)).1
    have hres := pv_sum hp hIn hR hX hFw hnu hC hV hS hM hw hg hEp (gm := mmaLane L X (g / L.block))
      (cell := tcDataCell L g .s32x32b (64 * c) jj) (d := d) (p := p) (j := j) (a := a)
      (hgc.symm.trans hcta) (by rw [hlane]) hd hp2' hterm hiss
    rw [hlane, hcol] at hres
    exact hres
  intro d
  induction d with
  | zero =>
    intro hd i x hch hiss hdone
    obtain ⟨j, a, base, hterms, hr, hx, hb⟩ :=
      pv_rec hp hIn hR hX hFw hnu hw hv0 hKn hd hc hjj hp2 hch hiss hdone
    rcases hb with ⟨-, hb0⟩ | ⟨h1, -⟩
    · have := hsum 0 hd j a hterms hr
      rw [hx, hb0, zero_add, Finset.sum_range_one]
      exact this
    · omega
  | succ d ih =>
    intro hd i x hch hiss hdone
    obtain ⟨j, a, base, hterms, hr, hx, hb⟩ :=
      pv_rec hp hIn hR hX hFw hnu hw hv0 hKn hd hc hjj hp2 hch hiss hdone
    rcases hb with ⟨h0, -⟩ | ⟨-, i', x', hiss', hdone', hch', hbase⟩
    · omega
    · have ih' := ih (by omega) i' x' hch' (by simpa using hiss') hdone'
      have hs := hsum (d + 1) hd j a hterms hr
      have hcan := rpow_cancel (carryM P X g (d + 1)) (carryM P X g (d + 1 + 1))
      rw [hx, hbase, Finset.sum_range_succ _ (d + 1), ← ih', ← hs, ← hcan]
      ring

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The words of the PV chains, per event

The operand elements of the MMAs before an event in the tcgen05 order are numbers
(`Safe.mmaElemBelow`, from the validity of warpgroup 0's prefixes before the P stores), and a load
whose source is a done PV MMA reads the end of its chain from the words of the events before the
load (`ld_word_pv_at`), without the whole trace's validity. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The operand elements of the MMAs below `b`** are numbers: the prefixes of warpgroup 0's
lanes before the events below `b` are valid. -/
theorem Safe.mmaElemBelow (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {b : EvId}
    (hv : ∀ h k2 ev, X.get (h, k2) = some ev →
      Relation.TransGen (TcMma.TcStep L X) (h, k2) b → warp L h < 4 →
      W0Valid P.scale ((X.tr h).take k2)) :
    ∀ w, (w = b ∨ Relation.TransGen (TcMma.TcStep L X) w b) → MmaElemAt X w := by
  intro w hw
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hb := Safe.tmBase hp hIn hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  have hBr := hIn.bar hp X hX hFw
  have ht := Safe.tmemOne hp hIn hX hFw
  have hSi : ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.IssueShape L i d s mask :=
    fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi
  refine TmRace.mma_elem_at hp hX hFw hMb hI hB hN hb.hv hSi hT hO ht hb.hmd w
    fun d s acc mask ops row col cell hi hd hops hc hd256 => ?_
  refine TmRace.pv_a_elem_at hp hX hFw hMb hI hB hBr hSi hT ?_ d s acc mask ops row col cell
    hi hd hops hc hd256
  intro h k2 ev hev htc hwh
  refine hv h k2 ev hev ?_ hwh
  rcases hw with rfl | hw
  · exact htc
  · exact htc.trans hw

/-- **A load register whose source is a done PV MMA reads the end of its chain**, from the words
of the events before the load (`TmClaim`, `RfClaim`) and the operand elements below it. -/
theorem ld_word_pv_at (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {h k a j kk i : Nat} {vals : List Value} {src : EvId}
    {sx : TcMma.OperandSpec} {mask : List Nat}
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (h, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (h, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (h, k)) →
      MmaElemAt X w)
    (hld : X.TLd (h, k) a vals .s32x32b)
    (hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j))
    (hs : TcMma.ReadSource L X .ld src (h, k) (tcDataCell L h .s32x32b a j))
    (hsrc : src = (mmaLane L X (h / L.block), i)) (hk8 : kk < 8)
    (hget : X.get src = some ⟨TmemRow.pvPc kk, .tc (.mma (128 * (kk % 2)) sx true mask)⟩)
    (hdone : X.async.mmaDone src = true)
    (hmc : X.MmaCell src (tcDataCell L h .s32x32b a j)) :
    ∃ x : ℝ, vals[j]? = some (.float .f32 x) ∧
      TmRace.PvChain L X (mmaLane L X (h / L.block)) i kk (tcDataCell L h .s32x32b a j)
        (.float .f32 x) := by
  subst hsrc
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hb := Safe.tmBase hp hIn hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hPS := Safe.pvStore hp hIn hX hFw
  have hG := Safe.guarded hp hIn hX hFw
  have ht := Safe.tmemOne hp hIn hX hFw
  have hold : ∀ i' src old cell,
      (i' = (h, k) ∨ Relation.TransGen (TcMma.TcStep L X) i' (h, k)) →
      Relation.TransGen (TcMma.TcStep L X) src i' →
      ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
        TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r := by
    intro i' src' old cell hi hdep hh
    have hdep' : Relation.TransGen (TcMma.TcStep L X) src' (h, k) := by
      rcases hi with rfl | hi
      · exact hdep
      · exact hdep.trans hi
    rcases hh with ⟨hds, hres⟩ | hst
    · obtain ⟨d, s, ac, mk, pc', hsrc'⟩ := hres.mmaIssue
      exact (hbelow src' _ hsrc' hdep').2 cell old hds hres
    · obtain ⟨a', vals', sh', j', ⟨pc', hsrc'⟩, -⟩ := id hst
      obtain ⟨r, -, hr⟩ := (hbelow src' _ hsrc' hdep').1.2 cell old hst
      exact ⟨r, hr⟩
  obtain ⟨d, s, acc, mk, row, col, hi, hpos⟩ := id hmc
  obtain ⟨rr, hres⟩ := (hbelow (mmaLane L X (h / L.block), i) _ hget hs.2.2.1.tcStep).1.1
    d s acc mk row col _ hi hdone hpos
  obtain ⟨word, hwd, hcont⟩ := TcMma.load_word hX.tcRead.1 hld hlc hs (.inl hres)
  have hch := TmRace.pv_chain hp hX hFw hMb hI hB hT hO hPS hG ht hb.hmd (h, k) hEb hold
    (kk / 2) kk rfl hk8 hget (fun _ => rfl) hdone hres
    (Or.inr hs.2.2.1.tcStep)
  rcases hcont with ⟨-, rfl⟩ | ⟨h2, -⟩
  · exact ⟨rr, hwd, hch⟩
  · simp [Value.bytes, FloatFmt.bytes] at h2

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The words of the accumulator loads, per event

A register `j` of a rescale load (`rs_ld_word_at`) or an output load (`old_ld_word_at`) of
warpgroup 0 holds a single-precision number (the end of a PV chain), from the words of the events
before the load in the tcgen05 order and the operand elements below it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A rescale load's word is the end of the previous block's PV chain**, per event. -/
theorem rs_ld_word_at (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {h k a j r : Nat} {c : Fin 4} {vals : List Value} {sh : TcShape}
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (h, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (h, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (h, k)) →
      MmaElemAt X w)
    (he : X.get (h, k) = some ⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) (h1r : 1 ≤ r)
    (hr : ∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
        ((X.tr h).take k) = ringUses 2 b.val r) :
    ∃ (i : Nat) (x : ℝ), vals[j]? = some (.float .f32 x) ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) =
        24 * (r - 1) + 16 + (6 + (a + j) / 128) ∧
      X.async.mmaDone (mmaLane L X (h / L.block), i) = true ∧
      TmRace.PvChain L X (mmaLane L X (h / L.block)) i (6 + (a + j) / 128)
        (tcDataCell L h .s32x32b a j) (.float .f32 x) := by
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  have hBr := hIn.bar hp X hX hFw
  have hPS := Safe.pvStore hp hIn hX hFw
  have hG := Safe.guarded hp hIn hX hFw
  have ht := Safe.tmemOne hp hIn hX hFw
  have hld : X.TLd (h, k) a vals sh := ⟨_, he⟩
  obtain ⟨hat, hsh, ha', -⟩ := TmRace.ld_class hp hX hFw he
  subst hsh
  obtain ⟨hca, -⟩ := wg0_rld_addr hp hX hFw hat.1 he
  have hlen := ldLen hp hX he rfl
  have hc4 := c.isLt
  have hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j) :=
    ⟨a, vals, .s32x32b, hld, hj, rfl⟩
  obtain ⟨src, hs⟩ := TmRace.ld_source hp hX hFw hMb hI hB hN hBr hPS hG ht
    hlc (TmRace.ld_write hp hX hFw hMb hI hB hN hld hj rfl)
  obtain ⟨i, sx, mask, hsrc, hget, hiss, hdone, hmc⟩ :=
    TmRace.ld_pin_rs hp hX hFw hMb hI hB hG he hj rfl h1r hr hs
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha' (j := j)
  rw [hcol] at hget hiss
  have hk6 : (6 + (a + j) / 128) % 2 = (a + j) / 128 := by omega
  obtain ⟨x, hx, hch⟩ := ld_word_pv_at hp hIn hX hFw hbelow hEb (kk := 6 + (a + j) / 128)
    hld hlc hs hsrc (by omega) (by rw [hk6]; exact hget) hdone hmc
  exact ⟨i, x, hx, hiss, hsrc ▸ hdone, hch⟩

/-- **An output load's word is the end of the last block's PV chain**, per event. -/
theorem old_ld_word_at (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {h k pc a j jw p0 : Nat} {vals : List Value} {sh : TcShape}
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (h, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (h, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (h, k)) →
      MmaElemAt X w)
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (ha : a ≤ 192) (hj : j < vals.length)
    (hjw : jw < k)
    (hpoll : X.get (h, jw) = some ⟨1184, .wait (mbarLoc L (h / L.block)
      (.svDone (slot2 (blocksOf P L (h / L.block) - 1)))) p0 true true .cta⟩) :
    ∃ (i : Nat) (x : ℝ), vals[j]? = some (.float .f32 x) ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) =
        24 * (blocksOf P L (h / L.block) - 1) + 16 + (6 + (a + j) / 128) ∧
      X.async.mmaDone (mmaLane L X (h / L.block), i) = true ∧
      TmRace.PvChain L X (mmaLane L X (h / L.block)) i (6 + (a + j) / 128)
        (tcDataCell L h .s32x32b a j) (.float .f32 x) := by
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  have hBr := hIn.bar hp X hX hFw
  have hPS := Safe.pvStore hp hIn hX hFw
  have hG := Safe.guarded hp hIn hX hFw
  have ht := Safe.tmemOne hp hIn hX hFw
  have hld : X.TLd (h, k) a vals sh := ⟨pc, he⟩
  obtain ⟨hat, hsh, ha', -⟩ := TmRace.ld_class hp hX hFw he
  subst hsh
  have hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j) :=
    ⟨a, vals, .s32x32b, hld, hj, rfl⟩
  obtain ⟨src, hs⟩ := TmRace.ld_source hp hX hFw hMb hI hB hN hBr hPS hG ht
    hlc (TmRace.ld_write hp hX hFw hMb hI hB hN hld hj rfl)
  obtain ⟨i, sx, mask, hsrc, hget, hiss, hdone, hmc⟩ :=
    TmRace.ld_pin_epi hp hX hFw hMb hI hB hN hG he ha hj rfl hjw hpoll hs
  subst hsrc
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha' (j := j)
  rw [hcol] at hget
  have hiss' := hiss
  rw [hcol] at hiss'
  have hlen := ldLen hp hX he rfl
  have hk6 : (6 + (a + j) / 128) % 2 = (a + j) / 128 := by omega
  obtain ⟨x, hx, hch⟩ :=
    ld_word_pv_at hp hIn hX hFw hbelow hEb (kk := 6 + (a + j) / 128) hld hlc hs rfl
    (by omega) (by rw [hk6]; exact hget) hdone hmc
  exact ⟨i, x, hx, hiss', hdone, hch⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The words a score load of warpgroup 0 reads

A register `j` of a load of warpgroup 0 at a score column `a` (`400 ≤ a`) holds the single-precision
number the QK chain of its block `r` leaves at the cell of its lane and column `a + j` (`ld_pin`,
`load_word`, `qk_cell_sum`): the sum over the sixteen MMAs and elements of the query value times the
slot's value, at the features of the lane, when the block's slot `a + j - 400` is valid
(`score_ld_word`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A score load's word is the QK chain's sum**, from the words of the events before the load in
the tcgen05 order (`TmClaim`, `RfClaim`). -/
theorem score_ld_word_at (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {h k pc a j : Nat} {vals : List Value} {sh : TcShape}
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (h, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : Wg0At L h pc) (ha : 400 ≤ a)
    (hj : j < vals.length) :
    ∃ r, (∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
        ((X.tr h).take k) = ringUses 2 b.val r) ∧
      (∃ x : ℝ, vals[j]? = some (.float .f32 x)) ∧
      (slotValid P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) r)
        (w0BlockSlot P (ctaidY L h) r (a + j - 400)) →
        vals[j]? = some (.float .f32 (∑ i ∈ Finset.range 16, ∑ t ∈ Finset.range 16,
          P.q (ctaidY L h) (ctaidX L h) (h % 384 % 64) (QueryTile.feature i (h % 384) t) *
            slotValue P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) r)
              (w0BlockSlot P (ctaidY L h) r (a + j - 400))
              (QueryTile.feature i (h % 384) t)))) := by
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hb := Safe.tmBase hp hIn hX hFw
  have hQk := Safe.qkElements hp hIn hX hFw
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.dequant hp X hX hFw
  have hRaw := hIn.raw hp X hX hFw
  have hNc := hIn.coord hp X hX hFw
  have hBr := hIn.bar hp X hX hFw
  have hPS := Safe.pvStore hp hIn hX hFw
  have hG := Safe.guarded hp hIn hX hFw
  have ht := Safe.tmemOne hp hIn hX hFw
  have hold : ∀ i src old cell, (i = (h, k) ∨ Relation.TransGen (TcMma.TcStep L X) i (h, k)) →
      Relation.TransGen (TcMma.TcStep L X) src i →
      ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
        TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r := by
    intro i src old cell hi hdep hh
    have hdep' : Relation.TransGen (TcMma.TcStep L X) src (h, k) := by
      rcases hi with rfl | hi
      · exact hdep
      · exact hdep.trans hi
    rcases hh with ⟨hds, hres⟩ | hst
    · obtain ⟨d, s, ac, mk, pc', hsrc⟩ := hres.mmaIssue
      exact (hbelow src _ hsrc hdep').2 cell old hds hres
    · obtain ⟨a', vals', sh', j', ⟨pc', hsrc⟩, -⟩ := id hst
      obtain ⟨r, -, hr⟩ := (hbelow src _ hsrc hdep').1.2 cell old hst
      exact ⟨r, hr⟩
  have hld : X.TLd (h, k) a vals sh := ⟨pc, he⟩
  obtain ⟨-, hsh, ha', -⟩ := TmRace.ld_class hp hX hFw he
  subst hsh
  have hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j) :=
    ⟨a, vals, .s32x32b, hld, hj, rfl⟩
  obtain ⟨src, hs⟩ := TmRace.ld_source hp hX hFw hMb hI hB hN hBr hPS hG ht hlc
    (TmRace.ld_write hp hX hFw hMb hI hB hN hld hj rfl)
  obtain ⟨r, hcnt, i, sx, mask, hsrc, hget, hiss, hdone, hmc⟩ :=
    TmRace.ld_pin hp hX hFw hMb hI hB hG he hat ha hj rfl hs
  subst hsrc
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha' (j := j)
  have hcw := (TmRace.writer_cases hp hX hT hs.2.1).1
  have hxc : mmaLane L X (h / L.block) / L.block = h / L.block := hcw.symm.trans hcta
  obtain ⟨d, s, acc, mk, row, col, hi, hpos⟩ := id hmc
  obtain ⟨rr, hres⟩ := (hbelow (mmaLane L X (h / L.block), i) _ hget hs.2.2.1.tcStep).1.1
    d s acc mk row col _ hi hdone hpos
  obtain ⟨word, hwd, hcont⟩ := TcMma.load_word hX.tcRead.1 hld hlc hs (.inl hres)
  have hy : ctaidY L (mmaLane L X (h / L.block)) = ctaidY L h := by simp only [ctaidY, ctaOf, hxc]
  have hx : ctaidX L (mmaLane L X (h / L.block)) = ctaidX L h := by simp only [ctaidX, ctaOf, hxc]
  have hfl : ∃ x : ℝ, vals[j]? = some (.float .f32 x) := by
    rcases hcont with ⟨-, rfl⟩ | ⟨h2, -⟩
    · exact ⟨rr, hwd⟩
    · simp [Value.bytes, FloatFmt.bytes] at h2
  refine ⟨r, hcnt, hfl, fun hvalid => ?_⟩
  have hv := TmRace.qk_cell_sum hp hX hFw hT hO hMb hI hB hN hRaw hNc hb.hv hPS hG ht hb.hmd
    hQk (h, k) hold hget hdone hres (.inr hs.2.2.1.tcStep) hiss (by rw [hy, hx, hcol]; exact hvalid)
  rw [hy, hx, hlane, hcol] at hv
  rcases hcont with ⟨-, rfl⟩ | ⟨h2, -⟩
  · rw [hwd, hv]
  · simp [Value.bytes, FloatFmt.bytes] at h2

/-- **The Tensor Memory words and float results of every event**, from the leaf of the warpgroup 0
trace (the claims of the induction `Safe.tmJoint`, as the old tree states them). -/
theorem Safe.tmClaimsR (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ∀ w e', X.get w = some e' → TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w := by
  have env := Safe.tmEnv hp hIn hR hX hFw hnu
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hTV := TmRace.tmem_values hp hX hFw hT hO (Safe.pvStore hp hIn hX hFw)
    (Safe.guarded hp hIn hX hFw) (Safe.tmemOne hp hIn hX hFw) env.hmd (hIn.mbar hp X hX hFw)
    (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw)
    (hIn.bar hp X hX hFw) env.hE env.hS
  exact fun w e' hw => ⟨hTV w e' hw,
    fun cell old hd (hr : TcMma.Result L Assumptions.all X w cell old) => by
      obtain ⟨d, s, ac, mk, pc', hsrc⟩ := hr.mmaIssue
      exact TmRace.result_float hp hX hT hO (Safe.guarded hp hIn hX hFw) env.hE
        (fun w' e'' hw' cell' old' hst => (hTV w' e'' hw').2 cell' old' hst) hsrc hd hr⟩

/-- **A score load's word is the QK chain's sum** (valid rows). -/
theorem score_ld_word (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {h k pc a j : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : Wg0At L h pc) (ha : 400 ≤ a)
    (hj : j < vals.length) :
    ∃ r, (∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
        ((X.tr h).take k) = ringUses 2 b.val r) ∧
      (∃ x : ℝ, vals[j]? = some (.float .f32 x)) ∧
      (slotValid P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) r)
        (w0BlockSlot P (ctaidY L h) r (a + j - 400)) →
        vals[j]? = some (.float .f32 (∑ i ∈ Finset.range 16, ∑ t ∈ Finset.range 16,
          P.q (ctaidY L h) (ctaidX L h) (h % 384 % 64) (QueryTile.feature i (h % 384) t) *
            slotValue P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) r)
              (w0BlockSlot P (ctaidY L h) r (a + j - 400))
              (QueryTile.feature i (h % 384) t)))) := by
  exact score_ld_word_at hp hIn hX hFw
    (fun w e' hw _ => Safe.tmClaimsR hp hIn hR hX hFw hnu w e' hw) he hat ha hj

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The low words at a peer store

At a peer store of a lane `h` of warpgroup 0 (pc `403 + 10 k0`) the low half of the block in
progress is the register file of the lane's low load: 32 words, each a single-precision number
(`score_ld_word`), and where the slot of the column is valid, the QK chain's sum of the cell of the
lane's row. The low load's column is `400 + 32 (1 - half)` (`wg0_sldCol`, `w0_sld_arm`), and its
block is the one of the store (ring counts, `w0Closed_of_ring`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {h : Nat}

/-- **The low words at a peer store** (valid rows): from the words of the events before the store
in the tcgen05 order and the validity of the lane's prefix before it. -/
theorem lo_at_pst_at (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L h < 4) {j k0 : Nat} {e : Event} (hv : W0Valid P.scale ((X.tr h).take j))
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (h, j) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) (hk0 : k0 < 8)
    (he : X.get (h, j) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 403 + 10 * k0) :
    (w0Words (w0Fin ((X.tr h).take j)).2).lo ≠ [] ∧
    (w0Words (w0Fin ((X.tr h).take j)).2).lo.length = 32 ∧
    (∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr h).take j)).2).lo.getD c (.pred false) = .float .f32 x) ∧
    ∀ c < 32, slotValid P (ctaidY L h) (ctaidX L h)
        (w0BlockExtra P (ctaidY L h) (w0Closed ((X.tr h).take j)))
        (w0BlockSlot P (ctaidY L h) (w0Closed ((X.tr h).take j))
          (if 2 ≤ warp L h then c else 32 + c)) →
      (w0Words (w0Fin ((X.tr h).take j)).2).lo.getD c (.pred false) =
        .float .f32 (∑ i ∈ Finset.range 16, ∑ t ∈ Finset.range 16,
          P.q (ctaidY L h) (ctaidX L h) (h % 384 % 64) (QueryTile.feature i (h % 384) t) *
            slotValue P (ctaidY L h) (ctaidX L h)
              (w0BlockExtra P (ctaidY L h) (w0Closed ((X.tr h).take j)))
              (w0BlockSlot P (ctaidY L h) (w0Closed ((X.tr h).take j))
                (if 2 ≤ warp L h then c else 32 + c))
              (QueryTile.feature i (h % 384) t)) := by
  obtain ⟨i, a, vals, sh, pc', hij, hget, hpc', hcl, hlo⟩ :=
    w0_lo_before_pst hp hX hFw hw hv hk0 he hub hpc
  have hbl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (h, i) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w := fun w e' hw htc =>
    hbelow w e' hw (.tail htc (.inl (.single (.inl (po_of_source_not_access rfl hij
      (len_of_get he) (by simp [hget, Event.acc]))))))
  have hmem : pc' ∈ [278, 280, 283, 285] := by simp only [List.mem_cons]; omega
  have hlen : vals.length = 32 := scoreLdLen hp hX (i := (h, i)) hget rfl hmem
  obtain ⟨hc4, hc3⟩ := wg0_sldCol hp hX hFw hget (by omega)
  have harm := w0_sld_arm hp hX hFw hw hget (noUb_kind_of_lt hX hget hij (len_of_get he))
    (by simp only; omega)
    (Wg0.W0Valid.take_le hv hij.le)
  simp only at harm
  have hat : Wg0At L h pc' := ⟨hw, by omega, by omega⟩
  have hrr : ∀ c < 32, ∃ x : ℝ, vals[c]? = some (.float .f32 x) ∧
      (slotValid P (ctaidY L h) (ctaidX L h)
        (w0BlockExtra P (ctaidY L h) (w0Closed ((X.tr h).take j)))
        (w0BlockSlot P (ctaidY L h) (w0Closed ((X.tr h).take j))
          (if 2 ≤ warp L h then c else 32 + c)) →
        vals[c]? = some (.float .f32 (∑ i ∈ Finset.range 16, ∑ t ∈ Finset.range 16,
          P.q (ctaidY L h) (ctaidX L h) (h % 384 % 64) (QueryTile.feature i (h % 384) t) *
            slotValue P (ctaidY L h) (ctaidX L h)
              (w0BlockExtra P (ctaidY L h) (w0Closed ((X.tr h).take j)))
              (w0BlockSlot P (ctaidY L h) (w0Closed ((X.tr h).take j))
                (if 2 ≤ warp L h then c else 32 + c))
              (QueryTile.feature i (h % 384) t)))) := by
    intro c hc
    obtain ⟨r', hcnt, ⟨x, hx⟩, hval⟩ := score_ld_word_at hp hIn hX hFw hbl hget hat
      (by rcases hpc' with h1 | h1
          · have := hc3 (by omega); omega
          · have := hc4 (by omega); omega) (j := c) (by omega)
    have hr' : r' = w0Closed ((X.tr h).take j) := by
      rw [← hcl]
      exact (w0Closed_of_ring hp hX hFw hw (fun b => (hcnt b).2) (noUbBefore_of_get hX hget)).symm
    subst hr'
    refine ⟨x, hx, fun hvalid => ?_⟩
    have ha : a + c - 400 = if 2 ≤ warp L h then c else 32 + c := by
      rcases hpc' with h1 | h1
      · have := hc3 (by omega)
        have h2 : ¬ 2 ≤ warp L h := by
          intro h3
          have := harm.mpr h3
          omega
        simp only [h2, ↓reduceIte]; omega
      · have := hc4 (by omega)
        have h2 : 2 ≤ warp L h := by
          apply harm.mp
          omega
        simp only [h2, ↓reduceIte]; omega
    rw [ha] at hval
    exact hval hvalid
  refine ⟨by rw [hlo]; intro h0; rw [h0] at hlen; simp at hlen, by rw [hlo]; exact hlen,
    fun c hc => ?_, fun c hc hvalid => ?_⟩
  · obtain ⟨x, hx, -⟩ := hrr c hc
    exact ⟨x, by rw [hlo, List.getD_eq_getElem?_getD, hx]; rfl⟩
  · obtain ⟨x, hx, hv'⟩ := hrr c hc
    rw [hlo, List.getD_eq_getElem?_getD, hv' hvalid]
    rfl

/-- **The low words at a peer store** (valid rows), with the leaf of the trace. -/
theorem lo_at_pst (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hw : warp L h < 4) (hv : W0Trace P X h) {j k0 : Nat} {e : Event} (hk0 : k0 < 8)
    (he : X.get (h, j) = some e) (hpc : e.pc = 403 + 10 * k0) :
    (w0Words (w0Fin ((X.tr h).take j)).2).lo ≠ [] ∧
    (w0Words (w0Fin ((X.tr h).take j)).2).lo.length = 32 ∧
    (∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr h).take j)).2).lo.getD c (.pred false) = .float .f32 x) ∧
    ∀ c < 32, slotValid P (ctaidY L h) (ctaidX L h)
        (w0BlockExtra P (ctaidY L h) (w0Closed ((X.tr h).take j)))
        (w0BlockSlot P (ctaidY L h) (w0Closed ((X.tr h).take j))
          (if 2 ≤ warp L h then c else 32 + c)) →
      (w0Words (w0Fin ((X.tr h).take j)).2).lo.getD c (.pred false) =
        .float .f32 (∑ i ∈ Finset.range 16, ∑ t ∈ Finset.range 16,
          P.q (ctaidY L h) (ctaidX L h) (h % 384 % 64) (QueryTile.feature i (h % 384) t) *
            slotValue P (ctaidY L h) (ctaidX L h)
              (w0BlockExtra P (ctaidY L h) (w0Closed ((X.tr h).take j)))
              (w0BlockSlot P (ctaidY L h) (w0Closed ((X.tr h).take j))
                (if 2 ≤ warp L h then c else 32 + c))
              (QueryTile.feature i (h % 384) t)) :=
  lo_at_pst_at hp hIn hX hFw hw (hv.take (j := j))
    (fun w e' hw' _ => Safe.tmClaimsR hp hIn hR hX hFw hnu w e' hw') hk0 he (noUb_kind hnu he) hpc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The scores a lane read (valid rows)

`score_read`: at the lane's epilogue, every finished block `t` and every column `i` its mask keeps
read the high score word plus the peer's word as `score` of the block's slot. The high word is the
QK chain's sum of the lane's cell (`hi_word`), the peer's word the partner's low word at the
partner's store of the block (`peer_pair`, `lo_at_pst`), the sum of the other contraction half
(`QueryTile.pair_sum`): together the 512 features. -/

/-! # The high words of a finished block

The high half of a finished block `t` of a lane of warpgroup 0 is the register file of the lane's
high load (pc 278, or 285 for the warps 2 and 3), at the column `400 + 32 half`: its word `i` is a
single-precision number, and where the slot `32 half + i` of the block is valid, the QK chain's sum
of the lane's cell (`score_ld_word`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The high word of a finished block** (valid rows). -/
theorem hi_word (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hw : warp L g < 4) (hv : W0Trace P X g) {K0 t i : Nat} (hi : i < 32)
    (hev : ∀ f ∈ (w0Fin ((X.tr g).take K0)).2, ∃ j < K0, X.get (g, j) = some f ∧
      w0Closed ((X.tr g).take j) = t)
    (hlen : ((w0Words (w0Fin ((X.tr g).take K0)).2).hi).length = 32) :
    ∃ S : ℝ, (w0Words (w0Fin ((X.tr g).take K0)).2).hi.getD i (.pred false) = .float .f32 S ∧
      (slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) t)
        (w0BlockSlot P (ctaidY L g) t (32 * w0Half L g + i)) →
        S = ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 16,
          P.q (ctaidY L g) (ctaidX L g) (g % 384 % 64) (QueryTile.feature a (g % 384) b) *
            slotValue P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) t)
              (w0BlockSlot P (ctaidY L g) t (32 * w0Half L g + i))
              (QueryTile.feature a (g % 384) b)) := by
  obtain ⟨vals, hlast⟩ : ∃ vals, w0Last w0TcVals [278, 285] (w0Fin ((X.tr g).take K0)).2 =
      some vals := by
    cases h : w0Last w0TcVals [278, 285] (w0Fin ((X.tr g).take K0)).2 with
    | some v => exact ⟨v, rfl⟩
    | none => simp [w0Words, h] at hlen
  have hhi : (w0Words (w0Fin ((X.tr g).take K0)).2).hi = vals := by simp [w0Words, hlast]
  rw [hhi] at hlen ⊢
  obtain ⟨f, hfseg, hfpc, hfv⟩ := w0Last_event hlast
  obtain ⟨j, hjK, hget, hcl⟩ := hev f hfseg
  obtain ⟨pc, kd⟩ := f
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfpc
  obtain ⟨a, vals', sh, rfl⟩ : ∃ a vals' sh, kd = .tc (.ld a vals' sh) := by
    cases kd with
    | tc k' =>
      cases k' <;> simp [w0TcVals] at hfv
      exact ⟨_, _, _, rfl⟩
    | _ => simp [w0TcVals] at hfv
  simp only [w0TcVals, Option.some.injEq] at hfv
  subst hfv
  obtain ⟨hc4, hc3⟩ := wg0_sldCol hp hX hFw hget (by omega)
  have harm := w0_sld_arm hp hX hFw hw hget (noUb_kind hnu hget) (by simp only; omega) (hv.take j)
  simp only at hfpc harm
  have hat : Wg0At L g pc := ⟨hw, by omega, by omega⟩
  obtain ⟨r', hcnt, ⟨x, hx⟩, hval⟩ := score_ld_word hp hIn hR hX hFw hnu hget hat
    (by rcases hfpc with h1 | h1
        · have := hc4 (by omega); omega
        · have := hc3 (by omega); omega) (j := i) (by omega)
  have hr' : r' = t := by
    rw [← hcl]
    exact (w0Closed_of_ring hp hX hFw hw (fun b => (hcnt b).2) hnu).symm
  subst hr'
  refine ⟨x, by rw [List.getD_eq_getElem?_getD, hx]; rfl, fun hvalid => ?_⟩
  have ha : a + i - 400 = 32 * w0Half L g + i := by
    simp only [w0Half, MbarRow.warp] at harm hw ⊢
    rcases hfpc with h1 | h1
    · have := hc4 (by omega)
      have h2 : ¬ 2 ≤ (L.tidOf g).x / 32 := fun h3 => by have := harm.mpr h3; omega
      omega
    · have := hc3 (by omega)
      have h2 : 2 ≤ (L.tidOf g).x / 32 := harm.mp (by omega)
      omega
  rw [ha] at hval
  have := hval hvalid
  rw [hx] at this
  have h3 := Option.some.inj this
  simpa using h3

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The number a single-precision float value reads as. -/
theorem w0F_float (x : ℝ) : w0F (.float .f32 x) = x := by
  simp [w0F, valFloat]
  rfl

/-- **A peer word of a block is the partner's low word**: word `i` of a block whose peer pair
`i / 4` is the partner's pairs `4 (i / 4) .. 4 (i / 4) + 3`. -/
theorem w0PeerF_lo {w : W0Words} {lo : List Value} {i : Nat}
    (hp : w.pw (i / 4) =
      (.pair (lo.getD (4 * (i / 4)) (.pred false)) (lo.getD (4 * (i / 4) + 1) (.pred false)),
       .pair (lo.getD (4 * (i / 4) + 2) (.pred false))
         (lo.getD (4 * (i / 4) + 3) (.pred false)))) :
    w0PeerF w i = w0F (lo.getD i (.pred false)) := by
  unfold w0PeerF
  simp only [hp]
  have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have e1 : (i / 2) % 2 = 0 := by omega
    have e2 : i % 2 = 0 := by omega
    have e3 : 4 * (i / 4) = i := by omega
    simp [e1, e2, splitValue, e3]
  · have e1 : (i / 2) % 2 = 0 := by omega
    have e2 : i % 2 ≠ 0 := by omega
    have e3 : 4 * (i / 4) + 1 = i := by omega
    simp [e1, e2, splitValue, e3]
  · have e1 : (i / 2) % 2 ≠ 0 := by omega
    have e2 : i % 2 = 0 := by omega
    have e3 : 4 * (i / 4) + 2 = i := by omega
    simp [e1, e2, splitValue, e3]
  · have e1 : (i / 2) % 2 ≠ 0 := by omega
    have e2 : i % 2 ≠ 0 := by omega
    have e3 : 4 * (i / 4) + 3 = i := by omega
    simp [e1, e2, splitValue, e3]

/-- **The scores a lane read** (valid rows). -/
theorem score_read (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hV : W0Rows P L X) : ScoreRead P L X hV := by
  intro g k e hg he hpc t seg hseg i hi hbit
  have hw : warp L g < 4 := wg0_warp_of_pc hp hX hFw hnu he (by omega)
  have hvg : W0Trace P X g := hV g hg (by simp only [warp] at hw; omega)
  have hmask := mask_read hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw) hnu hV g k e hg he hpc t seg hseg i hi
  have hvalid := hmask.mp hbit
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨K0, c0, hc0, hpc0, hK0lt, hlen0, rfl, hev⟩ := w0_seg_events hp hX hFw hw hseg hnu
  have hW : W0Ok P.scale (w0Words (w0Fin ((X.tr g).take K0)).2) :=
    (hvg.1 k hk.le).1 _ (List.mem_of_getElem? hseg)
  obtain ⟨S, hS, hSv⟩ := hi_word hp hIn hR hX hFw hnu hw hvg hi
    (fun f hf => by
      obtain ⟨j, hj, hget, hcl⟩ := hev f hf
      exact ⟨j, hj, hget, hcl⟩) hW.hiLen
  have hno := w0_noEarly hp hX hFw hnu hw K0
  have hclg : w0Closed ((X.tr g).take K0) = t := by
    rw [← w0Fin_length hno]; exact hlen0
  obtain ⟨hs, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hvp : W0Trace P X (w0Partner L g) := hV _ hs.1 (MemRow.wg0_tid hwh)
  have hne : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * (i / 4) →
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo ≠ [] := fun j f hf hpcf =>
    (lo_at_pst hp hIn hR hX hFw hnu hwh hvp (k0 := i / 4) (by omega) hf hpcf).1
  have hfl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * (i / 4) →
      ∀ c < 32, ∃ x : ℝ,
        (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c (.pred false) =
          .float .f32 x := fun j f hf hpcf =>
    (lo_at_pst hp hIn hR hX hFw hnu hwh hvp (k0 := i / 4) (by omega) hf hpcf).2.2.1
  obtain ⟨jp, fp, hfp, hfpc, hcl, hpeer⟩ := peer_pair hp hX hFw hnu (hIn.bar hp X hX hFw) hw hvg
    hvp (k0 := i / 4) (by omega) (hW.peer (i / 4) (by omega)) hne hfl
  obtain ⟨-, -, hflo, hlo⟩ := lo_at_pst hp hIn hR hX hFw hnu hwh hvp (k0 := i / 4) (by omega)
    hfp hfpc
  obtain ⟨T, hT⟩ := hflo i hi
  have hpw : (w0Words (w0Fin ((X.tr g).take K0)).2).pw (i / 4) =
      w0Peer (w0Fin ((X.tr g).take K0)).2 (i / 4) := by
    simp [w0Words, show i / 4 < 8 by omega]
  have hPF := w0PeerF_lo (w := w0Words (w0Fin ((X.tr g).take K0)).2) (i := i)
    (by rw [hpw, hpeer])
  rw [hS, w0F_float, hPF, hT, w0F_float]
  have hy : ctaidY L (w0Partner L g) = ctaidY L g := by simp only [ctaidY, ctaOf, hdiv]
  have hx : ctaidX L (w0Partner L g) = ctaidX L g := by simp only [ctaidX, ctaOf, hdiv]
  have hb : L.block = 384 := by have := hp.block; omega
  have hp384 : w0Partner L g % 384 = g % 384 ^^^ 64 := by rw [hb] at hmod; exact hmod
  have hr128 : g % 384 < 128 := by simp only [warp, tidOf_x_eq hp] at hw; omega
  have hkey : ∀ x < 128, (x ^^^ 64) % 64 = x % 64 ∧ (2 ≤ (x ^^^ 64) / 32 ↔ x / 64 = 0) := by
    decide
  obtain ⟨hk1, hk2⟩ := hkey _ hr128
  have hwp : warp L (w0Partner L g) = (g % 384 ^^^ 64) / 32 := by
    simp only [warp, tidOf_x_eq hp, hp384]
  have hhalf : w0Half L g = g % 384 / 64 := by simp [w0Half, tidOf_x_eq hp]
  have hidx : (if 2 ≤ warp L (w0Partner L g) then i else 32 + i) = 32 * w0Half L g + i := by
    rw [hwp, hhalf]
    by_cases h : g % 384 / 64 = 0
    · simp only [hk2.mpr h, ↓reduceIte, h]; omega
    · have : ¬ 2 ≤ (g % 384 ^^^ 64) / 32 := fun h3 => h (hk2.mp h3)
      have h1 : g % 384 / 64 = 1 := by omega
      simp only [this, ↓reduceIte, h1]
  have hvalid_p : slotValid P (ctaidY L (w0Partner L g)) (ctaidX L (w0Partner L g))
      (w0BlockExtra P (ctaidY L (w0Partner L g)) (w0Closed ((X.tr (w0Partner L g)).take jp)))
      (w0BlockSlot P (ctaidY L (w0Partner L g)) (w0Closed ((X.tr (w0Partner L g)).take jp))
        (if 2 ≤ warp L (w0Partner L g) then i else 32 + i)) := by
    rw [hy, hx, hcl, hclg, hidx]
    exact hvalid
  have hTv := hlo i hi hvalid_p
  rw [hT] at hTv
  have hTe := Option.some.inj (congrArg some hTv)
  simp only [Value.float.injEq, true_and] at hTe
  rw [hSv hvalid, hTe]
  simp only [hy, hx, hcl, hclg, hp384, hk1]
  have hpsum := QueryTile.pair_sum
    (fun t' => P.q (ctaidY L g) (ctaidX L g) (g % 384 % 64) t' *
      slotValue P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) t)
        (w0BlockSlot P (ctaidY L g) t (32 * w0Half L g + i)) t') hr128
  have hhead : w0Head L g = g % 384 % 64 := by simp [w0Head, tidOf_x_eq hp]
  unfold score
  rw [hidx, hhead]
  exact hpsum

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section

/-! # The stored log-sum-exp values

The second and the third conjunct of the Spec's `Post`: a row with a nonzero sum stores `lse`
(`Res.LseValues`), an empty row stores `+inf` (`Res.LseEmpty`). `Res.lse` proves them from the
valid words of warpgroup 0's loop (`Res.W0TraceIn`, a field of the Tensor Memory class's open
part): the masks (`Res.Lse.mask`) and the scores (`score_read`) they read. -/

/-! # The final LSE word of a row

The row `(e, q, h)`'s lane stores its word at pc 1178 (`w0_lse_row`: `+inf` for a zero row sum,
the Spec's `lse` otherwise); that store's four bytes are the final bytes of the word
(`lse_final`). So the memory after the execution holds `+inf` bytes at an empty row's word and the
number `lse` at the others. -/

/-! # The final byte of an LSE word is its store's byte

A write of a thread that covers a global byte is a lane's LSE store (pc 1178, `global_access`).
Every other write covering the byte is that store: an output tensor store's byte is apart from the
LSE output (`Pre`), and another lane's LSE store is at another word (the word is
`64 ctaOf + tid`, so the lane is the same) or is the same event (`w0_lse_once`). So the memory
after the execution holds the byte the store writes (`IsFinal.unique`). -/

/-! # The lane of a row and the word its LSE store covers

The row `(e, q, h)` is lane `g = (e s_q + q) 384 + h` of warpgroup 0 (`lse_lane`: the CTA
`e s_q + q` has `%ctaid` `(q, e)`, the thread `%tid.x = h`). A store of the lane at pc 1178 covers
exactly the four bytes of the row's word `lseLoc` (`lse_store_loc`): the memory row of warpgroup 0
at pc 1178 is the LSE write at the lane's word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The lane of a row**: a lane of warpgroup 0 below thread 64 in the CTA of the batch `e` and
query `q`, with thread index `h`. -/
theorem lse_lane (hp : Pre P L m) {e q h : Nat} (he : e < P.b) (hq : q < P.s_q) (hh : h < 64) :
    ∃ g, g < L.threads ∧ warp L g < 4 ∧ tidOf L g < 64 ∧ w0Batch L g = e ∧ w0Query L g = q ∧
      w0Head L g = h := by
  have hb : L.block = 384 := by have := hp.block; omega
  have hc : e * P.s_q + q < P.s_q * P.b := by
    have := Nat.mul_le_mul_right P.s_q (Nat.succ_le_of_lt he)
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm P.s_q P.b]
    omega
  refine ⟨(e * P.s_q + q) * 384 + h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hth : L.threads = L.grid * 384 := by simp only [Launch.threads, hb]
    rw [hth, hp.grid]
    nlinarith
  · simp only [warp, tidOf_x_eq hp]
    omega
  · show (L.tidOf _).x < 64
    rw [tidOf_x_eq hp]
    omega
  · unfold w0Batch
    have hd : ((e * P.s_q + q) * 384 + h) / L.block = e * P.s_q + q := by
      rw [hb]; omega
    rw [hd, ctaidOf_eq hp]
    have h1 : (e * P.s_q + q) / P.s_q = e := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := hp.sqPos; omega),
        Nat.div_eq_of_lt hq, Nat.zero_add]
    simp only [h1]
    have := hp.bLt
    rw [Nat.mod_eq_of_lt he]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold w0Query
    have hd : ((e * P.s_q + q) * 384 + h) / L.block = e * P.s_q + q := by
      rw [hb]; omega
    rw [hd, ctaidOf_eq hp]
    simp only
    have h1 : (e * P.s_q + q) % P.s_q = q := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    rw [h1]
    have := hp.sqLt
    exact Nat.mod_eq_of_lt (by omega)
  · unfold w0Head
    rw [tidOf_x_eq hp]
    omega

/-- **The LSE store covers its row's word**: the write at pc 1178 of a lane below thread 64 is at
the four bytes `lseLoc` of the lane's row. -/
theorem lse_store_loc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {bs : List Byte}
    (hget : X.get (g, k) = some ⟨1178, .wr a bs⟩) (hw : warp L g < 4) (hlow : tidOf L g < 64) :
    a.loc = lseLoc P (w0Batch L g) (w0Query L g) (w0Head L g) ∧ a.size = 4 := by
  have hg := V5.Frame.lt_of_get hX hget
  have hat : Wg0At L g 1178 := ⟨hw, by omega, by omega⟩
  have hm : MemRow.MemEvent (⟨1178, .wr a bs⟩ : Event) := .inr (.inr (.inl ⟨a, bs, rfl⟩))
  have hl : MemRow.Wg0Lse P L g 1178 a := by
    rcases memRow_wg0 hp hX hFw hg hget hat hm with ⟨a', bs', h⟩ | ⟨a', bs', h, -⟩ |
      ⟨a', bs', h, hw'⟩ | ⟨a', bs', h, hl | hs⟩
    · cases h
    · cases h
    · exfalso
      cases h
      rcases hw' with ⟨k', hk', hpc, -⟩ | ⟨hpc, -⟩ | ⟨k', hk', el, hel, hpc, -⟩ <;>
        simp only at hpc <;> omega
    · cases h; exact hl
    · exfalso
      cases h
      obtain ⟨c, hc, k', hk', el, hel, hpc, -⟩ := hs
      interval_cases c <;> simp at hpc <;> omega
  obtain ⟨-, hloc, hsz⟩ := hl
  refine ⟨?_, hsz⟩
  have hrow := ctaOf_row hp hg
  have hb : L.block = 384 := by have := hp.block; omega
  have h128 : (L.tidOf g).x < 64 := hlow
  have hcta : ctaOf L g < P.s_q * P.b := by
    rw [← hp.grid]
    exact (Nat.div_lt_iff_lt_mul (by rw [hb]; decide)).mpr hg
  have hN : lseBytes P = 256 * (P.s_q * P.b) := by unfold lseBytes; ring
  obtain ⟨-, -, hr⟩ := hp.tensorRange
  rw [hloc]
  have hy : ctaidY L g * P.s_q + ctaidX L g = ctaOf L g := hrow.symm
  unfold lseLoc w0Batch w0Query w0Head
  change (⟨.global, 0, (P.lseBase + 4 * (((L.ctaidOf (g / L.block)).y % 2 ^ 32 * P.s_q +
    (L.ctaidOf (g / L.block)).x % 2 ^ 32) * 64 + (L.tidOf g).x % 128)) % 2 ^ 64⟩ : Loc) = _
  have hy' : (L.ctaidOf (g / L.block)).y % 2 ^ 32 * P.s_q +
      (L.ctaidOf (g / L.block)).x % 2 ^ 32 = ctaOf L g := hrow.symm
  rw [hy', Nat.mod_eq_of_lt (a := (L.tidOf g).x) (by omega : (L.tidOf g).x < 128)]
  rw [Nat.mod_eq_of_lt (a := (L.tidOf g).x) (by omega : (L.tidOf g).x < 64)]
  unfold lseBytes at hr hN
  simp only [Loc.mk.injEq, true_and]
  exact Nat.mod_eq_of_lt (by omega)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The final byte of an LSE word**: a thread's write that covers a global byte `l` is the only
write of it, so the memory after the execution holds its byte. -/
theorem lse_final (hp : Pre P L mem0) {X : Execution} {mf : FinalMem}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hF : IsFinal L mem0 X mf) {g k : Nat} {a : Acc} {bs : List Byte} {l : Loc}
    (hw : X.MemWrites (.thread (g, k)) a bs) (hc : a.Covers l) (hl : l.space = .global) :
    mf l = some (wbyte a bs l) := by
  have hns : l.space ≠ .shared := by rw [hl]; exact nofun
  have hI : X.Access (g, k) a true := hw.intent
  have hgl : a.loc.space = .global := hc.1.symm.trans hl
  obtain ⟨-, pc, bs1, hget, hat, hpc1, -, -⟩ := global_access hp hX hFw hI hgl
  subst hpc1
  refine hF.unique hw hc fun w' a' bs' hw' hc' => ?_
  have hG := global_at hp hX hFw hnu hw.intent hc hns
  have hG' := global_at hp hX hFw hnu hw'.intent hc' hns
  cases hG with
  | lse hget1 htid1 hb1 hlo1 hhi1 =>
    cases hG' with
    | lse hget2 htid2 hb2 hlo2 hhi2 =>
      rename_i g2 k2 pc2 a2 bs2
      have hI2 : X.Access (g2, k2) a' true := hw'.intent
      have hgl2 : a'.loc.space = .global := hc'.1.symm.trans hl
      obtain ⟨-, pc3, bs3, hget3, hat3, hpc3, -, -⟩ := global_access hp hX hFw hI2 hgl2
      have hsame : ctaOf L g * 64 + tidOf L g = ctaOf L g2 * 64 + tidOf L g2 := by omega
      have hx1 := tidOf_x_eq hp g
      have hx2 := tidOf_x_eq hp g2
      have hb := hp.block
      have hgg : g = g2 := by
        simp only [ctaOf, tidOf, hx1, hx2, hb] at hsame htid1 htid2
        have e1 := Nat.div_add_mod g 384
        have e2 := Nat.div_add_mod g2 384
        omega
      subst hgg
      have hkk := w0_lse_once hp hX hFw hnu hat.1 hget
        (by rw [hpc3] at hget3; exact hget3)
      rw [hkk]
    | store _ _ _ _ _ _ _ _ hb =>
      obtain ⟨-, -, h1, h2⟩ := hb
      obtain ⟨-, -, h3, h4⟩ := (‹LseByte P l›)
      rcases hp.outApartLse with h | h <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The final bytes of a row's LSE word** (valid rows, complete, no undefined behaviour). -/
theorem lse_row_final (hp : Pre P L m) {X : Execution} {mf : FinalMem}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hR : BarRows P L X) (hC : Complete L X) (hF : IsFinal L m X mf) (hV : W0Rows P L X)
    (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV) {e q h : Nat} (he : e < P.b)
    (hq : q < P.s_q) (hh : h < 64) :
    (rowSum P e q h = 0 → ∀ k < 4, mf ((lseLoc P e q h).at k) = some (some (infByte k))) ∧
      (rowSum P e q h ≠ 0 → memFloat .f32 mf (lseLoc P e q h) = .ok (lse P e q h)) := by
  obtain ⟨g, hg, hw, hlow, rfl, rfl, rfl⟩ := lse_lane hp he hq hh
  obtain ⟨k, a, bs, hget, hcase⟩ := w0_lse_row hp hX hFw hnu hR hC hV hS hM hw hg hlow
  obtain ⟨hloc, hsz⟩ := lse_store_loc hp hX hFw hget hw hlow
  have hMW : X.MemWrites (.thread (g, k)) a bs := .inl ⟨1178, hget⟩
  have hbyte : ∀ kk < 4, mf ((lseLoc P (w0Batch L g) (w0Query L g) (w0Head L g)).at kk) =
      some (bs[kk]?) := by
    intro kk hkk
    have hc : a.Covers (a.loc.at kk) := Acc.covers_at (by omega)
    have := lse_final hp hX hFw hnu hF hMW hc (by rw [hloc]; rfl)
    rw [hloc] at this
    rw [this, ← hloc]
    simp [wbyte, Loc.at]
  constructor
  · intro h0 kk hkk
    rcases hcase with ⟨-, hbs⟩ | ⟨h1, -⟩
    · rw [hbyte kk hkk, hbs]
      have : (FVal.inf false).toValue .f32 = Value.bits 32 (BitVec.ofNat 64 2139095040) := by
        decide
      simp only [infByte, this, Value.toBytes]
      interval_cases kk <;> simp [Value.bytes]
    · exact absurd h0 h1
  · intro h0
    rcases hcase with ⟨h1, -⟩ | ⟨-, hbs⟩
    · exact absurd h1 h0
    · refine memFloat_float fun kk hkk => ?_
      have hkk' : kk < 4 := hkk
      rw [hbyte kk hkk', hbs]
      have hb : (Value.float .f32 (lse P (w0Batch L g) (w0Query L g) (w0Head L g))).bytes = 4 :=
        rfl
      simp only [Value.toBytes, hb]
      interval_cases kk <;> simp [Value.byteAt]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The second conjunct of `Post`: a non-empty row's LSE is `lse`. -/
@[expose]
def Res.LseValues (P : Params) (mf : FinalMem) : Prop :=
  ∀ e < P.b, ∀ q < P.s_q, ∀ h < 64, rowSum P e q h ≠ 0 →
    memFloat .f32 mf (lseLoc P e q h) = .ok (lse P e q h)

/-- The third conjunct of `Post`: an empty row's LSE is `+inf`. -/
@[expose]
def Res.LseEmpty (P : Params) (mf : FinalMem) : Prop :=
  ∀ e < P.b, ∀ q < P.s_q, ∀ h < 64, rowSum P e q h = 0 →
    ∀ k < 4, mf ((lseLoc P e q h).at k) = some (some (infByte k))

/-- The valid words of warpgroup 0's loop, as `Safe.W0TraceValid.w0Trace` states them
(in an execution without undefined behaviour). -/
abbrev Res.W0TraceIn (P : Params) (L : Launch) (mem0 : Mem0) : Prop :=
  ∀ X, Consistent L kernel Assumptions.all mem0 X → Follow P L X → ¬ HasUb X →
    ∀ g, MbarRow.warp L g < 4 → W0Trace P X g

/-- **The masks the lanes of warpgroup 0 read**, from their valid words. -/
theorem Res.Lse.mask (hp : Pre P L mem0) (hT : Res.W0TraceIn P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ∃ hV : W0Rows P L X, MaskRead P L X hV := by
  have hV : W0Rows P L X := fun g _ ht => hT X hX hFw hnu g (by simp only [MbarRow.warp]; omega)
  have hIn := Inputs.of_pre hp
  exact ⟨hV, mask_read hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
    (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw) hnu hV⟩

/-- **The LSE values of a complete, followed execution.** -/
theorem Res.lse (hp : Pre P L mem0) (hRn : Safe.W0TraceValid P L mem0) {X : Execution}
    {mf : FinalMem} (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hnu : ¬ HasUb X) (hC : Complete L X) (hF : IsFinal L mem0 X mf) :
    Res.LseValues P mf ∧ Res.LseEmpty P mf := by
  obtain ⟨hV, hM⟩ := Res.Lse.mask hp hRn.w0Trace hX hFw hnu
  have hS : ScoreRead P L X hV := score_read hp (Inputs.of_pre hp) hRn hX hFw hnu hV
  have hB := Inputs.bar (Inputs.of_pre hp) hp X hX hFw
  exact ⟨fun e he q hq h hh hne =>
      (lse_row_final hp hX hFw hnu hB hC hF hV hS hM he hq hh).2 hne,
    fun e he q hq h hh h0 =>
      (lse_row_final hp hX hFw hnu hB hC hF hV hS hM he hq hh).1 h0⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

public section

/-! # The stored output values and the untouched global bytes

The first and the fourth conjunct of the Spec's `Post`: every element of O is the attention
(`Res.OutValues`), and every global byte outside O and LSE keeps its launch value
(`Res.OutFrame`). `Res.output` proves both for a complete, followed execution: the staged words
are `out_read` (`Top/Result/OutReadProof.lean`), the scores and masks `score_read` and
`Res.Lse.mask`, the frame `frame_of`. -/

/-! # The untouched global bytes

Every write that covers a global byte is an LSE store or a slot of an output tensor store
(`global_at`), so it covers a byte of the LSE output or of the output tensor. A global byte
outside both keeps its launch content (`IsFinal.unwritten`). -/

/-! # The staged words of warpgroup 0 (`OutRead`)

At a staging store `ost2 c j` the lane's accumulator words are the chunk's load of the last block
(`w0_epiO_old`), each the end of the PV chain of its column (`old_ld_word`); the chain's end times
`2 ^ M` is the sum over the blocks of `weight * value` (`pv_total`), with all blocks finished
(`PairEpi`, from the row-sum exchange `rmax_peer_sum`). The sink word reads as the reference's
(`wg0_sink_rd`). -/

/-! # The words an output load of warpgroup 0 reads

A register `j` of an epilogue load of warpgroup 0 (column `a ≤ 192`) holds the single-precision
number that PV MMA `6 + p` of the last block (`p = (a + j) / 128`) leaves at the cell of its lane
and column `a + j` (`ld_pin_epi`, `load_word`): the end of the PV chain of the block (`PvChain`),
base plus the sum of the slices' products (`old_ld_word`). -/

/-! # The final bytes of the output elements

A byte `z` of the element `(e, q, h, d)` of O is the byte of the output tensor store of the CTA's
warp `w` and chunk `c` (`d = 128 w + off c + i`) that its slot `(i, h, z)` writes. That store
exists (`wg0_outStore`), its slot reads the byte `lsrc` of the staging area (`wg0_store_readEq`)
and its final byte is that of the staging store covering `lsrc` (`out_slot_final`), which is
the store `ost2 c (i / 8)` of thread `64 w + h` of the CTA (`out_geom`), whose bytes are the
`attn` pair (`w0_out_word`). So the memory after the execution holds byte `z` of the number
`attn` there (`out_byte`). -/

/-! # The final byte of an output slot is the staging store's byte

A tensor store's slot write covering a global byte is the only write of it: the slot's byte
determines the CTA, the warp, the chunk and the slot (`slot_inj`), so two stores covering it are
one event (`store_unique`); an LSE store is apart from the output tensor (`Pre`). So the memory
after the execution holds the byte the store writes (`IsFinal.unique`), which is the byte of the
staging store that the store read (`out_slot_byte`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The column `128 w + offset c + x` of a slot determines the warp, the chunk and the column. -/
theorem slot_col_inj {w w' c c' x x' : Nat} (hw : w < 2) (hw' : w' < 2) (hc : c < 4)
    (hc' : c' < 4) (hx : x < 64) (hx' : x' < 64)
    (h : 128 * w + [0, 64, 256, 320].getD c 0 + x =
      128 * w' + [0, 64, 256, 320].getD c' 0 + x') :
    w = w' ∧ c = c' ∧ x = x' := by
  interval_cases c <;> interval_cases c' <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> omega

/-- A chunk's column offset is at most 320. -/
theorem slot_off_le {c : Nat} (hc : c < 4) : [0, 64, 256, 320].getD c 0 ≤ 320 := by
  interval_cases c <;> simp

/-- **An output slot's write is the only write of its byte**: a thread-less write covering the
global byte `l` of the slot `(x, y, z)` of the store `i` is the slot write itself. -/
private theorem slot_write_unique (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {i : EvId} {x y z : Nat} {a a' : Acc} {l : Loc} {w' : AsyncCopy.Ref} {bs' : List Byte}
    (hi : X.Intent (.async i (.write (.store x y z))) a true) (hc : a.Covers l)
    (hw' : X.MemWrites w' a' bs') (hc' : a'.Covers l) (hl : l.space = .global) :
    w' = .async i (.write (.store x y z)) := by
  have hns : l.space ≠ .shared := by rw [hl]; exact nofun
  have hG := global_at hp hX hFw hnu hi hc hns
  have hG' := global_at hp hX hFw hnu hw'.intent hc' hns
  cases hG with
  | @store i x y z addr c s hs hw2 hc4 ho hx hy hz hl1 hb =>
    cases hG' with
    | lse hget2 htid2 hb2 hlo2 hhi2 =>
      obtain ⟨-, -, h1, h2⟩ := hb
      obtain ⟨-, -, h3, h4⟩ := hb2
      rcases hp.outApartLse with h | h <;> omega
    | @store i' x' y' z' addr' c' s' hs' hw2' hc4' ho' hx' hy' hz' hl2 hb' =>
      have hadr := congrArg Loc.addr (hl1.symm.trans hl2)
      simp only at hadr
      have o1 := slot_off_le hc4
      have o2 := slot_off_le hc4'
      have hcol : 128 * MbarRow.warp L i.1 + [0, 64, 256, 320].getD c 0 + x =
          128 * MbarRow.warp L i'.1 + [0, 64, 256, 320].getD c' 0 + x' ∧
          (ctaOf L i.1 * 64 + y) = (ctaOf L i'.1 * 64 + y') ∧ z = z' := by omega
      obtain ⟨hcol, hR, hzz⟩ := hcol
      obtain ⟨hw, hcc, hxx⟩ := slot_col_inj hw2 hw2' hc4 hc4' hx hx' hcol
      have hcta : i.1 / L.block = i'.1 / L.block := by
        simp only [ctaOf] at hR
        omega
      have hyy : y = y' := by omega
      subst hcc hxx hyy hzz
      obtain ⟨h1, h2⟩ := store_unique hp hX hFw hnu hs hs' hcta hw (by rw [ho, ho', hw])
      obtain rfl : i = i' := Prod.ext h1 h2
      rfl

/-- **The final byte of an output slot** (complete execution): the memory after the execution
holds, at the global byte `lw` that the slot `(x, y, z)` of the tensor store at `(g, k)` writes,
the byte `b` that one staging store of warpgroup 0 wrote at the byte `lsrc` the slot reads. -/
theorem out_slot_final (hp : Pre P L mem0) {X : Execution} {mf : FinalMem}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
    (hBar : BarRows P L X) (hO : OutRows P L X) (hC : Complete L X) (hF : IsFinal L mem0 X mf)
    {g k pcT addr x y z : Nat} {s : TensorStore.Spec} {lsrc lw : Loc}
    (hT : X.get (g, k) = some ⟨pcT, .tensorStore addr s⟩) (hat : Wg0At L g pcT)
    (hrl : TensorStore.readLoc s x y z = some lsrc)
    (hwl : TensorStore.writeLoc s x y z = some lw) (hlw : lw.space = .global) :
    ∃ b gS kS pcS ac bs, mf lw = some (some b) ∧ X.get (gS, kS) = some ⟨pcS, .wr ac bs⟩ ∧
      Wg0At L gS pcS ∧ MemRow.Wg0Stage L gS pcS ac ∧ ac.Covers lsrc ∧
      some b = wbyte ac bs lsrc := by
  obtain ⟨b, gS, kS, pcS, ac, bs, hmw, hget, hatS, hst, hcov, hb⟩ :=
    out_slot_byte hp hX hFw hR hI hB hN hnu hBar hO hC hT hat hrl hwl
  have hcw : (⟨lw, 1, false, false, .cta, 0, false⟩ : Acc).Covers lw := by
    have := Acc.covers_at (a := (⟨lw, 1, false, false, .cta, 0, false⟩ : Acc)) (k := 0)
      Nat.one_pos
    simpa [Loc.at] using this
  have hf := hF.unique hmw hcw fun w' a' bs' hw' hc' =>
    slot_write_unique hp hX hFw hnu hmw.intent hcw hw' hc' hlw
  refine ⟨b, gS, kS, pcS, ac, bs, ?_, hget, hatS, hst, hcov, hb⟩
  simpa [wbyte] using hf

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- A row-major index with column `x < s` determines the column and the row. -/
private theorem rowcol_eq {s x q y e : Nat} (hx : x < s) (hq : q < s)
    (h : y * s + x = e * s + q) : x = q ∧ y = e := by
  have h1 : (y * s + x) % s = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have h2 : (e * s + q) % s = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hs : 0 < s := by omega
  have h3 : (y * s + x) / s = y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hx, Nat.zero_add]
  have h4 : (e * s + q) / s = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [h] at h1 h3
  exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

/-- **The coordinates of a lane of CTA `e s_q + q`** are `(q, e)`. -/
theorem lane_coords (hp : Pre P L mem0) {g e q : Nat} (hg : g < L.threads)
    (hc : g / L.block = e * P.s_q + q) (hq : q < P.s_q) :
    w0Query L g = q ∧ w0Batch L g = e := by
  have hrow := ctaOf_row hp hg
  have hlt := ctaid_lt hp g
  have hc' : ctaOf L g = e * P.s_q + q := hc
  rw [hc'] at hrow
  exact rowcol_eq hlt.1 hq hrow.symm

/-- **The final byte of an output element** (valid rows, complete): byte `z` of the global
element `(e, q, h, d)` of O is byte `z` of the number `attn`. -/
theorem out_byte (hp : Pre P L mem0) {X : Execution} {mf : FinalMem}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hC : Complete L X) (hF : IsFinal L mem0 X mf) (hV : W0Rows P L X)
    (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV) (hOR : OutRead P L X hV)
    {e q h d z : Nat} (he : e < P.b) (hq : q < P.s_q) (hh : h < 64) (hd : d < 512) (hz : z < 2) :
    mf ((oLoc P e q h d).at z) = some (some (.float .bf16 (attn P e q h d), z)) := by
  have hIn := Inputs.of_pre hp
  have hBar := hIn.bar hp X hX hFw
  obtain ⟨w, c, i, hw, hc, hi, hdd⟩ := col_decomp hd
  have hcta : (e * P.s_q + q) * L.block < L.threads := by
    have hb : L.block = 384 := hp.block
    have hth : L.threads = L.grid * 384 := by simp only [Launch.threads, hb]
    have h1 := Nat.mul_le_mul_right P.s_q (Nat.succ_le_of_lt he)
    rw [Nat.succ_mul] at h1
    rw [hb, hth, hp.grid, Nat.mul_comm P.s_q P.b]
    omega
  obtain ⟨gT, kT, a, s, hgT, hwT, hget⟩ := wg0_outStore hp hX hFw hnu hC hcta hw hc
  have hgTl := V5.Frame.lt_of_get hX hget
  have hiss : X.TensorStoreIssue (gT, kT) a s := ⟨_, hget⟩
  obtain ⟨hw2, hrows, c', hc', hget', hor⟩ :=
    tensor_store_origin hp hX hFw (noUbInner hX) hiss
  rw [hget] at hget'
  have hcc : c' = c := by
    have h1 := congrArg Event.pc (Option.some.inj hget')
    simp only at h1
    interval_cases c <;> interval_cases c' <;> simp_all
  subst hcc
  obtain ⟨hcx, hcy⟩ := lane_coords hp hgTl hgT hq
  have hor' : BoxOrigin s.origin [128 * w + [0, 64, 256, 320].getD c' 0, 0, q, e] := by
    rw [← hwT]
    exact hcx ▸ hcy ▸ hor
  have hoff : [0, 64, 256, 320].getD c' 0 ≤ 320 := slot_off_le hc
  have hdesc := tensor_store_map hp hX hFw hiss
  obtain ⟨lw, hwl⟩ := out_writeLoc_some hdesc hor' hrows (by omega) hq he (x := i) hi hh hz
  obtain ⟨-, -, -, -, -, -, hloc⟩ := out_dest hdesc hor' hrows hwl
  have hat : Wg0At L gT ([1358, 1516, 1673, 1831].getD c' 0) := by
    refine ⟨by omega, ?_⟩
    interval_cases c' <;> simp
  obtain ⟨c'', hc'', hpc'', hread⟩ := wg0_store_readEq hp hX hFw hget hat rfl
  have hc3 : c'' = c' := by
    simp only at hpc''
    interval_cases c' <;> interval_cases c'' <;> simp_all
  have hc3' : c' = c'' := hc3.symm
  subst hc3'
  have hrl := hread i h z hi hh hz
  obtain ⟨b, gS, kS, pcS, ac, bs, hmf, hgS, hatS, hst, hcov, hb⟩ := out_slot_final hp hX hFw hnu
    (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
    (hIn.dequant hp X hX hFw) hBar (Prog.outRows hp hX hFw hnu) hC hF hget hat hrl hwl
    (by rw [hloc])
  obtain ⟨c2, hc2, k2, hk2, el2, hel2, hpcS, -⟩ := hst
  have hgSl := V5.Frame.lt_of_get hX hgS
  have hwS : warp L gS < 4 := hatS.1
  have hpcS' : (⟨pcS, .wr ac bs⟩ : Event).pc = Wg0.ost2Base ⟨c2, hc2⟩ + (⟨k2, hk2⟩ : Fin 8).val :=
    hpcS
  obtain ⟨q', hq', hsz, hlocS, hbs⟩ := w0_out_word hp hX hFw hnu hBar hC hV hS hM hOR hwS hgSl hgS
    hpcS' ac bs rfl
  obtain ⟨hsp, hct, hlo, hhi⟩ := hcov
  rw [hlocS] at hlo hhi hct
  rw [hsz] at hhi
  simp only [wsLoc] at hct hlo hhi
  have ht128 : tidOf L gS < 128 := MemRow.wg0_tid hwS
  obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le hlo
  have hs4 : s' < 4 := by omega
  have hkey : 16384 * w + MemRow.wg0OutOff c' + (128 * h +
      16 * ((i / 8) ^^^ (h % 8)) + 2 * (i % 8) + z) = 16384 * (tidOf L gS / 64) +
      128 * (tidOf L gS % 64) + 16 * (k2 ^^^ tidOf L gS % 8) + MemRow.wg0OutOff c2 + 4 * q' +
      s' := by omega
  obtain ⟨ht64, hth, hcc2, hk, hel, hsv⟩ := out_geom hw hc hc2 hi hh hz ht128 hk2 hq' hs4 hkey
  obtain ⟨hqS, hbS⟩ := lane_coords hp hgSl (hct.symm.trans hgT) hq
  have hHalf : w0Half L gS = w := ht64
  have hHead : w0Head L gS = h := by
    show tidOf L gS % 64 = h
    exact hth
  have hlwe : lw = (oLoc P e q h d).at z := by
    rw [hloc]
    simp only [oLoc, Loc.at, Loc.mk.injEq, true_and]
    rw [hdd]
  have hb2 : some b = bs[s']? := by
    rw [hb]
    unfold wbyte
    congr 2
    rw [hlocS]
    simp only [wsLoc]
    omega
  rw [hbs, pair_byte _ _ (by omega)] at hb2
  rw [← hlwe, hmf, Option.some.injEq]
  simp only [hqS, hbS, hHead, hHalf] at hb2
  rcases col_word (i := i) hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hs2 : s' < 2 := by omega
    simp only [hs2, ↓reduceIte, Option.some.injEq] at hb2
    rw [hb2]
    have : 128 * w + [0, 64, 256, 320].getD c2 0 + 2 * (4 * k2 + q') = d := by
      rw [hcc2]; omega
    rw [this, show s' = z by omega]
  · have hs2 : ¬ s' < 2 := by omega
    simp only [hs2, ↓reduceIte, Option.some.injEq] at hb2
    rw [hb2]
    have : 128 * w + [0, 64, 256, 320].getD c2 0 + (2 * (4 * k2 + q') + 1) = d := by
      rw [hcc2]; omega
    rw [this, show s' - 2 = z by omega]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **An output load's word is the end of the last block's PV chain** (valid rows). -/
theorem old_ld_word (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hR : Safe.W0TraceValid P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {h k pc a j jw p0 : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (ha : a ≤ 192) (hj : j < vals.length)
    (hjw : jw < k)
    (hpoll : X.get (h, jw) = some ⟨1184, .wait (mbarLoc L (h / L.block)
      (.svDone (slot2 (blocksOf P L (h / L.block) - 1)))) p0 true true .cta⟩) :
    ∃ (i : Nat) (x : ℝ), vals[j]? = some (.float .f32 x) ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) =
        24 * (blocksOf P L (h / L.block) - 1) + 16 + (6 + (a + j) / 128) ∧
      X.async.mmaDone (mmaLane L X (h / L.block), i) = true ∧
      TmRace.PvChain L X (mmaLane L X (h / L.block)) i (6 + (a + j) / 128)
        (tcDataCell L h .s32x32b a j) (.float .f32 x) := by
  have E := pvEnv hp hIn hR hX hFw hnu
  have hld : X.TLd (h, k) a vals sh := ⟨pc, he⟩
  obtain ⟨hat, hsh, ha', -⟩ := TmRace.ld_class hp hX hFw he
  subst hsh
  have hlc : TcMma.LoadCell L X (h, k) j (tcDataCell L h .s32x32b a j) :=
    ⟨a, vals, .s32x32b, hld, hj, rfl⟩
  obtain ⟨src, hs⟩ := TmRace.ld_source hp hX hFw E.hMb E.hI E.hB E.hN E.hBr E.hPS E.hG E.ht
    hlc (TmRace.ld_write hp hX hFw E.hMb E.hI E.hB E.hN hld hj rfl)
  obtain ⟨i, sx, mask, hsrc, hget, hiss, hdone, hmc⟩ :=
    TmRace.ld_pin_epi hp hX hFw E.hMb E.hI E.hB E.hN E.hG he ha hj rfl hjw hpoll hs
  subst hsrc
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha' (j := j)
  rw [hcol] at hget
  have hiss' := hiss
  rw [hcol] at hiss'
  have hlen := ldLen hp hX he rfl
  have hk6 : (6 + (a + j) / 128) % 2 = (a + j) / 128 := by omega
  obtain ⟨x, hx, hch⟩ :=
    ld_word_pv hp hX hFw E (kk := 6 + (a + j) / 128) hld hlc hs rfl (by omega)
    (by rw [hk6]; exact hget) hdone hmc
  exact ⟨i, x, hx, hiss', hdone, hch⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The words the lanes of warpgroup 0 staged** (complete, followed execution). -/
theorem out_read (hp : Pre P L mem0) (hRn : Safe.W0TraceValid P L mem0)
    {X : Execution} (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hnu : ¬ HasUb X) (hC : Complete L X) : ∃ hV : W0Rows P L X, OutRead P L X hV := by
  obtain ⟨hV, hM⟩ := Res.Lse.mask hp hRn.w0Trace hX hFw hnu
  have hIn := Inputs.of_pre hp
  have hS : ScoreRead P L X hV := score_read hp hIn hRn hX hFw hnu hV
  have hBar := hIn.bar hp X hX hFw
  refine ⟨hV, fun g k e c j hg he hpc => ?_⟩
  have hpr : ∀ c' : Fin 4, 1331 ≤ Wg0.ost2Base c' ∧ Wg0.ost2Base c' + 7 ≤ 1813 := by decide
  have hj8 := j.isLt
  have hpr' := hpr c
  have hw : warp L g < 4 := wg0_warp_of_pc hp hX hFw hnu he ⟨by omega, by omega⟩
  have hv0 : W0Trace P X g := w0Trace_of_rows hV hX hw
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  have hvh : W0Trace P X (w0Partner L g) := w0Trace_of_rows hV hX hwh
  obtain ⟨kp, f, a', bs', rP, kq, e', hf, hf1157, hfk, hkp, hfirst, hq, hq1157, hqlen, -, -,
    -, hlen⟩ := rmax_peer_sum hp hX hFw hnu hBar hw hv0 hvh hC he (by omega) (by omega)
  have hKl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hEp : PairEpi P L X g := by
    intro y hy
    rcases hy with h | h <;> subst h
    · exact ⟨kp, f, hf, hf1157, by
        rw [← w0_fin_epi hp hX hFw hw hv0 hf hf1157 hfk hkp hKl hfirst]; exact hlen⟩
    · exact ⟨kq, e', hq, hq1157, hqlen⟩
  obtain ⟨kl, jw, p, a, vals, hkl, hget, ha, hjw, hpoll, hvals⟩ :=
    w0_epiO_old hp hX hFw hnu hw hv0 he hpc
  have hc4 := c.isLt
  have hvlen : vals.length = 64 := by
    refine outLdLen hp hX hget rfl ?_
    have : ∀ c' : Fin 4, [1201, 1361, 1519, 1676].getD c'.val 0 ∈ [1201, 1361, 1519, 1676] := by
      decide
    exact this c
  refine ⟨by rw [hvals]; exact hvlen, wg0_sink_rd hp hX hFw hnu hw hv0 he (by omega),
    fun i hi => ?_⟩
  obtain ⟨i', x, hvx, hiss, hdone, hch⟩ := old_ld_word hp hIn hRn hX hFw hnu hget
    (a := a) (by omega) (j := i) (by omega) hjw hpoll
  subst ha
  have hT := blocksOf_pos hp (g / L.block)
  have hpt := pv_total hp hIn hRn hX hFw hnu hC hV hS hM hw hg hEp hc4 hi
    (p := (64 * c.val + i) / 128) rfl (blocksOf P L (g / L.block) - 1) (by omega) i' x hch
    hiss hdone
  have hT1 : blocksOf P L (g / L.block) - 1 + 1 = blocksOf P L (g / L.block) := by omega
  rw [hT1] at hpt
  have hfeat : ∀ c' : Nat, c' < 4 → 128 * (g % 384 / 64) + 128 * ((64 * c' + i) / 128) +
      (64 * c' + i) = 128 * (g % 384 / 64) + [0, 64, 256, 320].getD c' 0 + i := by
    intro c' hc'
    interval_cases c' <;> simp <;> omega
  have hhalf : w0Half L g = g % 384 / 64 := by simp only [w0Half, tidOf_x_eq hp]
  have hfin := fin_take_eq hp hX hFw hnu (k := k) hw
  rw [hlen] at hfin
  refine ⟨x, ?_, ?_⟩
  · rw [hvals, List.getD_eq_getElem?_getD, hvx]
    exact ⟨V5.Core.clean_float x, V5.Core.readEReal_float x, Or.inl ⟨x, rfl⟩⟩
  · rw [hlen, hhalf, ← hfeat c.val hc4, hfin, ← hpt]
    rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The frame**: a global byte outside the output tensor and the LSE output keeps its launch
content. -/
theorem frame_of (hp : Pre P L mem0) {X : Execution} {mf : FinalMem}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hF : IsFinal L mem0 X mf) (l : Loc) (hl : l.space = .global)
    (hO : ¬ (P.outBase ≤ l.addr ∧ l.addr < P.outBase + tensorBytes P))
    (hS : ¬ (P.lseBase ≤ l.addr ∧ l.addr < P.lseBase + lseBytes P)) : mf l = mem0 l := by
  refine hF.unwritten fun w a bs hw hc => ?_
  have hns : l.space ≠ .shared := by rw [hl]; exact nofun
  cases global_at hp hX hFw hnu hw.intent hc hns with
  | lse _ _ hb _ _ =>
    obtain ⟨-, -, h1, h2⟩ := hb
    exact hS ⟨h1, h2⟩
  | store _ _ _ _ _ _ _ _ hb =>
    obtain ⟨-, -, h1, h2⟩ := hb
    exact hO ⟨h1, h2⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The first conjunct of `Post`: element `(e, q, h, d)` of O is `attn`. -/
@[expose]
def Res.OutValues (P : Params) (mf : FinalMem) : Prop :=
  ∀ e < P.b, ∀ q < P.s_q, ∀ h < 64, ∀ d < 512,
    memFloat .bf16 mf (oLoc P e q h d) = .ok (attn P e q h d)

/-- The fourth conjunct of `Post`: every global byte outside O and LSE is preserved. -/
@[expose]
def Res.OutFrame (P : Params) (mem0 : Mem0) (mf : FinalMem) : Prop :=
  ∀ l, l.space = .global →
    ¬ (P.outBase ≤ l.addr ∧ l.addr < P.outBase + tensorBytes P) →
    ¬ (P.lseBase ≤ l.addr ∧ l.addr < P.lseBase + lseBytes P) → mf l = mem0 l

/-- **The output elements** of a complete, followed execution, from the staged words, scores and
masks. -/
theorem out_values (hp : Pre P L mem0)
    (hRn : Safe.W0TraceValid P L mem0) {X : Execution} {mf : FinalMem}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hC : Complete L X) (hF : IsFinal L mem0 X mf) : Res.OutValues P mf := by
  obtain ⟨hV, hOR⟩ := out_read hp hRn hX hFw hnu hC
  obtain ⟨hV2, hM'⟩ := Res.Lse.mask hp hRn.w0Trace hX hFw hnu
  have hM : MaskRead P L X hV := hM'
  have hS' : ScoreRead P L X hV := score_read hp (Inputs.of_pre hp) hRn hX hFw hnu hV
  intro e he q hq h hh d hd
  refine memFloat_float fun kk hkk => ?_
  exact out_byte hp hX hFw hnu hC hF hV hS' hM hOR he hq hh hd
    (by simpa [FloatFmt.bytes] using hkk)

/-- **The output values and the frame of a complete, followed execution.** -/
theorem Res.output (hp : Pre P L mem0)
    (hRn : Safe.W0TraceValid P L mem0) {X : Execution}
    {mf : FinalMem} (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hnu : ¬ HasUb X) (hC : Complete L X) (hF : IsFinal L mem0 X mf) :
    Res.OutValues P mf ∧ Res.OutFrame P mem0 mf :=
  ⟨out_values hp hRn hX hFw hnu hC hF, fun l hl hO hS => frame_of hp hX hFw hnu hF l hl hO hS⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

end

section

section

public section

/-! # Bounded executions

`BoundGoal`: consistent executions have bounded size (`Bound.terminates`). The size counts every
thread's counted events and the asynchronous stages of each of them (`Execution.size`); the
library bounds the stages per event (`terminates_of_count`), given that every copy writes at
most `2 ^ 32` bytes, which holds vacuously here: the code issues no bulk copy (`noCopy`). Every
thread's counted events are bounded under the following premise (`thread_counts`,
`Common/Export/Bound.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Consistent executions have bounded size**, from the following premise. -/
theorem Bound.terminates (hp : Pre P L mem0)
    (hF : ∀ X, Consistent L kernel Assumptions.all mem0 X → Follow P L X) :
    BoundGoal kernel Assumptions.all L mem0 := by
  obtain ⟨N, hN⟩ := thread_counts hp
  exact terminates_of_count N (fun X hX g hg => hN X hX (hF X hX) g hg)
    fun _ hX _ _ hc => (noCopy hX hc).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

section

section
public section
-- Merged from TcSource.lean
/-! # An event in the tcgen05 order below another is no undefined behaviour

`tcStep_nonUb`: the source of a step of the tcgen05 order (`TcMma.TcStep`) is no undefined
behaviour. A source is before a later event of its lane (program order, a barrier arrival, a
barrier wait, an MMA's commit) or is an event of a kind that is none (an arrival, a store, a fence).
So the facts of the events below an event hold for each of them, whatever the kind of the event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {L : Launch} {m : Mem0} {X : Execution}

private theorem nu_succ (hX : Consistent L kernel Assumptions.all m X) {x j i : Nat} {e : Event}
    (he : X.get (x, j) = some e) (hi : j < i) (hl : i < (X.tr x).length) :
    ∀ f, e.kind ≠ .ub f := noUb_kind_of_lt hX he hi hl

private theorem nu_kind {a : EvId} {e : Event} {k : Kind} {pc : Nat}
    (he : X.get a = some e) (h : X.get a = some ⟨pc, k⟩) (hk : ∀ f, k ≠ .ub f) :
    ∀ f, e.kind ≠ .ub f := by
  rw [he] at h
  obtain rfl := Option.some.inj h
  exact hk

private theorem len_of {x j : Nat} {ev : Event} (h : X.get (x, j) = some ev) :
    j < (X.tr x).length := (List.getElem?_eq_some_iff.mp h).1

/-- The source of a step of the program order, a synchronization or a fence order. -/
private theorem step_nonUb (hX : Consistent L kernel Assumptions.all m X) {a b : EvId} {e : Event}
    (h : po X a b ∨ CtaBarSync L X a b ∨ MSync L X a b ∨ ClusterSync L X a b ∨
      WarpBarSync L X a b ∨ synchronizesWith L X a b ∨ FenceSync L X a b)
    (he : X.get a = some e) : ∀ f, e.kind ≠ .ub f := by
  obtain ⟨x, j⟩ := a
  rcases h with ⟨rfl, hj, hb, -⟩ | ⟨-, key, i, j', ⟨-, ⟨c, pc, mode, hg⟩, -⟩, -, hi, -⟩ |
    ⟨x', w, mm, rs, as, ⟨tx, c, pc, hg⟩, -, -, -, -, -, hx, hjx⟩ |
    ⟨-, i, j', -, hl, hi, -⟩ |
    ⟨i, j', ⟨-, mask, inst, ⟨pc, hg⟩, -⟩, hi, -⟩ | ⟨a', b', bs, cs, hw, -⟩ | hF
  · exact nu_succ hX he hj hb
  · exact nu_succ hX he hi (len_of hg)
  · obtain ⟨x1, x2⟩ := x'
    subst hx
    rcases Nat.lt_or_ge j x2 with h | h
    · exact nu_succ hX he h (len_of hg)
    · obtain rfl : j = x2 := by simp only at hjx; omega
      exact nu_kind he hg (fun _ h => by cases h)
  · exact nu_succ hX he hi hl
  · exact nu_succ hX he hi (len_of hg)
  · rcases hw with ⟨pc, hg⟩ | ⟨old, pc, hg⟩
    · exact nu_kind he hg (fun _ h => by cases h)
    · exact nu_kind he hg (fun _ h => by cases h)
  · rcases hF with ⟨w, r, a', b', bs, cs, se, sf, hw, -, -, hrel, -, -⟩ | ⟨⟨s, s', hs, -, -⟩, -⟩
    · rcases hrel with ⟨rfl, -⟩ | ⟨sem, ⟨pc, hg⟩, -, -, -⟩
      · rcases hw with ⟨pc, hg⟩ | ⟨old, pc, hg⟩
        · exact nu_kind he hg (fun _ h => by cases h)
        · exact nu_kind he hg (fun _ h => by cases h)
      · exact nu_kind he hg (fun _ h => by cases h)
    · obtain ⟨pc, hg⟩ := hs
      exact nu_kind he hg (fun _ h => by cases h)

/-- **The source of a step of the tcgen05 order is no undefined behaviour.** -/
theorem tcStep_nonUb (hX : Consistent L kernel Assumptions.all m X) {a b : EvId}
    (h : TcMma.TcStep L X a b) {e : Event} (he : X.get a = some e) : ∀ f, e.kind ≠ .ub f := by
  rcases h with hb | ⟨mm, tx, c, rel, rs, acq, ws, ⟨pc, hg⟩, -⟩ |
    ⟨acq, ws, ⟨n, mm, ⟨commit, s, rank, -, ⟨hc1, hc2, -, s', ⟨pc, hg⟩⟩, -⟩, -⟩, -⟩
  · induction hb using Relation.TransGen.head_induction_on with
    | single hs => exact step_nonUb hX hs he
    | head hs _ _ => exact step_nonUb hX hs he
  · exact nu_kind he hg (fun _ h => by cases h)
  · obtain ⟨x, j⟩ := a
    obtain ⟨cx, cj⟩ := commit
    simp only at hc1 hc2 hg
    subst hc1
    exact nu_succ hX he hc2 (len_of hg)

/-- **An event below another in the tcgen05 order is no undefined behaviour.** -/
theorem tcTrans_nonUb (hX : Consistent L kernel Assumptions.all m X) {a b : EvId}
    (h : Relation.TransGen (TcMma.TcStep L X) a b) {e : Event} (he : X.get a = some e) :
    ∀ f, e.kind ≠ .ub f := by
  induction h using Relation.TransGen.head_induction_on with
  | single hs => exact tcStep_nonUb hX hs he
  | head hs _ _ => exact tcStep_nonUb hX hs he

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from RunClass.lean
/-! # The elements of a vector access and the pcs that are not quiet

Facts of runs (`SameAccess`) used by the step of warpgroup 0's trace: the consecutive elements of a
run are consecutive accesses (`sameAccess_adj`), every event of a run has an access, and an
event that is not quiet is at one of the pcs a clause lemma handles (`w0Quiet_or`). -/

/-! # Validity through the end of a vector access

`W0Run P L X w`: for an event `w = (g, k)` of warpgroup 0 the lane's prefix is valid through
every element `m` of the vector access that starts at `k`. Its proof at `w` starts from the run
start `s` of `w` (`runStart`: the least `s` with `SameAccess (g, s) (g, k)`, or `k`), where the
program order gives the validity of the prefix before the run, and steps through the run
(`W0Run.of_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {X : Execution}

theorem Acc.shift_shift (a b : Nat) (x : Acc) :
    Acc.shift a (Acc.shift b x) = Acc.shift (b + a) x := by
  simp only [Acc.shift, Loc.at, Nat.add_mul, Nat.add_assoc]

/-- **A prefix of a run is a run.** -/
theorem sameAccess_mid {g s j m : Nat} (h : SameAccess X (g, s) (g, m)) (h1 : s ≤ j)
    (h2 : j ≤ m) : SameAccess X (g, s) (g, j) := by
  obtain ⟨hf, hd⟩ := h
  have hs : ((X.get (g, s)).bind Event.acc).isSome := by
    have := hd (m - s) le_rfl
    rw [show s + (m - s) = m by omega] at this
    cases ha : (X.get (g, s)).bind Event.acc with
    | none => rw [ha] at this; simp [this] at hf
    | some a => simp
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨?_, fun d hd' => hd d (by simp only at hd' ⊢; omega)⟩
  have := hd (j - s) (by omega)
  rw [show s + (j - s) = j by omega, ha] at this
  simp [this]

/-- **Runs compose.** -/
theorem sameAccess_trans {g s k m : Nat} (h1 : SameAccess X (g, s) (g, k))
    (h2 : SameAccess X (g, k) (g, m)) (hsk : s ≤ k) (hkm : k ≤ m) :
    SameAccess X (g, s) (g, m) := by
  refine ⟨h2.1, fun d hd => ?_⟩
  simp only at hd ⊢
  by_cases hdk : d ≤ k - s
  · exact h1.2 d (by simpa using hdk)
  · have e1 := h1.2 (k - s) le_rfl
    have e2 := h2.2 (d - (k - s)) (by simp only; omega)
    simp only [show s + (k - s) = k by omega] at e1
    simp only [show k + (d - (k - s)) = s + d by omega] at e2
    rw [e2, e1]
    cases (X.get (g, s)).bind Event.acc <;> simp [Acc.shift_shift, show
      k - s + (d - (k - s)) = d by omega]

/-- **The run start of an event.** -/
theorem runStart (X : Execution) (g k : Nat) :
    ∃ s, s ≤ k ∧ (s = k ∨ SameAccess X (g, s) (g, k)) ∧
      ∀ j, j < s → ¬ SameAccess X (g, j) (g, k) := by
  classical
  have hex : ∃ s, s ≤ k ∧ (s = k ∨ SameAccess X (g, s) (g, k)) := ⟨k, le_rfl, Or.inl rfl⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hs => ?_⟩
  have hjk : j ≤ k := by have := (Nat.find_spec hex).1; omega
  exact Nat.find_min hex hj ⟨hjk, Or.inr hs⟩

/-- A run element is a memory access, unless the run is the single event. -/
@[expose]
def RunIn (X : Execution) (g s m j : Nat) : Prop :=
  s ≤ j ∧ j ≤ m ∧ (j = s ∨ SameAccess X (g, s) (g, j))

/-- **The claim `Q`**: the lane's prefix is valid through every element of the run at `w` that is
no undefined behaviour. -/
@[expose]
def W0Run (P : Params) (L : Launch) (X : Execution) (w : EvId) : Prop :=
  warp L w.1 < 4 → ∀ m, w.2 ≤ m → (m = w.2 ∨ SameAccess X w (w.1, m)) → NonUbAt X (w.1, m) →
    W0Valid P.scale ((X.tr w.1).take (m + 1))

theorem W0Run.valid {w : EvId} (h : W0Run P L X w) (hw : warp L w.1 < 4) (hn : NonUbAt X w) :
    W0Valid P.scale ((X.tr w.1).take (w.2 + 1)) := h hw w.2 le_rfl (Or.inl rfl) hn

/-- **The run step**: the prefix before the run and a step for each run element at `w` give
the claim at `w`. `hpre` is the validity of the prefix of the lane before the run start,
`hstep` the step of an element `j` of the run from `s` through `m`. -/
theorem W0Run.of_step {L : Launch} {m : Mem0}
    (hX : Consistent L kernel Assumptions.all m X) {g k : Nat} (hk : k < (X.tr g).length)
    (hpre : ∀ s, s ≤ k → (s = k ∨ SameAccess X (g, s) (g, k)) →
      (∀ j, j < s → ¬ SameAccess X (g, j) (g, k)) → W0Valid P.scale ((X.tr g).take s))
    (hstep : ∀ s m j, s ≤ k → (s = k ∨ SameAccess X (g, s) (g, k)) → k ≤ m →
      (m = k ∨ SameAccess X (g, k) (g, m)) → RunIn X g s m j → NonUbAt X (g, j) →
      W0Valid P.scale ((X.tr g).take j) → W0Valid P.scale ((X.tr g).take (j + 1))) :
    W0Run P L X (g, k) := by
  intro _ m hkm hm hnm
  have hml : m < (X.tr g).length := by
    rcases hm with rfl | hm
    · exact hk
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind hm.1)
      exact (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hsk, hs, hmin⟩ := runStart X g k
  have hsm : SameAccess X (g, s) (g, m) ∨ s = m := by
    rcases hm with rfl | hm
    · rcases hs with rfl | hs
      · exact Or.inr rfl
      · exact Or.inl hs
    · rcases hs with rfl | hs
      · exact Or.inl hm
      · exact Or.inl (sameAccess_trans hs hm hsk hkm)
  have hall : ∀ t, s ≤ t → t ≤ m → W0Valid P.scale ((X.tr g).take (t + 1)) := by
    intro t hst htm
    induction t, hst using Nat.le_induction with
    | base =>
      refine hstep s m s hsk hs hkm hm ⟨le_rfl, by omega, Or.inl rfl⟩ ?_ (hpre s hsk hs hmin)
      intro e he f
      rcases Nat.lt_or_ge s m with h | h
      · exact noUb_kind_of_lt hX he h hml f
      · obtain rfl : s = m := by omega
        exact hnm e he f
    | succ t hst ih =>
      have ht : W0Valid P.scale ((X.tr g).take (t + 1)) := ih (by omega)
      refine hstep s m (t + 1) hsk hs hkm hm ⟨by omega, htm, Or.inr ?_⟩ ?_ ht
      · rcases hsm with h | rfl
        · exact sameAccess_mid h (by omega) htm
        · omega
      · intro e he f
        rcases Nat.lt_or_ge (t + 1) m with h | h
        · exact noUb_kind_of_lt hX he h hml f
        · obtain rfl : t + 1 = m := by omega
          exact hnm e he f
  exact hall m (by omega) le_rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

noncomputable section

variable {X : Execution}

/-- The first element of a run has an access. -/
theorem shift_zero_aux (x : Acc) : Acc.shift 0 x = x := by
  obtain ⟨⟨a, b⟩, sz, ac, rl, sc, el, rx⟩ := x
  simp [Acc.shift, Loc.at]

theorem sameAccess_first {g s m : Nat} (h : SameAccess X (g, s) (g, m)) (hsm : s ≤ m) :
    ((X.get (g, s)).bind Event.acc).isSome := by
  have := h.2 (m - s) (by simp only; omega)
  rw [show s + (m - s) = m by omega] at this
  cases ha : (X.get (g, s)).bind Event.acc with
  | none =>
    rw [ha] at this
    have h1 := h.1
    simp only [this, Option.map_none] at h1
    simp at h1
  | some a => simp

/-- Every event of a run has an access. -/
theorem sameAccess_acc {g s m j : Nat} (h : SameAccess X (g, s) (g, m)) (h1 : s ≤ j)
    (h2 : j ≤ m) : ((X.get (g, j)).bind Event.acc).isSome := by
  have hs := sameAccess_first h (by omega)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  have := h.2 (j - s) (by simp only; omega)
  rw [show s + (j - s) = j by omega, ha] at this
  simp only [Option.map_some] at this
  rw [this]; rfl

/-- **The elements of a run are consecutive accesses.** -/
theorem sameAccess_adj {g s m j : Nat} (h : SameAccess X (g, s) (g, m)) (h1 : s ≤ j)
    (h2 : j < m) : SameAccess X (g, j) (g, j + 1) := by
  have hs := sameAccess_first h (by omega)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  have e1 := h.2 (j - s) (by simp only; omega)
  have e2 := h.2 (j + 1 - s) (by simp only; omega)
  rw [show s + (j - s) = j by omega, ha] at e1
  rw [show s + (j + 1 - s) = j + 1 by omega, ha] at e2
  refine ⟨by simp [e2], fun d hd => ?_⟩
  simp only at hd ⊢
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · have hz : Acc.shift 0 = id := funext shift_zero_aux
    cases (X.get (g, j)) <;> simp [hz]
  · rw [e1, e2]
    simp only [Option.map_some, Option.some.injEq]
    rw [show j + 1 - s = (j - s) + 1 by omega]
    simp [Acc.shift_shift]

/-- The pcs at which a clause lemma of warpgroup 0's trace is needed. -/
theorem w0Quiet_or (f : Event) : W0Quiet f ∨ f.pc = 103 ∨ f.pc = 156 ∨ f.pc = 200 ∨
    f.pc = 1122 ∨ f.pc = 278 ∨ f.pc = 280 ∨ f.pc = 283 ∨ f.pc = 285 ∨ f.pc = 289 ∨
    f.pc = 572 ∨ f.pc = 578 ∨ f.pc = 1157 ∨ (∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0) ∨
    f.pc ∈ w0OPcs := by
  by_cases h1 : f.pc = 103; · exact Or.inr (Or.inl h1)
  by_cases h2 : f.pc = 156; · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : f.pc = 200; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : f.pc = 1122; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : f.pc = 278; · simp [h5]
  by_cases h6 : f.pc = 280; · simp [h6]
  by_cases h7 : f.pc = 283; · simp [h7]
  by_cases h8 : f.pc = 285; · simp [h8]
  by_cases h9 : f.pc = 289; · simp [h9]
  by_cases h10 : f.pc = 572; · simp [h10]
  by_cases h11 : f.pc = 578; · simp [h11]
  by_cases h12 : f.pc = 1157; · simp [h12]
  by_cases h13 : ∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0
  · simp [h13]
  by_cases h14 : f.pc ∈ w0OPcs
  · simp [h14]
  refine Or.inl ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h12, h14⟩, ?_⟩
  · exact ⟨h4, h3⟩
  · exact ⟨h6, h7⟩
  · exact ⟨h5, h8⟩
  · exact h9
  · exact h10
  · exact h11
  · exact fun k hk hq => h13 ⟨k, hk, hq⟩
  · exact ⟨h1, h2⟩

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from VoteValid.lean
/-! # The vote keeps warpgroup 0's trace valid

At the vote (pc 578) the block in progress has read every word (`w0_block_seen`), and the words
are the valid block's (`W0Early` of the trace before it): each field that was read differs from its
default, so it is the valid block's. The exchange word's reading is the previous event's
(`hpm`, from the clause of the exchange load). The vote changes only its own result. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The last load of a half among the block's events reads 32 words. -/
theorem w0Last_tc_len (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) {pcs : List Nat} {seg : List Event} {K : Nat} (hal : LaneUbFree X g K)
    (hseg : ∀ ev ∈ seg, ∃ i, i < K ∧ X.get (g, i) = some ev)
    (hpcs : ∀ p ∈ pcs, p = 278 ∨ p = 280 ∨ p = 283 ∨ p = 285)
    (hex : ∃ ev ∈ seg, ev.pc ∈ pcs) :
    ∃ v, w0Last w0TcVals pcs seg = some v ∧ v.length = 32 := by
  obtain ⟨ev, hev, hpc⟩ := hex
  obtain ⟨i, hik, hi⟩ := hseg ev hev
  obtain ⟨a, vals, hk, -⟩ := wg0_sldKind hp hX hFw hi (hal.ne hik hi) (hpcs _ hpc)
  obtain ⟨v, hv⟩ := w0Last_some (f := w0TcVals) (seg := seg)
    ⟨ev, hev, hpc, by simp [w0TcVals, hk]⟩
  obtain ⟨ev', hev', hpc', hv'⟩ := w0Last_event hv
  obtain ⟨i', hik', hi'⟩ := hseg ev' hev'
  obtain ⟨a', vals', hk', -⟩ := wg0_sldKind hp hX hFw hi' (hal.ne hik' hi') (hpcs _ hpc')
  refine ⟨v, hv, ?_⟩
  have : w0TcVals ev' = some vals' := by simp [w0TcVals, hk']
  rw [this] at hv'
  obtain rfl := Option.some.inj hv'
  exact scoreLdLen hp hX hi' hk' (by simpa using hpcs _ hpc')

/-- The last mask word read of a block is a 32-bit word. -/
theorem w0Last_mask (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) {seg : List Event} {K : Nat} (hal : LaneUbFree X g K)
    (hseg : ∀ ev ∈ seg, ∃ i, i < K ∧ X.get (g, i) = some ev)
    (hex : ∃ ev ∈ seg, ev.pc = 289) :
    ∃ x : BitVec 64, w0Last w0RdVal [289] seg = some (.bits 32 x) := by
  have key : ∀ ev ∈ seg, ev.pc = 289 → ∃ x : BitVec 64, w0RdVal ev = some (.bits 32 x) := by
    intro ev hev hpc
    obtain ⟨i, hik, hi⟩ := hseg ev hev
    obtain ⟨a, bs, hk⟩ := wg0_vmKind hp hX hFw hi (hal.ne hik hi) hpc
    obtain ⟨pc, kd⟩ := ev
    simp only at hpc hk
    subst hpc hk
    obtain ⟨x, hx, -⟩ := valid_read_word hp hX hFw (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw)
      (hal.mono hik.le) hi
      ⟨hw, by norm_num, by norm_num⟩
    exact ⟨x, by simp [w0RdVal, hx]⟩
  obtain ⟨ev, hev, hpc⟩ := hex
  obtain ⟨x0, hx0⟩ := key ev hev hpc
  obtain ⟨v, hv⟩ := w0Last_some (f := w0RdVal) (pcs := [289]) (seg := seg)
    ⟨ev, hev, by simp [hpc], by simp [hx0]⟩
  obtain ⟨ev', hev', hpc', hv'⟩ := w0Last_event hv
  obtain ⟨x, hx⟩ := key ev' hev' (by simpa using hpc')
  rw [hx] at hv'
  exact ⟨x, by rw [hv, ← Option.some.inj hv']⟩

/-- **A complete peer pair is not the default**: the first element read is a value of eight
bytes, or the zero word. -/
theorem w0_peer_ne_default (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k k0 : Nat}
    (hv : W0Valid P.scale ((X.tr g).take k)) (hk0 : k0 < 8)
    (hn2 : 2 ≤ ((w0Scan ((X.tr g).take k)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length) (hal : LaneUbFree X g k) :
    (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 ≠ (.pred false, .pred false) := by
  obtain ⟨j0, j1, x, y, a0, b0, a1, b1, hj0, hj1, hx, hy, -, -, hkx, hky, hpx, hpy, hw0, hw1,
    hpeer⟩ := w0_peer_events hp hX hFw hw hv hk0 (Nat.le_succ k) hn2 hal
  have hpw : (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 =
      w0Peer (w0Fin ((X.tr g).take k)).2 k0 := by simp [w0Words, hk0]
  rw [hpw, hpeer]
  intro h
  have h1 := congrArg Prod.fst h
  simp only at h1
  obtain ⟨pc, kd⟩ := x
  simp only at hkx
  subst hkx
  have hlen : b0.length = 8 := by
    have := (hX.rf (.thread (g, j0)) a0 b0 (Or.inl ⟨pc, hx⟩)).1
    rw [this]; exact hw0.2
  simp only [w0A0] at h1
  cases hr : rebuild 3 b0 with
  | error f => simp [hr, Except.toOption] at h1
  | ok v =>
    have hb := PTX.V5.Core.rebuild_bytes_eq_length 3 b0 v hr
    rw [hlen] at hb
    simp only [hr, Except.toOption, Option.getD_some] at h1
    subst h1
    simp [Value.bytes] at hb

/-- **The block's words at the exchange store and at the vote agree with a valid block** on the
high half, the mask word and the peer pairs (they were read: `w0_block_seen`), and on the low
half and the exchange word where those were read (`W0Early`). -/
theorem w0_early_agree (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 566 ∨ e.pc = 578) (h : W0Valid P.scale
    ((X.tr g).take k)) :
    ∃ w' : W0Words, W0Ok P.scale w' ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).lo = [] ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).lo = w'.lo) ∧
      (w0Words (w0Fin ((X.tr g).take k)).2).hi = w'.hi ∧
      (w0Words (w0Fin ((X.tr g).take k)).2).mw = w'.mw ∧
      (∀ k0 < 8, (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 = w'.pw k0) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).pm = .pred false ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).pm = w'.pm) := by
  have hal := noUbBefore_of_get hX he
  obtain ⟨hlo, hhi, hmw, hpw⟩ := w0_block_seen hp hX hFw (LaneAlive.of_get hal he hub) hw he hpc h
  have hfs : (w0Scan ((X.tr g).take k)).2 = (w0Fin ((X.tr g).take k)).2 := (w0Fin_snd _).symm
  have hseg := w0_block_events X g k
  rw [hfs] at hlo hhi hmw
  obtain ⟨w', hw', e_lo, e_hi, e_mw, e_pw, e_pm⟩ : ∃ w' : W0Words, W0Ok P.scale w' ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).lo = [] ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).lo = w'.lo) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).hi = [] ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).hi = w'.hi) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).mw = .pred false ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).mw = w'.mw) ∧
      (∀ k0 < 8, (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 = (.pred false, .pred false) ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 = w'.pw k0) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).pm = .pred false ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).pm = w'.pm) := by
    rcases h.early with h0 | h1
    · obtain ⟨ev, hev, -⟩ := hlo
      rw [h0] at hev
      cases hev
    · exact h1
  refine ⟨w', hw', e_lo, ?_, ?_, fun k0 hk0 => ?_, e_pm⟩
  · refine e_hi.resolve_left fun h0 => ?_
    obtain ⟨v, hv, hl⟩ := w0Last_tc_len hp hX hFw hal hseg (pcs := [278, 285])
      (by intro p hp'; simp at hp'; omega)
      (by obtain ⟨ev, hev, hc⟩ := hhi; exact ⟨ev, hev, by simpa using hc⟩)
    simp only [w0Words, hv, Option.getD_some] at h0
    rw [h0] at hl
    cases hl
  · refine e_mw.resolve_left fun h0 => ?_
    obtain ⟨x, hx⟩ := w0Last_mask hp hIn hX hFw hw hal hseg hmw
    simp only [w0Words, hx, Option.getD_some] at h0
    cases h0
  · exact (e_pw k0 hk0).resolve_left (w0_peer_ne_default hp hX hFw hw h hk0 (hpw k0 hk0) hal)

/-- **The vote keeps the trace valid.** `hpm` is the exchange word's reading (the clause of the
event before the vote): it differs from the default. -/
theorem w0Valid_snoc_vote (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ u, e.kind ≠ .ub u)
    (hw : warp L g < 4) (hpc : e.pc = 578)
    (hpm : (w0Words (w0Fin ((X.tr g).take k)).2).pm ≠ .pred false)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  have hal := noUbBefore_of_get hX he
  obtain ⟨hlo, hhi, hmw, hpw⟩ := w0_block_seen hp hX hFw (LaneAlive.of_get hal he hub) hw he
    (Or.inr hpc) h
  have hfs : (w0Scan ((X.tr g).take k)).2 = (w0Fin ((X.tr g).take k)).2 := (w0Fin_snd _).symm
  have hseg := w0_block_events X g k
  rw [hfs] at hlo hhi hmw
  refine w0Core_vote hpc ?_ ?_ ?_ (fun k0 hk0 => w0_peer_ne_default hp hX hFw hw h hk0
    (hpw k0 hk0) hal) hpm h
  · obtain ⟨v, hv, hl⟩ := w0Last_tc_len hp hX hFw hal hseg (pcs := [280, 283])
      (by intro p hp'; simp at hp'; omega)
      (by obtain ⟨ev, hev, hc⟩ := hlo; exact ⟨ev, hev, by simpa using hc⟩)
    simp only [w0Words, hv, Option.getD_some]
    intro h0
    rw [h0] at hl
    cases hl
  · obtain ⟨v, hv, hl⟩ := w0Last_tc_len hp hX hFw hal hseg (pcs := [278, 285])
      (by intro p hp'; simp at hp'; omega)
      (by obtain ⟨ev, hev, hc⟩ := hhi; exact ⟨ev, hev, by simpa using hc⟩)
    simp only [w0Words, hv, Option.getD_some]
    intro h0
    rw [h0] at hl
    cases hl
  · obtain ⟨x, hx⟩ := w0Last_mask hp hIn hX hFw hw hal hseg hmw
    simp only [w0Words, hx, Option.getD_some]
    intro h0
    cases h0

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PmValid.lean
/-! # The exchange load keeps warpgroup 0's trace valid

The exchange load at pc 572 reads the word the partner's store at pc 566 wrote (`rmax_read_bytes`
with the partner's valid prefixes below the load). That store's word depends only on the block's
high words, mask word and peer pairs, which the partner's block had read (`w0_block_seen`) and
which agree with a valid block (`w0_early_agree`), so it is a number or negative infinity
(`w0_mst_word`, the score-word predicate): the word keeps the block's words valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The word of a store at pc 566 is a scalar number or negative infinity**, from the validity
of the lane's prefix before the store. -/
theorem w0_mst_store (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hpc : e.pc = 566)
    (h : W0Valid P.scale ((X.tr g).take k)) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧ ScoreWord v := by
  intro a bs hk
  obtain ⟨w', hw', -, eH, eM, eP, -⟩ := w0_early_agree hp hIn hX hFw hw he
    (fun _ h => by rw [hk] at h; cases h) (Or.inl hpc) h
  have hw'' : W0Ok P.scale { w' with pw := (w0Words (w0Fin ((X.tr g).take k)).2).pw } :=
    ⟨hw'.scale, hw'.hiLen, hw'.hi, hw'.loLen, hw'.lo, hw'.mask,
      fun j hj => by simpa only [eP j hj] using hw'.peer j hj, hw'.pm⟩
  obtain ⟨v, h1, h2, h4⟩ := w0_mst_word hp hX hFw hw he hpc h hw'' eH eM (fun _ => rfl)
    a bs hk
  exact ⟨v, h1, h2, h4⟩

/-- **The exchange load reads the partner's store at pc 566** (valid rows): with the partner's
valid prefixes below the load (`hbelow`), the load at pc 572 of lane `g` returns the word `v` the
partner's store at pc 566 after `2 r + 1` barrier-9 events wrote (`r` the blocks `g` has closed
before the load), a scalar number or negative infinity. -/
theorem w0_pm_peer_read (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hw : warp L g < 4) (hbelow : W0Below P L X (w0Partner L g) g k) :
    ∃ (j : Nat) (f : Event) (a' : Acc) (ws : List Byte) (v : Value),
      X.get (w0Partner L g, j) = some f ∧ f.pc = 566 ∧ f.kind = .wr a' ws ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) ∧
      bs = ws.map some ∧ ws = v.toBytes ∧ Scal v ∧ ScoreWord v ∧ rebuild 3 bs = .ok v := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hub : ∀ u, (⟨572, .rd a bs⟩ : Event).kind ≠ .ub u := fun _ h => by cases h
  have hcnt := w0_cnt_exch hp hX hFw hw he hub (Or.inl rfl)
  have hrR := w0_len_lt hp hX hFw hw he hub (Or.inr rfl)
  have hpl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 1155 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → False := by
    intro j f hf h1155 htc hcj
    have h1 := w0Fin_length_st hp hX hFw hwh hf (hbelow j f hf htc).2 (Or.inr h1155) hcj
    have h2 := w0_len_epi hp hX hFw hwh hf (hbelow j f hf htc).2 (Or.inl h1155)
    have h3 : blocksOf P L (w0Partner L g / L.block) = blocksOf P L (g / L.block) := by
      rw [hdiv]
    omega
  have hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → (f.pc = 566 ∨ f.pc = 1155) →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → ws.length = 4 := by
    intro j f a' ws hf hfpc hk' htc hcj
    rcases hfpc with h566 | h1155
    · obtain ⟨v, h1, -, h3⟩ := w0_mst_store hp hIn hX hFw hwh hf h566
        (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
      rw [h1]
      simp [Value.toBytes, (scoreWord_clean h3).1]
    · exact (hpl j f hf h1155 htc hcj).elim
  obtain ⟨j, f, a', ws, hf, hfpc, hk', hcj, htc, hbs⟩ := rmax_read_bytes hp hX hFw
    (hIn.bar hp X hX hFw) hw he (Or.inl rfl) hcnt hrR.le hbelow hlen
  have h566 : f.pc = 566 := hfpc.resolve_right fun h1155 => hpl j f hf h1155 htc hcj
  obtain ⟨v, hv1, hv2, hv3⟩ := w0_mst_store hp hIn hX hFw hwh hf h566
    (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
  refine ⟨j, f, a', ws, v, hf, h566, hk', hcj, htc, hbs, hv1, hv2, hv3, ?_⟩
  rw [hbs, hv1]
  exact rebuild_of_scal (by rw [(scoreWord_clean hv3).1]; omega) hv2

/-- **The word of the exchange load** (valid rows): a clean finite number or negative infinity. -/
theorem w0_pay_pm (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hw : warp L g < 4) (hbelow : W0Below P L X (w0Partner L g) g k) :
    ∃ v, rebuild 3 bs = .ok v ∧ V5.Core.Clean v ∧ (W0Fin v ∨ v = w0NegInf) := by
  obtain ⟨j, f, a', ws, v, -, -, -, -, -, -, -, -, hv3, hrb⟩ :=
    w0_pm_peer_read hp hIn hX hFw he hw hbelow
  exact ⟨v, hrb, scoreWord_clean hv3, (w0Ok_pm_of_has hv3).2⟩

/-- **The exchange load keeps the trace valid**: the new exchange word differs from the default. -/
theorem w0Valid_snoc_pm (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hw : warp L g < 4) (hbelow : W0Below P L X (w0Partner L g) g k)
    (h : W0Valid P.scale ((X.tr g).take k)) :
    W0Valid P.scale ((X.tr g).take (k + 1)) ∧
      (w0Words (w0Fin ((X.tr g).take (k + 1))).2).pm ≠ .pred false := by
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he (fun f hf => by cases hf)
    (by show 103 ≤ 572; omega) h
  rw [trace_take_succ he]
  exact w0Core_pm hp.scalePos rfl rfl hb (w0_pay_pm hp hIn hX hFw he hw hbelow) h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PeCarry.lean
/-! # The two lanes of a pair carry the same maximum, from valid prefixes

`W0Under P L X g k`: every event of a lane of warps 0 to 3 below the event `(g, k)` in the tcgen05
order has a valid prefix of its lane through it. At the epilogue's row-sum load of lane `g`
(pc 1157) and the partner's row-sum store (pc 1155) that the load reads, the blocks the two
lanes finished fold to the same true maximum (`w0_carry_eq`): block `t` of each lane has the
exchange word of the other's block `t` (`w0_pm_link`, both ways). -/

/-! # A block's exchange word is the partner's maximum, from valid prefixes

Block `t` of lane `x`, closed within the first `Nx` events, read at its exchange load (pc 572)
the word the partner's store at pc 566 of its block `t` wrote (`w0_pm_peer_read`); the partner's
block `t`, closed within its first `Ny` events, has the words that store reads as the partner's
`w0Loc` (`w0_mst_value_fin`), and the block's `pm` word is the load's value. The proof uses the
prefixes `W0Valid` of the two lanes only (no complete execution), and the guard `W0Below` of the
partner's events below the load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {x : Nat}

/-- **Block `t` of a lane and of its partner** (valid prefixes): the exchange word of the lane's
block `t` reads as the `w0Loc` of the partner's block `t`. -/
theorem w0_pm_link (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L x < 4) {t Nx Ny : Nat} (hax : LaneUbFree X x Nx)
    (hay : LaneUbFree X (w0Partner L x) Ny) (hvx : W0Valid P.scale ((X.tr x).take Nx))
    (hvy : W0Valid P.scale ((X.tr (w0Partner L x)).take Ny))
    (htx : t < (w0Fin ((X.tr x).take Nx)).1.length)
    (hty : t < (w0Fin ((X.tr (w0Partner L x)).take Ny)).1.length)
    (hG : ∀ kt a bs, kt < Nx → X.get (x, kt) = some ⟨572, .rd a bs⟩ →
      W0Below P L X (w0Partner L x) x kt) :
    ∃ sx sy, (w0Fin ((X.tr x).take Nx)).1[t]? = some sx ∧
      (w0Fin ((X.tr (w0Partner L x)).take Ny)).1[t]? = some sy ∧
      w0FE (w0Words sx).pm = w0Loc P.scale (w0Words sy) := by
  have hno : ∀ k, k ≤ Nx → W0NoEarlyClose ((X.tr x).take k) := fun k hk =>
    w0_noEarly_pre hp hX hFw hw (hax.mono hk)
  obtain ⟨K, c, hKc, hKpc, hct⟩ := w0_close_idx (l := (X.tr x).take Nx) (t := t)
    (by rw [← w0Fin_length (hno Nx le_rfl)]; exact htx)
  have hKk : K < Nx := by
    have := (List.getElem?_eq_some_iff.mp hKc).1
    simp only [List.length_take] at this
    omega
  have hK : X.get (x, K) = some c := by
    rw [List.getElem?_take_of_lt hKk] at hKc
    exact hKc
  have hg := V5.Frame.lt_of_get hX hK
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  have hnoh : ∀ k, k ≤ Ny → W0NoEarlyClose ((X.tr (w0Partner L x)).take k) := fun k hk =>
    w0_noEarly_pre hp hX hFw hwh (hay.mono hk)
  have hlK : (w0Fin ((X.tr x).take K)).1.length = t := by
    rw [w0Fin_length (hno K hKk.le), ← hct, List.take_take, Nat.min_eq_left hKk.le]
  obtain ⟨kt, a, bs, hkK, hget, hcnt⟩ := w0_load_of_close hp hX hFw hw
    (hax.mono hKk.le) (NoUbBefore.ne hax hKk hK)
    (Wg0.W0Valid.take_le hvx hKk.le) hK hKpc
  rw [hlK] at hcnt
  have hlkt : (w0Fin ((X.tr x).take kt)).1.length = t :=
    w0Fin_length_exch hp hX hFw hw hget (NoUbBefore.ne hax (by omega) hget) (Or.inl rfl) hcnt
  obtain ⟨j, f, a', ws, v, hf, h566, hk', hcj, htcf, hbs, hv1, hv2, -, hrb⟩ :=
    w0_pm_peer_read hp hIn hX hFw hget hw (hG kt a bs (by omega) hget)
  rw [hlkt] at hcj
  have hlj := w0Fin_length_st hp hX hFw hwh hf (tcTrans_nonUb hX htcf hf) (Or.inl h566) hcj
  obtain ⟨K', c', hKc', hKpc', hct'⟩ := w0_close_idx
    (l := (X.tr (w0Partner L x)).take Ny) (t := t)
    (by rw [← w0Fin_length (hnoh Ny le_rfl)]; exact hty)
  have hKk' : K' < Ny := by
    have := (List.getElem?_eq_some_iff.mp hKc').1
    simp only [List.length_take] at this
    omega
  have hK' : X.get (w0Partner L x, K') = some c' := by
    rw [List.getElem?_take_of_lt hKk'] at hKc'
    exact hKc'
  have hlK' : (w0Fin ((X.tr (w0Partner L x)).take K')).1.length = t := by
    rw [w0Fin_length (hnoh K' hKk'.le), ← hct', List.take_take, Nat.min_eq_left hKk'.le]
  have hjK' : j < K' := by
    by_contra hnot
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hlt
    · rw [hf] at hK'
      cases hK'
      omega
    · exact w0_noClose_between (X := X) (g := w0Partner L x) (k := K') (K := j)
        (by rw [← w0Fin_length (w0_noEarly_pre hp hX hFw hwh (noUbBefore_of_get hX hf)),
          ← w0Fin_length (hnoh K' hKk'.le), hlj, hlK']) K' le_rfl hlt c' hK'
        hKpc'
  obtain ⟨K0, hjK0, hK0K', ⟨c0, hc0, hc0pc⟩, hsame, hval⟩ := w0_mst_value_fin hp hX hFw hwh
    (Wg0.W0Valid.take_le hvy (by omega : K' + 1 ≤ Ny)) hf h566 hK'
    (NoUbBefore.ne hay hKk' hK') hKpc' hjK'
  obtain ⟨v2, hv2b, hv2s, hRd⟩ := hval a' ws hk'
  have hblocky := w0Fin_block_of_close hp hX hFw hwh hc0 hc0pc (by omega : K0 < Ny) hay
  rw [hsame, hlj] at hblocky
  obtain ⟨K0x, hkK0x, hK0xK, ⟨c0x, hc0x, hc0xpc⟩, hfirst⟩ := w0_first_close hK hKpc hkK
  have hpm := w0_pm_fin hp hX hFw hw (Wg0.W0Valid.take_le hvx (by omega : K0x ≤ Nx)) hget
    rfl rfl hc0x hkK0x hfirst
  have hrd := w0_pm_rd (Wg0.W0Valid.take_le hvx (by omega : K0x + 1 ≤ Nx)) hc0x hc0xpc
  have hlx : (w0Fin ((X.tr x).take K0x)).1.length = t := by
    rw [w0Fin_length (hno K0x (by omega)), w0Closed_take_eq hkK0x.le (fun q hq1 hq2 ev hev => by
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hq
      · rw [hget] at hev; cases hev; simp
      · exact hfirst q hq hq2 ev hev), ← w0Fin_length (hno kt (by omega))]
    exact hlkt
  have hblockx := w0Fin_block_of_close hp hX hFw hw hc0x hc0xpc (by omega : K0x < Nx) hax
  rw [hlx] at hblockx
  refine ⟨_, _, hblockx, hblocky, ?_⟩
  have hb4 : 0 < v2.bytes := by rw [hRd.1.1]; omega
  have hvv : v = v2 := by
    have h1 : rebuild 3 bs = .ok v2 := by
      rw [hbs, hv2b]
      exact rebuild_of_scal hb4 hv2s
    rw [hrb] at h1
    exact Except.ok.inj h1
  have hpmv : (w0Words (w0Fin ((X.tr x).take K0x)).2).pm = v2 := by
    rw [hpm, hrb, hvv]
    rfl
  rw [hpmv] at hrd ⊢
  exact rd_unique hrd hRd

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The events below an event are valid**: the induction hypothesis of the trace's proof. -/
@[expose]
def W0Under (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∀ y j f, X.get (y, j) = some f → warp L y < 4 →
    Relation.TransGen (TcMma.TcStep L X) (y, j) (g, k) → W0Valid P.scale ((X.tr y).take (j + 1))

/-- **The maxima of two folds of blocks agree** when the exchange word of each block of the
first is the maximum of the second's block, and the other way. -/
theorem w0MxCarry_eq {sc : ℝ} {A B : List (List Event)} (hlen : A.length = B.length)
    (h1 : ∀ t < A.length, ∃ sa sb, A[t]? = some sa ∧ B[t]? = some sb ∧
      w0FE (w0Words sa).pm = w0Loc sc (w0Words sb))
    (h2 : ∀ t < A.length, ∃ sb sa, B[t]? = some sb ∧ A[t]? = some sa ∧
      w0FE (w0Words sb).pm = w0Loc sc (w0Words sa)) : w0MxCarry sc A = w0MxCarry sc B := by
  let term : List Event → EReal := fun seg =>
    max (w0Loc sc (w0Words seg)) (w0FE (w0Words seg).pm)
  have hfold : ∀ bs : List (List Event), w0MxCarry sc bs = (bs.map term).foldl max ⊥ := by
    intro bs
    unfold w0MxCarry
    rw [List.foldl_map]
  have hmap : A.map term = B.map term := by
    refine List.ext_getElem? fun t => ?_
    by_cases ht : t < A.length
    · obtain ⟨sa, sb, ha, hb, h3⟩ := h1 t ht
      obtain ⟨sb', sa', hb', ha', h3'⟩ := h2 t ht
      rw [hb] at hb'
      rw [ha] at ha'
      cases hb'
      cases ha'
      simp only [List.getElem?_map, ha, hb, Option.map_some, term]
      rw [h3, h3', max_comm]
    · have h1 : A[t]? = none := by rw [List.getElem?_eq_none_iff]; omega
      have h2 : B[t]? = none := by rw [List.getElem?_eq_none_iff]; omega
      simp [List.getElem?_map, h1, h2]
  rw [hfold, hfold, hmap]

/-- **The carried maxima of a lane and its partner agree** (valid prefixes): at the lane's
row-sum load (pc 1157) and the partner's row-sum store (pc 1155) that it reads, the blocks of the
two lanes fold to the same true maximum. -/
theorem w0_carry_eq (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k j : Nat} {a : Acc} {bs : List (Option Byte)} {f : Event} (hw : warp L g < 4)
    (he : X.get (g, k) = some ⟨1157, .rd a bs⟩) (hv : W0Valid P.scale ((X.tr g).take k))
    (hf : X.get (w0Partner L g, j) = some f) (hpc : f.pc = 1155)
    (htc : Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k))
    (hU : W0Under P L X g k) :
    w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 =
      w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take j)).1 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hpp := w0Partner_partner hp hw hg
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hjl : j < (X.tr (w0Partner L g)).length := (List.getElem?_eq_some_iff.mp hf).1
  have hlx := w0_len_epi hp hX hFw hw he (fun _ h => by cases h) (Or.inr rfl)
  have hly := w0_len_epi hp hX hFw hwh hf (tcTrans_nonUb hX htc hf) (Or.inl hpc)
  rw [hdiv] at hly
  have hvj : W0Valid P.scale ((X.tr (w0Partner L g)).take (j + 1)) := hU _ j f hf hwh htc
  have hvj' : W0Valid P.scale ((X.tr (w0Partner L g)).take j) :=
    Wg0.W0Valid.take_le hvj (Nat.le_succ j)
  refine w0MxCarry_eq (by rw [hlx, hly]) (fun t ht => ?_) (fun t ht => ?_)
  · refine w0_pm_link hp hIn hX hFw hw (noUbBefore_of_get hX he) (noUbBefore_of_get hX hf) hv hvj'
      ht (by omega) ?_
    intro kt a' bs' hkt hget j' e' hget' htc'
    exact ⟨hU _ j' e' hget' hwh (htc'.trans (w0_tc_572 hp hX hFw hw hget rfl
      (Wg0.W0Valid.take_le hv (by omega)) hkt hkl)),
      tcTrans_nonUb hX (htc'.trans (w0_tc_572 hp hX hFw hw hget rfl
        (Wg0.W0Valid.take_le hv (by omega)) hkt hkl)) hget'⟩
  · have key := w0_pm_link hp hIn hX hFw hwh (t := t) (Nx := j) (Ny := k) (noUbBefore_of_get hX hf)
      (by rw [hpp]; exact noUbBefore_of_get hX he) hvj'
      (by rw [hpp]; exact hv) (by omega) (by rw [hpp]; omega) (by
        intro kt a' bs' hkt hget j' e' hget' htc'
        rw [hpp] at hget' htc'
        have := hU g j' e' hget' hw (htc'.trans ((w0_tc_572 hp hX hFw hwh hget rfl
          (Wg0.W0Valid.take_le hvj (by omega)) hkt hjl).trans htc))
        rw [hpp]
        exact ⟨this, tcTrans_nonUb hX (htc'.trans ((w0_tc_572 hp hX hFw hwh hget rfl
          (Wg0.W0Valid.take_le hvj (by omega)) hkt hjl).trans htc)) hget'⟩)
    rw [hpp] at key
    obtain ⟨sx, sy, h1, h2, h3⟩ := key
    exact ⟨sx, sy, h1, h2, h3⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PeValid.lean
/-! # The row-sum load keeps warpgroup 0's trace valid

The load at pc 1157 of lane `g` reads the word the partner's row-sum store at pc 1155 wrote
(`rmax_read_bytes`, with the partner's valid prefixes below the load): that word reads as
`w0ESum` of the partner's carried statistics (`w0_est_word`), which is nonnegative, and zero when
the lane's own true maximum is `-inf`, as the partner's carried maximum is the lane's
(`w0_carry_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The word of the row-sum load** (valid rows): it reads as `p`, with `0 ≤ p`, and `p = 0`
while the lane's true maximum is `-inf`. -/
theorem w0_pe_payload (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (hw : warp L g < 4)
    (he : X.get (g, k) = some ⟨1157, .rd a bs⟩) (hv : W0Valid P.scale ((X.tr g).take k))
    (hU : W0Under P L X g k) :
    ∃ (v : Value) (p : ℝ), rebuild 3 bs = .ok v ∧ 0 ≤ p ∧ Rd v p ∧
      (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 = ⊥ → p = 0) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hub : ∀ u, (⟨1157, .rd a bs⟩ : Event).kind ≠ .ub u := fun _ h => by cases h
  have hcnt := w0_cnt_exch hp hX hFw hw he hub (Or.inr rfl)
  have hlx := w0_len_epi hp hX hFw hw he hub (Or.inr rfl)
  have hbelow : W0Below P L X (w0Partner L g) g k := fun j f hf htc =>
    ⟨hU _ j f hf hwh htc, tcTrans_nonUb hX htc hf⟩
  have hp566 : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 566 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → False := by
    intro j f hf h566 htc hcj
    have h1 := w0Fin_length_st hp hX hFw hwh hf (tcTrans_nonUb hX htc hf) (Or.inl h566) hcj
    have h2 := w0_len_lt hp hX hFw hwh hf (tcTrans_nonUb hX htc hf) (Or.inl h566)
    rw [hdiv] at h2
    omega
  have hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → (f.pc = 566 ∨ f.pc = 1155) →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → ws.length = 4 := by
    intro j f a' ws hf hfpc hk' htc hcj
    rcases hfpc with h566 | h1155
    · exact (hp566 j f hf h566 htc hcj).elim
    · obtain ⟨v, h1, -, hRd⟩ := w0_est_word hp hX hFw hwh hf h1155
        (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
      rw [h1]
      simp [Value.toBytes, hRd.1.1]
  obtain ⟨j, f, a', ws, hf, hfpc, hk', hcj, htc, hbs⟩ := rmax_read_bytes hp hX hFw
    (hIn.bar hp X hX hFw) hw he (Or.inr rfl) hcnt hlx.le hbelow hlen
  have h1155 : f.pc = 1155 := hfpc.resolve_left fun h566 => hp566 j f hf h566 htc hcj
  obtain ⟨v, hv1, hv2, hRd⟩ := w0_est_word hp hX hFw hwh hf h1155
    (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
  have hcar := w0_carry_eq hp hIn hX hFw hw he hv hf h1155 htc hU
  refine ⟨v, _, ?_, ?_, hRd, fun hbot => ?_⟩
  · rw [hbs, hv1]
    exact rebuild_of_scal (by rw [hRd.1.1]; omega) hv2
  · unfold w0ESum
    split_ifs
    · exact le_rfl
    · exact w0Carry_nonneg _ _
  · have hb : w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take j)).1 = ⊥ := hcar ▸ hbot
    simp [w0ESum, hb]

/-- **The row-sum load keeps the trace valid.** -/
theorem w0Valid_snoc_pe (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (hw : warp L g < 4)
    (he : X.get (g, k) = some ⟨1157, .rd a bs⟩) (hv : W0Valid P.scale ((X.tr g).take k))
    (hU : W0Under P L X g k) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  exact w0Core_pe hp.scalePos rfl rfl (w0_pe_payload hp hIn hX hFw hw he hv hU) hv

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from ScoreValid.lean
/-! # A score load keeps warpgroup 0's trace valid

The load at pc 278, 280, 283 or 285 reads 32 words of the QK chain's cells (`score_ld_word_at`,
from the Tensor Memory words of the events before it in the tcgen05 order): each reads as a
single-precision number, so the new half of the block's words is valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The words of a score load** (valid rows): 32 words that read as `f32` numbers, the high
half's clean and finite, the low half's score halves. -/
theorem w0_pay_score (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4) (hpc : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) :
    ∃ vals, w0TcVals e = some vals ∧ vals.length = 32 ∧ ∀ c < 32,
      W0HiWord (vals.getD c (.pred false)) ∧ W0LoWord (vals.getD c (.pred false)) := by
  obtain ⟨a, vals, hk, -, -⟩ := wg0_sldKind hp hX hFw he hub hpc
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hk
  obtain ⟨hc4, hc3⟩ := wg0_sldCol hp hX hFw he hpc
  have hlen : vals.length = 32 := scoreLdLen hp hX he rfl (by simp only [List.mem_cons]; omega)
  have hat : Wg0At L g pc := ⟨hw, by omega, by omega⟩
  refine ⟨vals, rfl, hlen, fun c hc => ?_⟩
  obtain ⟨-, -, ⟨x, hx⟩, -⟩ := score_ld_word_at hp hIn hX hFw hbelow he hat
    (by by_cases h1 : pc = 278 ∨ pc = 283
        · have := hc4 h1; omega
        · have := hc3 (by omega); omega)
    (j := c) (by omega)
  rw [List.getD_eq_getElem?_getD, hx]
  exact ⟨⟨clean_float x, x, by simp [valFloat]; rfl⟩, trivial⟩

/-- **A score load keeps the trace valid.** -/
theorem w0Valid_snoc_score (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4)
    (hpc : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  obtain ⟨vals, hv, hlen, hpay⟩ := w0_pay_score hp hIn hX hFw he hub hw hpc hbelow
  rw [trace_take_succ he]
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he hub (by omega : 103 ≤ e.pc) h
  exact w0Core_score hp.scalePos hpc hv hb (fun _ => ⟨hlen, fun c hc => (hpay c hc).1⟩)
    (fun _ => ⟨hlen, fun c hc => (hpay c hc).2⟩) h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from OpcValid.lean
/-! # An accumulator load keeps warpgroup 0's trace valid

The load at a pc of `w0OPcs` (the rescale arm's and the epilogue's chunk loads) reads 64 words
that read as single-precision numbers (`rs_ld_word_at`, `old_ld_word_at`, from the words of the
events before the load in the tcgen05 order): the accumulator words of the block are valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The words of an accumulator load** (valid rows): 64 words that read as numbers. -/
theorem w0_pay_opc (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4)
    (hpc : e.pc ∈ w0OPcs)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (g, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (g, k)) →
      MmaElemAt X w)
    :
    ∃ vals, w0TcVals e = some vals ∧ vals.length = 64 ∧
      ∃ O : Nat → ℝ, ∀ i < 64, Rd (vals.getD i (.pred false)) (O i) := by
  obtain ⟨a, vals, c, hk, ha, hpcc⟩ := wg0_opcKind_hub hp hX hFw he hub hpc
  have he0 := he
  obtain ⟨pc, kd⟩ := e
  simp only at hk hpc hpcc
  subst hk
  have hlen : vals.length = 64 := by
    rcases hpcc with h1 | h1
    · exact rsLdLen hp hX he0 rfl (by rw [h1]; fin_cases c <;> simp)
    · exact outLdLen hp hX he0 rfl (by rw [h1]; fin_cases c <;> simp)
  have hx : ∀ i < 64, ∃ x : ℝ, vals.getD i (.pred false) = .float .f32 x := by
    intro i hi
    have hil : i < vals.length := by omega
    rcases hpcc with h1 | h1
    · subst h1
      obtain ⟨r, h1r, hr⟩ := wg0_rldPlace hp hX hFw c he0 hw
      obtain ⟨-, x, hx, -⟩ := rs_ld_word_at hp hIn hX hFw hbelow hEb he0 hil h1r hr
      exact ⟨x, by rw [List.getD_eq_getElem?_getD, hx]; rfl⟩
    · obtain ⟨jw, p0, hjw, hpoll⟩ := wg0_old_poll hp hX hFw hw he0
        ⟨c.val, c.isLt, h1⟩ (by simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
                                omega)
      obtain ⟨-, x, hx, -⟩ := old_ld_word_at hp hIn hX hFw hbelow hEb he0
        (by rw [ha]; have := c.isLt; omega) hil hjw hpoll
      exact ⟨x, by rw [List.getD_eq_getElem?_getD, hx]; rfl⟩
  have hx' : ∀ i, ∃ x : ℝ, i < 64 → vals.getD i (.pred false) = .float .f32 x := fun i => by
    by_cases hi : i < 64
    · obtain ⟨x, hxx⟩ := hx i hi
      exact ⟨x, fun _ => hxx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose O hO using hx'
  exact ⟨vals, rfl, hlen, O, fun i hi => by rw [hO i hi]; exact rd_float_f32 _⟩

/-- **An accumulator load keeps the trace valid.** -/
theorem w0Valid_snoc_opc (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4) (hpc : e.pc ∈ w0OPcs)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (g, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (g, k)) →
      MmaElemAt X w)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  obtain ⟨vals, hv, hpay⟩ := w0_pay_opc hp hIn hX hFw he hub hw hpc hbelow hEb
  rw [trace_take_succ he]
  exact w0Core_opc hp.scalePos hpc hv hpay h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PeerValid.lean
/-! # A peer read keeps warpgroup 0's trace valid

The read at pc `477 + 5 k0` is element 0 or 1 of the lane's slot (`w0_pld_el`). Element 0 leaves
the block's pair `k0` unchanged. Element 1 finishes it, and the pair is the partner's low words
at its peer store (`peer_pair_at`), which read as numbers (`lo_at_pst_at`) from the partner's
prefix before the store and the words of the events before the read in the tcgen05 order. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The bar events before an access run are the same**: no event of `[a, b)` is a barrier. -/
theorem countP_bar_run {X : Execution} {g n a b : Nat} (hab : a ≤ b) (hb : b ≤ (X.tr g).length)
    (hacc : ∀ q, a ≤ q → q < b → ((X.get (g, q)).bind Event.acc).isSome) :
    ((X.tr g).take a).countP (Execution.isBarId n) =
      ((X.tr g).take b).countP (Execution.isBarId n) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    obtain ⟨ev, hev⟩ : ∃ ev, X.get (g, b) = some ev :=
      ⟨_, (List.getElem?_eq_getElem (by omega : b < (X.tr g).length) : (X.tr g)[b]? = _)⟩
    rw [ih (by omega) (fun q h1 h2 => hacc q h1 (by omega)), trace_take_succ hev,
      List.countP_append]
    have := hacc b hab (by omega)
    rw [hev] at this
    obtain ⟨pc, kd⟩ := ev
    cases kd <;> simp_all [Event.acc, Execution.isBarId]

/-- **The partner's low words at its peer stores below a read** (valid rows): not empty, finite. -/
theorem w0_peer_lo (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {g kb k0 : Nat}
    (hg : g < L.threads) (hw : warp L g < 4) (hk0 : k0 < 8)
    (hbelow : W0Below P L X (w0Partner L g) g kb)
    (hcl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, kb) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) :
    ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo ≠ [] ∧ ∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c (.pred false) =
        .float .f32 x := fun j f hf hfp htc => by
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  obtain ⟨hne, -, hfl, -⟩ := lo_at_pst_at hp hIn hX hFw hwh
    (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j))
    (fun w e' hw' htc' => hcl w e' hw' (htc'.trans htc)) hk0 hf (tcTrans_nonUb hX htc hf) hfp
  exact ⟨hne, hfl⟩

/-- **The words of a peer read** (valid rows): the two halves of the 64-bit word read as finite
numbers. -/
theorem w0_pay_peer (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {g k k0 : Nat}
    {a : Acc} {bs : List (Option Byte)} (hw : warp L g < 4) (hk0 : k0 < 8)
    (he : X.get (g, k) = some ⟨477 + 5 * k0, .rd a bs⟩)
    (hbelow : W0Below P L X (w0Partner L g) g k)
    (hcl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) :
    ∃ v, rebuild 3 bs = .ok v ∧ W0Fin (splitValue 64 v).1 ∧ W0Fin (splitValue 64 v).2 := by
  obtain ⟨r, hr, -, hcnt⟩ := peer_cnt hp hX hFw hw hk0 he
  have hne := w0_peer_lo hp hIn hX hFw (V5.Frame.lt_of_get hX he) hw hk0 hbelow hcl
  obtain ⟨j, f, el, hf, hfp, -, htc, hel, -, hval⟩ := peer_read_value hp hX hFw
    (hIn.bar hp X hX hFw) hw hk0 he hcnt (List.getElem?_eq_some_iff.mp he).1 hcnt hr hbelow
    (fun j f hf hfp htc => (hne j f hf hfp htc).1) (fun j f hf hfp htc => (hne j f hf hfp htc).2)
  obtain ⟨x0, h0⟩ := (hne j f hf hfp htc).2 (4 * k0 + 2 * el) (by omega)
  obtain ⟨x1, h1⟩ := (hne j f hf hfp htc).2 (4 * k0 + 2 * el + 1) (by omega)
  rw [h0, h1] at hval
  simp only [w0RdVal, Option.some.injEq] at hval
  cases hrb : rebuild 3 bs with
  | error f => simp [hrb, Except.toOption] at hval
  | ok v =>
    simp only [hrb, Except.toOption, Option.getD_some] at hval
    subst hval
    exact ⟨_, rfl, ⟨x0, by simp [valFloat]; rfl⟩, ⟨x1, by simp [valFloat]; rfl⟩⟩

/-- **A peer read keeps the trace valid**: `hbelow` is the partner's valid prefixes before the
base event `(g, kb)` of the read's vector access in the tcgen05 order, `hcl` the words of the
Tensor Memory below it; between the read and the base only memory accesses occur. -/
theorem w0Valid_snoc_peer (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g k kb : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4) {k0 : Nat}
    (hk0 : k0 < 8) (hpc : e.pc = 477 + 5 * k0) (hkbl : kb < (X.tr g).length)
    (hbtw : ∀ q, min k kb ≤ q → q ≤ max k kb → ((X.get (g, q)).bind Event.acc).isSome)
    (hbelow : W0Below P L X (w0Partner L g) g kb)
    (hcl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, kb) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  have he0 := he
  rw [trace_take_succ he]
  obtain ⟨a, bs, el, hk, hel, hws, hpar⟩ := w0_peer_el hp hX hFw hw h hk0 he hub hpc
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hk
  have hr : (w0RdVal ⟨pc, .rd a bs⟩).isSome := by simp [w0RdVal]
  have hc : (⟨pc, .rd a bs⟩ : Event).pc ≠ w0ArrSPc ∧ (⟨pc, .rd a bs⟩ : Event).pc ≠ w0ArrLPc := by
    show pc ≠ w0ArrSPc ∧ pc ≠ w0ArrLPc
    simp only [w0ArrSPc, w0ArrLPc]; omega
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he (fun f hf => by cases hf)
    (by simp only; omega) h
  have hfs : (w0Fin ((X.tr g).take k)).2 = (w0Scan ((X.tr g).take k)).2 := w0Fin_snd _
  refine w0Core_peer hp.scalePos hk0 hpc hb ?_ h
  rw [hfs]
  have hel' : el = 0 ∨ el = 1 := by omega
  rcases hel' with rfl | rfl
  · exact Or.inl (w0Peer_snoc_first hpc hr hpar)
  · refine Or.inr ?_
    have he1 : X.get (g, k) = some ⟨477 + 5 * k0, .rd a bs⟩ := by rw [← hpc]; exact he0
    have hg := V5.Frame.lt_of_get hX he0
    obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
    obtain ⟨r, -, hr1, hcnt⟩ := peer_cnt hp hX hFw hw hk0 he1
    have hkb : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he0).1
    have hsp := trace_take_succ he0
    have hcl' : w0Closed ((X.tr g).take (k + 1)) = w0Closed ((X.tr g).take k) := by
      rw [hsp]
      simp only [w0Closed, List.countP_append, List.countP_cons, List.countP_nil]
      have : ¬ pc = w0ArrSPc := hc.1
      simp [this]
    have hsc : (w0Scan ((X.tr g).take (k + 1))).2 =
        (w0Scan ((X.tr g).take k)).2 ++ [⟨pc, .rd a bs⟩] := by
      rw [hsp, w0Scan_snoc_quiet hc]
    have hn2 : 2 ≤ ((w0Scan ((X.tr g).take (k + 1))).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length := by
      rw [hsc, List.filter_append]
      simp only [List.length_append]
      have h2 : ([(⟨pc, .rd a bs⟩ : Event)].filter fun e =>
          e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length = 1 := by
        simp [hpc, w0RdVal]
      rw [h2]
      omega
    have hnb : ((X.tr g).take kb).countP (Execution.isBarId (10 + warp L g % 2)) =
        w0Closed ((X.tr g).take (k + 1)) + 1 := by
      have hbase : ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) =
          w0Closed ((X.tr g).take (k + 1)) + 1 := by rw [hcnt, hcl', hr1]
      rw [← hbase]
      rcases le_total k kb with hle | hle
      · exact (countP_bar_run hle hkbl.le (fun q h1 h2 => hbtw q (by omega) (by omega))).symm
      · exact countP_bar_run hle hkb.le (fun q h1 h2 => hbtw q (by omega) (by omega))
    have hne := w0_peer_lo hp hIn hX hFw hg hw hk0 hbelow hcl
    obtain ⟨j, f, hf, hfp, htc, -, hpeer⟩ := peer_pair_at hp hX hFw (hIn.bar hp X hX hFw) hw
      h hk0 le_rfl hkbl hn2 (LaneUbFree.succ (noUbBefore_of_get hX he0) he0 hub) hnb hbelow
      (fun j f hf hfp htc => (hne j f hf hfp htc).1)
      (fun j f hf hfp htc => (hne j f hf hfp htc).2)
    have hfin : (w0Fin ((X.tr g).take (k + 1))).2 = (w0Scan ((X.tr g).take k)).2 ++
        [⟨pc, .rd a bs⟩] := by rw [w0Fin_snd, hsc]
    rw [hfin] at hpeer
    rw [hpeer]
    obtain ⟨-, hfl⟩ := hne j f hf hfp htc
    have hfin' : ∀ c < 32, W0Fin ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c
        (.pred false)) := fun c hc => by
      obtain ⟨x, hx⟩ := hfl c hc
      rw [hx]
      exact ⟨x, by simp [valFloat]; rfl⟩
    exact ⟨hfin' _ (by omega), hfin' _ (by omega), hfin' _ (by omega), hfin' _ (by omega)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
end

section
public section
-- Merged from W0Hq.lean
/-! # The step of warpgroup 0's valid trace

`Safe.w0Hq`: the claim `W0Q` at an event, from the claims and the facts of the Tensor Memory words
at the events below it in the tcgen05 order. The claim is the validity of the lane's prefix
through every element of the vector access at the event (`W0Run`) and, at a read of the exchange
word (pc 572), that the word read differs from the default. The elements of a vector access are
at one pc, a peer read's or a quiet one (`w0_vec_pair`), so only the run of a single event has a
clause at any other pc. -/

/-! # The words of the Tensor Memory and warpgroup 0's valid traces, by one induction

`Safe.tmJoint`: a claim `Q` about the events of warpgroup 0 (its lane's valid prefix) is proved
together with the facts of the Tensor Memory words (`TmClaim`, `RfClaim`) by induction on the
tcgen05 order (`Frame.values_by_tcStep`). The operand elements of a PV MMA and a rescale store's
words need the validity of warpgroup 0's prefixes only for the writes and the loads before them,
which are before the event in that order (`pv_a_tc`, `po`); so no fact consumes the validity of a
whole trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The empty trace is valid.** -/
theorem w0Valid_nil (sc : ℝ) : W0Valid sc [] := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    simp only [List.length_nil, nonpos_iff_eq_zero] at hj <;> subst hj <;>
    simp [W0Now, W0Early, W0EpiOk, w0Fin, w0Scan, w0SkWord, w0EpiPe, w0EpiO, w0SkRaw, w0Last,
      w0NegInf]

/-- **The joint induction**: a claim `Q` of the events with the facts of the words. The claim at
an event follows from the claims and facts at the events before it in the tcgen05 order
(`hQ`); `hQv` says a claim at `(g, k)` is the validity of the lane's prefix through the event. -/
theorem Safe.tmJoint (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (Q : EvId → Prop)
    (hQv : ∀ g k, Q (g, k) → warp L g < 4 → NonUbAt X (g, k) →
      W0Valid P.scale ((X.tr g).take (k + 1)))
    (hQ : ∀ w e, X.get w = some e →
      (∀ j e', X.get j = some e' → Relation.TransGen (TcMma.TcStep L X) j w →
        Q j ∧ TmRace.TmClaim L X j ∧ TmRace.RfClaim L X j) → Q w) :
    ∀ w e, X.get w = some e → Q w ∧ TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w := by
  have hT : TmemRows P L X := tmem_rows hp hX hFw
  have hO : MmaOne L X := mmaOne hp hX hFw
  have hPS : TmRace.PvStoreOrder L X := Safe.pvStore hp hIn hX hFw
  have hG : SyncGuarded L kernel X := Safe.guarded hp hIn hX hFw
  have ht : Tmem.One.Tmem1Facts L X 0 := Safe.tmemOne hp hIn hX hFw
  have hb := Safe.tmBase hp hIn hX hFw
  have hMb : MbarRows P L X := hIn.mbar hp X hX hFw
  have hI : InitRows L X := hIn.initRows hp X hX hFw
  have hB : Bar0Rows L X := hIn.bar0 hp X hX hFw
  have hN : DequantInputs L X := hIn.dequant hp X hX hFw
  have hBr : BarRows P L X := hIn.bar hp X hX hFw
  have hSi : ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.IssueShape L i d s mask :=
    fun _ _ _ _ _ hi => Safe.issueShape hp hX hFw hi
  refine Frame.values_by_tcStep hX hG _ fun w e hwe ih => ?_
  have hQw := hQ w e hwe ih
  have hbelow : ∀ h k2 ev, X.get (h, k2) = some ev →
      Relation.TransGen (TcMma.TcStep L X) (h, k2) w → warp L h < 4 →
      W0Valid P.scale ((X.tr h).take k2) := fun h k2 ev hev htc hw =>
    Wg0.W0Valid.take_le (hQv h k2 (ih _ _ hev htc).1 hw
      fun _ he => tcTrans_nonUb hX htc he) (Nat.le_succ k2)
  have hEw : MmaElemAt X w := TmRace.mma_elem_at hp hX hFw hMb hI hB hN hb.hv hSi hT hO ht
    hb.hmd w fun d s acc mask ops row col cell hi hd hops hc hd256 =>
      TmRace.pv_a_elem_at hp hX hFw hMb hI hB hBr hSi hT hbelow d s acc mask ops row col cell
        hi hd hops hc hd256
  obtain ⟨g, k⟩ := w
  have hSw : RescaleStepAt L X (g, k) := by
    intro cell old hsv
    refine w0_rescale_step_at hp hX hFw (fun hw => ?_) cell old hsv
    rcases k with _ | k'
    · simpa using w0Valid_nil P.scale
    · obtain ⟨a, vals, sh, jj, ⟨pc, he⟩, -, -⟩ := id hsv
      have hlen : k' + 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
      have hev : X.get (g, k') = some (X.tr g)[k'] :=
        List.getElem?_eq_getElem (show k' < (X.tr g).length by omega)
      have hpo : po X (g, k') (g, k' + 1) :=
        po_of_not_access rfl (Nat.lt_succ_self _) hlen (by rw [he]; rfl)
      exact hQv g k' (ih _ _ hev (.single (.inl (.single (.inl hpo))))).1 hw
        fun _ he' => noUb_kind_of_lt hX he' (Nat.lt_succ_self _) hlen
  refine ⟨hQw, TmRace.tm_step hp hX hFw hT hO hPS hG ht hb.hmd hMb hI hB hN hBr
    (fun j e' hj htg => (ih j e' hj htg).2.1) hEw hSw,
    TmRace.result_float_step hp hX hT hO hG hEw (fun s e' hs hdep cell old hst =>
      (ih s e' hs hdep).2.1.2 cell old hst) fun s e' hs hdep => (ih s e' hs hdep).2.2⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- At a read of the exchange word the word read is not the default. -/
@[expose]
def W0Flag (L : Launch) (X : Execution) (w : EvId) : Prop :=
  warp L w.1 < 4 → ∀ a bs, X.get w = some ⟨572, .rd a bs⟩ →
    (w0Words (w0Fin ((X.tr w.1).take (w.2 + 1))).2).pm ≠ .pred false

/-- **The claim of the trace's induction.** -/
@[expose]
def W0Q (P : Params) (L : Launch) (X : Execution) (w : EvId) : Prop :=
  W0Run P L X w ∧ W0Flag L X w

/-- An event that is neither quiet nor a peer read is in program order after the event before. -/
theorem po_of_class {g j : Nat} {f1 f : Event} (hp : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) (h1 : X.get (g, j) = some f1) (hf : X.get (g, j + 1) = some f)
    (hnq : ¬ W0Quiet f) (hnp : ¬ ∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0) :
    po X (g, j) (g, j + 1) := by
  have hl : j + 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hf).1
  refine ⟨rfl, Nat.lt_succ_self _, hl, fun hs => ?_⟩
  rcases Wg0.Control.w0_vec_pair hp hX hFw (noUbBefore_of_get hX hf) hw h1 hf hs with
      ⟨k0, hk0, hk, hpc⟩ | ⟨-, hq⟩
  · exact hnp ⟨k0, hk0, by omega⟩
  · exact hnq hq

/-- The index of an event with an access is below the trace's length. -/
theorem lt_length_of_acc {g m : Nat} (h : ((X.get (g, m)).bind Event.acc).isSome) :
    m < (X.tr g).length := by
  by_contra hc
  have : X.get (g, m) = none := by
    show (X.tr g)[m]? = none
    exact List.getElem?_eq_none (by omega)
  simp [this] at h

/-- **The step of the trace's induction at an event of warpgroup 0**, from the claims below it. -/
theorem Safe.w0Hq (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ∀ w e, X.get w = some e →
      (∀ j e', X.get j = some e' → Relation.TransGen (TcMma.TcStep L X) j w →
        W0Q P L X j ∧ TmRace.TmClaim L X j ∧ TmRace.RfClaim L X j) → W0Q P L X w := by
  rintro ⟨g, k⟩ e hwe ih
  by_cases hw : warp L g < 4
  swap
  · exact ⟨fun h => absurd h hw, fun h => absurd h hw⟩
  have hg : g < L.threads := V5.Frame.lt_of_get hX hwe
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hwe).1
  have hbc : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w :=
    fun w e' hw' ht => ⟨(ih w e' hw' ht).2.1, (ih w e' hw' ht).2.2⟩
  have hUnder : W0Under P L X g k := fun y j f hf hwy ht => ((ih (y, j) f hf ht).1.1).valid hwy
    fun _ he => tcTrans_nonUb hX ht he
  have hbel : ∀ h k2 ev, X.get (h, k2) = some ev →
      Relation.TransGen (TcMma.TcStep L X) (h, k2) (g, k) → warp L h < 4 →
      W0Valid P.scale ((X.tr h).take k2) := fun h k2 ev hev htc hwh =>
    Wg0.W0Valid.take_le (hUnder h k2 ev hev hwh htc) (Nat.le_succ k2)
  have hEb := Safe.mmaElemBelow hp hIn hX hFw (b := (g, k)) hbel
  have hWB : W0Below P L X (w0Partner L g) g k := fun j e' hj ht => ⟨
    hUnder _ j e' hj (w0Partner_facts hp hw hg).2.1 ht, tcTrans_nonUb hX ht hj⟩
  have hsuc : ∀ j, j + 1 < (X.tr g).length → NonUbAt X (g, j) := fun j hj _ he' =>
    noUb_kind_of_lt hX he' (Nat.lt_succ_self j) hj
  have hal0 : LaneUbFree X g k := noUbBefore_of_get hX hwe
  have hat : ∀ f : Event, 103 ≤ f.pc → f.pc < 1842 → Wg0At L g f.pc := fun f h1 h2 => ⟨hw, h1, h2⟩
  have hMb := hIn.mbar hp X hX hFw
  have hI := hIn.initRows hp X hX hFw
  have hB := hIn.bar0 hp X hX hFw
  have hN := hIn.coord hp X hX hFw
  -- the prefix before the event, when the event is no element of a vector access
  have hprev : ∀ j, j + 1 = k → ∀ f1, X.get (g, j) = some f1 → ¬ W0Quiet e →
      (¬ ∃ k0, k0 < 8 ∧ e.pc = 477 + 5 * k0) → W0Valid P.scale ((X.tr g).take k) := by
    intro j hj f1 hf1 hnq hnp
    subst hj
    have hpo := po_of_class hp hX hFw hw hf1 hwe hnq hnp
    exact ((ih _ _ hf1 (.single (.inl (.single (.inl hpo))))).1.1).valid hw (hsuc _ hk)
  -- the clause of the event at `k`, when no other element of a vector access is at `k`
  have hsingle : NonUbAt X (g, k) → W0Valid P.scale ((X.tr g).take k) →
      W0Valid P.scale ((X.tr g).take (k + 1)) := by
    intro hn hv
    have hubk : ∀ f, e.kind ≠ .ub f := hn e hwe
    rcases w0Quiet_or e with hq | h103 | h156 | h200 | h1122 | h278 | h280 | h283 | h285 | h289 |
      h572 | h578 | h1157 | ⟨k0, hk0, hpc⟩ | hopc
    · rw [trace_take_succ hwe]; exact hv.snoc_quiet hp.scalePos hq
    · exact w0Valid_snoc_sink_pre hp hX hFw hal0 hwe (hat e (by omega) (by omega)) (Or.inl h103) hv
    · exact w0Valid_snoc_sink_pre hp hX hFw hal0 hwe (hat e (by omega) (by omega)) (Or.inr h156) hv
    · exact w0Valid_snoc_restart_hub hp hX hFw hwe hubk hw h200 hv
    · exact w0Valid_snoc_cut_alive hp hX hFw (LaneAlive.of_get hal0 hwe hubk) hw hwe h1122 hv
    · exact w0Valid_snoc_score hp hIn hX hFw hwe hubk hw (Or.inl h278) hbc hv
    · exact w0Valid_snoc_score hp hIn hX hFw hwe hubk hw (Or.inr (Or.inl h280)) hbc hv
    · exact w0Valid_snoc_score hp hIn hX hFw hwe hubk hw (Or.inr (Or.inr (Or.inl h283))) hbc hv
    · exact w0Valid_snoc_score hp hIn hX hFw hwe hubk hw (Or.inr (Or.inr (Or.inr h285))) hbc hv
    · obtain ⟨a, bs, hkd⟩ := wg0_vmKind hp hX hFw hwe hubk h289
      have he2 : X.get (g, k) = some ⟨289, .rd a bs⟩ := by
        obtain ⟨pc, kd⟩ := e
        simp only at h289 hkd
        subst h289 hkd
        exact hwe
      exact w0Valid_snoc_mask hp hX hFw hMb hI hB hN he2 hw hv
    · obtain ⟨a, bs, hkd, -⟩ := (wg0_peerPlace hp hX hFw hwe hubk (hat e (by omega) (by omega))
        (Or.inr (Or.inl h572))).2 (Or.inl h572)
      have he2 : X.get (g, k) = some ⟨572, .rd a bs⟩ := by
        obtain ⟨pc, kd⟩ := e
        simp only at h572 hkd
        subst h572 hkd
        exact hwe
      exact (w0Valid_snoc_pm hp hIn hX hFw he2 hw hWB hv).1
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
        cases k with
        | zero => exact (Wg0.w0_not_first hp hX hFw hwe hubk ⟨by omega, by omega⟩).elim
        | succ j => exact ⟨j, rfl⟩
      have hb : w0Body e.pc = true := by rw [h578]; decide
      obtain ⟨f1, hf1, hfp⟩ := w0_prev_pc hp hX hFw hw hwe hubk hb hv
      have h572 : f1.pc = 572 := by rw [h578] at hfp; simpa [w0Prev] using hfp
      obtain ⟨a, bs, hkd, -⟩ := (wg0_peerPlace hp hX hFw hf1
        (noUb_kind_of_lt hX hf1 (Nat.lt_succ_self j) hk) (hat f1
        (by omega) (by omega))
        (Or.inr (Or.inl h572))).2 (Or.inl h572)
      have he1 : X.get (g, j) = some ⟨572, .rd a bs⟩ := by
        obtain ⟨pc, kd⟩ := f1
        simp only at h572 hkd
        subst h572 hkd
        exact hf1
      have hpo := po_of_class hp hX hFw hw hf1 hwe (fun hq => hq.vt h578)
        (fun ⟨k0, hk0, h⟩ => by omega)
      have hpm := (ih _ _ hf1 (.single (.inl (.single (.inl hpo))))).1.2 hw a bs he1
      exact w0Valid_snoc_vote hp hIn hX hFw hwe hubk hw h578 hpm hv
    · obtain ⟨a, bs, hkd, -⟩ := (wg0_peerPlace hp hX hFw hwe hubk (hat e (by omega) (by omega))
        (Or.inr (Or.inr (Or.inr h1157)))).2 (Or.inr h1157)
      have he2 : X.get (g, k) = some ⟨1157, .rd a bs⟩ := by
        obtain ⟨pc, kd⟩ := e
        simp only at h1157 hkd
        subst h1157 hkd
        exact hwe
      exact w0Valid_snoc_pe hp hIn hX hFw hw he2 hv hUnder
    · obtain ⟨a, bs, el, hkd, -⟩ := w0_peer_el hp hX hFw hw hv hk0 hwe hubk hpc
      refine w0Valid_snoc_peer hp hIn hX hFw hwe hubk hw hk0 hpc hk (fun q h1 h2 => ?_) hWB hbc hv
      have hacc : e.acc = some a := by
        obtain ⟨pc, kd⟩ := e
        simp only at hkd
        subst hkd
        rfl
      rw [show q = k by omega]
      simp [hwe, hacc]
    · exact w0Valid_snoc_opc hp hIn hX hFw hwe hubk hw hopc hbc hEb hv
  have hpre : ∀ s, s ≤ k → (s = k ∨ SameAccess X (g, s) (g, k)) →
      (∀ j, j < s → ¬ SameAccess X (g, j) (g, k)) → W0Valid P.scale ((X.tr g).take s) := by
    intro s hsk _ hmin
    rcases s with _ | s'
    · simpa using w0Valid_nil P.scale
    · have hlen' : s' < (X.tr g).length := by omega
      have hev : X.get (g, s') = some (X.tr g)[s'] := List.getElem?_eq_getElem hlen'
      have hpo : po X (g, s') (g, k) := ⟨rfl, by omega, hk, hmin s' (by omega)⟩
      exact ((ih _ _ hev (.single (.inl (.single (.inl hpo))))).1.1).valid hw (hsuc _ (by omega))
  have hstep : ∀ s m j, s ≤ k → (s = k ∨ SameAccess X (g, s) (g, k)) → k ≤ m →
      (m = k ∨ SameAccess X (g, k) (g, m)) → RunIn X g s m j → NonUbAt X (g, j) →
      W0Valid P.scale ((X.tr g).take j) → W0Valid P.scale ((X.tr g).take (j + 1)) := by
    intro s m j hsk hs hkm hm hj hnj hv
    obtain ⟨hsj, hjm, -⟩ := hj
    have hSA : s = m ∨ SameAccess X (g, s) (g, m) := by
      rcases hm with rfl | hm
      · rcases hs with rfl | hs
        · exact Or.inl rfl
        · exact Or.inr hs
      · rcases hs with rfl | hs
        · exact Or.inr hm
        · exact Or.inr (sameAccess_trans hs hm hsk hkm)
    have hmlen : m < (X.tr g).length := by
      rcases hm with rfl | hm
      · exact hk
      · exact lt_length_of_acc hm.1
    have hjlen : j < (X.tr g).length := by omega
    obtain ⟨f, hf⟩ : ∃ f, X.get (g, j) = some f := ⟨_, List.getElem?_eq_getElem hjlen⟩
    by_cases hq : W0Quiet f
    · rw [trace_take_succ hf]; exact hv.snoc_quiet hp.scalePos hq
    by_cases hsm : s = m
    · have hjk : j = k := by omega
      subst hjk
      have hfe : f = e := Option.some.inj (hf.symm.trans hwe)
      subst hfe
      exact hsingle hnj hv
    have hSA' : SameAccess X (g, s) (g, m) := hSA.resolve_left hsm
    have hcls : ∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0 := by
      by_cases hjm' : j < m
      · obtain ⟨f', hf'⟩ : ∃ f', X.get (g, j + 1) = some f' :=
          Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind (sameAccess_acc hSA'
            (by omega) (by omega)))
        rcases Wg0.Control.w0_vec_pair hp hX hFw (noUbBefore_of_get hX hf') hw hf hf'
          (sameAccess_adj hSA' hsj hjm')
          with ⟨k0, hk0, hpc, -⟩ | ⟨hqf, -⟩
        · exact ⟨k0, hk0, hpc⟩
        · exact absurd hqf hq
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj'len : j' < (X.tr g).length := by omega
        obtain ⟨f1, hf1⟩ : ∃ f1, X.get (g, j') = some f1 :=
          ⟨_, List.getElem?_eq_getElem hj'len⟩
        rcases Wg0.Control.w0_vec_pair hp hX hFw (noUbBefore_of_get hX hf) hw hf1 hf
          (sameAccess_adj hSA' (by omega) (by omega)) with ⟨k0, hk0, hpc, hpc'⟩ | ⟨-, hqf⟩
        · exact ⟨k0, hk0, by omega⟩
        · exact absurd hqf hq
    obtain ⟨k0, hk0, hpc⟩ := hcls
    exact w0Valid_snoc_peer hp hIn hX hFw hf (hnj f hf) hw hk0 hpc hk
      (fun q h1 h2 => sameAccess_acc hSA' (by omega) (by omega)) hWB hbc hv
  have hrun : W0Run P L X (g, k) := W0Run.of_step hX hk hpre hstep
  refine ⟨hrun, fun _ a bs hev => ?_⟩
  have hfe : e = ⟨572, .rd a bs⟩ := Option.some.inj (hwe.symm.trans hev)
  subst hfe
  have hv : W0Valid P.scale ((X.tr g).take k) := by
    rcases k with _ | j
    · simpa using w0Valid_nil P.scale
    · have hlen' : j < (X.tr g).length := by omega
      have hf1 : X.get (g, j) = some (X.tr g)[j] := List.getElem?_eq_getElem hlen'
      exact hprev j rfl _ hf1 (fun hq => hq.pm rfl) (fun ⟨k0, hk0, h⟩ => by simp at h; omega)
  exact (w0Valid_snoc_pm hp hIn hX hFw hev hw hWB hv).2

/-- **Warpgroup 0's trace is valid at every event, with the facts of the Tensor Memory words.** -/
theorem Safe.w0Joint (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ∀ w e, X.get w = some e →
      W0Q P L X w ∧ TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w :=
  Safe.tmJoint hp hIn hX hFw (W0Q P L X) (fun _ _ h hw hn => h.1.valid hw hn)
    (Safe.w0Hq hp hIn hX hFw)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from Payloads.lean
/-! # The typing of warpgroup 0's words

`w0_payloads`: every event of warps 0 to 3 carries the typed words (`W0Payloads`), from the joint
induction `Safe.w0Joint` (the prefix before the event is valid, the Tensor Memory words below it
are known) and the clause lemmas, one per field. No event is assumed to be no undefined
behaviour: the event's own kind says so for each field. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem tcVals_kind {e : Event} {vals : List Value} (h : w0TcVals e = some vals) :
    ∀ f, e.kind ≠ .ub f := by
  obtain ⟨pc, kd⟩ := e
  intro f hf
  simp only [w0TcVals] at h hf
  rw [hf] at h
  cases h

/-- **The typing of warpgroup 0's words.** -/
theorem w0_payloads (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) : W0Payloads P L X := by
  intro g k e hg hw he
  have hIn := Inputs.of_pre hp
  have J := Safe.w0Joint hp hIn hX hFw
  have hbc : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w := fun w e' h _ =>
    ⟨(J w e' h).2.1, (J w e' h).2.2⟩
  have hv : W0Valid P.scale ((X.tr g).take k) := by
    rcases k with _ | j
    · simpa using w0Valid_nil P.scale
    · have hl : j + 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
      have hev : X.get (g, j) = some (X.tr g)[j] := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hl)
      exact ((J (g, j) _ hev).1.1).valid hw (fun _ he' =>
        noUb_kind_of_lt hX he' (Nat.lt_succ_self j) hl)
  have hU : W0Under P L X g k := fun y j f hf hwy ht =>
    ((J (y, j) f hf).1.1).valid hwy fun _ he' => tcTrans_nonUb hX ht he'
  have hWB : W0Below P L X (w0Partner L g) g k := fun j e' hj ht =>
    ⟨hU _ j e' hj (w0Partner_facts hp hw hg).2.1 ht, tcTrans_nonUb hX ht hj⟩
  have hal : LaneUbFree X g k := noUbBefore_of_get hX he
  have hat : ∀ pc, 103 ≤ pc → pc < 1842 → Wg0At L g pc := fun _ h1 h2 => ⟨hw, h1, h2⟩
  have hEb := Safe.mmaElemBelow hp hIn hX hFw (b := (g, k)) fun h k2 ev hev htc hwh =>
    Wg0.W0Valid.take_le (hU h k2 ev hev hwh htc) (Nat.le_succ k2)
  have hscore : ∀ vals, w0TcVals e = some vals →
      (e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285) →
      vals.length = 32 ∧ ∀ c < 32, W0HiWord (vals.getD c (.pred false)) ∧
        W0LoWord (vals.getD c (.pred false)) := fun vals h hpc => by
    obtain ⟨vals', h', hlen, hpay⟩ := w0_pay_score hp hIn hX hFw he (tcVals_kind h) hw hpc hbc
    rw [h] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨hlen, hpay⟩
  refine ⟨fun vals h hpc => ?_, fun vals h hpc => ?_, fun x bs hk hpc => ?_,
    fun x bs hk hpc => ?_, fun x bs hk hpc => ?_, fun x bs hk hpc => ?_, fun x bs hk hpc => ?_,
    fun x bs hk hpc => ?_, fun vals h hpc => ?_⟩
  · obtain ⟨hlen, hpay⟩ := hscore vals h (by omega)
    exact ⟨hlen, fun c hc => (hpay c hc).1⟩
  · obtain ⟨hlen, hpay⟩ := hscore vals h (by omega)
    exact ⟨hlen, fun c hc => (hpay c hc).2⟩
  · exact wg0_len_word_pre hp hX hFw hal he (hat _ (by omega) (by omega)) hpc hk
  · obtain ⟨pc, kd⟩ := e
    simp only at hk hpc
    subst hk hpc
    exact w0_pay_mask hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw) hal he hw
  · obtain ⟨k0, hk0, hpc'⟩ := hpc
    obtain ⟨pc, kd⟩ := e
    simp only at hk hpc'
    subst hk hpc'
    exact w0_pay_peer hp hIn hX hFw hw hk0 he hWB hbc
  · obtain ⟨pc, kd⟩ := e
    simp only at hk hpc
    subst hk hpc
    obtain ⟨v, hrb, hc, hf⟩ := w0_pay_pm hp hIn hX hFw he hw hWB
    exact ⟨v, hrb, hc, hf⟩
  · exact wg0_sink_word_pre hp hX hFw hal he (hat _ (by omega) (by omega)) hpc hk
  · obtain ⟨pc, kd⟩ := e
    simp only at hk hpc
    subst hk hpc
    exact w0_pe_payload hp hIn hX hFw hw he hv hU
  · obtain ⟨vals', h', hlen, hpay⟩ := w0_pay_opc hp hIn hX hFw he (tcVals_kind h) hw hpc hbc hEb
    rw [h] at h'
    obtain rfl := Option.some.inj h'
    exact ⟨hlen, hpay⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoUb.lean
/-! # ERR-UNDEFINED-INSTRUCTION: no undefined-behaviour event

The safety class of Core's `Unsafe` this file owns (`HasUb`), proved by the leaves of the roles
(`Safe.noUb`): warpgroup 0's from the typing of its words (`w0_payloads`), warpgroup 2's from the
valid data (`dq_valid`). No event after a lane's read-back of the allocation word is undefined
behaviour (`Safe.noTrap`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Warpgroup 0's leaf**: its events are no undefined behaviour (`wg0_noUb`), from the typing of
its words. -/
theorem Safe.wg0Leaf : NoUbLeaf P L mem0 .wg0 :=
  fun hp _ hX hFw _ k e he ha => wg0_noUb hp hX hFw (w0_payloads hp hX hFw) k e he ha

/-- **The startup's leaf**: the startup's events are no undefined behaviour, the read-back
at pc 92 reading `b32 0` (`allocRead`, `startup_noUb`). -/
theorem Safe.startupLeaf : NoUbLeaf P L mem0 .startup :=
  fun hp _ hX hFw g k e he ha =>
    startup_noUb hp hX (fun _ _ _ _ h => allocRead hp hX hFw (V5.Frame.lt_of_get hX h) h)
    g k e he ha

/-- **Warpgroup 1's leaf**: the head's and the idle code's events are no undefined behaviour
(`wg1_noUb`). -/
theorem Safe.wg1Leaf : NoUbLeaf P L mem0 .wg1 :=
  fun hp _ hX _ g k e he ha => wg1_noUb hp hX g k e he ha

/-- **The MMA warp's leaf**: its events are no undefined behaviour (`mma_noUb`). -/
theorem Safe.mmaLeaf : NoUbLeaf P L mem0 .mma :=
  fun hp _ hX hFw g k e he ha => mma_noUb hp hX hFw g k e he ha

/-- **The index warp's leaf**: its events are no undefined behaviour (`index_noUb`). -/
theorem Safe.indexLeaf : NoUbLeaf P L mem0 .index :=
  fun hp _ hX hFw g k e he ha => index_noUb hp hX hFw g k e he ha

/-- **The TMA warp's leaf**: its events are no undefined behaviour (`tma_noUb`), the reads of its
coordinates rebuilding 32-bit words (`coord_words_bits`: the bytes are the index warp's stores). -/
theorem Safe.tmaLeaf : NoUbLeaf P L mem0 .tma :=
  fun hp _ hX hFw g k e he ha =>
    tma_noUb hp hX hFw (coord_words_bits hp hX hFw
      ((Inputs.of_pre hp).mbar hp _ hX hFw) ((Inputs.of_pre hp).initRows hp _ hX hFw)
      ((Inputs.of_pre hp).bar0 hp _ hX hFw) ((Inputs.of_pre hp).coord hp _ hX hFw)) g k e he ha

/-- **Warpgroup 2's leaf**: its events are no undefined behaviour (`dequant_noUb`), the data its
lanes read being valid (`dq_valid`; `noUbInner`). -/
theorem Safe.dequantLeaf : NoUbLeaf P L mem0 .dequant :=
  fun hp _ hX hFw g k e he ha =>
    dequant_noUb hp hX hFw (fun g' k' hk => dq_valid hp hX hFw
      ((Inputs.of_pre hp).mbar hp _ hX hFw) ((Inputs.of_pre hp).initRows hp _ hX hFw)
      ((Inputs.of_pre hp).bar0 hp _ hX hFw) ((Inputs.of_pre hp).raw hp _ hX hFw)
      (noUbInner hX) ((Inputs.of_pre hp).coord hp _ hX hFw)
      g' k' hk) g k e he ha

/-- **ERR-UNDEFINED-INSTRUCTION**: no undefined-behaviour event. -/
theorem Safe.noUb (hp : Pre P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) :
    ¬ HasUb X :=
  noUb_of_leaves hp (fun r => by
    cases r
    exacts [Safe.startupLeaf, Safe.wg1Leaf, Safe.mmaLeaf, Safe.tmaLeaf, Safe.indexLeaf,
      Safe.dequantLeaf, Safe.wg0Leaf]) hX hFw

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoTmemRest.lean
/-! # The validity of warpgroup 0's trace

`Safe.W0TraceValid` states that the words of warpgroup 0's loop are valid, in a followed
execution without undefined behaviour. It is proved from the joint induction `Safe.w0Joint`: the
trace of a lane is valid through its last event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The words of warpgroup 0's loop are valid.** -/
theorem Safe.w0TraceValid (hp : Pre P L mem0) : Safe.W0TraceValid P L mem0 :=
  ⟨fun X hX hFw hnu g hg => by
    cases hn : (X.tr g).length with
    | zero =>
      have : X.tr g = [] := List.length_eq_zero_iff.mp hn
      rw [W0Trace, this]
      exact w0Valid_nil P.scale
    | succ m =>
      have hm : m < (X.tr g).length := by omega
      have hev : X.get (g, m) = some (X.tr g)[m] := List.getElem?_eq_getElem hm
      have h := ((Safe.w0Joint hp (Inputs.of_pre hp) hX hFw (g, m) _ hev).1.1).valid hg
        fun _ he => noUb_kind hnu he
      have ht : (X.tr g).take (m + 1) = X.tr g := by rw [← hn]; exact List.take_length
      rw [W0Trace, ← ht]
      exact h⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoRace.lean
/-! # ERR-DATA-RACE: conflicting accesses are ordered

The safety class of Core's `Unsafe` this file owns (`Race`), by the reduction of
`Protocol/Shared/Ordered.lean`: memory is ordered once each region of the workspace but the
mbarriers' (which no access covers) is (`RegionOrdered`) and the bytes outside shared memory are
(`global_ordered`). Every region is proved: the dequantized tiles by `dequant_ordered` (with the
output rows `Prog.outRows`), the allocation word by the startup's facts on it
(`tmemWord_ordered_of`, `allocWordRows`), the TMA coordinates and the token-validity bytes by the
index ring (`tmaCoord_ordered`, `tokenValid_ordered`, with the shared inputs' rows), the raw tiles
by the raw ring (`raw_ordered`, without undefined behaviour), the row maxima by warpgroup 0's
barrier 9 (`rowMax_ordered`), the P exchange by its barriers and the score ring
(`pExchange_ordered`). The same facts give ERR-MIXED-SIZE (`Top/Safe/NoMixed.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- The regions but the mbarriers' are ordered. -/
theorem Safe.NoRace.regions (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ∀ r, r ≠ .mbars → RegionOrdered L X r
  | .dequant b, _ => dequant_ordered hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.dequant hp X hX hFw) (hIn.bar hp X hX hFw)
      (Prog.outRows hp hX hFw hnu) b
  | .raw b, _ => raw_ordered hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.raw hp X hX hFw) hnu b
  | .pExchange, _ => pExchange_ordered hp hX hFw (hIn.bar hp X hX hFw)
      (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw)
  | .rowMax, _ => rowMax_ordered hp hX hFw (hIn.bar hp X hX hFw)
  | .tokenValid, _ => tokenValid_ordered hp hX hFw (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw)
  | .tmaCoord, _ => tmaCoord_ordered hp hX hFw (hIn.mbar hp X hX hFw) (hIn.initRows hp X hX hFw)
      (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw)
  | .tmemWord, _ => tmemWord_ordered_of hp hX hFw (allocWordRows hp hX hFw)
  | .mbars, h => (h rfl).elim

/-- **ERR-DATA-RACE**: conflicting accesses are ordered. -/
theorem Safe.noRace (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ Race L X :=
  no_race hp hX hFw (Safe.NoRace.regions hp hIn hX hFw hnu) (global_ordered hp hX hFw hnu)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from NoMixed.lean
/-! # ERR-MIXED-SIZE: no mixed-size conflicting accesses

The safety class of Core's `Unsafe` this file owns (`Mixed`). It needs no fact of its own: the
regions' and the outside bytes' orders that ERR-DATA-RACE takes (`Safe.NoRace.regions`) order every
conflict, so none is of mixed size (`no_mixed`, `Protocol/Shared/Ordered.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **ERR-MIXED-SIZE**: no mixed-size conflicting accesses. -/
theorem Safe.noMixed (hp : Pre P L mem0) (hIn : Inputs P L mem0) {X : Execution}
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) (hnu : ¬ HasUb X) :
    ¬ Mixed L X :=
  no_mixed hp hX hFw (Safe.NoRace.regions hp hIn hX hFw hnu) (global_ordered hp hX hFw hnu)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
end

end

section

public section

/-! # The progress assembly: every open obligation steps

`ProgressGoal` given safety, by ranked descent (`PTX.V5.Descent.progress_of_steps` with the time
table's rank `V5.Progress.rank (timed P L)`). An open obligation of a maximal execution is of
one class
(`Top/Prog/Classes.lean`), found by the next event of a lane only:

* a pending lane that is not released is blocked by its last event (`Prog.blocked`);
* a pending released lane steps, or its next event is a failed poll (`next_cls`, from
  `Prog.nextRow`); the poll's pc is one of the sixteen waits (`poll_pcs`), whose channel's class
  steps it (`Prog.sites_cls`): every class is proved from the inputs (`Prog.qTmaPoll`,
  `Prog.qUtccpMmaPoll`, `Prog.dequantReadyPoll`, `Prog.closePoll`, `Prog.rawFreePoll`,
  `Prog.soReadyPoll`, `Prog.rawReadyPoll`, `Prog.qUtccpRestPoll`, `Prog.coordReadyPoll`,
  `Prog.coordFreePoll`, `Prog.qkDonePoll`, `Prog.svDonePoll`);
* an asynchronous obligation is of its class (`tensor`, `tc`, `store`, `tmem`, `other`; `other`
  and `tmem` are proved, `Prog.other`, `Prog.tmem`; `store` from the stores' publication,
  `Prog.store`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A failed poll steps**, by its channel. -/
theorem Prog.poll_steps (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hF : ∀ X, Consistent L kernel Assumptions.all mem0 X → Follow P L X)
    (hs : SafeGoal kernel Assumptions.all L mem0)
    {X : Execution} (hmax : Maximal L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g pc : Nat} (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hf : FailsAt L mem0 X g pc) : V5.Progress.Steps (timed P L) mem0 X (.thread g) := by
  obtain ⟨_, _, _, Y, hY, -, he⟩ := id hf
  rcases Prog.sites_cls (poll_pcs hY he) with h | h | h | h | h | h | h | h | h | h | h
  · exact Prog.qTmaPoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.qUtccpMmaPoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.qUtccpRestPoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · rcases Prog.coord_split h with h | h
    · exact Prog.coordReadyPoll hp hIn hF hs X hmax hFw h hpd hrel hf
    · exact Prog.coordFreePoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.qkDonePoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.svDonePoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.dequantReadyPoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.soReadyPoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.closePoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.rawFreePoll hp hIn hF hs X hmax hFw h hpd hrel hf
  · exact Prog.rawReadyPoll hp hIn hF hs X hmax hFw h hpd hrel hf

/-- **Every open obligation of a maximal execution steps.** -/
theorem Prog.obl_steps (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hF : ∀ X, Consistent L kernel Assumptions.all mem0 X → Follow P L X)
    (hs : SafeGoal kernel Assumptions.all L mem0) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {o : Descent.Obligation} (ho : Descent.Obl L X o) : V5.Progress.Steps (timed P L) mem0 X o := by
  cases o with
  | thread g =>
    by_cases hrel : Step.Released L X g
    · have hpub := Prog.storePub hp fun X hX hFw => hIn.bar hp X hX hFw
      rcases next_cls hp hFw (Prog.nextRow hIn hp hpub X) (Prog.tail hp hpub X)
        (Prog.dequantRow hIn hp hpub X) (Prog.indexRow hIn hp hpub X)
        (Prog.tmaRow hIn hp hpub X)
        (Prog.wg1Row hIn hp hpub X)
        (Prog.mmaRow hIn hp hpub X) (Prog.wg0Row hIn hp hpub X)
        (Prog.startupRow hIn hp hpub X) hs hmax ho hrel
        with h | ⟨pc, hf⟩
      · exact h
      · exact Prog.poll_steps hp hIn hF hs hmax hFw ho hrel hf
    · exact Prog.blocked hp hIn hs X hmax hFw ho hrel
  | tensor => exact Prog.tensor hp hs X hmax hFw _ (by simp) ho
  | mma => exact Prog.tc hp hIn hs X hmax hFw _ (by simp) ho
  | commit => exact Prog.tc hp hIn hs X hmax hFw _ (by simp) ho
  | store =>
    exact Prog.store (Prog.storePub hp (fun X hX hFw => hIn.bar hp X hX hFw)) hs X
      hmax hFw _ (by simp) ho
  | tmem => exact Prog.tmem hp hIn hs X hmax hFw _ (by simp) ho
  | bulk => exact Prog.other hs X hmax hFw _ (by simp) ho
  | arriveOn => exact Prog.other hs X hmax hFw _ (by simp) ho
  | clc => exact Prog.other hs X hmax hFw _ (by simp) ho

/-- **Progress by ranked descent**, given safety. -/
theorem progress (hp : Pre P L mem0)
    (hs : SafeGoal kernel Assumptions.all L mem0) : ProgressGoal kernel Assumptions.all L mem0 :=
  PTX.V5.Descent.progress_of_steps (Descent.Obl L) (V5.Progress.rank (timed P L))
    (fun _ _ hc => Descent.cover hc) fun X _ hmax ho' =>
      Prog.obl_steps hp (Inputs.of_pre hp) (follow_of hp) hs hmax (follow_of hp X hmax.1) ho'

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

section

public section

/-! # Safety by class

`SafeGoal` for every consistent execution, split by the classes of Core's `Unsafe`, one file per
class (`Top/Safe/<Class>.lean`). A class that is a static check of the decoded program is proved
in its file from `Lib/StaticCode.lean`, `Lib/StaticPoll.lean` or `Lib/StaticCommit.lean` (no
cancellation, tensor-store reduction, poll shape, commit group, cluster barrier, warp divergence
or warp matrix fault); the uniform Tensor Core group is `kernel_groupUniform`. A class proved
from the shared inputs (`Top/Inputs.lean`) is called as `Safe.<class> hp hIn hX hFw` with
`hIn := Inputs.of_pre hp` (the
initialization of the mbarriers, `Safe.noUninit`; their lifetimes, `Safe.noTma`; the warps'
barriers, `Safe.noBarMismatch`, `Safe.noCtaBar`; the Tensor Memory allocator,
`Safe.noTmemResource`, `Safe.noTmemRelease`; the Tensor Memory writes and MMA reads,
`Safe.noTmemWrites`, `Safe.noTmemReads`). Every other class is called as
`Safe.<class> hp hX hFw`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Safety**: no consistent execution is unsafe, class by class. -/
theorem safe (hp : Pre P L mem0) :
    SafeGoal kernel Assumptions.all L mem0 := by
  refine ⟨kernel_groupUniform, fun X hX hBad => ?_⟩
  have hFw := follow_of hp X hX
  have hIn := Inputs.of_pre hp
  simp only [Unsafe, Safe.noUb hp hX hFw,
    Safe.noUnalloc hp hIn hX hFw (Safe.noUb hp hX hFw),
    Safe.noRace hp hIn hX hFw (Safe.noUb hp hX hFw),
    Safe.noMixed hp hIn hX hFw (Safe.noUb hp hX hFw),
    Safe.noBarMismatch hp hIn hX hFw, Safe.noTma hp hIn hX hFw,
    Safe.noTmemSource hp hIn (Safe.w0TraceValid hp) hX hFw (Safe.noUb hp hX hFw),
    Safe.noAssumptionUb hp hX hFw (Safe.noUb hp hX hFw),
    Safe.noAligned hp hIn hX hFw (Safe.noUb hp hX hFw),
    Safe.noSharedLifetime hp hIn hX hFw
      (Safe.noUb hp hX hFw),
    Safe.noClc hp hX, Safe.noTensor hp hX hFw, Safe.noTensorStore hp hX,
    Safe.noTensorAllocation hp hX hFw (Safe.noUb hp hX hFw),
    Safe.noTmemResource hp hIn hX hFw, Safe.noTmemRelease hp hIn hX hFw,
    Safe.noPollShape hp hX, Safe.noTmemAccess hp hIn hX hFw,
    Safe.noTcCommit hp hX,
    Safe.noTmemWrites hp hIn hX hFw,
    Safe.noTmemInstruction hp (Safe.completed hp hIn (Safe.w0TraceValid hp) hX hFw
      (Safe.noUb hp hX hFw)) hX hFw,
    Safe.noTmemReads hp hIn hX hFw,
    Safe.noRegister hp hX hFw (Safe.noUb hp hX hFw),
    Safe.noCtaBar hp hIn hX hFw, Safe.noClusterFault hp hX, Safe.noWarpDivergence hp hX,
    Safe.noMatrix hp hX, Safe.noUninit hp hIn hX hFw, or_self] at hBad

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

section

public section

/-! # The kernel is correct, from the precondition

The four goals of `Correct` (`correct_of`, `Lemmas/Kernel/Goals.lean`):

* safety: `safe` (`Top/Safety.lean`), one file per class of `Unsafe` (`Top/Safe/<Class>.lean`);
* progress: `progress` (`Top/Assembly.lean`), given safety (`Top/Prog/`);
* bound: `Bound.terminates` (`Top/Bound.lean`);
* result: the four conjuncts of the Spec's `Post` for a complete execution, the output values and
  the frame and the log-sum-exp values (`Top/Result.lean`).

`correct` takes `Pre` alone: no premise is open. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **The kernel is correct**, from the precondition. -/
theorem correct (hp : Pre P L mem0) :
    Correct kernel Assumptions.all L mem0 (Post P mem0) :=
  correct_of (safe hp) (progress hp) (Bound.terminates hp (follow_of hp))
    fun X mf hX hC hF => by
      have hFw := follow_of hp X hX
      obtain ⟨hO, hFrame⟩ := Res.output hp (Safe.w0TraceValid hp) hX hFw
        (Safe.noUb hp hX hFw) hC hF
      obtain ⟨hL, hE⟩ := Res.lse hp (Safe.w0TraceValid hp) hX hFw
        (Safe.noUb hp hX hFw) hC hF
      exact ⟨hO, hL, hE, hFrame⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

end

end

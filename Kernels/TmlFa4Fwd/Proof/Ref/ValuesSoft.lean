-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesLoader
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanMma
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanCorr
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRounds
public import Kernels.TmlFa4Fwd.Proof.Ref.Local
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalMem
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesCorr
public import Kernels.TmlFa4Fwd.Proof.Top.Result

import Kernels.TmlFa4Fwd.Proof.Ref.SoftOpsRun
import Kernels.TmlFa4Fwd.Proof.Math.Online
import Kernels.TmlFa4Fwd.Proof.Iface.Values
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Core.Values
import Tactics.KernelRfl

import Lemmas.V5.SiteStep.Mem
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftBase
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft0
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft1
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft2
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft3

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The collective schedule of the roles' scans**: every collective received its scheduled
value, and the output, MMA, softmax and correction warps follow their closed-form schedules. -/
structure SchedW (p : Params) (L : Launch) (X : Execution) (S : CollSched L) : Prop where
  rb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k
  epi : TraceScan.EpiSched p L S
  mma : TraceScanMma.MmaSched p L S
  soft : TraceSoft.SoftSched p L S
  corr : TraceScan.Follows L S .correction
    (TraceScan.Corr.corrColl p L (TraceScan.Corr.votePredX X)) (TraceScan.Corr.corrTotal p L)

/-- The used-K words read are the launch words (the MMA scan's statement). -/
theorem usedKWords_mma (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    TraceScanMma.UsedKWords p X :=
  fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he

/-- The used-K words read are the launch words (the correction scan's statement). -/
theorem inputWordsK (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    TraceScan.Corr.InputWordsK p X :=
  fun g k pc b bs hb he => Local.usedKWords hp hX g k pc b bs hb he

theorem role_corr {g : Nat} (hw : IsCorr L g) : Role.ofWarp (Thread.warp L g) = .correction := by
  unfold IsCorr Iface.warp at hw
  unfold Role.ofWarp Thread.warp
  split_ifs <;> first | rfl | omega

/-! ## Tiles -/

/-- **The work of the CTAs with a tile** (`Iface.TileFacts`). -/
theorem tileFacts_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X)
    {S : CollSched L} (hS : SchedW p L X S) :
    TileFacts L X (Thread.tileMap p L) where
  mma_tile hi := TraceScanMma.mma_tile hp hX htr ht.mma (Local.inputWords hp hX)
    (usedKWords_mma hp hX) hS.mma hS.rb hi
  wr_tile {g k pc a bs} hg he hsp := by
    have hc := Local.Glob.globalWr_corr hp hX ht htr hg he rfl hsp
    exact TraceScan.Corr.wr_tile hp hX (Local.inputWords hp hX) (inputWordsK hp hX) hS.corr htr hg
      (role_corr hc) (hS.rb g hg) he
  store_tile := TraceEpi.store_tile hp hX htr hS.rb hS.epi (Local.inputWords hp hX)
    (LocalMem.Kinds.store_epi hp hX htr)

/-- **The output warp's values** (`Iface.EpiValues`). -/
theorem epiValues_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SchedW p L X S) :
    EpiValues p L X (Thread.tileMap p L) :=
  TraceEpi.epiValues hp hX htr hS.rb hS.epi (Local.inputWords hp hX)

/-! ## The loader -/

/-- **The open loader values**: the `cp.async` sources (`LdValues.kv_src`, `LdValues.kv_any`)
and the loader's tile coordinates at its TMA sites (`ValuesLoader.QRefs`). -/
structure LdOpen (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop where
  kv_src : ∀ {g k e} {s : AsyncCopy.Spec}, g < L.threads → IsLd L g → At X g k e →
    e.kind = .copy s → ∀ t, T (cta L g) = some t →
    kvPackets L X g k / 2 < t.n ∧ ∃ r d, r < 128 ∧ d < 128 ∧ d % 8 = 0 ∧ s.dst.size = 16 ∧
      s.dst.loc = kvSlotLoc L (cta L g) (kvPackets L X g k % 3) r d ∧
      (t.key (kvPackets L X g k / 2) r < p.kLength t.batch → s.src.size = 16 ∧
        s.src.loc = (if kvPackets L X g k % 2 = 0 then p.kLayout else p.vLayout).loc
          (p.page t.batch (t.key (kvPackets L X g k / 2) r / 16)) (t.head / 6)
          (t.key (kvPackets L X g k / 2) r % 16) d)
  kv_any : ∀ {y jc pc} {sp : AsyncCopy.Spec}, y < L.threads → IsLd L y →
    At X y jc ⟨pc, .copy sp⟩ → sp.src.size = 0 ∨
      (sp.src.size = 16 ∧ ∃ lay : CacheLayout, ∃ page h r d, (lay = p.kLayout ∨ lay = p.vLayout) ∧
        page < p.pages ∧ h < p.kvHeads ∧ r < 16 ∧ d < 128 ∧ d % 8 = 0 ∧
        sp.src.loc = lay.loc page h r d)
  q_refs : ValuesLoader.QRefs p L X T
  /-- The Bias boxes (`LdValues.bias_box`; `TraceScanLd.biasBox_ld` for `Thread.tileMap`). -/
  bias_box : ∀ {g k e a} {sp : TensorCopy.Spec} {st : Fin 2}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → sp.mbar = (Mb.biasFull st).loc L (cta L g) →
    ∀ t, T (cta L g) = some t → a = p.biasMapAddress ∧
      issues L X g k (.biasFull st) / 2 < t.n ∧
      sp.toTensorBox = ⟨2, p.biasMap, ![biasOrg p t st.val (issues L X g k (.biasFull st)),
        ((p.qOffset t.batch + t.row + 128 * st.val : Nat) : Int), ((t.head : Nat) : Int)],
        biasBoxLoc L (cta L g) st.val (issues L X g k (.biasFull st) % 2), none⟩

/-- **The loader's values** (`Iface.LdValues`), from the open `cp.async` sources and tile
coordinates. -/
theorem ldValues_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) {T : TileMap}
    (ho : LdOpen p L X T) : LdValues p L X T where
  kv_src := ho.kv_src
  kv_any := ho.kv_any
  tma_map hg he hk := ValuesLoader.tma_map hp hX htr ht.ring hg he hk
  q_box hg he hk hm t hT := ValuesLoader.q_box hp hX htr ht.ring ho.q_refs hg he hk hm t hT
  bias_box := ho.bias_box

/-! ## The softmax statistics -/

/-- **The open softmax values**: the lane's link (`Iface.SoftLink`) and the values of its
statistics stores (the value halves of `SoftStats.factor` and `SoftStats.rowMax`). -/
structure SoftOpen (p : Params) (L : Launch) (X : Execution) (T : TileMap) (D : Nat → RowData) :
    Prop where
  link : SoftLink p L X T D
  factor : ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 →
    ∀ t, T (cta L h) = some t →
      ∀ u, bars X h k (statId (softStage L h) (Iface.warp L h % 4)) = u → 1 ≤ u → u ≤ t.n →
      (u < t.n → bs = (Value.float .f32 ((D h).f u)).toBytes ∨
        ((D h).f u = 1 ∧ bs = (Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes)) ∧
        (u = t.n → bs = (Value.float .f32 ((D h).rs)).toBytes)
  rowMax : ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
    e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1 →
    ∀ t, T (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
    bs = (Value.float .f32 ((D h).rm)).toBytes

/-- The scheduler hypotheses of a softmax lane of a CTA with a tile. -/
theorem softLaneOf (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SchedW p L X S) {h : Nat}
    (hg : h < L.threads) (hw : IsSoft L h) {t : Tile}
    (hT : Thread.tileMap p L (cta L h) = some t) : TraceSoft.SoftLane p L m X S h t :=
  ⟨hp, hX, htr, Local.inputWords hp hX, Local.usedKWords' hp hX, hS.soft, hS.rb h hg, hg, hw, hT⟩

/-- **The softmax lanes' statistics stores** (`Iface.SoftStats`), from their values. -/
theorem softStats_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : SchedW p L X S)
    {D : Nat → RowData} (ho : SoftOpen p L X (Thread.tileMap p L) D) :
    SoftStats p L X (Thread.tileMap p L) D where
  factor {h k e a bs} hg hw he hk hloc t hT u hu := by
    have c := softLaneOf hp hX htr hS hg hw hT
    obtain ⟨d, -, h0⟩ := TraceSoft.stat_word0 c he hk hloc
    have hb : 1 ≤ u ∧ u ≤ t.n := by
      simp only [TraceSoft.nBars] at h0
      rw [hu] at h0
      have hn := ((Thread.tileCover hp).ok _ _ hT).2.blocks
      rcases h0 with ⟨-, -, h1, h2, -⟩ | ⟨-, h1⟩ <;> omega
    exact ⟨hb.1, hb.2, ho.factor hg hw he hk hloc t hT u hu hb.1 hb.2⟩
  rowMax := ho.rowMax
  max_stored {h i pc cnt md t} hg hw he hT hb := by
    cases cnt with
    | some n => exact TraceSoft.max_stored (softLaneOf hp hX htr hS hg hw hT) he hb
    | none =>
      have hc := ht.sched.bar_count hg he rfl
      unfold barCount barStart barTmem barSoft statId at hc
      split_ifs at hc; omega

/-! ## The value facts -/

/-- **The correction lanes' values** (`Iface.CorrValues`), from their inputs
(`ValuesCorr.CorrIn`). -/
theorem corrValues (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L} (hS : SchedW p L X S)
    (hin : ∀ g < L.threads, IsCorr L g → ∀ k,
      ValuesCorr.CorrIn L X (Thread.tileMap p L) g k) :
    CorrValues p L X (Thread.tileMap p L) :=
  ValuesCorr.corrValues_of hp hX htr
    ⟨Local.inputWords hp hX, inputWordsK hp hX, hS.corr, hS.rb⟩ hin

/-- **The correction lanes' inputs** (`ValuesCorr.CorrIn`), from the softmax lanes' open values
(their statistics stores, `softStats_of`), nonnegative row sums, the maximum words of every row
(`ValuesCorr.MaxWords`) and the accumulator loads (`ValuesCorr.CorrLoads`). -/
theorem corrIn (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) {S : CollSched L}
    (hS : SchedW p L X S) {D : Nat → RowData} (ho : SoftOpen p L X (Thread.tileMap p L) D)
    (hrs : ∀ h, IsSoft L h → 0 ≤ (D h).rs) (hmw : ValuesCorr.MaxWords L X)
    (hld : ValuesCorr.CorrLoads L X) :
    ∀ g < L.threads, IsCorr L g → ∀ k, ValuesCorr.CorrIn L X (Thread.tileMap p L) g k :=
  ValuesCorr.corrIn_of hp hX htr ⟨Local.inputWords hp hX, inputWordsK hp hX, hS.corr, hS.rb⟩ ht
    (softStats_of hp hX ht htr hS ho) hrs hmw hld

/-- **The open value facts**: the loader's `cp.async` sources and tile coordinates, the softmax
lanes' row data with their link and stored statistics, and the correction lanes' inputs (FP32
loads and statistics words, `ValuesCorr.CorrIn`). -/
structure ValuesOpen (p : Params) (L : Launch) (X : Execution) (T : TileMap) : Prop where
  ld : LdOpen p L X T
  soft : ∃ D, SoftOpen p L X T D
  corrIn : ∀ g < L.threads, IsCorr L g → ∀ k, ValuesCorr.CorrIn L X T g k

/-- **The value facts of the scheduler's tile map** (`Iface.ValueFacts`), from the schedule
witness, the LSE sites and the open value facts. -/
theorem valueFacts_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X)
    {S : CollSched L} (hS : SchedW p L X S) (ho : ValuesOpen p L X (Thread.tileMap p L)) :
    ∃ D, ValueFacts p L X (Thread.tileMap p L) D := by
  obtain ⟨D, hD⟩ := ho.soft
  exact ⟨D, ldValues_of hp hX ht htr ho.ld, hD.link, softStats_of hp hX ht htr hS hD,
    corrValues hp hX htr hS ho.corrIn,
    epiValues_of hp hX htr hS, tileFacts_of hp hX ht htr hS⟩

/-- `valueFacts_of` with the schedule witness as an existential (the hole's shape). -/
theorem valueFacts_all (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X)
    (hS : ∃ S, SchedW p L X S) (ho : ValuesOpen p L X (Thread.tileMap p L)) :
    ∃ D, ValueFacts p L X (Thread.tileMap p L) D :=
  let ⟨_, hS⟩ := hS
  valueFacts_of hp hX ht htr hS ho

/-- **The open facts of the value chain** (`Top.ValueOpen`), from its two fields. -/
theorem valueOpen_of {T : TileMap} (hx : OperandExtra p L X T)
    (hb : ∀ c t st ρ, T c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
      BiasReads p L X t (softLane L c st ρ)) : Top.ValueOpen p L X T :=
  ⟨hx, hb⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

/-! # The softmax math layer: plain round (closed forms) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem pu3_keep_5137 (W : ℕ → Value) : chainV W pcsPU3 5137 = W 5137 := by
  kernel_rfl

theorem pu3_keep_5140 (W : ℕ → Value) : chainV W pcsPU3 5140 = W 5140 := by
  kernel_rfl

theorem pu3_keep_5143 (W : ℕ → Value) : chainV W pcsPU3 5143 = W 5143 := by
  kernel_rfl

theorem pu3_keep_5146 (W : ℕ → Value) : chainV W pcsPU3 5146 = W 5146 := by
  kernel_rfl

theorem pu3_keep_5149 (W : ℕ → Value) : chainV W pcsPU3 5149 = W 5149 := by
  kernel_rfl

theorem pu3_keep_5152 (W : ℕ → Value) : chainV W pcsPU3 5152 = W 5152 := by
  kernel_rfl

theorem pu3_keep_5155 (W : ℕ → Value) : chainV W pcsPU3 5155 = W 5155 := by
  kernel_rfl

theorem pu3_keep_5158 (W : ℕ → Value) : chainV W pcsPU3 5158 = W 5158 := by
  kernel_rfl

theorem pu3_keep_5161 (W : ℕ → Value) : chainV W pcsPU3 5161 = W 5161 := by
  kernel_rfl

theorem pu3_keep_5164 (W : ℕ → Value) : chainV W pcsPU3 5164 = W 5164 := by
  kernel_rfl

theorem pu3_keep_5167 (W : ℕ → Value) : chainV W pcsPU3 5167 = W 5167 := by
  kernel_rfl

theorem pu3_keep_5170 (W : ℕ → Value) : chainV W pcsPU3 5170 = W 5170 := by
  kernel_rfl

theorem pu3_keep_5173 (W : ℕ → Value) : chainV W pcsPU3 5173 = W 5173 := by
  kernel_rfl

theorem pu3_keep_7257 (W : ℕ → Value) : chainV W pcsPU3 7257 = W 7257 := by
  kernel_rfl

theorem pb_keep_7257 (W : ℕ → Value) : chainV W pcsPB 7257 = W 7257 := by
  kernel_rfl

theorem pb_keep_1492 (W : ℕ → Value) : chainV W pcsPB 1492 = W 1492 := by
  kernel_rfl

theorem pu1_raw_5749 (W : ℕ → Value) :
    chainV W pcsPU1 5749 = (splitValue 64 (W 8799)).1 := by
  kernel_rfl

theorem pu5749 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5749 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 29) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5749, pb8799 hp g v hM]
  rfl

theorem pu1_raw_5750 (W : ℕ → Value) :
    chainV W pcsPU1 5750 = (splitValue 64 (W 8799)).2 := by
  kernel_rfl

theorem pu5750 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5750 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 31) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5750, pb8799 hp g v hM]
  rfl

theorem pu1_raw_5751 (W : ℕ → Value) :
    chainV W pcsPU1 5751 = (splitValue 64 (W 8798)).1 := by
  kernel_rfl

theorem pu5751 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5751 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 13) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5751, pb8798 hp g v hM]
  rfl

theorem pu1_raw_5752 (W : ℕ → Value) :
    chainV W pcsPU1 5752 = (splitValue 64 (W 8798)).2 := by
  kernel_rfl

theorem pu5752 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5752 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 15) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5752, pb8798 hp g v hM]
  rfl

theorem pu1_raw_5753 (W : ℕ → Value) :
    chainV W pcsPU1 5753 = (splitValue 64 (W 8805)).1 := by
  kernel_rfl

theorem pu5753 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5753 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 25) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5753, pb8805 hp g v hM]
  rfl

theorem pu1_raw_5754 (W : ℕ → Value) :
    chainV W pcsPU1 5754 = (splitValue 64 (W 8805)).2 := by
  kernel_rfl

theorem pu5754 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5754 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 27) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5754, pb8805 hp g v hM]
  rfl

theorem pu1_raw_5755 (W : ℕ → Value) :
    chainV W pcsPU1 5755 = (splitValue 64 (W 8804)).1 := by
  kernel_rfl

theorem pu5755 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5755 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 21) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5755, pb8804 hp g v hM]
  rfl

theorem pu1_raw_5756 (W : ℕ → Value) :
    chainV W pcsPU1 5756 = (splitValue 64 (W 8804)).2 := by
  kernel_rfl

theorem pu5756 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5756 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 23) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5756, pb8804 hp g v hM]
  rfl

theorem pu1_raw_5757 (W : ℕ → Value) :
    chainV W pcsPU1 5757 = (splitValue 64 (W 8803)).1 := by
  kernel_rfl

theorem pu5757 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5757 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 17) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5757, pb8803 hp g v hM]
  rfl

theorem pu1_raw_5758 (W : ℕ → Value) :
    chainV W pcsPU1 5758 = (splitValue 64 (W 8803)).2 := by
  kernel_rfl

theorem pu5758 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5758 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 19) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5758, pb8803 hp g v hM]
  rfl

theorem pu1_raw_5759 (W : ℕ → Value) :
    chainV W pcsPU1 5759 = (splitValue 64 (W 8802)).1 := by
  kernel_rfl

theorem pu5759 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5759 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 9) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5759, pb8802 hp g v hM]
  rfl

theorem pu1_raw_5760 (W : ℕ → Value) :
    chainV W pcsPU1 5760 = (splitValue 64 (W 8802)).2 := by
  kernel_rfl

theorem pu5760 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5760 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 11) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5760, pb8802 hp g v hM]
  rfl

theorem pu1_raw_5761 (W : ℕ → Value) :
    chainV W pcsPU1 5761 = (splitValue 64 (W 8801)).1 := by
  kernel_rfl

theorem pu5761 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5761 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 5) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5761, pb8801 hp g v hM]
  rfl

theorem pu1_raw_5762 (W : ℕ → Value) :
    chainV W pcsPU1 5762 = (splitValue 64 (W 8801)).2 := by
  kernel_rfl

theorem pu5762 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5762 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 7) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5762, pb8801 hp g v hM]
  rfl

theorem pu1_raw_5763 (W : ℕ → Value) :
    chainV W pcsPU1 5763 = (splitValue 64 (W 8800)).1 := by
  kernel_rfl

theorem pu5763 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5763 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 1) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5763, pb8800 hp g v hM]
  rfl

theorem pu1_raw_5764 (W : ℕ → Value) :
    chainV W pcsPU1 5764 = (splitValue 64 (W 8800)).2 := by
  kernel_rfl

theorem pu5764 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP1 p L g v 5764 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 1 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 1 3) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP1_eq, pu1_raw_5764, pb8800 hp g v hM]
  rfl

theorem pu2_raw_5765 (W : ℕ → Value) :
    chainV W pcsPU2 5765 = (splitValue 64 (W 8835)).1 := by
  kernel_rfl

theorem pu5765 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5765 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 29) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5765, vP1_eq, pu1_keep_8835, pb8835 hp g v hM]
  rfl

theorem pu2_raw_5766 (W : ℕ → Value) :
    chainV W pcsPU2 5766 = (splitValue 64 (W 8835)).2 := by
  kernel_rfl

theorem pu5766 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5766 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 31) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5766, vP1_eq, pu1_keep_8835, pb8835 hp g v hM]
  rfl

theorem pu2_raw_5767 (W : ℕ → Value) :
    chainV W pcsPU2 5767 = (splitValue 64 (W 8834)).1 := by
  kernel_rfl

theorem pu5767 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5767 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 13) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5767, vP1_eq, pu1_keep_8834, pb8834 hp g v hM]
  rfl

theorem pu2_raw_5768 (W : ℕ → Value) :
    chainV W pcsPU2 5768 = (splitValue 64 (W 8834)).2 := by
  kernel_rfl

theorem pu5768 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5768 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 15) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5768, vP1_eq, pu1_keep_8834, pb8834 hp g v hM]
  rfl

theorem pu2_raw_5769 (W : ℕ → Value) :
    chainV W pcsPU2 5769 = (splitValue 64 (W 8841)).1 := by
  kernel_rfl

theorem pu5769 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5769 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 25) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5769, vP1_eq, pu1_keep_8841, pb8841 hp g v hM]
  rfl

theorem pu2_raw_5770 (W : ℕ → Value) :
    chainV W pcsPU2 5770 = (splitValue 64 (W 8841)).2 := by
  kernel_rfl

theorem pu5770 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5770 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 27) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5770, vP1_eq, pu1_keep_8841, pb8841 hp g v hM]
  rfl

theorem pu2_raw_5771 (W : ℕ → Value) :
    chainV W pcsPU2 5771 = (splitValue 64 (W 8840)).1 := by
  kernel_rfl

theorem pu5771 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5771 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 21) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5771, vP1_eq, pu1_keep_8840, pb8840 hp g v hM]
  rfl

theorem pu2_raw_5772 (W : ℕ → Value) :
    chainV W pcsPU2 5772 = (splitValue 64 (W 8840)).2 := by
  kernel_rfl

theorem pu5772 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5772 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 23) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5772, vP1_eq, pu1_keep_8840, pb8840 hp g v hM]
  rfl

theorem pu2_raw_5773 (W : ℕ → Value) :
    chainV W pcsPU2 5773 = (splitValue 64 (W 8839)).1 := by
  kernel_rfl

theorem pu5773 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5773 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 17) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5773, vP1_eq, pu1_keep_8839, pb8839 hp g v hM]
  rfl

theorem pu2_raw_5774 (W : ℕ → Value) :
    chainV W pcsPU2 5774 = (splitValue 64 (W 8839)).2 := by
  kernel_rfl

theorem pu5774 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5774 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 19) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5774, vP1_eq, pu1_keep_8839, pb8839 hp g v hM]
  rfl

theorem pu2_raw_5775 (W : ℕ → Value) :
    chainV W pcsPU2 5775 = (splitValue 64 (W 8838)).1 := by
  kernel_rfl

theorem pu5775 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5775 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 9) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5775, vP1_eq, pu1_keep_8838, pb8838 hp g v hM]
  rfl

theorem pu2_raw_5776 (W : ℕ → Value) :
    chainV W pcsPU2 5776 = (splitValue 64 (W 8838)).2 := by
  kernel_rfl

theorem pu5776 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5776 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 11) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5776, vP1_eq, pu1_keep_8838, pb8838 hp g v hM]
  rfl

theorem pu2_raw_5777 (W : ℕ → Value) :
    chainV W pcsPU2 5777 = (splitValue 64 (W 8837)).1 := by
  kernel_rfl

theorem pu5777 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5777 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 5) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5777, vP1_eq, pu1_keep_8837, pb8837 hp g v hM]
  rfl

theorem pu2_raw_5778 (W : ℕ → Value) :
    chainV W pcsPU2 5778 = (splitValue 64 (W 8837)).2 := by
  kernel_rfl

theorem pu5778 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5778 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 7) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5778, vP1_eq, pu1_keep_8837, pb8837 hp g v hM]
  rfl

theorem pu2_raw_5779 (W : ℕ → Value) :
    chainV W pcsPU2 5779 = (splitValue 64 (W 8836)).1 := by
  kernel_rfl

theorem pu5779 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5779 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 1) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5779, vP1_eq, pu1_keep_8836, pb8836 hp g v hM]
  rfl

theorem pu2_raw_5780 (W : ℕ → Value) :
    chainV W pcsPU2 5780 = (splitValue 64 (W 8836)).2 := by
  kernel_rfl

theorem pu5780 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP2 p L g v 5780 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 2 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 2 3) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP2_eq, pu2_raw_5780, vP1_eq, pu1_keep_8836, pb8836 hp g v hM]
  rfl

theorem pu3_raw_5782 (W : ℕ → Value) :
    chainV W pcsPU3 5782 = (splitValue 64 (W 8849)).1 := by
  kernel_rfl

theorem pu5782 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5782 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 29) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5782, vP2_eq, pu2_keep_8849, vP1_eq, pu1_keep_8849, pb8849 hp g v hM]
  rfl

theorem pu3_raw_5783 (W : ℕ → Value) :
    chainV W pcsPU3 5783 = (splitValue 64 (W 8849)).2 := by
  kernel_rfl

theorem pu5783 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5783 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 31) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5783, vP2_eq, pu2_keep_8849, vP1_eq, pu1_keep_8849, pb8849 hp g v hM]
  rfl

theorem pu3_raw_5784 (W : ℕ → Value) :
    chainV W pcsPU3 5784 = (splitValue 64 (W 8848)).1 := by
  kernel_rfl

theorem pu5784 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5784 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 25) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5784, vP2_eq, pu2_keep_8848, vP1_eq, pu1_keep_8848, pb8848 hp g v hM]
  rfl

theorem pu3_raw_5785 (W : ℕ → Value) :
    chainV W pcsPU3 5785 = (splitValue 64 (W 8848)).2 := by
  kernel_rfl

theorem pu5785 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5785 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 27) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5785, vP2_eq, pu2_keep_8848, vP1_eq, pu1_keep_8848, pb8848 hp g v hM]
  rfl

theorem pu3_raw_5786 (W : ℕ → Value) :
    chainV W pcsPU3 5786 = (splitValue 64 (W 8847)).1 := by
  kernel_rfl

theorem pu5786 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5786 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 21) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5786, vP2_eq, pu2_keep_8847, vP1_eq, pu1_keep_8847, pb8847 hp g v hM]
  rfl

theorem pu3_raw_5787 (W : ℕ → Value) :
    chainV W pcsPU3 5787 = (splitValue 64 (W 8847)).2 := by
  kernel_rfl

theorem pu5787 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5787 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 23) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5787, vP2_eq, pu2_keep_8847, vP1_eq, pu1_keep_8847, pb8847 hp g v hM]
  rfl

theorem pu3_raw_5788 (W : ℕ → Value) :
    chainV W pcsPU3 5788 = (splitValue 64 (W 8846)).1 := by
  kernel_rfl

theorem pu5788 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5788 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 17) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5788, vP2_eq, pu2_keep_8846, vP1_eq, pu1_keep_8846, pb8846 hp g v hM]
  rfl

theorem pu3_raw_5789 (W : ℕ → Value) :
    chainV W pcsPU3 5789 = (splitValue 64 (W 8846)).2 := by
  kernel_rfl

theorem pu5789 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5789 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 19) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5789, vP2_eq, pu2_keep_8846, vP1_eq, pu1_keep_8846, pb8846 hp g v hM]
  rfl

theorem pu3_raw_5790 (W : ℕ → Value) :
    chainV W pcsPU3 5790 = (splitValue 64 (W 8845)).1 := by
  kernel_rfl

theorem pu5790 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5790 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 13) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5790, vP2_eq, pu2_keep_8845, vP1_eq, pu1_keep_8845, pb8845 hp g v hM]
  rfl

theorem pu3_raw_5791 (W : ℕ → Value) :
    chainV W pcsPU3 5791 = (splitValue 64 (W 8845)).2 := by
  kernel_rfl

theorem pu5791 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5791 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 15) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5791, vP2_eq, pu2_keep_8845, vP1_eq, pu1_keep_8845, pb8845 hp g v hM]
  rfl

theorem pu3_raw_5792 (W : ℕ → Value) :
    chainV W pcsPU3 5792 = (splitValue 64 (W 8844)).1 := by
  kernel_rfl

theorem pu5792 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5792 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 9) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5792, vP2_eq, pu2_keep_8844, vP1_eq, pu1_keep_8844, pb8844 hp g v hM]
  rfl

theorem pu3_raw_5793 (W : ℕ → Value) :
    chainV W pcsPU3 5793 = (splitValue 64 (W 8844)).2 := by
  kernel_rfl

theorem pu5793 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5793 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 11) * abiFloat p.scaleLog2Bits +
      (M * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5793, vP2_eq, pu2_keep_8844, vP1_eq, pu1_keep_8844, pb8844 hp g v hM]
  rfl

theorem pu3_raw_5794 (W : ℕ → Value) :
    chainV W pcsPU3 5794 = (splitValue 64 (W 8843)).1 := by
  kernel_rfl

theorem pu5794 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5794 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 5) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5794, vP2_eq, pu2_keep_8843, vP1_eq, pu1_keep_8843, pb8843 hp g v hM]
  rfl

theorem pu3_raw_5795 (W : ℕ → Value) :
    chainV W pcsPU3 5795 = (splitValue 64 (W 8843)).2 := by
  kernel_rfl

theorem pu5795 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5795 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 7) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5795, vP2_eq, pu2_keep_8843, vP1_eq, pu1_keep_8843, pb8843 hp g v hM]
  rfl

theorem pu3_raw_5796 (W : ℕ → Value) :
    chainV W pcsPU3 5796 = (splitValue 64 (W 8842)).1 := by
  kernel_rfl

theorem pu5796 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5796 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 1) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5796, vP2_eq, pu2_keep_8842, vP1_eq, pu1_keep_8842, pb8842 hp g v hM]
  rfl

theorem pu3_raw_5797 (W : ℕ → Value) :
    chainV W pcsPU3 5797 = (splitValue 64 (W 8842)).2 := by
  kernel_rfl

theorem pu5797 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5797 =
    (.pair (.float .bf16 (Real.rpow 2 ((v.sv 3 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) (.float .bf16 (Real.rpow 2 ((v.sv 3 3) * abiFloat p.scaleLog2Bits + (M
      * (-abiFloat p.scaleLog2Bits)))))) := by
  rw [vP3_eq, pu3_raw_5797, vP2_eq, pu2_keep_8842, vP1_eq, pu1_keep_8842, pb8842 hp g v hM]
  rfl

theorem p3x1493 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1493 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1493, vP2_eq, pu2_keep_1493, vP1_eq, pu1_keep_1493, pb1493 hp g v hM]

theorem p3x1494 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1494 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1494, vP2_eq, pu2_keep_1494, vP1_eq, pu1_keep_1494, pb1494 hp g v hM]

theorem p3x1495 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1495 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1495, vP2_eq, pu2_keep_1495, vP1_eq, pu1_keep_1495, pb1495 hp g v hM]

theorem p3x1496 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1496 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1496, vP2_eq, pu2_keep_1496, vP1_eq, pu1_keep_1496, pb1496 hp g v hM]

theorem p3x1497 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1497 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1497, vP2_eq, pu2_keep_1497, vP1_eq, pu1_keep_1497, pb1497 hp g v hM]

theorem p3x1498 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1498 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1498, vP2_eq, pu2_keep_1498, vP1_eq, pu1_keep_1498, pb1498 hp g v hM]

theorem p3x1499 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1499 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1499, vP2_eq, pu2_keep_1499, vP1_eq, pu1_keep_1499, pb1499 hp g v hM]

theorem p3x1500 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1500 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1500, vP2_eq, pu2_keep_1500, vP1_eq, pu1_keep_1500, pb1500 hp g v hM]

theorem p3x1501 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1501 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1501, vP2_eq, pu2_keep_1501, vP1_eq, pu1_keep_1501, pb1501 hp g v hM]

theorem p3x1502 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1502 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1502, vP2_eq, pu2_keep_1502, vP1_eq, pu1_keep_1502, pb1502 hp g v hM]

theorem p3x1503 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1503 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1503, vP2_eq, pu2_keep_1503, vP1_eq, pu1_keep_1503, pb1503 hp g v hM]

theorem p3x1504 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1504 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1504, vP2_eq, pu2_keep_1504, vP1_eq, pu1_keep_1504, pb1504 hp g v hM]

theorem p3x1505 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1505 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1505, vP2_eq, pu2_keep_1505, vP1_eq, pu1_keep_1505, pb1505 hp g v hM]

theorem p3x1506 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1506 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1506, vP2_eq, pu2_keep_1506, vP1_eq, pu1_keep_1506, pb1506 hp g v hM]

theorem p3x1507 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1507 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1507, vP2_eq, pu2_keep_1507, vP1_eq, pu1_keep_1507, pb1507 hp g v hM]

theorem p3x1508 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1508 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1508, vP2_eq, pu2_keep_1508, vP1_eq, pu1_keep_1508, pb1508 hp g v hM]

theorem p3x1509 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1509 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1509, vP2_eq, pu2_keep_1509, vP1_eq, pu1_keep_1509, pb1509 hp g v hM]

theorem p3x1510 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1510 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1510, vP2_eq, pu2_keep_1510, vP1_eq, pu1_keep_1510, pb1510 hp g v hM]

theorem p3x1511 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1511 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1511, vP2_eq, pu2_keep_1511, vP1_eq, pu1_keep_1511, pb1511 hp g v hM]

theorem p3x1512 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1512 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1512, vP2_eq, pu2_keep_1512, vP1_eq, pu1_keep_1512, pb1512 hp g v hM]

theorem p3x1513 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1513 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1513, vP2_eq, pu2_keep_1513, vP1_eq, pu1_keep_1513, pb1513 hp g v hM]

theorem p3x1514 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1514 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1514, vP2_eq, pu2_keep_1514, vP1_eq, pu1_keep_1514, pb1514 hp g v hM]

theorem p3x1515 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1515 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1515, vP2_eq, pu2_keep_1515, vP1_eq, pu1_keep_1515, pb1515 hp g v hM]

theorem p3x1516 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1516 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1516, vP2_eq, pu2_keep_1516, vP1_eq, pu1_keep_1516, pb1516 hp g v hM]

theorem p3x1517 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1517 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1517, vP2_eq, pu2_keep_1517, vP1_eq, pu1_keep_1517, pb1517 hp g v hM]

theorem p3x1518 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1518 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1518, vP2_eq, pu2_keep_1518, vP1_eq, pu1_keep_1518, pb1518 hp g v hM]

theorem p3x1519 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1519 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1519, vP2_eq, pu2_keep_1519, vP1_eq, pu1_keep_1519, pb1519 hp g v hM]

theorem p3x1520 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1520 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1520, vP2_eq, pu2_keep_1520, vP1_eq, pu1_keep_1520, pb1520 hp g v hM]

theorem p3x1521 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1521 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1521, vP2_eq, pu2_keep_1521, vP1_eq, pu1_keep_1521, pb1521 hp g v hM]

theorem p3x1522 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1522 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1522, vP2_eq, pu2_keep_1522, vP1_eq, pu1_keep_1522, pb1522 hp g v hM]

theorem p3x1523 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1523 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1523, vP2_eq, pu2_keep_1523, vP1_eq, pu1_keep_1523, pb1523 hp g v hM]

theorem p3x1524 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1524 =
    (.float .f32 (Real.rpow 2 ((v.sv 0 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1524, vP2_eq, pu2_keep_1524, vP1_eq, pu1_keep_1524, pb1524 hp g v hM]

theorem p3x1525 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1525 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1525, vP2_eq, pu2_keep_1525, vP1_eq, pu1_keep_1525, pb1525 hp g v hM]

theorem p3x1526 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1526 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1526, vP2_eq, pu2_keep_1526, vP1_eq, pu1_keep_1526, pb1526 hp g v hM]

theorem p3x1527 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1527 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1527, vP2_eq, pu2_keep_1527, vP1_eq, pu1_keep_1527, pb1527 hp g v hM]

theorem p3x1528 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1528 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1528, vP2_eq, pu2_keep_1528, vP1_eq, pu1_keep_1528, pb1528 hp g v hM]

theorem p3x1529 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1529 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1529, vP2_eq, pu2_keep_1529, vP1_eq, pu1_keep_1529, pb1529 hp g v hM]

theorem p3x1530 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1530 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1530, vP2_eq, pu2_keep_1530, vP1_eq, pu1_keep_1530, pb1530 hp g v hM]

theorem p3x1531 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1531 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1531, vP2_eq, pu2_keep_1531, vP1_eq, pu1_keep_1531, pb1531 hp g v hM]

theorem p3x1532 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1532 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1532, vP2_eq, pu2_keep_1532, vP1_eq, pu1_keep_1532, pb1532 hp g v hM]

theorem p3x1533 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1533 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1533, vP2_eq, pu2_keep_1533, vP1_eq, pu1_keep_1533, pb1533 hp g v hM]

theorem p3x1534 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1534 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1534, vP2_eq, pu2_keep_1534, vP1_eq, pu1_keep_1534, pb1534 hp g v hM]

theorem p3x1535 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1535 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1535, vP2_eq, pu2_keep_1535, vP1_eq, pu1_keep_1535, pb1535 hp g v hM]

theorem p3x1536 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1536 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1536, vP2_eq, pu2_keep_1536, vP1_eq, pu1_keep_1536, pb1536 hp g v hM]

theorem p3x1537 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1537 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1537, vP2_eq, pu2_keep_1537, vP1_eq, pu1_keep_1537, pb1537 hp g v hM]

theorem p3x1538 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1538 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1538, vP2_eq, pu2_keep_1538, vP1_eq, pu1_keep_1538, pb1538 hp g v hM]

theorem p3x1539 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1539 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1539, vP2_eq, pu2_keep_1539, vP1_eq, pu1_keep_1539, pb1539 hp g v hM]

theorem p3x1540 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1540 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1540, vP2_eq, pu2_keep_1540, vP1_eq, pu1_keep_1540, pb1540 hp g v hM]

theorem p3x1541 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1541 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1541, vP2_eq, pu2_keep_1541, vP1_eq, pu1_keep_1541, pb1541 hp g v hM]

theorem p3x1542 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1542 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1542, vP2_eq, pu2_keep_1542, vP1_eq, pu1_keep_1542, pb1542 hp g v hM]

theorem p3x1543 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1543 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1543, vP2_eq, pu2_keep_1543, vP1_eq, pu1_keep_1543, pb1543 hp g v hM]

theorem p3x1544 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1544 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1544, vP2_eq, pu2_keep_1544, vP1_eq, pu1_keep_1544, pb1544 hp g v hM]

theorem p3x1545 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1545 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1545, vP2_eq, pu2_keep_1545, vP1_eq, pu1_keep_1545, pb1545 hp g v hM]

theorem p3x1546 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1546 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1546, vP2_eq, pu2_keep_1546, vP1_eq, pu1_keep_1546, pb1546 hp g v hM]

theorem p3x1547 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1547 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1547, vP2_eq, pu2_keep_1547, vP1_eq, pu1_keep_1547, pb1547 hp g v hM]

theorem p3x1548 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1548 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1548, vP2_eq, pu2_keep_1548, vP1_eq, pu1_keep_1548, pb1548 hp g v hM]

theorem p3x1549 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1549 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1549, vP2_eq, pu2_keep_1549, vP1_eq, pu1_keep_1549, pb1549 hp g v hM]

theorem p3x1550 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1550 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1550, vP2_eq, pu2_keep_1550, vP1_eq, pu1_keep_1550, pb1550 hp g v hM]

theorem p3x1551 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1551 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1551, vP2_eq, pu2_keep_1551, vP1_eq, pu1_keep_1551, pb1551 hp g v hM]

theorem p3x1552 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1552 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1552, vP2_eq, pu2_keep_1552, vP1_eq, pu1_keep_1552, pb1552 hp g v hM]

theorem p3x1553 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1553 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1553, vP2_eq, pu2_keep_1553, vP1_eq, pu1_keep_1553, pb1553 hp g v hM]

theorem p3x1554 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1554 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1554, vP2_eq, pu2_keep_1554, vP1_eq, pu1_keep_1554, pb1554 hp g v hM]

theorem p3x1555 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1555 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1555, vP2_eq, pu2_keep_1555, vP1_eq, pu1_keep_1555, pb1555 hp g v hM]

theorem p3x1556 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1556 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1556, vP2_eq, pu2_keep_1556, vP1_eq, pu1_keep_1556, pb1556 hp g v hM]

theorem p3x1557 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1557 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1557, vP2_eq, pu2_keep_1557, vP1_eq, pu1_keep_1557, pb1557 hp g v hM]

theorem p3x1558 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1558 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1558, vP2_eq, pu2_keep_1558, vP1_eq, pu1_keep_1558, pb1558 hp g v hM]

theorem p3x1559 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1559 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1559, vP2_eq, pu2_keep_1559, vP1_eq, pu1_keep_1559, pb1559 hp g v hM]

theorem p3x1560 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1560 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1560, vP2_eq, pu2_keep_1560, vP1_eq, pu1_keep_1560, pb1560 hp g v hM]

theorem p3x1561 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1561 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1561, vP2_eq, pu2_keep_1561, vP1_eq, pu1_keep_1561, pb1561 hp g v hM]

theorem p3x1562 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1562 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1562, vP2_eq, pu2_keep_1562, vP1_eq, pu1_keep_1562, pb1562 hp g v hM]

theorem p3x1563 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1563 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1563, vP2_eq, pu2_keep_1563, vP1_eq, pu1_keep_1563, pb1563 hp g v hM]

theorem p3x1564 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1564 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1564, vP2_eq, pu2_keep_1564, vP1_eq, pu1_keep_1564, pb1564 hp g v hM]

theorem p3x1565 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1565 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1565, vP2_eq, pu2_keep_1565, vP1_eq, pu1_keep_1565, pb1565 hp g v hM]

theorem p3x1566 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1566 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1566, vP2_eq, pu2_keep_1566, vP1_eq, pu1_keep_1566, pb1566 hp g v hM]

theorem p3x1567 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1567 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1567, vP2_eq, pu2_keep_1567, vP1_eq, pu1_keep_1567, pb1567 hp g v hM]

theorem p3x1568 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1568 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1568, vP2_eq, pu2_keep_1568, vP1_eq, pu1_keep_1568, pb1568 hp g v hM]

theorem p3x1569 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1569 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1569, vP2_eq, pu2_keep_1569, vP1_eq, pu1_keep_1569, pb1569 hp g v hM]

theorem p3x1570 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1570 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1570, vP2_eq, pu2_keep_1570, vP1_eq, pu1_keep_1570, pb1570 hp g v hM]

theorem p3x1571 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1571 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1571, vP2_eq, pu2_keep_1571, vP1_eq, pu1_keep_1571, pb1571 hp g v hM]

theorem p3x1572 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1572 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1572, vP2_eq, pu2_keep_1572, vP1_eq, pu1_keep_1572, pb1572 hp g v hM]

theorem p3x1573 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1573 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 0) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1573, vP2_eq, pu2_keep_1573, vP1_eq, pu1_keep_1573, pb1573 hp g v hM]

theorem p3x1574 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1574 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 1) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1574, vP2_eq, pu2_keep_1574, vP1_eq, pu1_keep_1574, pb1574 hp g v hM]

theorem p3x1575 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1575 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 2) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1575, vP2_eq, pu2_keep_1575, vP1_eq, pu1_keep_1575, pb1575 hp g v hM]

theorem p3x1576 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1576 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 3) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1576, vP2_eq, pu2_keep_1576, vP1_eq, pu1_keep_1576, pb1576 hp g v hM]

theorem p3x1577 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1577 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 4) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1577, vP2_eq, pu2_keep_1577, vP1_eq, pu1_keep_1577, pb1577 hp g v hM]

theorem p3x1578 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1578 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 5) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1578, vP2_eq, pu2_keep_1578, vP1_eq, pu1_keep_1578, pb1578 hp g v hM]

theorem p3x1579 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1579 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 6) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1579, vP2_eq, pu2_keep_1579, vP1_eq, pu1_keep_1579, pb1579 hp g v hM]

theorem p3x1580 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1580 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 7) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1580, vP2_eq, pu2_keep_1580, vP1_eq, pu1_keep_1580, pb1580 hp g v hM]

theorem p3x1581 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1581 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 8) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1581, vP2_eq, pu2_keep_1581, vP1_eq, pu1_keep_1581, pb1581 hp g v hM]

theorem p3x1582 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1582 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 9) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1582, vP2_eq, pu2_keep_1582, vP1_eq, pu1_keep_1582, pb1582 hp g v hM]

theorem p3x1583 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1583 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 10) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1583, vP2_eq, pu2_keep_1583, vP1_eq, pu1_keep_1583, pb1583 hp g v hM]

theorem p3x1584 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1584 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 11) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1584, vP2_eq, pu2_keep_1584, vP1_eq, pu1_keep_1584, pb1584 hp g v hM]

theorem p3x1585 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1585 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1585, vP2_eq, pu2_keep_1585, vP1_eq, pu1_keep_1585, pb1585 hp g v hM]

theorem p3x1586 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1586 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1586, vP2_eq, pu2_keep_1586, vP1_eq, pu1_keep_1586, pb1586 hp g v hM]

theorem p3x1587 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1587 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1587, vP2_eq, pu2_keep_1587, vP1_eq, pu1_keep_1587, pb1587 hp g v hM]

theorem p3x1588 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1588 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1588, vP2_eq, pu2_keep_1588, vP1_eq, pu1_keep_1588, pb1588 hp g v hM]

theorem p3x1589 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1589 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 16) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1589, vP2_eq, pu2_keep_1589, vP1_eq, pu1_keep_1589, pb1589 hp g v hM]

theorem p3x1590 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1590 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 17) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1590, vP2_eq, pu2_keep_1590, vP1_eq, pu1_keep_1590, pb1590 hp g v hM]

theorem p3x1591 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1591 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 18) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1591, vP2_eq, pu2_keep_1591, vP1_eq, pu1_keep_1591, pb1591 hp g v hM]

theorem p3x1592 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1592 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 19) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1592, vP2_eq, pu2_keep_1592, vP1_eq, pu1_keep_1592, pb1592 hp g v hM]

theorem p3x1593 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1593 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 20) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1593, vP2_eq, pu2_keep_1593, vP1_eq, pu1_keep_1593, pb1593 hp g v hM]

theorem p3x1594 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1594 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 21) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1594, vP2_eq, pu2_keep_1594, vP1_eq, pu1_keep_1594, pb1594 hp g v hM]

theorem p3x1595 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1595 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 22) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1595, vP2_eq, pu2_keep_1595, vP1_eq, pu1_keep_1595, pb1595 hp g v hM]

theorem p3x1596 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1596 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 23) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1596, vP2_eq, pu2_keep_1596, vP1_eq, pu1_keep_1596, pb1596 hp g v hM]

theorem p3x1597 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1597 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 24) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1597, vP2_eq, pu2_keep_1597, vP1_eq, pu1_keep_1597, pb1597 hp g v hM]

theorem p3x1598 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1598 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 25) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1598, vP2_eq, pu2_keep_1598, vP1_eq, pu1_keep_1598, pb1598 hp g v hM]

theorem p3x1599 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1599 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 26) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1599, vP2_eq, pu2_keep_1599, vP1_eq, pu1_keep_1599, pb1599 hp g v hM]

theorem p3x1600 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1600 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 27) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1600, vP2_eq, pu2_keep_1600, vP1_eq, pu1_keep_1600, pb1600 hp g v hM]

theorem p3x1601 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1601 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1601, vP2_eq, pu2_keep_1601, vP1_eq, pu1_keep_1601, pb1601 hp g v hM]

theorem p3x1602 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1602 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1602, vP2_eq, pu2_keep_1602, vP1_eq, pu1_keep_1602, pb1602 hp g v hM]

theorem p3x1603 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1603 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1603, vP2_eq, pu2_keep_1603, vP1_eq, pu1_keep_1603, pb1603 hp g v hM]

theorem p3x1604 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 1604 =
    (.float .f32 (Real.rpow 2 ((v.sv 3 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_1604, vP2_eq, pu2_keep_1604, vP1_eq, pu1_keep_1604, pb1604 hp g v hM]

theorem p3x5128 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5128 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5128, vP2_eq, pu2_keep_5128, vP1_eq, pu1_keep_5128, pb5128 hp g v hM]

theorem p3x5131 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5131 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5131, vP2_eq, pu2_keep_5131, vP1_eq, pu1_keep_5131, pb5131 hp g v hM]

theorem p3x5134 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5134 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5134, vP2_eq, pu2_keep_5134, vP1_eq, pu1_keep_5134, pb5134 hp g v hM]

theorem p3x5137 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5137 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5137, vP2_eq, pu2_keep_5137, vP1_eq, pu1_keep_5137, pb5137 hp g v hM]

theorem p3x5140 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5140 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5140, vP2_eq, pu2_keep_5140, vP1_eq, pu1_keep_5140, pb5140 hp g v hM]

theorem p3x5143 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5143 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5143, vP2_eq, pu2_keep_5143, vP1_eq, pu1_keep_5143, pb5143 hp g v hM]

theorem p3x5146 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5146 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5146, vP2_eq, pu2_keep_5146, vP1_eq, pu1_keep_5146, pb5146 hp g v hM]

theorem p3x5149 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5149 =
    (.float .f32 (Real.rpow 2 ((v.sv 1 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5149, vP2_eq, pu2_keep_5149, vP1_eq, pu1_keep_5149, pb5149 hp g v hM]

theorem p3x5152 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5152 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 12) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5152, vP2_eq, pu2_keep_5152, vP1_eq, pu1_keep_5152, pb5152 hp g v hM]

theorem p3x5155 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5155 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 13) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5155, vP2_eq, pu2_keep_5155, vP1_eq, pu1_keep_5155, pb5155 hp g v hM]

theorem p3x5158 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5158 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 14) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5158, vP2_eq, pu2_keep_5158, vP1_eq, pu1_keep_5158, pb5158 hp g v hM]

theorem p3x5161 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5161 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 15) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5161, vP2_eq, pu2_keep_5161, vP1_eq, pu1_keep_5161, pb5161 hp g v hM]

theorem p3x5164 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5164 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 28) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5164, vP2_eq, pu2_keep_5164, vP1_eq, pu1_keep_5164, pb5164 hp g v hM]

theorem p3x5167 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5167 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 29) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5167, vP2_eq, pu2_keep_5167, vP1_eq, pu1_keep_5167, pb5167 hp g v hM]

theorem p3x5170 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5170 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 30) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5170, vP2_eq, pu2_keep_5170, vP1_eq, pu1_keep_5170, pb5170 hp g v hM]

theorem p3x5173 {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat)
    (v : V) {M : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) :
    vP3 p L g v 5173 =
    (.float .f32 (Real.rpow 2 ((v.sv 2 31) * abiFloat p.scaleLog2Bits + (M * (-abiFloat
      p.scaleLog2Bits))))) := by
  rw [vP3_eq, pu3_keep_5173, vP2_eq, pu2_keep_5173, vP1_eq, pu1_keep_5173, pb5173 hp g v hM]

theorem vP3_7257 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vP3 p L g v 7257 = vPA p L g v 7257 := by
  rw [vP3_eq, pu3_keep_7257, vP2_eq, pu2_keep_7257, vP1_eq, pu1_keep_7257, vP0_eq, pb_keep_7257]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte]

theorem vP3_1492 (p : Params) (L : Launch) (g : Nat) (v : V) :
    vP3 p L g v 1492 = vPA p L g v 1492 := by
  rw [vP3_eq, pu3_keep_1492, vP2_eq, pu2_keep_1492, vP1_eq, pu1_keep_1492, vP0_eq, pb_keep_1492]
  simp only [pbIn, Nat.reduceEqDiff, ↓reduceIte]

/-- The score of exponential `i` of the plain round (registers `1493 …`, then the software
`exp2` outputs `5128 …`). -/
@[expose] def pbScore (v : V) : ℕ → ℝ
  | 0 => v.sv 0 0
  | 1 => v.sv 0 1
  | 2 => v.sv 0 2
  | 3 => v.sv 0 3
  | 4 => v.sv 0 4
  | 5 => v.sv 0 5
  | 6 => v.sv 0 6
  | 7 => v.sv 0 7
  | 8 => v.sv 0 8
  | 9 => v.sv 0 9
  | 10 => v.sv 0 10
  | 11 => v.sv 0 11
  | 12 => v.sv 0 12
  | 13 => v.sv 0 13
  | 14 => v.sv 0 14
  | 15 => v.sv 0 15
  | 16 => v.sv 0 16
  | 17 => v.sv 0 17
  | 18 => v.sv 0 18
  | 19 => v.sv 0 19
  | 20 => v.sv 0 20
  | 21 => v.sv 0 21
  | 22 => v.sv 0 22
  | 23 => v.sv 0 23
  | 24 => v.sv 0 24
  | 25 => v.sv 0 25
  | 26 => v.sv 0 26
  | 27 => v.sv 0 27
  | 28 => v.sv 0 28
  | 29 => v.sv 0 29
  | 30 => v.sv 0 30
  | 31 => v.sv 0 31
  | 32 => v.sv 1 0
  | 33 => v.sv 1 1
  | 34 => v.sv 1 2
  | 35 => v.sv 1 3
  | 36 => v.sv 1 4
  | 37 => v.sv 1 5
  | 38 => v.sv 1 6
  | 39 => v.sv 1 7
  | 40 => v.sv 1 8
  | 41 => v.sv 1 9
  | 42 => v.sv 1 10
  | 43 => v.sv 1 11
  | 44 => v.sv 1 16
  | 45 => v.sv 1 17
  | 46 => v.sv 1 18
  | 47 => v.sv 1 19
  | 48 => v.sv 1 20
  | 49 => v.sv 1 21
  | 50 => v.sv 1 22
  | 51 => v.sv 1 23
  | 52 => v.sv 1 24
  | 53 => v.sv 1 25
  | 54 => v.sv 1 26
  | 55 => v.sv 1 27
  | 56 => v.sv 2 0
  | 57 => v.sv 2 1
  | 58 => v.sv 2 2
  | 59 => v.sv 2 3
  | 60 => v.sv 2 4
  | 61 => v.sv 2 5
  | 62 => v.sv 2 6
  | 63 => v.sv 2 7
  | 64 => v.sv 2 8
  | 65 => v.sv 2 9
  | 66 => v.sv 2 10
  | 67 => v.sv 2 11
  | 68 => v.sv 2 16
  | 69 => v.sv 2 17
  | 70 => v.sv 2 18
  | 71 => v.sv 2 19
  | 72 => v.sv 2 20
  | 73 => v.sv 2 21
  | 74 => v.sv 2 22
  | 75 => v.sv 2 23
  | 76 => v.sv 2 24
  | 77 => v.sv 2 25
  | 78 => v.sv 2 26
  | 79 => v.sv 2 27
  | 80 => v.sv 3 0
  | 81 => v.sv 3 1
  | 82 => v.sv 3 2
  | 83 => v.sv 3 3
  | 84 => v.sv 3 4
  | 85 => v.sv 3 5
  | 86 => v.sv 3 6
  | 87 => v.sv 3 7
  | 88 => v.sv 3 8
  | 89 => v.sv 3 9
  | 90 => v.sv 3 10
  | 91 => v.sv 3 11
  | 92 => v.sv 3 12
  | 93 => v.sv 3 13
  | 94 => v.sv 3 14
  | 95 => v.sv 3 15
  | 96 => v.sv 3 16
  | 97 => v.sv 3 17
  | 98 => v.sv 3 18
  | 99 => v.sv 3 19
  | 100 => v.sv 3 20
  | 101 => v.sv 3 21
  | 102 => v.sv 3 22
  | 103 => v.sv 3 23
  | 104 => v.sv 3 24
  | 105 => v.sv 3 25
  | 106 => v.sv 3 26
  | 107 => v.sv 3 27
  | 108 => v.sv 3 28
  | 109 => v.sv 3 29
  | 110 => v.sv 3 30
  | 111 => v.sv 3 31
  | 112 => v.sv 1 12
  | 113 => v.sv 1 13
  | 114 => v.sv 1 14
  | 115 => v.sv 1 15
  | 116 => v.sv 1 28
  | 117 => v.sv 1 29
  | 118 => v.sv 1 30
  | 119 => v.sv 1 31
  | 120 => v.sv 2 12
  | 121 => v.sv 2 13
  | 122 => v.sv 2 14
  | 123 => v.sv 2 15
  | 124 => v.sv 2 28
  | 125 => v.sv 2 29
  | 126 => v.sv 2 30
  | 127 => v.sv 2 31
  | _ => 0

theorem vPE_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPE p L g v = chainV (vP3 p L g v) pcsPE := rfl

/-- The plain row-sum stretch as one run. -/
@[expose] def itemsPE : List Item := match pcsPE with
  | [.run its] => its
  | _ => []

theorem pcsPE_run : pcsPE = [.run itemsPE] := by kernel_rfl

open PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Cert in
private def sAtPE (pc : Nat) : Option Instr :=
  if Shard6.basePc ≤ pc then CodeLookup.shard6Instr pc
  else if Shard5.basePc ≤ pc then CodeLookup.shard5Instr pc
  else if Shard4.basePc ≤ pc then CodeLookup.shard4Instr pc
  else CodeLookup.shard3Instr pc

private theorem okPE : runOk sAtPE 7466 trkPP itemsPE = true := by decide +kernel

theorem domPE7257 : 7257 ∈ runDom trkPP itemsPE := by decide +kernel

/-- The plain round's exponentials: `2 ^ (σ S_i - σ M)` for the round's maximum `M`. -/
@[expose] def xPB (p : Params) (v : V) (M : ℝ) (i : ℕ) : ℝ :=
  Real.rpow 2 (pbScore v i * abiFloat p.scaleLog2Bits + M * -abiFloat p.scaleLog2Bits)

/-- The plain round's tracked registers at its last P site hold the row-sum inputs. -/
theorem agreePE {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M l : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) (hl : vPA p L g v 7257 = .float .f32 l)
    {fv : Value} (hf : vPA p L g v 1492 = fv) :
    ∀ r ∈ trkPP, vP3 p L g v r = wPE (xPB p v M) l fv (vP3 p L g v) r := by
  intro r hr
  simp only [trkPP, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vP3_1492, hf]; rfl
  · rw [p3x1493 hp g v hM]; rfl
  · rw [p3x1494 hp g v hM]; rfl
  · rw [p3x1495 hp g v hM]; rfl
  · rw [p3x1496 hp g v hM]; rfl
  · rw [p3x1497 hp g v hM]; rfl
  · rw [p3x1498 hp g v hM]; rfl
  · rw [p3x1499 hp g v hM]; rfl
  · rw [p3x1500 hp g v hM]; rfl
  · rw [p3x1501 hp g v hM]; rfl
  · rw [p3x1502 hp g v hM]; rfl
  · rw [p3x1503 hp g v hM]; rfl
  · rw [p3x1504 hp g v hM]; rfl
  · rw [p3x1505 hp g v hM]; rfl
  · rw [p3x1506 hp g v hM]; rfl
  · rw [p3x1507 hp g v hM]; rfl
  · rw [p3x1508 hp g v hM]; rfl
  · rw [p3x1509 hp g v hM]; rfl
  · rw [p3x1510 hp g v hM]; rfl
  · rw [p3x1511 hp g v hM]; rfl
  · rw [p3x1512 hp g v hM]; rfl
  · rw [p3x1513 hp g v hM]; rfl
  · rw [p3x1514 hp g v hM]; rfl
  · rw [p3x1515 hp g v hM]; rfl
  · rw [p3x1516 hp g v hM]; rfl
  · rw [p3x1517 hp g v hM]; rfl
  · rw [p3x1518 hp g v hM]; rfl
  · rw [p3x1519 hp g v hM]; rfl
  · rw [p3x1520 hp g v hM]; rfl
  · rw [p3x1521 hp g v hM]; rfl
  · rw [p3x1522 hp g v hM]; rfl
  · rw [p3x1523 hp g v hM]; rfl
  · rw [p3x1524 hp g v hM]; rfl
  · rw [p3x1525 hp g v hM]; rfl
  · rw [p3x1526 hp g v hM]; rfl
  · rw [p3x1527 hp g v hM]; rfl
  · rw [p3x1528 hp g v hM]; rfl
  · rw [p3x1529 hp g v hM]; rfl
  · rw [p3x1530 hp g v hM]; rfl
  · rw [p3x1531 hp g v hM]; rfl
  · rw [p3x1532 hp g v hM]; rfl
  · rw [p3x1533 hp g v hM]; rfl
  · rw [p3x1534 hp g v hM]; rfl
  · rw [p3x1535 hp g v hM]; rfl
  · rw [p3x1536 hp g v hM]; rfl
  · rw [p3x1537 hp g v hM]; rfl
  · rw [p3x1538 hp g v hM]; rfl
  · rw [p3x1539 hp g v hM]; rfl
  · rw [p3x1540 hp g v hM]; rfl
  · rw [p3x1541 hp g v hM]; rfl
  · rw [p3x1542 hp g v hM]; rfl
  · rw [p3x1543 hp g v hM]; rfl
  · rw [p3x1544 hp g v hM]; rfl
  · rw [p3x1545 hp g v hM]; rfl
  · rw [p3x1546 hp g v hM]; rfl
  · rw [p3x1547 hp g v hM]; rfl
  · rw [p3x1548 hp g v hM]; rfl
  · rw [p3x1549 hp g v hM]; rfl
  · rw [p3x1550 hp g v hM]; rfl
  · rw [p3x1551 hp g v hM]; rfl
  · rw [p3x1552 hp g v hM]; rfl
  · rw [p3x1553 hp g v hM]; rfl
  · rw [p3x1554 hp g v hM]; rfl
  · rw [p3x1555 hp g v hM]; rfl
  · rw [p3x1556 hp g v hM]; rfl
  · rw [p3x1557 hp g v hM]; rfl
  · rw [p3x1558 hp g v hM]; rfl
  · rw [p3x1559 hp g v hM]; rfl
  · rw [p3x1560 hp g v hM]; rfl
  · rw [p3x1561 hp g v hM]; rfl
  · rw [p3x1562 hp g v hM]; rfl
  · rw [p3x1563 hp g v hM]; rfl
  · rw [p3x1564 hp g v hM]; rfl
  · rw [p3x1565 hp g v hM]; rfl
  · rw [p3x1566 hp g v hM]; rfl
  · rw [p3x1567 hp g v hM]; rfl
  · rw [p3x1568 hp g v hM]; rfl
  · rw [p3x1569 hp g v hM]; rfl
  · rw [p3x1570 hp g v hM]; rfl
  · rw [p3x1571 hp g v hM]; rfl
  · rw [p3x1572 hp g v hM]; rfl
  · rw [p3x1573 hp g v hM]; rfl
  · rw [p3x1574 hp g v hM]; rfl
  · rw [p3x1575 hp g v hM]; rfl
  · rw [p3x1576 hp g v hM]; rfl
  · rw [p3x1577 hp g v hM]; rfl
  · rw [p3x1578 hp g v hM]; rfl
  · rw [p3x1579 hp g v hM]; rfl
  · rw [p3x1580 hp g v hM]; rfl
  · rw [p3x1581 hp g v hM]; rfl
  · rw [p3x1582 hp g v hM]; rfl
  · rw [p3x1583 hp g v hM]; rfl
  · rw [p3x1584 hp g v hM]; rfl
  · rw [p3x1585 hp g v hM]; rfl
  · rw [p3x1586 hp g v hM]; rfl
  · rw [p3x1587 hp g v hM]; rfl
  · rw [p3x1588 hp g v hM]; rfl
  · rw [p3x1589 hp g v hM]; rfl
  · rw [p3x1590 hp g v hM]; rfl
  · rw [p3x1591 hp g v hM]; rfl
  · rw [p3x1592 hp g v hM]; rfl
  · rw [p3x1593 hp g v hM]; rfl
  · rw [p3x1594 hp g v hM]; rfl
  · rw [p3x1595 hp g v hM]; rfl
  · rw [p3x1596 hp g v hM]; rfl
  · rw [p3x1597 hp g v hM]; rfl
  · rw [p3x1598 hp g v hM]; rfl
  · rw [p3x1599 hp g v hM]; rfl
  · rw [p3x1600 hp g v hM]; rfl
  · rw [p3x1601 hp g v hM]; rfl
  · rw [p3x1602 hp g v hM]; rfl
  · rw [p3x1603 hp g v hM]; rfl
  · rw [p3x1604 hp g v hM]; rfl
  · rw [p3x5128 hp g v hM]; rfl
  · rw [p3x5131 hp g v hM]; rfl
  · rw [p3x5134 hp g v hM]; rfl
  · rw [p3x5137 hp g v hM]; rfl
  · rw [p3x5140 hp g v hM]; rfl
  · rw [p3x5143 hp g v hM]; rfl
  · rw [p3x5146 hp g v hM]; rfl
  · rw [p3x5149 hp g v hM]; rfl
  · rw [p3x5152 hp g v hM]; rfl
  · rw [p3x5155 hp g v hM]; rfl
  · rw [p3x5158 hp g v hM]; rfl
  · rw [p3x5161 hp g v hM]; rfl
  · rw [p3x5164 hp g v hM]; rfl
  · rw [p3x5167 hp g v hM]; rfl
  · rw [p3x5170 hp g v hM]; rfl
  · rw [p3x5173 hp g v hM]; rfl
  · rfl
  · rw [vP3_7257, hl]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The plain round's row sum** (`vPE 7257`): the previous sum times the factor plus the
round's exponentials. -/
theorem pe_plain {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M l fa : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) (hl : vPA p L g v 7257 = .float .f32 l)
    (hf : vPA p L g v 1492 = .float .f32 fa) :
    vPE p L g v 7257 = .float .f32 (sumPE (xPB p v M) (l * fa)) := by
  rw [vPE_eq, ← pe_closed (xPB p v M) l fa (vP3 p L g v), pcsPE_run]
  exact runV_congr itemsPE 7466 trkPP _ _ okPE (agreePE hp g v hM hl hf) 7257 domPE7257

theorem pe_plain_one {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    {M l : ℝ} (hM : vPA p L g v 5514 = .float .f32 M) (hl : vPA p L g v 7257 = .float .f32 l)
    (hf : vPA p L g v 1492 = .bits 32 (BitVec.ofNat 64 1065353216)) :
    vPE p L g v 7257 = .float .f32 (sumPE (xPB p v M) (l * 1)) := by
  rw [vPE_eq, ← pe_closed_one (xPB p v M) l (vP3 p L g v), pcsPE_run]
  exact runV_congr itemsPE 7466 trkPP _ _ okPE (agreePE hp g v hM hl hf) 7257 domPE7257

theorem vPA_eq (p : Params) (L : Launch) (g : Nat) (v : V) :
    vPA p L g v = chainV (inP p L g v) pcsPA := rfl

theorem pa_keep_7257 (W : ℕ → Value) : chainV W pcsPA 7257 = W 7257 := by
  kernel_rfl

theorem vPA_7257 (p : Params) (L : Launch) (g : Nat) (v : V) : vPA p L g v 7257 = v.l := by
  rw [vPA_eq, pa_keep_7257]
  rfl

/-- **The plain round in real form** (from the previous maximum `m` and sum `l`, both finite):
with `σ` the exponent scale, `M` the scores' maximum and the lazy test `keep`, the round ends with
maximum `M'` (`m` if kept, else `M`), the factor (the bits of one if kept, else
`2 ^ (σ (m - M))`), and the row sum `l · f + Σ 2 ^ (σ S_i - σ M')`. -/
theorem plain_round {p : Params} {L : Launch} {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : V)
    {m l : ℝ} (hm : v.m = .float .f32 m) (hl : v.l = .float .f32 l) :
    endM p L g .plain v = .float .f32
      (if -8 ≤ abiFloat p.scaleLog2Bits * (m - maxPA v m) then m else maxPA v m) ∧
    vPA p L g v 1492 =
      (if -8 ≤ abiFloat p.scaleLog2Bits * (m - maxPA v m) then
        .bits 32 (BitVec.ofNat 64 1065353216)
      else .float .f32 (Real.rpow 2 (abiFloat p.scaleLog2Bits * (m - maxPA v m)))) ∧
    endL p L g .plain v = .float .f32 (sumPE
      (xPB p v (if -8 ≤ abiFloat p.scaleLog2Bits * (m - maxPA v m) then m else maxPA v m))
      (l * (if -8 ≤ abiFloat p.scaleLog2Bits * (m - maxPA v m) then 1
        else Real.rpow 2 (abiFloat p.scaleLog2Bits * (m - maxPA v m))))) := by
  have hσ : Assumption.readEReal .f32 (inP p L g v 7133) =
      some (.ok (abiFloat p.scaleLog2Bits : EReal)) := (scale_read hp).1
  obtain ⟨-, h7256, h5514, h1492⟩ := pa_closed p L g v hm hσ
  have hl' : vPA p L g v 7257 = .float .f32 l := by rw [vPA_7257, hl]
  refine ⟨h7256, h1492, ?_⟩
  show vPE p L g v 7257 = _
  by_cases hk : -8 ≤ abiFloat p.scaleLog2Bits * (m - maxPA v m)
  · simp only [hk, ↓reduceIte] at h1492 h5514
    simp only [hk, ↓reduceIte]
    exact pe_plain_one hp g v h5514 hl' h1492
  · simp only [hk, ↓reduceIte] at h1492 h5514
    simp only [hk, ↓reduceIte]
    exact pe_plain hp g v h5514 hl' h1492

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # The softmax math layer: Bias round (closed forms) -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX

/-- **The first round's masked elements, by key**: element `n` keeps its product iff key
`t.key 0 n` is below the row's key count (a valid row of a CTA with tile `t`, after the scan). -/
theorem xF_key {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) {t : Iface.Tile}
    {v : V} (hT : Thread.tileMap p L (Iface.cta L g) = some t) (hw : Iface.warp L g < 8)
    (hv : TraceSoft.PostWords p L g t v.ctl)
    (hval : t.Valid p (Iface.softStage L g) (Iface.row L g)) (ι : ℝ) {n : Nat} (hn : n < 128) :
    xF p L g v ι n = if t.key 0 n < p.keyCount t.batch (t.rowOf (Iface.softStage L g)
      (Iface.row L g)) then feF v ι n else ⊥ := by
  rw [xF_mre p L g v ι hn]
  exact TraceSoft.first_mask hp hT hw hv hval hn _

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # Round constancy of the softmax data machine -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-- The data fields a round's values are read from. -/
@[expose] def DataEq (v v' : Softmax.V) : Prop :=
  v'.m = v.m ∧ v'.l = v.l ∧ v'.sv = v.sv ∧ v'.bk = v.bk ∧ v'.br = v.br

/-- A site that does not change the data fields (no load, Bias read or round end). -/
@[expose] def Quiet (s : Softmax.Site) : Prop :=
  (∀ r, s ≠ .pwend r) ∧ (∀ r c, s ≠ .sld r c) ∧ (∀ b c, s ≠ .bld b c)

theorem DataEq.trans {a b c : Softmax.V} (h1 : DataEq a b) (h2 : DataEq b c) :
    DataEq a c := by
  obtain ⟨h1, h2', h3, h4, h5⟩ := h1
  obtain ⟨k1, k2, k3, k4, k5⟩ := h2
  exact ⟨k1.trans h1, k2.trans h2', k3.trans h3, k4.trans h4, k5.trans h5⟩

/-- A step of the data machine out of a quiet site keeps the data fields. -/
theorem quiet_step {p : Params} {L : Launch} {g : Nat} {dd dd' : Softmax.D} {e : Event}
    (hn : Softmax.Data.succ p L g dd e = some (some dd')) (hq : Quiet dd.site) :
    DataEq dd.v dd'.v := by
  obtain ⟨h1, h2, h3⟩ := succ_data hn
  obtain ⟨q1, q2, q3⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases h1 with ⟨a, -⟩ | ⟨r, hr, -⟩
    · exact a
    · exact absurd hr (q1 r)
  · rcases h1 with ⟨-, a⟩ | ⟨r, hr, -⟩
    · exact a
    · exact absurd hr (q1 r)
  · rcases h2 with a | ⟨r, c, hr⟩
    · exact a
    · exact absurd hr (q2 r c)
  · rcases h3 with ⟨a, -⟩ | ⟨b, c, hr⟩
    · exact a
    · exact absurd hr (q3 b c)
  · rcases h3 with ⟨-, a⟩ | ⟨b, c, hr⟩
    · exact a
    · exact absurd hr (q3 b c)

/-- **Round constancy**: along followed softmax data states whose sites are quiet, the data
fields do not change. -/
theorem data_const {p : Params} {L : Launch} {X : Execution} {g k : Nat} {dd : Softmax.D}
    (hdd : Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩))) :
    ∀ n (dd' : Softmax.D),
      (∀ j < n, ∃ dj : Softmax.D, Frame.stateAt (Thread.code p L) X g (k + j) =
        some (some (.inr ⟨.softmax, dj⟩)) ∧ Quiet dj.site) →
      Frame.stateAt (Thread.code p L) X g (k + n) = some (some (.inr ⟨.softmax, dd'⟩)) →
      DataEq dd.v dd'.v := by
  intro n
  induction n with
  | zero =>
    intro dd' _ h
    rw [Nat.add_zero, hdd] at h
    have := Option.some.inj (Option.some.inj h)
    simp only [Sum.inr.injEq] at this
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp this).2
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro dd' hq h
    obtain ⟨dn, hdn, hqn⟩ := hq n (by omega)
    have h1 := ih dn (fun j hj => hq j (by omega)) hdn
    refine h1.trans ?_
    by_cases hl : k + n < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k + n]? = some e :=
        ⟨_, List.getElem?_eq_getElem hl⟩
      rw [show k + (n + 1) = k + n + 1 by omega, Frame.stateAt_succ he, hdn,
        Option.bind_some] at h
      have h2 := (Thread.br_next_inr (R := Thread.role p L)).mp h
      change (Softmax.Data.succ p L g dn e).map _ = _ at h2
      rcases h3 : Softmax.Data.succ p L g dn e with _ | _ | dn' <;> rw [h3] at h2 <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
          Sum.inr.injEq] at h2
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      exact quiet_step h3 hqn
    · rw [Frame.stateAt_of_le (by omega), ← Frame.stateAt_of_le (show (X.tr g).length ≤ k + n
        by omega), hdn] at h
      have := Option.some.inj (Option.some.inj h)
      simp only [Sum.inr.injEq] at this
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp this).2
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! # The cross-round invariant and the statistics stores -/


/-! # The running maximum and sum after the first round (scratch A2)

After the first round's closing poll, every followed softmax data state holds a running maximum
`erealValue` of a non-`⊤` extended real and an FP32 running sum (`MInv`), given that the round
ends keep that form (`EndOk`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-- The running maximum and sum words of a round's values. -/
@[expose] def MInvML (m l : Value) : Prop :=
  (∃ x : EReal, x ≠ ⊤ ∧ m = Assumption.erealValue .f32 x) ∧
    ∃ y : ℝ, 0 ≤ y ∧ l = .float .f32 y

/-- The sites after the first round's closing poll. -/
@[expose] def PF : Softmax.Site → Prop
  | .ws r | .sld r _ | .narr r | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r
  | .pwend r => r ≠ .first
  | .sldw _ | .stat _ | .fin _ | .finarr => True
  | .wb b | .bld b _ | .fence b | .bsync b | .barr b => b = true
  | .word k | .down k | .up k _ | .total k => k = .second ∨ k = .loop2
  | .vote l | .pre l | .tiles l | .wend l | .barEnd l | .exit l => l = true
  | _ => False

/-- **The rounds after the first are entered only from the first round's closing poll.** -/
theorem pf_entry {p : Params} {L : Launch} {g : Nat} {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : ¬ PF d.site)
    (h' : PF d'.site) : d.site = .pwend .first := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [PF, not_true_eq_false, not_false_eq_true, ne_eq, not_not]
    at h <;> (try subst h) <;> (try rfl)
  all_goals
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext] at hn
  all_goals (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
    Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;> simp_all [PF, Softmax.loopOf]

/-- A closing poll keeps its site (a failed poll) or ends the round with `endM`/`endL`. -/
theorem pwend_succ {p : Params} {L : Launch} {g : Nat} {r : Softmax.Rd} {v : Softmax.V}
    {kk : Fin 4} {acc : List Value} {e : Event} {dd' : Softmax.D}
    (hn : Softmax.Data.succ p L g ⟨.pwend r, v, kk, acc⟩ e = some (some dd')) :
    dd'.site = .pwend r ∨
      (dd'.v.m = Softmax.Data.endM p L g r v ∧ dd'.v.l = Softmax.Data.endL p L g r v) := by
  unfold Softmax.Data.succ at hn
  simp only [Softmax.Data.dataTag] at hn
  repeat' split at hn
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl rfl

/-- **The round ends keep the running maximum and sum in form**: the first round's from any
values, the later rounds' from values in form. -/
@[expose] def EndOk (p : Params) (L : Launch) (g : Nat) : Prop :=
  (∀ v, MInvML (Softmax.Data.endM p L g .first v) (Softmax.Data.endL p L g .first v)) ∧
  ∀ r v, r ≠ .first → MInvML v.m v.l →
    MInvML (Softmax.Data.endM p L g r v) (Softmax.Data.endL p L g r v)

variable {p : Params} {L : Launch} {X : Execution}

/-- **After the first round the running maximum and sum are in form** (`MInvML`) at every
followed softmax data state. -/
theorem minv_along {g : Nat} (hend : EndOk p L g) :
    ∀ k (dd : Softmax.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      PF dd.site → MInvML dd.v.m dd.v.l := by
  refine Thread.lift (R := Thread.role p L) (i := .softmax)
    (fun dd _ => PF dd.site → MInvML dd.v.m dd.v.l) ?_ ?_
  · intro _ _ _ _ _ _ hP
    exact absurd hP (by simp [PF])
  · intro k d e d' _ hP _ hn hP'
    change Softmax.Data.succ p L g d e = some (some d') at hn
    by_cases hd : PF d.site
    · have hI := hP hd
      rcases (succ_data hn).1 with ⟨h1, h2⟩ | ⟨r, hr, h1, h2⟩
      · rw [h1, h2]; exact hI
      · rw [h1, h2]
        rw [hr] at hd
        exact hend.2 r d.v hd hI
    · have hc := (Softmax.Data.erases p L g).next hn
      have hs := pf_entry hc hd hP'
      obtain ⟨site, v, kk, acc⟩ := d
      change site = _ at hs
      subst hs
      rcases pwend_succ hn with h | ⟨h1, h2⟩
      · rw [h] at hP'; exact absurd hP' (by simp [PF])
      · rw [h1, h2]; exact hend.1 v

theorem erealValue_coeR (x : ℝ) : Assumption.erealValue .f32 (x : EReal) = .float .f32 x := by
  unfold Assumption.erealValue
  rw [ite_eq_right (EReal.coe_ne_top x), ite_eq_right (EReal.coe_ne_bot x)]
  rfl

theorem minv_float {y : ℝ} {l : Value} (hl : ∃ z : ℝ, 0 ≤ z ∧ l = .float .f32 z) :
    MInvML (.float .f32 y) l :=
  ⟨⟨y, EReal.coe_ne_top y, (erealValue_coeR y).symm⟩, hl⟩

theorem pw_nonneg (z : EReal) : 0 ≤ Softmax.Data.pw z := by
  unfold Softmax.Data.pw
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (by norm_num) _

/-- **The plain round's end is in form** (both a finite and a `-∞` running maximum). -/
theorem endOk_plain {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hv : MInvML v.m v.l) :
    MInvML (Softmax.Data.endM p L g .plain v) (Softmax.Data.endL p L g .plain v) := by
  obtain ⟨⟨x, hxt, hx⟩, l, hl0, hl⟩ := hv
  induction x using EReal.rec with
  | top => exact absurd rfl hxt
  | coe x =>
    rw [erealValue_coeR] at hx
    obtain ⟨h1, -, h3⟩ := Softmax.Data.plain_round hp g v hx hl
    rw [h1, h3]
    refine minv_float ⟨_, ?_, rfl⟩
    rw [Softmax.Data.sumPE_eq]
    refine add_nonneg (mul_nonneg hl0 ?_)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by norm_num) _)
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (by norm_num) _
  | bot =>
    rw [SoftOps.erealValue_botP] at hx
    obtain ⟨-, h7256, h5514, h1492⟩ :=
      Softmax.Data.pa_ninf p L g v hx (Softmax.Data.scale_read hp).1
      (Softmax.Data.scale_read hp).2
    have hl' : Softmax.Data.vPA p L g v 7257 = .float .f32 l := by
      rw [Softmax.Data.vPA_7257, hl]
    have hE := Softmax.Data.pe_plain hp g v h5514 hl' h1492
    refine ⟨⟨(Softmax.Data.maxPA v (v.sv 0 0) : ℝ), EReal.coe_ne_top _, ?_⟩, _, ?_, hE⟩
    · show Softmax.Data.vPA p L g v 7256 = _
      rw [h7256, erealValue_coeR]
    · rw [Softmax.Data.sumPE_eq, mul_zero]
      exact add_nonneg le_rfl
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by norm_num) _)

theorem ba_keep_7257 (s : Nat) (W : Nat → Value) :
    SoftOps.chainV W (Softmax.Data.pcsBA s) 7257 = W 7257 := by
  kernel_rfl

theorem ba_keep_7132 (s : Nat) (W : Nat → Value) :
    SoftOps.chainV W (Softmax.Data.pcsBA s) 7132 = W 7132 := by
  kernel_rfl

theorem vBA_7257 (p : Params) (L : Launch) (g : Nat) (v : Softmax.V) :
    Softmax.Data.vBA p L g v 7257 = v.l := by
  show SoftOps.chainV _ _ 7257 = _
  rw [ba_keep_7257]
  simp [Softmax.Data.inB]

theorem vBA_7132 (p : Params) (L : Launch) (g : Nat) (v : Softmax.V) :
    Softmax.Data.vBA p L g v 7132 = Softmax.w32 (Softmax.paramW p.scaleLog2Bits) := by
  show SoftOps.chainV _ _ 7132 = _
  rw [ba_keep_7132]
  simp [Softmax.Data.inB]

theorem x_ne_top {σ : ℝ} (hσ : 0 < σ) {x : EReal} (hx : x ≠ ⊤) (c : ℝ) :
    (σ : EReal) * (x + -((c : ℝ) : EReal)) ≠ ⊤ := by
  induction x using EReal.rec with
  | top => exact absurd rfl hx
  | bot =>
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hσ]
    simp
  | coe y =>
    rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul]
    exact EReal.coe_ne_top _

set_option maxRecDepth 100000 in
/-- **The Bias round's end is in form.** -/
theorem endOk_bias {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hv : MInvML v.m v.l) :
    MInvML (Softmax.Data.endM p L g .bias v) (Softmax.Data.endL p L g .bias v) := by
  obtain ⟨⟨x, hxt, hx⟩, l, hl0, hl⟩ := hv
  obtain ⟨hib, hib0⟩ := Softmax.Data.invScale_pair hp
  obtain ⟨hσ, hσ0⟩ := Softmax.Data.scale_word hp
  have hib' : SoftOps.pairRead (Softmax.Data.inB p L g v 7896) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
        EReal))) := by
    simp only [Softmax.Data.inB]; exact hib
  have hσ' : Assumption.readEReal .f32 (Softmax.Data.inB p L g v 7132) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
    simp only [Softmax.Data.inB]; exact hσ
  obtain ⟨-, h7256, h1362⟩ := Softmax.Data.ba_closed p L g v hx hxt hib' hib0 hσ' hσ0
  have ha := Softmax.Data.ba_a p L g v hx hxt hib' hib0 hσ' hσ0
  have hMt := Softmax.Data.maxBA_ne_top v hxt hib0
  have hXt := x_ne_top hσ0 hxt (Softmax.Data.gBA (Softmax.Data.maxBA v x
    (abiFloat p.invScaleBits)))
  have hσ2 : SoftOps.pairRead (joinValue (Softmax.Data.inBB p L g v 7132)
      (Softmax.Data.inBB p L g v 7132)) = some (.ok (((abiFloat p.scaleLog2Bits : ℝ) :
        EReal), ((abiFloat p.scaleLog2Bits : ℝ) : EReal))) := by
    rw [Softmax.Data.inBB_of (r := 7132) (by decide) (by decide), vBA_7132]
    exact Softmax.Data.scale_pair hp
  refine ⟨?_, ?_⟩
  · show ∃ x, x ≠ ⊤ ∧ Softmax.Data.vBA p L g v 7256 = _
    rw [h7256]
    split_ifs
    · exact ⟨x, hxt, rfl⟩
    · exact ⟨_, hMt, rfl⟩
  · have hlf : ∃ lf : ℝ, 0 ≤ lf ∧ SoftOps.mulE (Softmax.Data.vBA p L g v 7257)
        (Softmax.Data.vBA p L g v 1362) = .ok (.float .f32 lf) := by
      rw [vBA_7257, hl, h1362]
      split_ifs
      · exact ⟨_, by rw [mul_one]; exact hl0, SoftOps.mulE_fone l⟩
      · rw [Softmax.Data.ex2E_pw hXt, SoftOps.okVal_ok]
        exact ⟨_, mul_nonneg hl0 (pw_nonneg _), SoftOps.mulE_ff _ _⟩
    obtain ⟨lf, hlf0, hlf⟩ := hlf
    have hS : ∀ ibr σ a, 0 ≤ lf + Softmax.Data.sumB v ibr σ a := fun ibr σ a =>
      add_nonneg hlf0 (Finset.sum_nonneg fun i _ => add_nonneg (pw_nonneg _) (pw_nonneg _))
    show ∃ y : ℝ, 0 ≤ y ∧ Softmax.Data.vBE p L g v 7257 = _
    cases hb : Softmax.Data.bPath p L g v
    · rw [← Softmax.Data.vB3h_7257 p L g v hb, ← Softmax.Data.vB3h_1362 p L g v hb] at hlf
      exact ⟨_, hS _ _ _, Softmax.Data.bEh p L g v hb hib' hib0 hσ0 hσ2 ha hlf⟩
    · rw [← Softmax.Data.vB3s_7257 p L g v hb, ← Softmax.Data.vB3s_1362 p L g v hb] at hlf
      exact ⟨_, hS _ _ _, Softmax.Data.bEs p L g v hb hib' hib0 hσ0 hσ2 ha hlf⟩

/-- **The round ends are in form** (`EndOk`), given the first round's closed forms (fork F4:
`fa_max` with `maxTR_ne_top`, `fE`). -/
theorem endOk_of {m0 : Mem0} (hp : Pre p L m0) (g : Nat)
    (hFA : ∀ v, ∃ x : EReal, x ≠ ⊤ ∧
      Softmax.Data.vFA p L g v 7256 = Assumption.erealValue .f32 x)
    (hFE : ∀ v, ∃ y : ℝ, 0 ≤ y ∧ Softmax.Data.vFE p L g v 7257 = .float .f32 y) :
    EndOk p L g := by
  refine ⟨fun v => ⟨hFA v, hFE v⟩, fun r v hr hv => ?_⟩
  cases r with
  | first => exact absurd rfl hr
  | bias => exact endOk_bias hp g v hv
  | plain => exact endOk_plain hp g v hv

/-- **The round ends are in form** (`EndOk`) for every lane. -/
theorem endOk {m0 : Mem0} (hp : Pre p L m0) (g : Nat) : EndOk p L g :=
  endOk_of hp g
    (fun v => ⟨_, Softmax.Data.maxTR_ne_top _ fun n _ =>
      Softmax.Data.xF_ne_top p L g v (Softmax.Data.invScale_pair hp).2 n,
      Softmax.Data.fa_max hp g v⟩)
    (fun v => ⟨_, Finset.sum_nonneg fun _ _ => pw_nonneg _, Softmax.Data.fE hp g v⟩)

/-- **After the first round the running maximum and sum are in form**, unconditionally. -/
theorem minv {m0 : Mem0} (hp : Pre p L m0) {X : Execution} {g : Nat} :
    ∀ k (dd : Softmax.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      PF dd.site → MInvML dd.v.m dd.v.l :=
  minv_along (endOk hp g)

/-- The bit pattern of `1.0`, the factor word of a round that keeps its maximum. -/
abbrev oneW : Value := .bits 32 (BitVec.ofNat 64 1065353216)

/-- A factor word: the bits of one or an FP32 number. -/
@[expose] def ScaleW (w : Value) : Prop := w = oneW ∨ ∃ y : ℝ, w = .float .f32 y

set_option maxRecDepth 100000 in
/-- **The Bias round's factor word** (`%r1362`). -/
theorem factorB_form {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hv : MInvML v.m v.l) : ScaleW (Softmax.Data.vBA p L g v 1362) := by
  obtain ⟨⟨x, hxt, hx⟩, -⟩ := hv
  obtain ⟨hib, hib0⟩ := Softmax.Data.invScale_pair hp
  obtain ⟨hσ, hσ0⟩ := Softmax.Data.scale_word hp
  have hib' : SoftOps.pairRead (Softmax.Data.inB p L g v 7896) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
        EReal))) := by
    simp only [Softmax.Data.inB]; exact hib
  have hσ' : Assumption.readEReal .f32 (Softmax.Data.inB p L g v 7132) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
    simp only [Softmax.Data.inB]; exact hσ
  obtain ⟨-, -, h1362⟩ := Softmax.Data.ba_closed p L g v hx hxt hib' hib0 hσ' hσ0
  have hXt := x_ne_top hσ0 hxt (Softmax.Data.gBA (Softmax.Data.maxBA v x
    (abiFloat p.invScaleBits)))
  rw [h1362]
  split_ifs
  · exact .inl rfl
  · rw [Softmax.Data.ex2E_pw hXt, SoftOps.okVal_ok]
    exact .inr ⟨_, rfl⟩

/-- **The plain round's factor word** (`%r1492`). -/
theorem factorP_form {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hv : MInvML v.m v.l) : ScaleW (Softmax.Data.vPA p L g v 1492) := by
  obtain ⟨⟨x, hxt, hx⟩, l, -, hl⟩ := hv
  induction x using EReal.rec with
  | top => exact absurd rfl hxt
  | coe x =>
    rw [erealValue_coeR] at hx
    obtain ⟨-, h2, -⟩ := Softmax.Data.plain_round hp g v hx hl
    rw [h2]
    split_ifs
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  | bot =>
    rw [SoftOps.erealValue_botP] at hx
    obtain ⟨-, -, -, h1492⟩ :=
      Softmax.Data.pa_ninf p L g v hx (Softmax.Data.scale_read hp).1
      (Softmax.Data.scale_read hp).2
    exact .inr ⟨_, h1492⟩

theorem erealValue_bytes {x : EReal} (hx : x ≠ ⊤) :
    (Assumption.erealValue .f32 x).bytes = 4 := by
  induction x using EReal.rec with
  | top => exact absurd rfl hx
  | coe y => rw [erealValue_coeR]; rfl
  | bot => rw [SoftOps.erealValue_botP]; rfl

/-- **The bytes of a softmax lane's statistics stores**: a round's factor word (the bits of one
or an FP32 number) at `stat`, the FP32 row sum at `fin 0`, the row maximum (`erealValue` of a
non-`⊤` number) at `fin 1`. -/
theorem stat_bytes {m0 : Mem0} (hp : Pre p L m0) (hX : Consistent L kernel Assumptions.all m0 X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) {g : Nat} (hg : g < L.threads)
    (hw : Iface.IsSoft L g) {k : Nat} {e : Event} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some e) (hk : e.kind = .wr a bs) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩))) :
    (∃ pl, d.site = .stat pl ∧ ∃ w, ScaleW w ∧ bs = w.toBytes) ∨
      (d.site = .fin 0 ∧ ∃ y : ℝ, 0 ≤ y ∧ bs = (Value.float .f32 y).toBytes) ∨
      (d.site = .fin 1 ∧ ∃ x : EReal, x ≠ ⊤ ∧ bs = (Assumption.erealValue .f32 x).toBytes) := by
  obtain ⟨hsite, dd, hdd, her, v', hv', hbs⟩ := wr_bytes hp hX hl hbw hg hw he hk hσ
  have hsd : dd.site = d.site := by rw [← her]; rfl
  have hkl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hPF : PF dd.site := by
    rw [hsd]; rcases hsite with ⟨pl, h⟩ | ⟨j, h⟩ <;> rw [h] <;> trivial
  have hI := minv hp k dd hkl hdd hPF
  have hst : ∀ w : Value, w.bytes = 4 → storeValue 32 w = .ok v' → v' = w := by
    intro w hw4 h
    rw [storeValue_of_bytes (by rw [hw4])] at h
    exact (Except.ok.inj h).symm
  rcases hsite with ⟨pl, hs⟩ | ⟨j, hs⟩
  · refine .inl ⟨pl, hs, ?_⟩
    rw [hs] at hv'
    cases pl
    · have hf := factorB_form hp g dd.v hI
      change storeValue 32 (Softmax.Data.vBA p L g dd.v 1362) = _ at hv'
      have h4 : (Softmax.Data.vBA p L g dd.v 1362).bytes = 4 := by
        rcases hf with h | ⟨y, h⟩ <;> rw [h] <;> rfl
      exact ⟨_, hf, by rw [hbs, hst _ h4 hv']⟩
    · have hf := factorP_form hp g dd.v hI
      change storeValue 32 (Softmax.Data.vPA p L g dd.v 1492) = _ at hv'
      have h4 : (Softmax.Data.vPA p L g dd.v 1492).bytes = 4 := by
        rcases hf with h | ⟨y, h⟩ <;> rw [h] <;> rfl
      exact ⟨_, hf, by rw [hbs, hst _ h4 hv']⟩
  · obtain ⟨⟨x, hxt, hx⟩, l, hl0, hl'⟩ := hI
    rw [hs] at hv'
    fin_cases j
    · refine .inr (.inl ⟨hs, l, hl0, ?_⟩)
      change storeValue 32 (if (7257 : Nat) = 7257 then dd.v.l else dd.v.m) = _ at hv'
      simp only [↓reduceIte, hl'] at hv'
      rw [hbs, hst _ rfl hv']
    · refine .inr (.inr ⟨hs, x, hxt, ?_⟩)
      change storeValue 32 (if (7256 : Nat) = 7257 then dd.v.l else dd.v.m) = _ at hv'
      simp only [show (7256 : Nat) ≠ 7257 by decide, ↓reduceIte, hx] at hv'
      rw [hbs, hst _ (erealValue_bytes hxt) hv']

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! ## The statistics stores of a lane are unique per barrier count -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L} {g : Nat}
  {t : Iface.Tile}

theorem ctl_next {k : Nat} {e : Event} {d d' : Softmax.Control.D}
    (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hn : Softmax.Control.succ p L g d e = some (some d')) :
    Frame.stateAt (Thread.ctl p L) X g (k + 1) = some (some (.inr ⟨.softmax, d'⟩)) := by
  have he' : (X.tr g)[k]? = some e := he
  rw [Frame.stateAt_succ he', hσ, Option.bind_some]
  exact (Thread.br_next_inr (R := Thread.roleCtl p L)).mpr (by
    change (Softmax.Control.succ p L g d e).map _ = _; rw [hn]; rfl)

theorem bars_mono {k k' id : Nat} (h : k ≤ k') :
    Iface.bars X g k id ≤ Iface.bars X g k' id := by
  unfold Iface.bars Iface.pre
  exact (List.take_sublist_take_left h).countP_le

theorem succ_go {d : Softmax.Control.D} {e : Event} :
    (d.site = .stat false → Softmax.Control.succ p L g d e =
      some (some (Softmax.Control.D.mk' (.narr .bias) d.v))) ∧
    (d.site = .stat true → Softmax.Control.succ p L g d e =
      some (some (Softmax.Control.D.mk' (.narr .plain) d.v))) ∧
    (d.site = .fin 0 → Softmax.Control.succ p L g d e =
      some (some (Softmax.Control.D.mk' (.fin 1) d.v))) ∧
    (d.site = .fin 1 → Softmax.Control.succ p L g d e =
      some (some (Softmax.Control.D.mk' .finarr d.v))) := by
  rcases d with ⟨site, v, k, acc⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only at h <;> subst h <;>
    rfl


/-- The event at a statistics-barrier site (`narr`, `finarr`) is the barrier: one more arrival. -/
theorem bar_after (c : SoftLane p L m X S g t) {k : Nat} {e : Event} {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hs : (∃ r, d.site = .narr r) ∨ d.site = .finarr) (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    nBars X L g (k + 1) = nBars X L g k + 1 ∧ ∀ a bs, e.kind ≠ .wr a bs := by
  obtain ⟨hE, -⟩ := ev_at c.hp c.hX c.hg he hub hσ
  have hk : e.kind = .bar (Softmax.nbW L g).toNat (some 64) .arrive := by
    rcases hs with ⟨r, hr⟩ | hr <;>
      simpa only [Softmax.Control.Ev, hr] using hE
  rw [nbW_eq c.hw] at hk
  refine ⟨?_, fun a bs h => by rw [hk] at h; cases h⟩
  unfold nBars Iface.bars Iface.pre
  rw [Thread.countP_succ he]
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  simp [Execution.isBarId, Iface.softStage]

theorem get_succ {k k' : Nat} {e' : Event} (he' : X.get (g, k') = some e') (h : k < k') :
    ∃ e, X.get (g, k) = some e := by
  have hl := (List.getElem?_eq_some_iff.mp (show (X.tr g)[k']? = some e' from he')).1
  exact ⟨(X.tr g)[k]'(by omega),
    show (X.tr g)[k]? = some _ from List.getElem?_eq_getElem (by omega)⟩

theorem wr_noBar {k : Nat} {e : Event} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some e)
    (hk : e.kind = .wr a bs) : nBars X L g (k + 1) = nBars X L g k :=
  bars_succ he (fun _ _ _ h => by rw [hk] at h; cases h)


theorem state_eq {k : Nat} {d d' : Softmax.Control.D}
    (h1 : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (h2 : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d'⟩))) : d = d' := by
  have h := h1.symm.trans h2
  simpa using h

/-- Two later states after a store at `stat`/`fin 0`, before another word-0 store: the lane passes
a statistics barrier first. -/
theorem word0_lt (c : SoftLane p L m X S g t) {k1 k2 : Nat} {e1 e2 : Event} {a1 a2 : Acc}
    {bs1 bs2 : List Byte} (he1 : X.get (g, k1) = some e1) (hk1 : e1.kind = .wr a1 bs1)
    (hl1 : a1.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 0)
    (he2 : X.get (g, k2) = some e2) (hk2 : e2.kind = .wr a2 bs2)
    (hl2 : a2.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 0)
    (hlt : k1 < k2) : nBars X L g k1 < nBars X L g k2 := by
  obtain ⟨d1, hσ1, h1⟩ := stat_word0 c he1 hk1 hl1
  obtain ⟨d2, hσ2, h2⟩ := stat_word0 c he2 hk2 hl2
  have h0 := wr_noBar (L := L) he1 hk1
  have hne : ∀ {j} {d : Softmax.Control.D}, j = k2 →
      Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d⟩)) →
      (∃ r, d.site = .narr r) ∨ d.site = .fin 1 ∨ d.site = .finarr → False := by
    intro j d hj hσ hs
    subst hj
    obtain rfl := state_eq hσ2 hσ
    rcases h2 with ⟨pl, hs2, -⟩ | ⟨hs2, -⟩ <;> rw [hs2] at hs <;> simp at hs
  have hbar : ∀ j (d : Softmax.Control.D), j < k2 →
      Frame.stateAt (Thread.ctl p L) X g j = some (some (.inr ⟨.softmax, d⟩)) →
      ((∃ r, d.site = .narr r) ∨ d.site = .finarr) →
      nBars X L g (j + 1) = nBars X L g j + 1 := by
    intro j d hj hσ hs
    obtain ⟨e, he⟩ := get_succ he2 hj
    exact (bar_after c hσ hs he (noub_before c.hX he2 hj he)).1
  rcases h1 with ⟨pl, hs1, -⟩ | ⟨hs1, hn1⟩
  · have hn : Softmax.Control.succ p L g d1 e1 = some (some (Softmax.Control.D.mk'
        (.narr (if pl then .plain else .bias)) d1.v)) := by
      cases pl
      · exact succ_go.1 hs1
      · exact succ_go.2.1 hs1
    have hσ' := ctl_next he1 hσ1 hn
    rcases Nat.lt_or_ge (k1 + 1) k2 with hk | hk
    · have hb := hbar (k1 + 1) _ hk hσ' (.inl ⟨_, rfl⟩)
      have := bars_mono (X := X) (g := g)
        (id := Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
        (show k1 + 1 + 1 ≤ k2 by omega)
      simp only [nBars] at hb h0 ⊢
      omega
    · exact (hne (show k1 + 1 = k2 by omega) hσ' (.inl ⟨_, rfl⟩)).elim
  · have hσ' := ctl_next he1 hσ1 (succ_go.2.2.1 hs1)
    rcases Nat.lt_or_ge (k1 + 1) k2 with hk | hk
    · obtain ⟨e', he'⟩ := get_succ he2 hk
      have hσ'' := ctl_next he' hσ' (succ_go.2.2.2 rfl)
      rcases Nat.lt_or_ge (k1 + 2) k2 with hk2' | hk2'
      · have hb := hbar (k1 + 1 + 1) _ hk2' hσ'' (.inr rfl)
        have m1 := bars_mono (X := X) (g := g)
          (id := Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
          (show k1 ≤ k1 + 1 + 1 by omega)
        have m2 := bars_mono (X := X) (g := g)
          (id := Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
          (show k1 + 1 + 1 + 1 ≤ k2 by omega)
        simp only [nBars] at hb ⊢
        omega
      · exact (hne (show k1 + 1 + 1 = k2 by omega) hσ'' (.inr (.inr rfl))).elim
    · exact (hne (show k1 + 1 = k2 by omega) hσ' (.inr (.inl rfl))).elim


/-- Two word-1 stores of a lane are separated by a statistics barrier. -/
theorem word1_lt (c : SoftLane p L m X S g t) {k1 k2 : Nat} {e1 e2 : Event} {a1 a2 : Acc}
    {bs1 bs2 : List Byte} (he1 : X.get (g, k1) = some e1) (hk1 : e1.kind = .wr a1 bs1)
    (hl1 : a1.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 1)
    (he2 : X.get (g, k2) = some e2) (hk2 : e2.kind = .wr a2 bs2)
    (hl2 : a2.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 1)
    (hlt : k1 < k2) : nBars X L g k1 < nBars X L g k2 := by
  obtain ⟨d1, hσ1, hs1, -⟩ := stat_word1 c he1 hk1 hl1
  obtain ⟨d2, hσ2, hs2, -⟩ := stat_word1 c he2 hk2 hl2
  have h0 := wr_noBar (L := L) he1 hk1
  have hσ' := ctl_next he1 hσ1 (succ_go.2.2.2 hs1)
  rcases Nat.lt_or_ge (k1 + 1) k2 with hk | hk
  · obtain ⟨e, he⟩ := get_succ he2 hk
    have hb := (bar_after c hσ' (.inr rfl) he (noub_before c.hX he2 hk he)).1
    have := bars_mono (X := X) (g := g)
      (id := Iface.statId (Iface.softStage L g) (Iface.warp L g % 4))
        (show k1 + 1 + 1 ≤ k2 by omega)
    simp only [nBars] at hb h0 ⊢
    omega
  · have hk' : k2 = k1 + 1 := by omega
    subst hk'
    obtain rfl := state_eq hσ2 hσ'
    simp at hs2

/-- A word-`n` statistics store of lane `g` after `u` arrivals, with bytes `bs`. -/
@[expose] def WStore (X : Execution) (L : Launch) (g n u : Nat) (bs : List Byte) : Prop :=
  ∃ k pc a, X.get (g, k) = some ⟨pc, .wr a bs⟩ ∧
    a.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) n ∧
    nBars X L g k = u

/-- **The statistics stores are unique per word and arrival count.** -/
theorem wstore_unique (c : SoftLane p L m X S g t) {n u : Nat} (hn : n = 0 ∨ n = 1)
    {bs bs' : List Byte} (h : WStore X L g n u bs) (h' : WStore X L g n u bs') : bs = bs' := by
  obtain ⟨k1, pc1, a1, he1, hl1, hb1⟩ := h
  obtain ⟨k2, pc2, a2, he2, hl2, hb2⟩ := h'
  have key : ∀ {k1 k2 pc1 pc2 a1 a2 bs1 bs2}, X.get (g, k1) = some ⟨pc1, .wr a1 bs1⟩ →
      a1.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) n →
      X.get (g, k2) = some ⟨pc2, .wr a2 bs2⟩ →
      a2.loc = Iface.statLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) n →
      k1 < k2 → nBars X L g k1 < nBars X L g k2 := by
    intro k1 k2 pc1 pc2 a1 a2 bs1 bs2 he1 hl1 he2 hl2 hlt
    rcases hn with rfl | rfl
    · exact word0_lt c he1 rfl hl1 he2 rfl hl2 hlt
    · exact word1_lt c he1 rfl hl1 he2 rfl hl2 hlt
  rcases Nat.lt_trichotomy k1 k2 with hl | rfl | hl
  · have := key he1 hl1 he2 hl2 hl; omega
  · rw [he1] at he2
    simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at he2
    exact he2.2.2
  · have := key he2 hl2 he1 hl1 hl; omega

open Classical in
/-- The real an FP32 store reads as (`dflt` otherwise). -/
@[expose] def readF (bs : List Byte) (dflt : ℝ) : ℝ :=
  if h : ∃ y : ℝ, bs = (Value.float .f32 y).toBytes then h.choose else dflt

theorem f32_inj {x y : ℝ} (h : (Value.float .f32 x).toBytes = (Value.float .f32 y).toBytes) :
    x = y := by
  have := congrArg (·[0]?) h
  simpa [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes] using this

theorem readF_f32 (y dflt : ℝ) : readF (Value.float .f32 y).toBytes dflt = y := by
  have h : ∃ z : ℝ, (Value.float .f32 y).toBytes = (Value.float .f32 z).toBytes := ⟨y, rfl⟩
  unfold readF
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (f32_inj h.choose_spec).symm

theorem one_ne_f32 (y : ℝ) : oneW.toBytes ≠ (Value.float .f32 y).toBytes := by
  intro h
  have := congrArg (·[0]?) h
  simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes] at this

theorem readF_one (dflt : ℝ) : readF oneW.toBytes dflt = dflt := by
  unfold readF
  rw [dite_eq_right_of_eq_false (eq_false (fun ⟨y, h⟩ => one_ne_f32 y h))]

open Classical in
/-- The real stored at word `n` after `u` arrivals (`dflt` if none or not FP32). -/
@[expose] def wordReal (X : Execution) (L : Launch) (g n u : Nat) (dflt : ℝ) : ℝ :=
  if h : ∃ bs, WStore X L g n u bs then readF h.choose dflt else dflt

theorem wordReal_of (c : SoftLane p L m X S g t) {n u : Nat} (hn : n = 0 ∨ n = 1)
    {bs : List Byte} (h : WStore X L g n u bs) (dflt : ℝ) :
    wordReal X L g n u dflt = readF bs dflt := by
  have he : ∃ bs, WStore X L g n u bs := ⟨bs, h⟩
  unfold wordReal
  rw [dite_eq_left_of_eq_true (eq_true he), wstore_unique c hn he.choose_spec h]


/-- A finite running maximum word. -/
@[expose] def FinM (m : Value) : Prop :=
  ∃ x : EReal, x ≠ ⊤ ∧ x ≠ ⊥ ∧ m = Assumption.erealValue .f32 x

/-- **A plain round ends with a finite maximum**, from any running maximum in form. -/
theorem finM_plain {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hv : MInvML v.m v.l) : FinM (Softmax.Data.endM p L g .plain v) := by
  obtain ⟨⟨x, hxt, hx⟩, l, -, hl⟩ := hv
  induction x using EReal.rec with
  | top => exact absurd rfl hxt
  | coe x =>
    rw [erealValue_coeR] at hx
    obtain ⟨h1, -, -⟩ := Softmax.Data.plain_round hp g v hx hl
    rw [h1]
    exact ⟨((if -8 ≤ abiFloat p.scaleLog2Bits * (x - Softmax.Data.maxPA v x) then x
      else Softmax.Data.maxPA v x : ℝ) : EReal), EReal.coe_ne_top _, EReal.coe_ne_bot _,
      (erealValue_coeR _).symm⟩
  | bot =>
    rw [SoftOps.erealValue_botP] at hx
    obtain ⟨-, h7256, -, -⟩ :=
      Softmax.Data.pa_ninf p L g v hx (Softmax.Data.scale_read hp).1
      (Softmax.Data.scale_read hp).2
    refine ⟨_, EReal.coe_ne_top (Softmax.Data.maxPA v (v.sv 0 0)), EReal.coe_ne_bot _, ?_⟩
    show Softmax.Data.vPA p L g v 7256 = _
    rw [h7256, erealValue_coeR]

set_option maxRecDepth 100000 in
/-- **A Bias round keeps a finite maximum finite** (the maximum only grows). -/
theorem finM_bias {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hf : FinM v.m) : FinM (Softmax.Data.endM p L g .bias v) := by
  obtain ⟨x, hxt, hxb, hx⟩ := hf
  obtain ⟨hib, hib0⟩ := Softmax.Data.invScale_pair hp
  obtain ⟨hσ, hσ0⟩ := Softmax.Data.scale_word hp
  have hib' : SoftOps.pairRead (Softmax.Data.inB p L g v 7896) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
        EReal))) := by
    simp only [Softmax.Data.inB]; exact hib
  have hσ' : Assumption.readEReal .f32 (Softmax.Data.inB p L g v 7132) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
    simp only [Softmax.Data.inB]; exact hσ
  obtain ⟨-, h7256, -⟩ := Softmax.Data.ba_closed p L g v hx hxt hib' hib0 hσ' hσ0
  have hMt := Softmax.Data.maxBA_ne_top v hxt hib0
  show FinM (Softmax.Data.vBA p L g v 7256)
  rw [h7256]
  split_ifs
  · exact ⟨x, hxt, hxb, rfl⟩
  · refine ⟨_, hMt, fun h => hxb ?_, rfl⟩
    have := Softmax.Data.le_maxBA v x (abiFloat p.invScaleBits)
    rw [h] at this
    exact le_bot_iff.mp this

/-- **After a round with a finite maximum, every later round ends finite.** -/
theorem finM_end {m0 : Mem0} (hp : Pre p L m0) (g : Nat) {r : Softmax.Rd} (hr : r ≠ .first)
    (v : Softmax.V) (hv : MInvML v.m v.l) (hf : FinM v.m) :
    FinM (Softmax.Data.endM p L g r v) := by
  cases r with
  | first => exact absurd rfl hr
  | bias => exact finM_bias hp g v hf
  | plain => exact finM_plain hp g v hv

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! ## The statistics values of `SoftOpen` -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The row data of a softmax lane**: the factors, row sum and row maximum are the reals its
statistics stores hold (word 0 after `u` arrivals, word 0 and word 1 after `t.n`); the
probabilities and scales are parameters. -/
@[expose] def softD (p : Params) (L : Launch) (X : Execution) (P : Nat → Nat → Nat → ℝ)
    (c : Nat → Nat → ℝ) (h : Nat) : RowData where
  P := P h
  c := c h
  f u := wordReal X L h 0 u 1
  rs := match Thread.tileMap p L (cta L h) with
    | some t => wordReal X L h 0 t.n 0
    | none => 0
  rm := match Thread.tileMap p L (cta L h) with
    | some t => wordReal X L h 1 t.n 0
    | none => 0

/-- The row maximum of a valid row is finite (the row has an attended key). -/
@[expose] def MaxFinite (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {h k pc a bs t} {x : EReal}, h < L.threads → IsSoft L h →
    X.get (h, k) = some ⟨pc, .wr a bs⟩ → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1 →
    Thread.tileMap p L (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
    bs = (Assumption.erealValue .f32 x).toBytes → x ≠ ⊥

private theorem get_wr {h k : Nat} {e : Event} {a : Acc} {bs : List Byte}
    (he : X.get (h, k) = some e) (hk : e.kind = .wr a bs) :
    X.get (h, k) = some ⟨e.pc, .wr a bs⟩ := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  exact he

/-- **`SoftOpen.factor`** for `softD`. -/
theorem softD_factor (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (P : Nat → Nat → Nat → ℝ) (c : Nat → Nat → ℝ) :
    ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
      e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 0 →
      ∀ t, Thread.tileMap p L (cta L h) = some t →
        ∀ u, bars X h k (statId (softStage L h) (Iface.warp L h % 4)) = u → 1 ≤ u → u ≤ t.n →
        (u < t.n → bs = (Value.float .f32 ((softD p L X P c h).f u)).toBytes ∨
          ((softD p L X P c h).f u = 1 ∧
            bs = (Value.bits 32 (BitVec.ofNat 64 1065353216)).toBytes)) ∧
          (u = t.n → bs = (Value.float .f32 ((softD p L X P c h).rs)).toBytes) := by
  intro h k e a bs hg hw he hk hloc t hT u hu _ _
  have cl := softLaneOf hp hX htr hS hg hw hT
  obtain ⟨d, hσ, hsite⟩ := stat_word0 cl he hk hloc
  have hb : nBars X L h k = u := hu
  have hW : WStore X L h 0 u bs := ⟨k, e.pc, a, get_wr he hk, hloc, hb⟩
  have hf : (softD p L X P c h).f u = readF bs 1 := wordReal_of cl (.inl rfl) hW 1
  have hB := stat_bytes hp hX hl hbw hg hw he hk hσ
  refine ⟨fun hut => ?_, fun hut => ?_⟩
  · rcases hsite with ⟨pl, hs, -⟩ | ⟨-, hn⟩
    · rcases hB with ⟨pl', hs', w, hsw, rfl⟩ | ⟨hs', -⟩ | ⟨hs', -⟩
      · rw [hf]
        rcases hsw with rfl | ⟨y, rfl⟩
        · exact .inr ⟨readF_one 1, rfl⟩
        · exact .inl (by rw [readF_f32])
      · rw [hs] at hs'; cases hs'
      · rw [hs] at hs'; cases hs'
    · omega
  · subst hut
    rcases hsite with ⟨pl, hs, -, hlt, -⟩ | ⟨hs, -⟩
    · omega
    · rcases hB with ⟨pl', hs', -⟩ | ⟨-, y, -, rfl⟩ | ⟨hs', -⟩
      · rw [hs] at hs'; cases hs'
      · have hr : (softD p L X P c h).rs = readF (Value.float .f32 y).toBytes 0 := by
          simp only [softD, hT]
          exact wordReal_of cl (.inl rfl) hW 0
        rw [hr, readF_f32]
      · rw [hs] at hs'; cases hs'

/-- **`SoftOpen.rowMax`** for `softD`, given that valid rows have finite maxima. -/
theorem softD_rowMax (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hmf : MaxFinite p L X)
    (P : Nat → Nat → Nat → ℝ) (c : Nat → Nat → ℝ) :
    ∀ {h k e} {a : Acc} {bs : List Byte}, h < L.threads → IsSoft L h → At X h k e →
      e.kind = .wr a bs → a.loc = statLoc L (cta L h) (softStage L h) (row L h) 1 →
      ∀ t, Thread.tileMap p L (cta L h) = some t → t.Valid p (softStage L h) (row L h) →
      bs = (Value.float .f32 ((softD p L X P c h).rm)).toBytes := by
  intro h k e a bs hg hw he hk hloc t hT hval
  have cl := softLaneOf hp hX htr hS hg hw hT
  obtain ⟨d, hσ, hs, hn⟩ := stat_word1 cl he hk hloc
  have hW : WStore X L h 1 t.n bs := ⟨k, e.pc, a, get_wr he hk, hloc, hn⟩
  have hB := stat_bytes hp hX hl hbw hg hw he hk hσ
  rcases hB with ⟨pl', hs', -⟩ | ⟨hs', -⟩ | ⟨-, x, hxt, hbs⟩
  · rw [hs] at hs'; cases hs'
  · rw [hs] at hs'; cases hs'
  · have hxb := hmf hg hw (get_wr he hk) hloc hT hval hbs
    induction x using EReal.rec with
    | top => exact absurd rfl hxt
    | bot => exact absurd rfl hxb
    | coe y =>
      rw [erealValue_coeR] at hbs
      subst hbs
      have hr : (softD p L X P c h).rm = readF (Value.float .f32 y).toBytes 0 := by
        simp only [softD, hT]
        exact wordReal_of cl (.inr rfl) hW 0
      rw [hr, readF_f32]

/-- **The row-maximum words are `Correction.mxVal` words** (`ValuesCorr.MaxWords`). -/
theorem maxWords (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) (hl : SoftLoads L X) (hbw : BiasWords p L X) :
    ValuesCorr.MaxWords L X := by
  intro h k e a bs hg hw he hk hloc
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨d, hσ⟩ := soft_state hp hX htr hw he hub (by rw [hk]; simp)
  have hx := evX_at hp hX hg hw he hub hσ
  have hw0 : (∃ pl, d.site = .stat pl) ∨ d.site = .fin 0 → False := by
    intro hs
    rcases hs with ⟨pl, hs⟩ | hs <;> simp only [EvX, hs] at hx <;>
      obtain ⟨a', bs', hk', hl', -⟩ := hx <;> rw [hk] at hk' <;>
      simp only [Kind.wr.injEq] at hk' <;> obtain ⟨rfl, rfl⟩ := hk' <;> rw [hloc] at hl' <;>
      simp only [statLoc, softStage, Loc.mk.injEq, true_and] at hl' <;> omega
  rcases stat_bytes hp hX hl hbw hg hw he hk hσ with ⟨pl', hs', -⟩ | ⟨hs', -⟩ | ⟨-, x, hxt, hbs⟩
  · exact (hw0 (.inl ⟨pl', hs'⟩)).elim
  · exact (hw0 (.inr hs')).elim
  · exact ⟨⟨x, hxt⟩, hbs⟩


/-- **The row sum of `softD` is nonnegative** (the final statistics word is the FP32 row sum,
nonnegative by `minv`). -/
theorem softD_rs (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (P : Nat → Nat → Nat → ℝ) (c : Nat → Nat → ℝ) :
    ∀ h, IsSoft L h → 0 ≤ (softD p L X P c h).rs := by
  intro h hw
  simp only [softD]
  split
  · rename_i t hT
    unfold wordReal
    split_ifs with hex
    · obtain ⟨k, pc, a, he, hloc, hb⟩ := hex.choose_spec
      have hg : h < L.threads := Frame.lt_of_get hX he
      have cl := softLaneOf hp hX htr hS hg hw hT
      obtain ⟨d, hσ, hsite⟩ := stat_word0 cl he rfl hloc
      rcases hsite with ⟨pl, hs, -, hlt, -⟩ | ⟨hs, -⟩
      · omega
      · rcases stat_bytes hp hX hl hbw hg hw he rfl hσ with ⟨pl', hs', -⟩ | ⟨-, y, hy, hbs⟩ |
          ⟨hs', -⟩
        · rw [hs] at hs'; cases hs'
        · rw [hbs, readF_f32]; exact hy
        · rw [hs] at hs'; cases hs'
    · exact le_rfl
  · exact le_rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values

/-! # Strict typed rules and the plain exponent stretch (PB) -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

/-- `pw` of a scaled score shifted by a real maximum is `Math.prob`. -/
theorem pw_prob {σ : ℝ} (hσ : 0 < σ) (M : ℝ) {x : EReal} (hx : x ≠ ⊤) :
    pw (x * (σ : EReal) + ((M * -σ : ℝ) : EReal)) = Math.prob σ (M : EReal) x := by
  induction x using EReal.rec with
  | bot =>
    have : (⊥ : EReal) * (σ : EReal) = ⊥ := EReal.bot_mul_of_pos (by exact_mod_cast hσ)
    simp [pw, Math.prob, this]
  | coe r =>
    have : ((r : EReal) * (σ : EReal) + ((M * -σ : ℝ) : EReal)) = ((r * σ + M * -σ : ℝ) : EReal)
      := by norm_cast
    rw [this]
    simp only [pw, Math.prob, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]
  | top => exact absurd rfl hx

/-- **The first round's probability of element `n`** is `Math.prob` of its masked score under
the guarded maximum. -/
theorem PF_prob {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    (n : Nat) :
    PF p L g v n = Math.prob (abiFloat p.scaleLog2Bits)
      ((gBA (maxTR (xF p L g v (abiFloat p.invScaleBits))) : ℝ) : EReal)
      (xF p L g v (abiFloat p.invScaleBits) n) := by
  have hσ := (scale_word hp).2
  have hι := (invScale_pair hp).2
  have hc : cF p L g v = gBA (maxTR (xF p L g v (abiFloat p.invScaleBits))) *
      -abiFloat p.scaleLog2Bits := by
    simp only [cF, scl, abiFloat]; push_cast; ring
  unfold PF
  rw [hc]
  exact pw_prob hσ _ (xF_ne_top p L g v hι n)

/-- **The first round's row sum** is the scale of the guarded maximum times the round's
weights. -/
theorem fE_scale {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V) :
    vFE p L g v 7257 = .float .f32
      (Math.scale (abiFloat p.scaleLog2Bits)
          ((gBA (maxTR (xF p L g v (abiFloat p.invScaleBits))) : ℝ) : EReal) *
        ∑ n ∈ Finset.range 128,
          Math.weight (abiFloat p.scaleLog2Bits) (xF p L g v (abiFloat p.invScaleBits) n)) := by
  rw [fE hp g v, ← Math.sum_prob]
  congr 1
  exact Finset.sum_congr rfl fun n _ => PF_prob hp g v n

/-- **The plain round's probability of element `i`** (a finite score) is `Math.prob`. -/
theorem xPB_prob (p : Params) (v : V) (M : ℝ) (i : Nat) :
    xPB p v M i = Math.prob (abiFloat p.scaleLog2Bits) (M : EReal) (pbScore v i : EReal) := by
  simp only [xPB, Math.prob, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe]

/-- The plain round's row sum, through `Math.scale` and `Math.weight`. -/
theorem sumPE_scale (p : Params) (v : V) (M lf : ℝ) :
    sumPE (xPB p v M) lf = lf + Math.scale (abiFloat p.scaleLog2Bits) (M : EReal) *
      ∑ i ∈ Finset.range 128, Math.weight (abiFloat p.scaleLog2Bits) (pbScore v i : EReal) := by
  rw [sumPE_eq, ← Math.sum_prob]
  congr 1

/-- A sum over `2 k` elements by pairs. -/
theorem sum_pairs (f : Nat → ℝ) (k : Nat) :
    ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) = ∑ n ∈ Finset.range (2 * k), f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-- The bias round's 128 masked scores, in element order `2 i + l`. -/
@[expose] def xB (v : V) (ibr : ℝ) (n : Nat) : EReal :=
  bel v (n / 2 / 4) (2 * (n / 2 % 4) + n % 2) ibr (n / 2) (n % 2)

/-- **The bias round's exponentials** (shift `a = M · (−σ)`) are `Math.prob`, and their sum is
the scale of `M` times the round's weights. -/
theorem sumB_scale (v : V) {ibr σ : ℝ} (hib : 0 < ibr) (hσ : 0 < σ) (M : ℝ) :
    sumB v ibr σ (M * -σ) = Math.scale σ (M : EReal) *
      ∑ n ∈ Finset.range 128, Math.weight σ (xB v ibr n) := by
  rw [← Math.sum_prob, show (128 : Nat) = 2 * 64 from rfl, ← sum_pairs]
  unfold sumB zB
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (2 * i) / 2 = i ∧ (2 * i) % 2 = 0 := by omega
  have h1 : (2 * i + 1) / 2 = i ∧ (2 * i + 1) % 2 = 1 := by omega
  simp only [xB, h0.1, h0.2, h1.1, h1.2]
  rw [pw_prob hσ M (bel_ne_top v _ _ hib _ _), pw_prob hσ M (bel_ne_top v _ _ hib _ _)]

/-- **A rescale factor is the ratio of the scales** of the new and the old maximum (`1` when the
maximum is kept). -/
theorem factor_ratio (σ m M : ℝ) (keep : Prop) [Decidable keep] :
    (if keep then (1 : ℝ) else Real.rpow 2 (σ * (m - M))) =
      Math.scale σ (((if keep then m else M : ℝ)) : EReal) / Math.scale σ (m : EReal) := by
  rw [Math.scale_ratio]
  split
  · simp
  · rw [sub_eq_add_neg]

/-- A rescale factor is at most one when the candidate maximum is at least the old one. -/
theorem factor_le_one {σ : ℝ} (hσ : 0 < σ) {m M : ℝ} (hM : m ≤ M) (keep : Prop) [Decidable keep] :
    (if keep then (1 : ℝ) else Real.rpow 2 (σ * (m - M))) ≤ 1 := by
  split
  · exact le_rfl
  · rw [Real.rpow_eq_pow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hσ.le (by linarith))

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

/-! # Finite maxima along the rounds (last-round route) -/


/-! # The finite row maximum (fork A5)

* `finm_along`: once the first round ends with a finite maximum, every later followed data state
  holds a finite maximum (`finM_end`, the plain/Bias rounds keep it finite);
* (the round-0 end alone need not be finite: a short stage-0 row may mask its whole first
  block; see `finS_finM` below for the last round). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {p : Params} {L : Launch} {X : Execution}

/-- **A finite maximum persists**: from a finite first-round end, every followed data state past
the first round holds a finite maximum. -/
theorem finm_along {m0 : Mem0} (hp : Pre p L m0) {g : Nat}
    (hfirst : ∀ k (dd : Softmax.D),
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      dd.site = .pwend .first → FinM (Softmax.Data.endM p L g .first dd.v)) :
    ∀ k (dd : Softmax.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      PF dd.site → FinM dd.v.m := by
  refine Thread.lift (R := Thread.role p L) (i := .softmax)
    (fun dd _ => PF dd.site → FinM dd.v.m) ?_ ?_
  · intro _ _ _ _ _ _ hP
    exact absurd hP (by simp [PF])
  · intro k d e d' hσ hP he hn hP'
    change Softmax.Data.succ p L g d e = some (some d') at hn
    by_cases hd : PF d.site
    · have hI := hP hd
      rcases (succ_data hn).1 with ⟨h1, -⟩ | ⟨r, hr, h1, -⟩
      · rw [h1]; exact hI
      · rw [h1]
        have hkl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
        have hM := minv hp k d hkl hσ hd
        rw [hr] at hd
        exact finM_end hp g hd d.v hM hI
    · have hc := (Softmax.Data.erases p L g).next hn
      have hs := pf_entry hc hd hP'
      obtain ⟨site, v, kk, acc⟩ := d
      change site = _ at hs
      subst hs
      rcases pwend_succ hn with h | ⟨h1, -⟩
      · rw [h] at hP'; exact absurd hP' (by simp [PF])
      · rw [h1]; exact hfirst k ⟨.pwend .first, v, kk, acc⟩ hσ rfl

/-- **A first round with an attended element of a present Bias half ends finite**: the maximum
register is the maximum of the masked elements (`fa_max`), at least the attended one. -/
theorem endFirst_fin {m0 : Mem0} (hp : Pre p L m0) {g : Nat} {t : Iface.Tile} {v : Softmax.V}
    (hT : Thread.tileMap p L (Iface.cta L g) = some t) (hw : Iface.warp L g < 8)
    (hv : PostWords p L g t v.ctl) (hval : t.Valid p (Iface.softStage L g) (Iface.row L g))
    {n : Nat} (hn : n < 128)
    (hk : t.key 0 n < p.keyCount t.batch (t.rowOf (Iface.softStage L g) (Iface.row L g)))
    (hb : v.bk ⟨n / 8 % 16, Nat.mod_lt _ (by decide)⟩ (n % 8) = true) :
    FinM (Softmax.Data.endM p L g .first v) := by
  have hι := (Softmax.Data.invScale_pair hp).2
  refine ⟨_, Softmax.Data.maxTR_ne_top _ fun i _ => Softmax.Data.xF_ne_top p L g v hι i,
    ?_, Softmax.Data.fa_max hp g v⟩
  intro hbot
  have hle := Softmax.Data.le_maxTR (Softmax.Data.xF p L g v (abiFloat p.invScaleBits)) n hn
  rw [hbot, le_bot_iff, Softmax.Data.xF_key hp hT hw hv hval _ hn, ite_eq_left_iff.mpr
    (fun h => absurd hk h)] at hle
  revert hle
  simp only [Softmax.Data.feF, Softmax.Data.bel, Softmax.Data.bev, SoftOps.ev, hb,
    ↓reduceIte]
  rw [← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_ne_bot _

theorem ninf_ne_f32 (y : ℝ) :
    (Assumption.erealValue .f32 ⊥).toBytes ≠ (Value.float .f32 y).toBytes := by
  rw [SoftOps.erealValue_botP]
  intro h
  have := congrArg (·[0]?) h
  simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes] at this

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft


/-! # The last round ends finite (fork A7)

* `fins_entry`: the final statistics sites are entered only from a round's closing poll;
* `last_round`: a closing poll that enters them closes round `t.n - 1`;
* `endBias_fin`: a Bias round from an all-masked maximum ends finite when its first element's
  Bias half is present;
* `finS_finM`: every followed final-statistics state holds a finite maximum, given the first
  Bias half of the last round (`LastBk`), hence `maxFinite_of`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.TraceSched

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The final statistics sites are entered only from a round's closing poll.** -/
theorem fins_entry {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h : ¬ FinS d.site)
    (h' : FinS d'.site) : ∃ r, d.site = .pwend r := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [FinS, not_true_eq_false, not_false_eq_true] at h <;>
    (try exact ⟨_, rfl⟩)
  all_goals
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext] at hn
  all_goals (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
    Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [FinS]

/-- **A closing poll that enters the final statistics closes the last round** `t.n - 1`. -/
theorem last_round {S : CollSched L} {t : Iface.Tile} (c : SoftLane p L m X S g t) {k : Nat}
    {e : Event} {d d' : Softmax.Control.D} {r : Softmax.Rd} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    (hs : d.site = .pwend r) (hn : Softmax.Control.succ p L g d e = some (some d'))
    (hf : FinS d'.site) :
    ∃ u, (ctOf L X g k).C = u + 1 ∧ u + 1 = t.n ∧ (r = .first ↔ u = 0) ∧
      (r = .bias ↔ 1 ≤ u ∧ u ≤ biasRounds p L g t) ∧
      (r = .plain ↔ biasRounds p L g t < u) := by
  obtain ⟨u, hC, -, h1, h2, h3⟩ := c.round he hσ (r := r) (by rw [hs]; rfl)
  obtain ⟨pc, mb, par, ok, acq, sc, rfl, hd'⟩ := pwend_step hn hs
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hd'
    subst hd'; rw [hs] at hf; exact absurd hf (by simp [FinS])
  | true =>
    have hub : ∀ f, (Kind.wait mb par true acq sc) ≠ .ub f := fun f h => by cases h
    obtain ⟨hev, -⟩ := ev_at c.hp c.hX c.hg he hub hσ
    rcases d with ⟨site, v, kk, acc⟩
    simp only at hs; subst hs
    obtain ⟨ok', hk⟩ := hev
    simp only [Kind.wait.injEq] at hk
    obtain ⟨rfl, -, -, -, -⟩ := hk
    have hC1 : (ctOf L X g (k + 1)).C = u + 2 := by
      rw [ctOf_succ he]
      simp only [tick, hC, b2n, okPoll, sourceWaitSuccess, Softmax.pollOff]
      simp
    have hσ' := ctl_next he hσ hn
    have hno : NoUb X g (k + 1) := by
      intro j hj e' he' f
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact noUb_of c.hX he j hj e' he' f
      · rw [he] at he'; cases he'; exact fun h => by cases h
    have hfin := fin_of c.hp c.hX c.hI c.hU c.hS c.hrb c.hg c.hw c.hT
      (List.getElem?_eq_some_iff.mp he).1 hσ' hno hf
    have hCn : (ctOf L X g (k + 1)).C = t.n + 1 := hfin.2.2.1
    exact ⟨u, hC, by omega, h1, h2, h3⟩

set_option maxRecDepth 100000 in
/-- **A Bias round from an all-masked maximum ends finite** when its first element's Bias half
is present. -/
theorem endBias_fin {m0 : Mem0} (hp : Pre p L m0) (g : Nat) (v : Softmax.V)
    (hm : v.m = Assumption.erealValue .f32 ⊥)
    (hb : v.bk ⟨0, by decide⟩ 0 = true) : FinM (Softmax.Data.endM p L g .bias v) := by
  obtain ⟨hib, hib0⟩ := Softmax.Data.invScale_pair hp
  obtain ⟨hσ, hσ0⟩ := Softmax.Data.scale_word hp
  have hib' : SoftOps.pairRead (Softmax.Data.inB p L g v 7896) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal), ((abiFloat p.invScaleBits : ℝ) :
        EReal))) := by
    simp only [Softmax.Data.inB]; exact hib
  have hσ' : Assumption.readEReal .f32 (Softmax.Data.inB p L g v 7132) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) := by
    simp only [Softmax.Data.inB]; exact hσ
  obtain ⟨-, h7256, -⟩ := Softmax.Data.ba_closed p L g v hm (by simp) hib' hib0 hσ' hσ0
  have hMt := Softmax.Data.maxBA_ne_top v (m := ⊥) (by simp) hib0
  show FinM (Softmax.Data.vBA p L g v 7256)
  rw [h7256]
  split_ifs with hX
  · exfalso
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos hσ0] at hX
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hX)
  refine ⟨_, hMt, fun h => ?_, rfl⟩
  have hle : Softmax.Data.bel v 0 0 (abiFloat p.invScaleBits) 0 0 ≤
      Softmax.Data.maxBA v ⊥ (abiFloat p.invScaleBits) := by
    simp only [Softmax.Data.maxBA, le_max_iff, le_refl, true_or, or_true]
  rw [h, le_bot_iff] at hle
  revert hle
  simp only [Softmax.Data.bel, Softmax.Data.bev, SoftOps.ev, hb, ↓reduceIte]
  rw [← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_ne_bot _

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The last round's first Bias half is present** (open premise; from the guarded Bias reads):
at the closing poll of the last round (`t.n` credit polls before it) of a valid row, the first
round kind's or a Bias round's first element (`bk 0 0`) holds a BF16 payload. -/
@[expose] def LastBk (p : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ g < L.threads, IsSoft L g → ∀ t, Thread.tileMap p L (cta L g) = some t →
    t.Valid p (softStage L g) (row L g) → ∀ k (dd : Softmax.D) (r : Softmax.Rd),
    Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
    dd.site = .pwend r → r ≠ .plain → (ctOf L X g k).C = t.n →
    dd.v.bk ⟨0, by decide⟩ 0 = true

/-- A valid row attends its first key. -/
theorem keyCount_pos (hp : Pre p L m) {c : Nat} {t : Tile}
    (hT : Thread.tileMap p L c = some t) {st ρ : Nat} (hval : t.Valid p st ρ) :
    0 < p.keyCount t.batch (t.rowOf st ρ) := by
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  obtain ⟨-, hl, -⟩ := hp.lengths t.batch hok.batch
  unfold Tile.Valid at hval
  unfold Params.keyCount
  omega

/-- **Every followed final-statistics state of a valid row holds a finite maximum.** -/
theorem finS_finM (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hlb : LastBk p L X) {g : Nat} (hg : g < L.threads) (hw : IsSoft L g) {t : Tile}
    (hT : Thread.tileMap p L (cta L g) = some t) (hval : t.Valid p (softStage L g) (row L g)) :
    ∀ k (dd : Softmax.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      FinS dd.site → FinM dd.v.m := by
  have c := softLaneOf hp hX htr hS hg hw hT
  refine Thread.lift (R := Thread.role p L) (i := .softmax)
    (fun dd _ => FinS dd.site → FinM dd.v.m) ?_ ?_
  · intro _ _ _ _ _ _ hP
    exact absurd hP (by simp [FinS])
  · intro k d e d' hσ hP he hn hP'
    change Softmax.Data.succ p L g d e = some (some d') at hn
    by_cases hd : FinS d.site
    · rcases (succ_data hn).1 with ⟨h1, -⟩ | ⟨r, hr, -, -⟩
      · rw [h1]; exact hP hd
      · rw [hr] at hd; exact absurd hd (by simp [FinS])
    · have hc := (Softmax.Data.erases p L g).next hn
      obtain ⟨r, hr⟩ := fins_entry hc hd hP'
      obtain ⟨site, v, kk, acc⟩ := d
      change site = _ at hr
      subst hr
      rcases pwend_succ hn with h | ⟨h1, -⟩
      · rw [h] at hP'; exact absurd hP' (by simp [FinS])
      rw [h1]
      have hσc := Thread.ctl_of_code_inr hσ
      obtain ⟨u, hC, hun, h1r, h2r, -⟩ := last_round c he hσc rfl hc hP'
      have hkl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
      cases r with
      | plain => exact finM_plain hp g v (minv hp k _ hkl hσ (by simp [PF]))
      | bias =>
        have hb := hlb g hg hw t hT hval k _ .bias hσ rfl (by decide) (by omega)
        obtain ⟨⟨x, hxt, hx⟩, -⟩ := minv hp k _ hkl hσ (by simp [PF])
        by_cases hxb : x = ⊥
        · subst hxb; exact endBias_fin hp g v hx hb
        · exact finM_bias hp g v ⟨x, hxt, hxb, hx⟩
      | first =>
        have hu0 : u = 0 := h1r.mp rfl
        have hb := hlb g hg hw t hT hval k _ .first hσ rfl (by decide) (by omega)
        have hv := post_words hp hX c.hI c.hU c.hS c.hrb hg hw
          (List.getElem?_eq_some_iff.mp he).1 hσc trivial hT
        refine endFirst_fin hp hT hw hv hval (n := 0) (by decide) ?_ hb
        have := keyCount_pos hp hT hval
        simp only [Tile.key]
        omega

/-- **The row maximum of a valid row is finite** (`MaxFinite`), from the last round's first
Bias half (`LastBk`). -/
theorem maxFinite_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hlb : LastBk p L X) : MaxFinite p L X := by
  intro h k pc a bs t x hg hw he hloc hT hval hbs
  have cl := softLaneOf hp hX htr hS hg hw hT
  obtain ⟨d, hσ, hs, -⟩ := stat_word1 cl he rfl hloc
  obtain ⟨-, dd, hdd, her, v', hv', hbs'⟩ := wr_bytes hp hX hl hbw hg hw he rfl hσ
  have hsd : dd.site = .fin 1 := by rw [← hs, ← her]; rfl
  have hkl : k ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨y, hyt, hyb, hy⟩ :=
    finS_finM hp hX htr hS hlb hg hw hT hval k dd hkl hdd (by rw [hsd]; trivial)
  rw [hs] at hv'
  change storeValue 32 (if (7256 : Nat) = 7257 then dd.v.l else dd.v.m) = _ at hv'
  simp only [show (7256 : Nat) ≠ 7257 by decide, ↓reduceIte, hy] at hv'
  rw [storeValue_of_bytes (by rw [erealValue_bytes hyt])] at hv'
  obtain rfl := (Except.ok.inj hv').symm
  rintro rfl
  induction y using EReal.rec with
  | top => exact hyt rfl
  | bot => exact hyb rfl
  | coe r =>
    rw [erealValue_coeR] at hbs'
    exact ninf_ne_f32 r (hbs.symm.trans hbs')

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values


/-! # The last round reads its first Bias half (LastBk) -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX.Kernels.TmlFa4Fwd.Proof.Cert

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private def dstOfInstrB (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some d :: _ => d | _ => 0
  | .int i => match i.dsts with | some d :: _ => d | _ => 0
  | .warp w => match w.dsts with | some d :: _ => d | _ => 0
  | .mem m => match m.dsts with | some d :: _ => d | _ => 0
  | .float f => match f.dsts with | some d :: _ => d | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait d .. => d
  | _ => 0

private theorem dstAt_shardB {basePc : Nat} {shard : List Instr}
    (hslice : checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstrB ins == r
        | none => false) = true) :
    dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      shard_code hslice (by simp [shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [dstAt, dstOfInstrB, hc] at h ⊢ <;> exact h

private theorem rD_eqB : dstAt 3302 = 2784 ∧ dstAt 5188 = 4170 := by
  refine ⟨?_, ?_⟩ <;> exact dstAt_shardB Shard4.shardCode_ok (by decide) (by kernel_rfl)

private theorem readBits_w32B {t : TState} {r : Nat} {x : BitVec 64}
    (hr : t.regs r = some (w32 x)) : readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, hr, w32, bind, Except.bind, pure, Except.pure]

private theorem fires_load_shB {pc base : Nat} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {x : BitVec 64} {off : Nat}
    (hr0 : a.rule = some .threadAccess) (hl : a.locSpace? = some .shared)
    (hb : a.addr.base = .reg base 32) (hk : a.kind = .load) (hs : a.sem = .weak)
    (hnc : a.nc = false) (hoff : a.addr.off = (off : Int)) (hw : a.elem.width = 32)
    (hreg : t.regs base = some (w32 x))
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ acc bs, e.kind = .rd acc bs ∧ acc.loc = ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat + 4 * t.sub⟩ := by
  change Fires pc (memTmpl Assumptions.all L g t a) e o at hf
  rw [memTmpl_direct_weakLoad hr0 hl hb hk hs] at hf
  unfold loadTmpl at hf
  have heff : effAddr L g t .shared base a.addr.off = .ok ⟨.shared, g / L.block,
      (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ := by
    simp only [effAddr, sharedEffAddr, readReg, hreg, w32, readBits_w32B hreg, hoff, bind,
      Except.bind, pure, Except.pure]
  rw [heff, hnc, hw] at hf
  simp only [bind, Except.bind, elemAcc] at hf
  by_cases hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
      (4 * a.regs.length) = 0
  · have hc : ¬(32 / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
        (32 / 8 * a.regs.length) ≠ 0) := by
      simp only [show (32 : Nat) / 8 = 4 from rfl]; omega
    simp only [hc, ↓reduceIte, pure, Except.pure, Bool.false_eq_true, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨_, bs, by rw [he], by simp [Loc.at]⟩
  · have hc : (32 / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
        (32 / 8 * a.regs.length) ≠ 0) := by
      simp only [show (32 : Nat) / 8 = 4 from rfl]; omega
    simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact absurd (by rw [hf.1]) (hub _)


private theorem trB (x : BitVec 64) : (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

private theorem i32B {n : Nat} (h : n < 2 ^ 31) : (i32 (n : Int)).toNat = n := by
  simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

private theorem andiB (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 31) :
    (andi x (n : Int)).toNat = (x.toNat % 2 ^ 32) &&& n := by
  simp only [andi, BitVec.toNat_and, r32, trB, i32B hn]

private theorem shr112B : ∀ R < 8, ∀ C < 8, (16 * R + 2 * C) &&& 112 = 16 * R := by decide
private theorem xor16B : ∀ R < 8, ∀ C < 8, (16 * C) ^^^ (16 * R) = 16 * (C ^^^ R) := by
  decide

private theorem swz_natB {Q R C : Nat} (hR : R < 8) (hC : C < 8) :
    (1024 * Q + 128 * R + 16 * C) ^^^ (16 * R) = 1024 * Q + 128 * R + 16 * (C ^^^ R) := by
  have hx : C ^^^ R < 8 := Nat.xor_lt_two_pow (n := 3) hC hR
  have h1 := Nat.xor_div_two_pow (a := 1024 * Q + 128 * R + 16 * C) (b := 16 * R) (n := 7)
  have h2 := Nat.xor_mod_two_pow (a := 1024 * Q + 128 * R + 16 * C) (b := 16 * R) (n := 7)
  have e1 : (1024 * Q + 128 * R + 16 * C) / 2 ^ 7 = 8 * Q + R := by omega
  have e2 : 16 * R / 2 ^ 7 = 0 := by omega
  have e3 : (1024 * Q + 128 * R + 16 * C) % 2 ^ 7 = 16 * C := by omega
  have e4 : 16 * R % 2 ^ 7 = 16 * R := by omega
  rw [e1, e2, Nat.xor_zero] at h1
  rw [e3, e4, xor16B R hR C hC] at h2
  have := Nat.div_add_mod ((1024 * Q + 128 * R + 16 * C) ^^^ (16 * R)) (2 ^ 7)
  rw [h1, h2] at this
  omega

private theorem swz_valB {x : BitVec 64} {Q R C : Nat} (hR : R < 8) (hC : C < 8)
    (hx : x.toNat = 1024 * Q + 128 * R + 16 * C) (hlt : 1024 * Q + 128 * R + 16 * C < 2 ^ 32) :
    (swz x).toNat = 1024 * Q + 128 * R + 16 * (C ^^^ R) := by
  have h3 : (shru x ((3 : Nat) : Int)).toNat = 128 * Q + 16 * R + 2 * C := by
    unfold shru
    simp only [i32B (show 3 < 2 ^ 31 by omega), show ¬ (3 ≥ 32) by omega, ↓reduceIte]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, r32, trB, hx,
      Nat.mod_eq_of_lt hlt]
    omega
  have ha : (andi (shru x ((3 : Nat) : Int)) ((112 : Nat) : Int)).toNat = 16 * R := by
    rw [andiB _ (by decide), h3, Nat.mod_eq_of_lt (by omega)]
    have h1 : (128 * Q + 16 * R + 2 * C) &&& 112 < 2 ^ 7 :=
      lt_of_le_of_lt Nat.and_le_right (by decide)
    have h2 := Nat.and_mod_two_pow (a := 128 * Q + 16 * R + 2 * C) (b := 112) (n := 7)
    rw [Nat.mod_eq_of_lt h1, show 112 % 2 ^ 7 = 112 by decide,
      show (128 * Q + 16 * R + 2 * C) % 2 ^ 7 = 16 * R + 2 * C by omega] at h2
    rw [h2, shr112B R hR C hC]
  show (xor32 (andi (shru x ((3 : Nat) : Int)) ((112 : Nat) : Int)) x).toNat = _
  simp only [xor32, BitVec.toNat_xor, r32, trB]
  rw [ha, hx, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.xor_comm,
    swz_natB hR hC]

private theorem rowSb_valB (hp : Pre p L m) :
    (rowSb L g).toNat = L.sharedBase + 128 * Iface.row L g := by
  have hs := hp.shared
  have hb := hp.block
  have hlt : g % L.block < 512 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have ht : (tidW L g).toNat = g % L.block := by
    simp only [tidW, Launch.oneDim_tidOf hp.cluster.2.2, Dim3.get, trB, BitVec.toNat_ofNat]
    omega
  have h7 : (i32 7).toNat = 7 := by decide
  have hsh : (shl (tidW L g) 7).toNat = (g % L.block) * 128 := by
    simp only [shl, h7, show ¬ (7 ≥ 32) by decide, ↓reduceIte, r32, trB,
      BitVec.toNat_shiftLeft, ht]
    generalize g % L.block = u at hlt ⊢
    rw [Nat.shiftLeft_eq]; omega
  have hand : (andi (shl (tidW L g) 7) 16256).toNat = 128 * Iface.row L g := by
    simp only [andi, r32, i32, trB, BitVec.toNat_and, hsh, Iface.row]
    have h1 : (BitVec.ofInt 64 16256).toNat % 2 ^ 32 = 16256 := by decide
    rw [h1]
    generalize g % L.block = u at hlt ⊢
    have h2 : u * 128 % 2 ^ 32 = u <<< 7 := by rw [Nat.shiftLeft_eq]; omega
    rw [h2, show (16256 : Nat) = 127 <<< 7 from rfl, ← Nat.shiftLeft_and_distrib,
      show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  simp only [rowSb, add32, r32, trB, BitVec.toNat_add, sbW, BitVec.toNat_ofNat, hand]
  have : Iface.row L g < 128 := by simp only [Iface.row]; omega
  omega

private theorem bOff_valB (hw : Iface.warp L g < 8) :
    (bOff L g).toNat = 32768 * (Iface.warp L g / 4) := by
  have key : ∀ w, w < 8 → (sel (compare Cmp.gt IType.s 32 (r32 (BitVec.ofNat 64 w)) (i32 3))
      (i32 32768) (i32 0)).toNat = 32768 * (w / 4) := by decide
  exact key _ hw

theorem bAddr0_val (hp : Pre p L m) (hw : Iface.warp L g < 8) :
    (truncBits 32 (truncBits 32 (bAddr0 L g) + BitVec.ofInt 64 ((0 : Nat) : Int))).toNat =
      L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) + 128 * Iface.row L g +
        16 * (Iface.row L g % 8) := by
  obtain ⟨hsb0, hsb, -⟩ := hp.shared
  have hr : Iface.row L g < 128 := by simp only [Iface.row]; omega
  have hR : Iface.row L g % 8 < 8 := Nat.mod_lt _ (by decide)
  have hx : (addi (rowSb L g) 166912).toNat =
      1024 * ((L.sharedBase + 166912) / 1024 + Iface.row L g / 8) + 128 * (Iface.row L g % 8) +
        16 * 0 := by
    simp only [addi, r32, trB, BitVec.toNat_add, rowSb_valB hp]
    rw [show (BitVec.ofInt 64 166912).toNat % 2 ^ 32 = 166912 by decide]
    omega
  have hsw := swz_valB hR (show 0 < 8 by decide) hx (by omega)
  rw [Nat.zero_xor] at hsw
  have h0 : (BitVec.ofInt 64 ((0 : Nat) : Int)).toNat = 0 := by decide
  have hw4 : Iface.warp L g / 4 ≤ 1 := by omega
  simp only [bAddr0, add32, r32, trB, BitVec.toNat_add, h0, hsw, bOff_valB hw]
  omega

/-- **The first Bias word of a round**: the read of chunk 0 at sub-step 0 is the row's word 0. -/
theorem bld0_loc (hp : Pre p L m) (hw : Iface.warp L g < 8) {d : Control.D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {b : Bool} {a : Acc} {bs : List (Option Byte)}
    (hat : Control.AtD p L g d t) (hs : d.site = .bld b 0) (hk0 : d.k.val = 0)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (he : e.kind = .rd a bs) :
    a.loc = Iface.biasLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 0 := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [he] at h; cases h
  have hsub : t.sub = 0 := by rw [hat.2.2.1]; exact hk0
  have hsr := hat.2.2.2.2.2
  simp only [Control.SiteRegs, hs] at hsr
  rw [hs] at hc hf
  obtain ⟨d1, d2⟩ := rD_eqB
  have hfin : ∀ {acc : Acc} {bs' : List (Option Byte)}, e.kind = .rd acc bs' →
      acc.loc = ⟨.shared, g / L.block,
        (truncBits 32 (truncBits 32 (bAddr0 L g) + BitVec.ofInt 64 ((0 : Nat) : Int))).toNat +
          4 * t.sub⟩ →
      a.loc = Iface.biasLoc L (Iface.cta L g) (Iface.softStage L g) (Iface.row L g) 0 := by
    intro acc bs' hk hloc
    rw [he] at hk
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    rw [hloc, bAddr0_val hp hw, hsub]
    have hw4 : Iface.warp L g / 4 % 2 = Iface.warp L g / 4 := by omega
    simp only [Iface.biasLoc, Iface.Sh.base, Iface.softStage, Iface.cta, hw4, Nat.zero_xor,
      Nat.zero_div, Nat.zero_mod]
    rw [show L.sharedBase + (166912 + 32768 * (Iface.warp L g / 4)) + 16384 * 0 +
      128 * Iface.row L g = L.sharedBase + 166912 + 32768 * (Iface.warp L g / 4) +
        128 * Iface.row L g by omega]
  cases b
  · obtain ⟨-, -, ⟨-, -, -, -, -, -, h0, -, -, -, -⟩, -⟩ := hsr
    rw [d1] at h0
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_53)
    obtain ⟨acc, bs', hk, hloc⟩ :=
      fires_load_shB (off := 0) rfl rfl rfl rfl rfl rfl rfl rfl h0 hf hub
    exact hfin hk hloc
  · obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0,
      -⟩⟩ := hsr
    replace h0 := h0 (by simp only [Site.pc, ↓reduceIte]; omega)
    rw [d2] at h0
    obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_69)
    obtain ⟨acc, bs', hk, hloc⟩ :=
      fires_load_shB (off := 0) rfl rfl rfl rfl rfl rfl rfl rfl h0 hf hub
    exact hfin hk hloc

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {p : Params} {L : Launch} {g : Nat}

/-- The sites of a non-plain round after its first Bias chunk is recorded. -/
@[expose] def BkS : Softmax.Site → Prop
  | .bld _ c => c ≠ 0
  | .fence _ | .bsync _ | .barr _ | .stat false => True
  | .narr r | .pst r _ | .pwst r _ | .parr r | .pws r | .pel r | .parr2 r | .pwend r =>
    r ≠ .plain
  | _ => False

/-- A control step into the recorded sites comes from one of them or from the first chunk. -/
theorem bk_src {d d' : Softmax.Control.D} {e : Event}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (hpw : ∀ r, d.site ≠ .pwend r)
    (h' : BkS d'.site) : BkS d.site ∨ ∃ b, d.site = .bld b 0 := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [ne_eq, Softmax.Site.pwend.injEq, forall_eq',
    not_false_eq_true, reduceCtorEq] at hpw <;>
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all [BkS] <;> tauto

/-- A control step into the first Bias chunk comes from the chunk itself or from its wait (with
an empty word list). -/
theorem bld0_src {d d' : Softmax.Control.D} {e : Event} {b : Bool}
    (hn : Softmax.Control.succ p L g d e = some (some d')) (h' : d'.site = .bld b 0) :
    d.site = .bld b 0 ∨ (d.site = .wb b ∧ d'.acc = []) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;>
    simp only [Softmax.Control.succ, Softmax.Control.afterTotal, Softmax.Control.scanExit,
      Softmax.Control.loopHead, Softmax.Control.D.ite, Softmax.Control.passStart,
      Softmax.Control.scAt, Softmax.Control.word32, Softmax.Control.afterTiles,
      Softmax.afterLoads, Softmax.pstNext, Softmax.Control.afterRound,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.plainEntry] at hn <;>
    (repeat' split at hn) <;> (try simp only [Option.some.injEq, reduceCtorEq,
      Option.map_some, Option.map_none] at hn) <;> (try subst hn) <;>
    simp_all
  all_goals omega

/-- A round's closing step leaves the round: the next round's wait or the final statistics. -/
theorem afterRound_site (c : Softmax.Control.D) (r : Softmax.Rd) :
    (∃ r', (Softmax.Control.afterRound p L g c r).site = .ws r') ∨
      (Softmax.Control.afterRound p L g c r).site = .fin 0 := by
  cases r <;>
    simp only [Softmax.Control.afterRound, Softmax.Control.afterFirst,
      Softmax.Control.afterBias, Softmax.Control.afterPlain, Softmax.Control.plainEntry,
      Softmax.Control.D.ite, Softmax.Control.D.mk'] <;>
    (repeat' split) <;> simp

/-- The first Bias half of a non-plain round, once recorded, and the first chunk's word list. -/
@[expose] def BkQ (dd : Softmax.D) : Prop :=
  (BkS dd.site → dd.v.bk ⟨0, by decide⟩ 0 = true) ∧
    (∀ b, dd.site = .bld b 0 → dd.acc = [] ∨ (Softmax.halfOf dd.acc 0).isSome = true)

theorem halfOf_append {acc : List Value} (h : acc ≠ []) (x : Value) :
    Softmax.halfOf (acc ++ [x]) 0 = Softmax.halfOf acc 0 := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil h
  rfl

/-- **The step of `BkQ`**: a data step keeps it, given that the first word of the first chunk
holds a Bias half (`hread`). -/
theorem bkq_step {d d' : Softmax.D} {e : Event}
    (hn : Softmax.Data.succ p L g d e = some (some d')) (hq : BkQ d)
    (hread : ∀ b a bs x, d.site = .bld b 0 → d.acc = [] → e.kind = .rd a bs →
      rebuild 3 bs = .ok x → (Softmax.halfOf [x] 0).isSome = true) : BkQ d' := by
  obtain ⟨site, v, kk, acc⟩ := d
  obtain ⟨hq1, hq2⟩ := hq
  unfold Softmax.Data.succ at hn
  cases site
  case sld r c =>
    simp only [Softmax.Data.dataTag] at hn
    repeat' split at hn
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
    all_goals (try subst hn)
    all_goals refine ⟨fun h => absurd h ?_, fun b h => absurd h ?_⟩
    all_goals (try rcases r with _ | _ | _)
    all_goals simp [BkS, Softmax.afterLoads]
  case bld b c =>
    simp only [Softmax.Data.dataTag] at hn
    split at hn
    · rename_i a bs heq
      split at hn
      · rename_i x hr
        have hfirst : c = 0 → (Softmax.halfOf (acc ++ [x]) 0).isSome = true := by
          intro hc0
          subst hc0
          by_cases ha : acc = []
          · subst ha
            exact hread b a bs x rfl rfl heq hr
          · rw [halfOf_append ha]
            rcases hq2 b rfl with h | h
            · exact absurd h ha
            · exact h
        by_cases hb : Softmax.biasOk x = true
        swap
        · simp [hb] at hn
        by_cases hk : kk.val < 3
        · simp only [hb, hk, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          refine ⟨fun h => hq1 h, fun b' h => ?_⟩
          simp only [Softmax.Site.bld.injEq] at h
          exact .inr (hfirst h.2)
        · simp only [hb, hk, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          refine ⟨fun _ => ?_, fun b' h => ?_⟩
          · by_cases hc0 : c = 0
            · subst hc0
              show Function.update v.bk 0 _ 0 0 = true
              rw [Function.update_self]
              exact hfirst rfl
            · show Function.update v.bk c _ 0 0 = true
              rw [Function.update_of_ne (Ne.symm hc0)]
              exact hq1 hc0
          · exfalso
            simp only at h
            split_ifs at h with h15
            · simp only [Softmax.Site.bld.injEq] at h
              obtain ⟨-, h⟩ := h
              omega
      · simp at hn
    · simp at hn
  case pwend r =>
    simp only [Softmax.Data.dataTag] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · refine ⟨fun h => ?_, fun b h => ?_⟩
        · exfalso
          rcases afterRound_site (p := p) (L := L) (g := g)
            (Softmax.erase ⟨.pwend r, v, kk, acc⟩) r with ⟨r', h1⟩ | h1 <;>
            simp_all [Softmax.Data.afterRound, Softmax.Data.liftCtl, BkS]
        · exfalso
          rcases afterRound_site (p := p) (L := L) (g := g)
            (Softmax.erase ⟨.pwend r, v, kk, acc⟩) r with ⟨r', h1⟩ | h1 <;>
            simp_all [Softmax.Data.afterRound, Softmax.Data.liftCtl]
      · exact ⟨hq1, hq2⟩
    · simp at hn
  all_goals
    simp only [Softmax.Data.dataTag] at hn
    rcases hc : Softmax.Control.succ p L g (Softmax.erase ⟨_, v, kk, acc⟩) e with _ | _ | c <;>
      rw [hc] at hn <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
        reduceCtorEq] at hn
    subst hn
    refine ⟨fun h => ?_, fun b h => ?_⟩
    · rcases bk_src hc (by simp [Softmax.erase]) h with h1 | ⟨b, h1⟩
      · exact hq1 h1
      · simp [Softmax.erase] at h1
    · rcases bld0_src hc h with h1 | ⟨-, h1⟩
      · simp [Softmax.erase] at h1
      · exact .inl h1

theorem bk_enter {d d' : Softmax.D} {e : Event}
    (hn : Softmax.Data.succ p L g d e = some (some d'))
    (h' : BkS d'.site ∨ ∃ b, d'.site = .bld b 0) : (rk d.site).isSome = true := by
  obtain ⟨site, v, kk, acc⟩ := d
  have hrk : ∀ s : Softmax.Site, (BkS s ∨ ∃ b, s = .bld b 0 ∨ s = .wb b) → (rk s).isSome := by
    intro s hs
    rcases hs with hs | ⟨b, rfl | rfl⟩
    · cases s <;> simp_all [BkS, rk]
    · simp [rk]
    · simp [rk]
  cases site
  case sld r c => simp [rk]
  case bld b c => simp [rk]
  case pwend r => simp [rk]
  all_goals
    unfold Softmax.Data.succ at hn
    simp only [Softmax.Data.dataTag] at hn
    rcases hc : Softmax.Control.succ p L g (Softmax.erase ⟨_, v, kk, acc⟩) e with _ | _ | c <;>
      rw [hc] at hn <;> simp only [Option.map_none, Option.map_some, Option.some.injEq,
        reduceCtorEq] at hn
    subst hn
    refine hrk _ ?_
    rcases h' with h' | ⟨b, h'⟩
    · rcases bk_src hc (by simp [Softmax.erase]) h' with h1 | ⟨b, h1⟩
      · exact .inl h1
      · exact .inr ⟨b, .inl h1⟩
    · rcases bld0_src hc h' with h1 | ⟨h1, -⟩
      · exact .inr ⟨b, .inl h1⟩
      · exact .inr ⟨b, .inr h1⟩

theorem rb_pairB (y : ℝ) (o : Option ℝ) : rebuild 3 (((biasValue (some y)).toBytes ++
    (biasValue o).toBytes).map some) = .ok (.pair (.float .bf16 y) (biasValue o)) := by
  have h2 : List.range 2 = [0, 1] := rfl
  cases o <;>
  · simp only [biasValue, Value.toBytes, Value.bytes, FloatFmt.bytes, h2, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    unfold rebuild
    simp only [Value.byteAt]
    unfold rebuild.halves
    simp [Value.bytes, FloatFmt.bytes, intByte, Value.toBytes, Value.byteAt, h2]
    unfold rebuild
    simp [Value.bytes, FloatFmt.bytes, Value.toBytes, Value.byteAt, h2, pure, Except.pure, bind,
      Except.bind]

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

/-! ## The last round's first Bias half (`LastBk`) from the Bias reads -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem keyCount_posB (hp : Pre p L m) {c : Nat} {t : Tile}
    (hT : Thread.tileMap p L c = some t) {st ρ : Nat} (hval : t.Valid p st ρ) :
    0 < p.keyCount t.batch (t.rowOf st ρ) := by
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  obtain ⟨-, hl, -⟩ := hp.lengths t.batch hok.batch
  unfold Tile.Valid at hval
  unfold Params.keyCount
  omega

/-- The Bias half of a valid row's first key is present. -/
theorem biasRd_key0 (hp : Pre p L m) {c : Nat} {t : Tile}
    (hT : Thread.tileMap p L c = some t) {st ρ : Nat} (hval : t.Valid p st ρ) :
    ∃ y, biasRd p t.batch t.head (t.rowOf st ρ) 0 = some y := by
  obtain ⟨-, hok⟩ := Thread.tileOk hp hT
  have hk := keyCount_posB hp hT hval
  unfold biasRd
  simp only
  split_ifs with h
  · have hm := hp.biasMask t.batch hok.batch _ hval t.head hok.head 0 h.1 h.2
    simp only [hk, decide_true] at hm
    exact Option.isSome_iff_exists.mp hm
  · exact ⟨0, rfl⟩

/-- **The last round's first Bias half is recorded** (the body of `LastBk`): at a followed data
state of a non-plain round with `t.n` credit polls (the last round), the first Bias half of chunk
0 is present — the round reads key 0's Bias word (`BiasReads`, the guard holds since key 0 is
attended), and the later steps of the round keep it (`bkq_step`). -/
theorem lastBk_body (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {S : TraceSched.CollSched L} (hS : SchedW p L X S)
    (hB : ∀ g < L.threads, IsSoft L g → ∀ t, Thread.tileMap p L (cta L g) = some t →
      t.Valid p (softStage L g) (row L g) → BiasReads p L X t g) :
    ∀ g < L.threads, IsSoft L g → ∀ t, Thread.tileMap p L (cta L g) = some t →
      t.Valid p (softStage L g) (row L g) → ∀ k (dd : Softmax.D) (r : Softmax.Rd),
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      dd.site = .pwend r → r ≠ .plain → (ctOf L X g k).C = t.n →
      dd.v.bk ⟨0, by decide⟩ 0 = true := by
  intro g hg hw t hT hval
  have cl := softLaneOf hp hX htr hS hg hw hT
  have hBg := hB g hg hw t hT hval
  have main : ∀ k (dd : Softmax.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.code p L) X g k = some (some (.inr ⟨.softmax, dd⟩)) →
      (ctOf L X g k).C = t.n → BkQ dd := by
    refine Thread.lift (R := Thread.role p L) (i := .softmax)
      (fun dd k => (ctOf L X g k).C = t.n → BkQ dd) ?_ ?_
    · intro _ _ _ _ _ _ _
      exact ⟨fun h => absurd h (by simp [BkS]), fun b h => absurd h (by simp)⟩
    · intro k d e d' hσ hP he hn hC1
      change Softmax.Data.succ p L g d e = some (some d') at hn
      have hct : (ctOf L X g (k + 1)).C = (ctOf L X g k).C +
          b2n (okPoll (Softmax.bl L g 192) e) := by rw [ctOf_succ he]; rfl
      have hσc : Frame.stateAt (Thread.ctl p L) X g k =
          some (some (.inr ⟨.softmax, Softmax.erase d⟩)) := Thread.ctl_of_code_inr hσ
      by_cases hpoll : okPoll (Softmax.bl L g 192) e = true
      · obtain ⟨par, acq, sc, hk⟩ := Domain.okPoll_wait_form hpoll
        have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
        obtain ⟨hev, -⟩ := ev_at hp hX hg he hub hσc
        by_cases hpw : ∃ r, d.site = .pwend r
        · obtain ⟨r, hr⟩ := hpw
          obtain ⟨site, v, kk, acc⟩ := d
          simp only at hr
          subst hr
          unfold Softmax.Data.succ at hn
          simp only [Softmax.Data.dataTag, hk, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          refine ⟨fun h => absurd h ?_, fun b h => absurd h ?_⟩ <;>
            rcases afterRound_site (p := p) (L := L) (g := g)
              (Softmax.erase ⟨.pwend r, v, kk, acc⟩) r with ⟨r', h1⟩ | h1 <;>
            simp_all [Softmax.Data.afterRound, Softmax.Data.liftCtl, BkS]
        · have hrk : (rk d.site).isSome = false := by
            by_contra hc
            have := credit_free (p := p) hev
              (.inl (by simpa [Softmax.erase, Option.isSome_iff_ne_none] using hc))
              (fun r h => hpw ⟨r, h⟩)
            rw [hpoll] at this
            cases this
          refine ⟨fun h => ?_, fun b h => ?_⟩
          · have := bk_enter hn (.inl h); rw [hrk] at this; cases this
          · have := bk_enter hn (.inr ⟨b, h⟩); rw [hrk] at this; cases this
      · have hC : (ctOf L X g k).C = t.n := by
          simp only [Bool.not_eq_true] at hpoll
          rw [hct, hpoll] at hC1
          simpa [b2n] using hC1
        refine bkq_step hn (hP hC) fun b a bs x hs hacc hek hr => ?_
        have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hek] at h; cases h
        obtain ⟨tt, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσc
        have hk0 : d.k.val = 0 := by
          have hinv := hin.1
          simp only [Softmax.Control.Inv, Softmax.erase, hs, hacc, List.length_nil] at hinv
          omega
        have hloc := bld0_loc (b := b) hp hw hat (by simp [Softmax.erase, hs]) hk0 hc hf hek
        have hl := cl.led he hσc
        simp only [Led, Softmax.erase, hs] at hl
        obtain ⟨u, hR, -⟩ := hl
        simp only [Rnd] at hR
        obtain ⟨hS1, hC2, -⟩ := hR
        have hu : u = t.n - 1 := by omega
        have hpl := ct_S (X := X) hw k
        have he' : X.get (g, k) = some ⟨e.pc, .rd a bs⟩ := by
          rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hek; rw [hek]
        have hkey : ∀ j, t.key u j = j := by
          intro j; simp only [Tile.key, hu]; omega
        have hk1 := keyCount_posB hp hT hval
        have hbs := hBg k e.pc a bs u 0 he' hloc (by rw [← hpl, hS1])
          (.inr (by rw [hkey]; exact hk1))
        obtain ⟨y, hy⟩ := biasRd_key0 hp hT hval
        simp only [Nat.mul_zero, Nat.zero_add, hkey, hy] at hbs
        rw [hbs, rb_pairB] at hr
        obtain rfl := (Except.ok.inj hr).symm
        rfl
  intro k dd r hdd hs hr hC
  by_cases hkl : k ≤ (X.tr g).length
  · exact (main k dd hkl hdd hC).1 (by rw [hs]; exact hr)
  · have hle : (X.tr g).length ≤ k := by omega
    rw [Frame.stateAt_of_le hle] at hdd
    have hC' : (ctOf L X g (X.tr g).length).C = t.n := by
      rw [← hC]; simp only [ctOf, List.take_of_length_le hle, List.take_length]
    exact (main _ dd le_rfl hdd hC').1 (by rw [hs]; exact hr)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Values


/-! # The first round's P stores -/


namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5

noncomputable section

private theorem tsF0 : TraceSoft.tsSrcs (Site.pst .first 0).pc =
    (List.range 16).map fun j => stF0.getD (14 - 2 * (j / 2) + j % 2) 0 := by decide +kernel
private theorem tsF1 : TraceSoft.tsSrcs (Site.pst .first 1).pc =
    (List.range 16).map fun j => stF1.getD (14 - 2 * (j / 2) + j % 2) 0 := by decide +kernel
private theorem tsF2 : TraceSoft.tsSrcs (Site.pst .first 2).pc =
    (List.range 16).map fun j => stF2.getD (14 - 2 * (j / 2) + j % 2) 0 := by decide +kernel
private theorem tsF3 : TraceSoft.tsSrcs (Site.pst .first 3).pc =
    (List.range 16).map fun j => stF3.getD (14 - 2 * (j / 2) + j % 2) 0 := by decide +kernel

private theorem kP_inv (q : Nat) {j : Nat} (hj : j < 16) :
    kP q (14 - 2 * (j / 2) + j % 2) = 16 * q + j := by
  unfold kP; omega

/-- **The first round's P-store words**: word `j` of P store `q` packs the probabilities of
elements `2 (16 q + j)` and `2 (16 q + j) + 1`. -/
theorem pst_first_vals {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) (g : Nat) (v : V)
    (q : Fin 4) {j : Nat} (hj : j < 16) :
    ((TraceSoft.tsSrcs (Site.pst .first q).pc).map (tbl p L g (.pst .first q) v))[j]? =
      some (.pair (.float .bf16 (PF p L g v (2 * (16 * q.val + j))))
        (.float .bf16 (PF p L g v (2 * (16 * q.val + j) + 1)))) := by
  have ht : 14 - 2 * (j / 2) + j % 2 < 16 := by omega
  fin_cases q
  · show ((TraceSoft.tsSrcs (Site.pst .first 0).pc).map (tbl p L g (.pst .first 0) v))[j]? =
      some (.pair (.float .bf16 (PF p L g v (2 * (16 * 0 + j))))
        (.float .bf16 (PF p L g v (2 * (16 * 0 + j) + 1))))
    rw [tsF0, List.map_map, List.getElem?_map, List.getElem?_range hj]
    simp only [Function.comp, Option.map_some]
    rw [show tbl p L g (.pst .first 0) v = vF0 p L g v from rfl, fP0 hp g v ht, kP_inv 0 hj]
  · show ((TraceSoft.tsSrcs (Site.pst .first 1).pc).map (tbl p L g (.pst .first 1) v))[j]? =
      some (.pair (.float .bf16 (PF p L g v (2 * (16 * 1 + j))))
        (.float .bf16 (PF p L g v (2 * (16 * 1 + j) + 1))))
    rw [tsF1, List.map_map, List.getElem?_map, List.getElem?_range hj]
    simp only [Function.comp, Option.map_some]
    rw [show tbl p L g (.pst .first 1) v = vF1 p L g v from rfl, fP1 hp g v ht, kP_inv 1 hj]
  · show ((TraceSoft.tsSrcs (Site.pst .first 2).pc).map (tbl p L g (.pst .first 2) v))[j]? =
      some (.pair (.float .bf16 (PF p L g v (2 * (16 * 2 + j))))
        (.float .bf16 (PF p L g v (2 * (16 * 2 + j) + 1))))
    rw [tsF2, List.map_map, List.getElem?_map, List.getElem?_range hj]
    simp only [Function.comp, Option.map_some]
    rw [show tbl p L g (.pst .first 2) v = vF2 p L g v from rfl, fP2 hp g v ht, kP_inv 2 hj]
  · show ((TraceSoft.tsSrcs (Site.pst .first 3).pc).map (tbl p L g (.pst .first 3) v))[j]? =
      some (.pair (.float .bf16 (PF p L g v (2 * (16 * 3 + j))))
        (.float .bf16 (PF p L g v (2 * (16 * 3 + j) + 1))))
    rw [tsF3, List.map_map, List.getElem?_map, List.getElem?_range hj]
    simp only [Function.comp, Option.map_some]
    rw [show tbl p L g (.pst .first 3) v = vF3 p L g v from rfl, fP3 hp g v ht, kP_inv 3 hj]

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A first-round P store**: at a followed `pst .first q` state, word `j` of the store packs
the probabilities (`PF`) of the round's elements `2 x` and `2 x + 1`, where `x` is the word's
P column (`column = 128 · stage + 64 + x`). -/
theorem pstore_first (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : SoftLoads L X) (hbw : BiasWords p L X) (hg : g < L.threads) (hw : Iface.IsSoft L g)
    {k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some e) (hk : e.kind = .tc (.st a vals sh)) {d : Softmax.Control.D}
    (hσ : Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)))
    {q : Fin 4} (hs : d.site = .pst .first q) :
    ∃ dd : Softmax.D, Frame.stateAt (Thread.code p L) X g k =
        some (some (.inr ⟨.softmax, dd⟩)) ∧ Softmax.erase dd = d ∧ vals.length = 16 ∧
      ∀ j < vals.length, ∃ x, (tcDataCell32 L g a j).column =
          128 * Iface.softStage L g + 64 + x ∧ x = 16 * q.val + j ∧
        vals[j]? = some (.pair (.float .bf16 (Softmax.Data.PF p L g dd.v (2 * x)))
          (.float .bf16 (Softmax.Data.PF p L g dd.v (2 * x + 1)))) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hx := evX_at hp hX hg hw he hub hσ
  simp only [EvX, hs] at hx
  rcases hx with ⟨-, -, hk'⟩ | ⟨-, a', vals', hk', hlen, ha⟩
  · rw [hk] at hk'; cases hk'
  rw [hk] at hk'
  simp only [Kind.tc.injEq, TcKind.st.injEq] at hk'
  obtain ⟨rfl, rfl, -⟩ := hk'
  obtain ⟨r, q', hs', dd, hdd, her, hv⟩ := st_vals hp hX hl hbw hg hw he hk hσ
  rw [hs] at hs'
  simp only [Softmax.Site.pst.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  refine ⟨dd, hdd, her, hlen, fun j hj => ⟨16 * q.val + j, ?_, rfl, ?_⟩⟩
  · simp only [tcDataCell32, ha, pCol, Iface.softStage]
    omega
  · rw [hv]
    exact Softmax.Data.pst_first_vals hp g dd.v q (by omega)

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft

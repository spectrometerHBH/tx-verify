-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdentity
public import Lemmas.Hw.CtaBarrier.CtaBarrierTraceHistory
public import Lemmas.Protocol.ClusterPhase
public import Lemmas.Protocol.NamedBarSources
public import Lemmas.Hw.Step.BulkWaitReady
import Kernels.Fp16Gemm8192.Proof.Protocol.Core

public section

/-! # The output barriers -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain CtaBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace OutputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The responses read after successful response polls of two threads of a cluster agree at
each poll count below `n` (`AllResponsesAgree` restricted to those counts). -/
@[expose] def ResponsesAgreeBelow (L : Launch) (X : Execution) (n : Nat) : Prop :=
  ∀ (c g1 g2 j1 j2 pc1 pc2 p1 p2 pcr1 pcr2 : Nat) (acq1 acq2 : Bool) (sc1 sc2 : MbarScope)
    (src1 src2 : Acc) (bs1 bs2 : List (Option Byte)),
    g1 / L.block / 2 = c → g2 / L.block / 2 = c →
    X.get (g1, j1) = some ⟨pc1, .wait (Bar.loc L (g1 / L.block) ⟨.clc, 0, true⟩) p1 true acq1 sc1⟩ →
    X.get (g2, j2) = some ⟨pc2, .wait (Bar.loc L (g2 / L.block) ⟨.clc, 0, true⟩) p2 true acq2 sc2⟩ →
    okPolls (Bar.loc L (g1 / L.block) ⟨.clc, 0, true⟩) ((X.tr g1).take j1) =
      okPolls (Bar.loc L (g2 / L.block) ⟨.clc, 0, true⟩) ((X.tr g2).take j2) →
    okPolls (Bar.loc L (g1 / L.block) ⟨.clc, 0, true⟩) ((X.tr g1).take j1) < n →
    X.get (g1, j1 + 1) = some ⟨pcr1, .rd src1 bs1⟩ →
    src1.SameFootprint ⟨⟨.shared, g1 / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
        false⟩ →
    X.get (g2, j2 + 1) = some ⟨pcr2, .rd src2 bs2⟩ →
    src2.SameFootprint ⟨⟨.shared, g2 / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
        false⟩ →
    bs1 = bs2

theorem ResponsesAgreeBelow.of_all (h : AllResponsesAgree L X) (n : Nat) :
    ResponsesAgreeBelow L X n :=
  fun c g1 g2 j1 j2 pc1 pc2 p1 p2 pcr1 pcr2 acq1 acq2 sc1 sc2 src1 src2 bs1 bs2 hc1 hc2 hw1 hw2
    hn _ hr1 hf1 hr2 hf2 =>
  h c g1 g2 j1 j2 pc1 pc2 p1 p2 pcr1 pcr2 acq1 acq2 sc1 sc2 src1 src2 bs1 bs2 hc1 hc2 hw1 hw2 hn
    hr1 hf1 hr2 hf2

/-- The warps of consumer warp group `q`. -/
@[expose] def group (q : Nat) : Finset Nat := {4 * q, 4 * q + 1, 4 * q + 2, 4 * q + 3}

theorem group_card (q : Nat) : (group q).card = 4 := by
  simp only [group]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by omega)]

theorem group_bound (hpre : Pre P L mem0) {q : Nat} (hq : q < 2) :
    ∀ w ∈ group q, w < L.block / 32 := by
  intro w hw
  rw [hpre.block]
  simp only [group, Finset.mem_insert, Finset.mem_singleton] at hw
  omega

/-- A named barrier arrival is a consumer's: its group's CLC barrier or output barrier, counting
128. -/
theorem bar_facts (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {e : EvId}
    {id pc : Nat} {cnt : Option Nat}
    (he : X.IsBarrier e id cnt pc) (hg : e.1 < L.threads) :
    cnt = some 128 ∧ (id = Consumer.tidOf L e.1 / 32 / 4 + 1 ∨ id = Consumer.outId L e.1) ∧
      Consumer.tidOf L e.1 / 32 < 8 ∧ ∃ c, Frame.stateAt (code L) X e.1 e.2 =
        some (some (.inr (.cons c))) := by
  obtain ⟨g, k⟩ := e
  have he' : X.get (g, k) = some ⟨pc, .bar id cnt⟩ := he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he' (by simp)
  obtain ⟨c, rfl⟩ := ht.bar_role hg he' hσ rfl
  have hrw := ht.role_warp hg (idx_le he') hσ
  simp only [roleWarp] at hrw
  rcases (ht.cons_out hg he' hσ).2.2.2.2.1 id cnt rfl with ⟨-, hid, hc⟩ | ⟨-, hid, hc⟩
  · exact ⟨hc, .inl hid, hrw, c, hσ⟩
  · exact ⟨hc, .inr hid, hrw, c, hσ⟩

/-- The shape of a group's named barriers: the four warps of group `q`, each counting 128. -/
theorem group_shape (hpre : Pre P L mem0) {q id : Nat} (hq : q < 2) (hid : id < 16) :
    NamedBar.Shape L (some 128) (group q) id := by
  refine ⟨by rw [group_card]; decide, ?_, group_bound hpre hq, hid⟩
  rw [group_card]
  exact NamedBar.target_some_mul (n := 4) (by decide) (by decide)

/-- **The sources of output barrier `q + 10`**: only the warps of group `q` arrive there, each
counting 128. -/
theorem out_sources (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) (q : Nat) :
    NamedBar.Sources L X (some 128) (group q) (q + 10) := by
  intro e pc cnt he hg
  obtain ⟨hc, hid, hw8, -⟩ := bar_facts hX ht (hX.isBarrier_of_arrival Fact.out he) hg
  simp only [Consumer.tidOf, Consumer.outId] at hid hw8
  refine ⟨?_, hc⟩
  simp only [group, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A consumer whose trace ends at its exit is in an exit stage at its exit, with its counts. -/
theorem exited_state (ht : ThreadFacts L X) {g pc : Nat} (hg : g < L.threads)
    (hw : g % L.block / 32 < 8) (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩) :
    ∃ c, Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some (.inr (.cons c))) ∧
      Consumer.exitOff c ≠ none ∧ c.clcHold = 0 ∧ Consumer.tileOpen c = 0 ∧ c.inEpi = 0 ∧
      c.outPhase = 0 ∧ X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
  have hne : X.tr g ≠ [] := fun h => by simp [h] at hlast
  have hget : X.get (g, (X.tr g).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  obtain ⟨d, hσ, hoff⟩ := ht.exit_event_state hg hget
  rcases d with p | (l | m | sd | c)
  · simp [ThreadD.exitOff] at hoff
  all_goals have hrw := ht.role_warp hg (Nat.sub_le _ 1) hσ
  all_goals simp only [roleWarp] at hrw
  · omega
  · omega
  · omega
  · refine ⟨c, hσ, hoff, ?_⟩
    have hx : Consumer.exitOff c ≠ none := hoff
    unfold Consumer.exitOff at hx
    unfold Consumer.tileOpen Consumer.D.clcHold Consumer.D.inEpi Consumer.D.outPhase
    cases hs : c.site <;> simp_all

/-- **No consumer polls past an exited consumer of its cluster.** The exited consumer's last
successful response poll read a response claiming no CTA; a consumer with more successful polls
read the same response at that poll and then polled again, so it read it as claiming. The
agreement is used at the exited consumer's last poll, below `n` when `n + 1` bounds the other
consumer's polls. -/
theorem polls_le_exited (ht : ThreadFacts L X) {n : Nat} (hagree : ResponsesAgreeBelow L X n)
    {g f j pc : Nat} {c : Consumer.D} (hg : g < L.threads) (hgw : g % L.block / 32 < 8)
    (hf : f < L.threads) (hcta : f / L.block = g / L.block)
    (hlast : (X.tr g).getLast? = some ⟨pc, .exit⟩)
    (hσ : Frame.stateAt (code L) X f j = some (some (.inr (.cons c))))
    (hn : okPolls (Bar.loc L (f / L.block) ⟨.clc, 0, true⟩) ((X.tr f).take j) ≤ n + 1) :
    okPolls (Bar.loc L (f / L.block) ⟨.clc, 0, true⟩) ((X.tr f).take j) ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  by_contra hlt
  push Not at hlt
  rw [hcta] at hlt hn
  obtain ⟨-, jg, pcw, p, acq, sc, pcr, a, bs, rr, hwg, hrg, hsf, hresp, hnc, hcnt⟩ :=
    ht.cons_exit_tiles hg hgw hlast
  set m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩ with hmdef
  set E := (X.tr f).take j with hE
  unfold okPolls at hlt hcnt
  obtain ⟨jm, e, hjm, hok, hprior⟩ := countP_index (xs := E) (p := okPoll m)
    (n := ((X.tr g).take jg).countP (okPoll m)) (by omega)
  -- a later poll follows within `E`, so the read after this poll is in `E`
  have hEl : jm + 1 < E.length := by
    by_contra hn
    push Not at hn
    have h2 : (E.take (jm + 1)).countP (okPoll m) = (E.take jm).countP (okPoll m) + 1 := by
      rw [List.take_add_one, hjm]
      simp [hok]
    rw [List.take_of_length_le hn] at h2
    omega
  have hlenE : E.length = min j (X.tr f).length := List.length_take
  obtain ⟨pm, acqm, scm, hkm⟩ := okPoll_wait_form hok
  obtain ⟨pcm, km⟩ := e
  simp only at hkm
  subst hkm
  have hjm' : X.get (f, jm) = some ⟨pcm, .wait m pm true acqm scm⟩ := by
    change (X.tr f)[jm]? = _
    rw [← hjm, hE, List.getElem?_take_of_lt (by omega)]
  have hjmf : X.get (f, jm) =
      some ⟨pcm, .wait (Bar.loc L (f / L.block) ⟨.clc, 0, true⟩) pm true acqm scm⟩ := by
    rw [hcta]
    exact hjm'
  obtain ⟨pcr2, src2, bs2, hrd2, hsf2⟩ := ht.poll_read hf hjmf (by omega)
  have htk : E.take jm = (X.tr f).take jm := by
    rw [hE, List.take_take, Nat.min_eq_left (by omega)]
  have hord : okPolls (Bar.loc L (f / L.block) ⟨.clc, 0, true⟩) ((X.tr f).take jm) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jg) := by
    rw [hcta, ← htk]
    exact hprior
  have hbs := hagree (g / L.block / 2) f g jm jg pcm pcw pm p pcr2 pcr acqm acq scm sc src2 a
    bs2 bs (by rw [hcta]) rfl hjmf hwg hord
    (by rw [hord, ← hmdef]; unfold okPolls at hn ⊢; omega) hrd2 hsf2 hrg hsf
  subst hbs
  apply hnc
  refine ht.cons_claims hf hσ jm pcm pm acqm scm pcr2 src2 bs2 rr ?_ ?_ hsf2 hresp ?_
  · rw [List.getElem?_take_of_lt (by omega)]
    exact hjmf
  · rw [List.getElem?_take_of_lt (by omega)]
    exact hrd2
  · rw [hcta, ← hmdef]
    unfold okPolls
    rw [← hE, hprior]
    omega

/-- **An exited consumer has made more arrivals on each of its group's barriers than another member
before any of its arrivals.** -/
theorem bars_lt_exited (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g pcx : Nat}
    {f : EvId} {id pc : Nat} {cnt : Option Nat} (hg : g < L.threads) (hgw : g % L.block / 32 < 8)
    (hlast : (X.tr g).getLast? = some ⟨pcx, .exit⟩) (he : X.IsBarrier f id cnt pc)
    (hf : f.1 < L.threads) (hcta : f.1 / L.block = g / L.block)
    (hgrp : f.1 % L.block / 32 / 4 = g % L.block / 32 / 4)
    (hagree : ResponsesAgreeBelow L X (((X.tr f.1).take f.2).countP (Execution.isBarId id))) :
    ((X.tr f.1).take f.2).countP (Execution.isBarId id) <
      (X.tr g).countP (Execution.isBarId id) := by
  obtain ⟨cg, hσg, -, hh0, ht0, hi0, ho0, hgx⟩ := exited_state ht hg hgw hlast
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get hgx
    simp only at this
    omega
  -- the exited consumer's totals: its counts before its exit
  have htr : X.tr g = (X.tr g).take ((X.tr g).length - 1) ++ [⟨pcx, .exit⟩] := by
    conv_lhs => rw [← List.take_append_drop ((X.tr g).length - 1) (X.tr g)]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    congr 1
    have := hgx
    change (X.tr g)[(X.tr g).length - 1]? = _ at this
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hc1 := ht.cons_clc hg hgx hσg
  obtain ⟨qg, hq1, hq2⟩ := ht.cons_bar_phase hg hσg
  rw [hh0] at hc1 hq1
  rw [ht0] at hq1
  rw [hi0, ho0] at hq2
  have hT : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take ((X.tr g).length - 1)) := by
    conv_lhs => rw [htr]
    rw [okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]
  have hbtot : ∀ i, (X.tr g).countP (Execution.isBarId i) =
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId i) := by
    intro i
    conv_lhs => rw [htr]
    simp [Execution.isBarId]
  -- the other member's arrival
  obtain ⟨-, -, -, cf, hσf⟩ := bar_facts hX ht he hf
  obtain ⟨g1, k1⟩ := f
  simp only at hf hcta hgrp hσf hagree ⊢
  have he' : X.get (g1, k1) = some ⟨pc, .bar id cnt⟩ := he
  have hc2 := ht.cons_clc hf he' hσf
  obtain ⟨qf, hr1, hr2⟩ := ht.cons_bar_phase hf hσf
  rw [hbtot]
  rcases (ht.cons_out hf he' hσf).2.2.2.2.1 id cnt rfl with ⟨hs, hid', -⟩ | ⟨⟨s, hs | hs⟩, hid', -⟩
  · -- the group's CLC barrier: the arrival consumes a held response
    have hh : cf.clcHold = 1 := by simp [Consumer.D.clcHold, hs]
    have hidg : id = Consumer.tidOf L g / 32 / 4 + 1 := by
      rw [hid']
      simp only [Consumer.tidOf]
      omega
    rw [← hid'] at hc2
    have hle := polls_le_exited ht hagree hg hgw hf hcta hlast hσf (by omega)
    rw [hcta] at hle hc2
    rw [← hidg] at hc1
    omega
  all_goals
    have hh : cf.clcHold = 0 := by simp [Consumer.D.clcHold, hs]
    have hto : Consumer.tileOpen cf = 0 := by simp [Consumer.tileOpen, hs]
    have hie : cf.inEpi = 1 := by simp [Consumer.D.inEpi, hs]
    have hop : cf.outPhase ≤ 15 := by simp [Consumer.D.outPhase, hs]; omega
    have hout : Consumer.outId L g1 = Consumer.outId L g := by
      simp only [Consumer.outId, Consumer.tidOf]
      omega
    rw [Consumer.outBars_eq, ← hout, ← hid'] at hq2
    rw [Consumer.outBars_eq, ← hid'] at hr2
    have hle := polls_le_exited ht hagree hg hgw hf hcta hlast hσf (by omega)
    rw [hcta] at hle hc2
    omega

/-- **An exited member makes every arrival of another member.** A consumer of a group whose trace
ends at its exit has an arrival on each of the group's barriers of every ordinal another member of
the group arrives at. -/
theorem exited_member_arrival (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {g pcx : Nat} {f : EvId} {id pc : Nat} {cnt : Option Nat} (hg : g < L.threads)
    (hgw : g % L.block / 32 < 8) (hlast : (X.tr g).getLast? = some ⟨pcx, .exit⟩)
    (he : X.IsBarrier f id cnt pc) (hf : f.1 < L.threads) (hcta : f.1 / L.block = g / L.block)
    (hgrp : f.1 % L.block / 32 / 4 = g % L.block / 32 / 4)
    (hagree : ResponsesAgreeBelow L X (((X.tr f.1).take f.2).countP (Execution.isBarId id))) :
    ∃ i pc', X.IsBarrier (g, i) id (some 128) pc' ∧
      ((X.tr g).take i).countP (Execution.isBarId id) =
        ((X.tr f.1).take f.2).countP (Execution.isBarId id) := by
  obtain ⟨i, ev, hi, hb, hprior⟩ :=
    countP_index (bars_lt_exited hX ht hg hgw hlast he hf hcta hgrp hagree)
  obtain ⟨pc', kd⟩ := ev
  cases kd <;> simp only [Execution.isBarId, beq_iff_eq, Bool.false_eq_true] at hb
  rename_i id' cnt' mode'
  subst hb
  have hbar : X.IsBarrier (g, i) id' cnt' pc' :=
    hX.isBarrier_of_arrival Fact.out ⟨mode', hi⟩
  obtain ⟨hc128, -⟩ := bar_facts hX ht hbar hg
  subst hc128
  exact ⟨i, pc', hbar, hprior⟩
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The staging stores cover the TMA store's source -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace OutputRing
/-- The tensor store's source byte of the output map: the swizzled offset of the byte in its box. -/
theorem output_readLoc {globalBase cta base x y byte : Nat}
    {cls : TensorDescriptor.AllocationClass} {origin : Fin 2 → Int}
    (hx : x < 32) (hy : y < 128) (hb : byte < 2) :
    TensorStore.readLoc ⟨⟨1, Fp16Gemm8192.mapD globalBase cls, origin, ⟨.shared, cta, base⟩, none⟩,
      none⟩ x y byte =
      some ⟨.shared, cta, base + TensorSwizzle.offset .b64 base (64 * y + 2 * x + byte)⟩ := by
  rcases (by omega : byte = 0 ∨ byte = 1) with rfl | rfl <;>
  simp [TensorStore.readLoc, TensorTransfer.slotAt, TensorBox.sharedLoc, Fp16Gemm8192.mapD,
    encodeTiled, TensorTile.count, TensorTile.step, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rows, TensorTile.rowsOf, Fin.succ_zero_eq_one, TensorTile.rowBytes,
    TensorTile.swizzleWidth, TensorDescriptor.Format.bytes, hx, hy, hb, Nat.mul_comm]
  exacts [⟨_, _, .inl ⟨rfl, rfl⟩⟩, ⟨_, _, .inr ⟨rfl, rfl⟩⟩]

/-- The raw layout's four-vector permutation at a row. -/
@[expose] def vectorIndex (row vector : Nat) : Nat := Nat.xor vector (row / 2 % 4)

/-- Physical vector index including the base's phase. -/
@[expose] def physicalChunk (base row vector : Nat) : Nat :=
  ((BitVec.ofNat 3 (4 * (row % 2) + vector)) ^^^
    (BitVec.ofNat 3 ((base / 128 + row / 2) % 4))).toNat

/-- A byte of a row's chunk, from the hardware swizzle's 128-byte pattern row. -/
theorem swizzle_offset {base row vector byte : Nat} (hv : vector < 4) (hb : byte < 16) :
    TensorSwizzle.offset .b64 base (64 * row + 16 * vector + byte) =
      128 * (row / 2) + 16 * physicalChunk base row vector + byte := by
  have hd128 : (64 * row + 16 * vector + byte) / 128 = row / 2 := by omega
  have hd16 : (64 * row + 16 * vector + byte) / 16 = 4 * row + vector := by omega
  have hm16 : (64 * row + 16 * vector + byte) % 16 = byte := by omega
  have he : BitVec.ofNat 3 (4 * row + vector) = BitVec.ofNat 3 (4 * (row % 2) + vector) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [TensorSwizzle.offset, hd128, hd16, hm16, he, physicalChunk, TensorSwizzle.chunk,
    TensorSwizzle.mask, TensorSwizzle.sectors]

/-- A zero pattern phase reproduces the permutation. -/
theorem chunk_zero_phase {base row vector : Nat} (hphase : base / 128 % 4 = 0) (hv : vector < 4) :
    physicalChunk base row vector = 4 * (row % 2) + vectorIndex row vector := by
  have hm : (base / 128 + row / 2) % 4 = row / 2 % 4 := by omega
  unfold physicalChunk vectorIndex
  rw [hm]
  have hp : row % 2 < 2 := by omega
  have hq : row / 2 % 4 < 4 := by omega
  generalize row % 2 = p at *
  generalize row / 2 % 4 = q at *
  interval_cases p <;> interval_cases q <;> interval_cases vector <;> rfl

/-- At a zero phase the swizzle is the row's 64 bytes and the permuted chunk. -/
theorem swizzle_zero_phase {base row vector byte : Nat} (hphase : base / 128 % 4 = 0)
    (hv : vector < 4) (hb : byte < 16) :
    TensorSwizzle.offset .b64 base (64 * row + 16 * vector + byte) =
      64 * row + 16 * vectorIndex row vector + byte := by
  rw [swizzle_offset hv hb, chunk_zero_phase hphase hv]
  omega

/-- **The source byte is in the staging store of its row's thread.** For a staging buffer of base
`T`'s group and parity `par`, with a base of zero phase, the byte at column `x`, row `y` and byte
`b` of the output map lies in the four bytes of chunk `x / 8` and element `x / 2 % 4` of the thread
of that group whose index in the group is `y`. -/
theorem source_in_store {sb T t' par x y b : Nat}
    (hphase : (sb + Consumer.stagingBase T par) / 128 % 4 = 0)
    (hx : x < 32) (hy : y < 128) (hb : b < 2) (ht' : t' = 128 * (T / 32 / 4) + y) :
    sb + Consumer.stagingOff t' par (x / 8) (x / 2 % 4) ≤
        (sb + Consumer.stagingBase T par) +
          TensorSwizzle.offset .b64 (sb + Consumer.stagingBase T par) (64 * y + 2 * x + b) ∧
      (sb + Consumer.stagingBase T par) +
          TensorSwizzle.offset .b64 (sb + Consumer.stagingBase T par) (64 * y + 2 * x + b) <
        sb + Consumer.stagingOff t' par (x / 8) (x / 2 % 4) + 4 := by
  have hv : x / 8 < 4 := by omega
  have h1 : 64 * y + 2 * x + b = 64 * y + 16 * (x / 8) + (4 * (x / 2 % 4) + 2 * (x % 2) + b) := by
    omega
  rw [h1, swizzle_zero_phase hphase hv (by omega)]
  have hxor : (t' / 2 % 4) ^^^ (x / 8) = vectorIndex y (x / 8) := by
    unfold vectorIndex
    rw [show t' / 2 % 4 = y / 2 % 4 by omega, Nat.xor_comm]
    rfl
  simp only [Consumer.stagingOff, Consumer.stage, Consumer.stagingBase, hxor]
  omega
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The staging layout -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
noncomputable section
namespace OutputRing
theorem xor_lt4 {a b : Nat} (ha : a < 4) (hb : b < 4) : a ^^^ b < 4 :=
  Nat.xor_lt_two_pow (n := 2) ha hb

/-- A staging element lies in its group's buffer of its slice parity. -/
theorem stagingOff_bounds {t b i el : Nat} (hi : i < 4) (he : el < 4) :
    Consumer.stagingBase t b ≤ Consumer.stagingOff t b i el ∧
      Consumer.stagingOff t b i el + 4 ≤ Consumer.stagingBase t b + 8192 := by
  have hx := xor_lt4 (a := t / 2 % 4) (b := i) (Nat.mod_lt _ (by decide)) hi
  simp only [Consumer.stagingBase, Consumer.stagingOff, Consumer.stage]
  omega

/-- Within a group, distinct threads, chunks and elements write distinct staging bytes. -/
theorem stagingOff_inj {t t' b b' i i' el el' : Nat} (hq : t / 32 / 4 = t' / 32 / 4)
    (hi : i < 4) (hi' : i' < 4) (he : el < 4) (he' : el' < 4)
    (h : Consumer.stagingOff t b i el = Consumer.stagingOff t' b' i' el') :
    t = t' ∧ b = b' ∧ i = i' ∧ el = el' := by
  have hx := xor_lt4 (a := t / 2 % 4) (b := i) (Nat.mod_lt _ (by decide)) hi
  have hx' := xor_lt4 (a := t' / 2 % 4) (b := i') (Nat.mod_lt _ (by decide)) hi'
  simp only [Consumer.stagingOff, Consumer.stage] at h
  have hel : el = el' := by omega
  have hxe : (t / 2 % 4) ^^^ i = (t' / 2 % 4) ^^^ i' := by omega
  have ht2 : t / 2 % 16 = t' / 2 % 16 := by omega
  have ht1 : t % 2 = t' % 2 := by omega
  have hw : t / 32 % 4 = t' / 32 % 4 := by omega
  have hbb : b = b' := by omega
  have htt : t = t' := by omega
  subst htt
  refine ⟨rfl, hbb, ?_, hel⟩
  have := congrArg (· ^^^ (t / 2 % 4)) hxe
  simp only [Nat.xor_comm (t / 2 % 4) i, Nat.xor_comm (t / 2 % 4) i', Nat.xor_assoc,
    Nat.xor_self, Nat.xor_zero] at this
  exact this
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Synchronization through the output barriers -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain CtaBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace OutputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An output barrier arrival is of a warp of its group. -/
theorem out_warp (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {q : Nat} {e : EvId}
    {pc : Nat} {cnt : Option Nat}
    (he : X.IsBarrier e (q + 10) cnt pc) (hg : e.1 < L.threads) :
    (e.1 % L.block) / 32 ∈ group q ∧ cnt = some 128 ∧ Consumer.outId L e.1 = q + 10 := by
  obtain ⟨hc, hid, hw8, -⟩ := bar_facts hX ht he hg
  simp only [Consumer.tidOf, Consumer.outId] at hid hw8 ⊢
  refine ⟨?_, hc, by omega⟩
  simp only [group, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Two output barrier arrivals of a group with the same ordinal: what the first thread did
before its arrival happens before what the second does after passing its own. -/
theorem out_baseCausality (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {q : Nat} (hq : q < 2)
    {g h i j before after pc pc' : Nat} (hsame : SameCta L g h)
    (he : X.IsBarrier (g, i) (q + 10) (some 128) pc)
    (hf : X.IsBarrier (h, j) (q + 10) (some 128) pc')
    (hpassed : j + 1 < (X.tr h).length)
    (hordinal : ((X.tr g).take i).countP (Execution.isBarId (q + 10)) =
      ((X.tr h).take j).countP (Execution.isBarId (q + 10)))
    (hbefore : before < i) (hafter : j < after) (hlen : after < (X.tr h).length) :
    baseCausality L X (g, before) (h, after) :=
  (out_sources hX ht q).same_ordinal_baseCausality hX (group_shape hpre hq (by omega)) hsame he hf
    hpassed hordinal hbefore hafter hlen
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The order of the output ring -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain CtaBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace OutputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A passed generation of a group's output barrier has the arrival of that ordinal of every
thread of the group in the CTA: from the released generation for a thread that never exits, and
for an exited thread from its arrivals (`exited_member_arrival`). -/
theorem member_arrival (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {q : Nat} (hq : q < 2) {f : EvId} {pc : Nat}
    (hf : X.IsBarrier f (q + 10) (some 128) pc)
    (hpassed : f.2 + 1 < (X.tr f.1).length)
    (hagree : OutputRing.ResponsesAgreeBelow L X
      (((X.tr f.1).take f.2).countP (Execution.isBarId (q + 10))))
    {g : Nat} (hcta : g / L.block = f.1 / L.block) (hgt : g < L.threads)
    (hw : (g % L.block) / 32 ∈ group q) :
    ∃ i pc', X.IsBarrier (g, i) (q + 10) (some 128) pc' ∧
      ((X.tr g).take i).countP (Execution.isBarId (q + 10)) =
        ((X.tr f.1).take f.2).countP (Execution.isBarId (q + 10)) := by
  refine (out_sources hX ht q).member_arrival hX (group_shape hpre hq (by omega)) hf hpassed hcta
    hw fun ⟨j, pcx, hj⟩ => ?_
  have hfg : f.1 < L.threads := Frame.lt_of_get hX hf
  have hl := Execution.exit_last hX hgt hj
  have hlast : (X.tr g).getLast? = some ⟨pcx, .exit⟩ := by
    rw [List.getLast?_eq_getElem?, show (X.tr g).length - 1 = j by omega]
    exact hj
  have hfw := (out_warp hX ht hf hfg).1
  simp only [group, Finset.mem_insert, Finset.mem_singleton] at hw hfw
  exact exited_member_arrival hX ht hgt (by omega) hlast hf hfg hcta.symm (by omega) hagree

/-- An event that is not counted precedes the counted event of the same ordinal. -/
theorem lt_of_count {p : Event → Bool} {es : List Event} {s i : Nat} {ev ei : Event}
    (hs : es[s]? = some ev) (hnp : p ev = false) (hi : es[i]? = some ei) (hp : p ei = true)
    (hc : (es.take s).countP p = (es.take i).countP p) : s < i := by
  by_contra hn
  have hle : i + 1 ≤ s := by
    rcases Nat.lt_or_ge i s with h | h
    · omega
    · have : i = s := by omega
      subst this
      rw [hs] at hi
      cases hi
      rw [hnp] at hp
      cases hp
  have hmono := (List.take_sublist_take_left (l := es) hle).countP_le (p := p)
  have hil : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.take_add_one, List.countP_append] at hmono
  simp only [List.getElem?_eq_getElem hil] at hi
  rw [List.getElem?_eq_getElem hil] at hmono
  simp only [Option.toList_some, List.countP_singleton, Option.some.injEq] at hmono hi
  rw [hi, hp] at hmono
  simp only [↓reduceIte] at hmono
  omega

/-- An event of a thread of the group, not on the output barrier, made when its output barrier
arrivals equal a passed arrival's ordinal, happens before what follows that passed arrival. -/
theorem before_passed (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    {q : Nat} (hq : q < 2) {h j after pc : Nat}
    (hj : X.IsBarrier (h, j) (q + 10) (some 128) pc) (hpassed : j + 1 < (X.tr h).length)
    (hafter : j < after) (hlen : after < (X.tr h).length) {g s : Nat} {ev : Event}
    (hcta : g / L.block = h / L.block) (hgt : g < L.threads)
    (hw : (g % L.block) / 32 ∈ group q) (hs : X.get (g, s) = some ev)
    (hnb : Execution.isBarId (q + 10) ev = false)
    (hcnt : ((X.tr g).take s).countP (Execution.isBarId (q + 10)) =
      ((X.tr h).take j).countP (Execution.isBarId (q + 10))) :
    baseCausality L X (g, s) (h, after) := by
  obtain ⟨i, pc', hi, hci⟩ := member_arrival hpre hX ht hq hj hpassed (.of_all hagree _) hcta hgt hw
  have hsi : s < i := lt_of_count (es := X.tr g) hs hnb hi (by simp [Execution.isBarId])
    (hcnt.trans hci.symm)
  have hht : h < L.threads := Frame.lt_of_get hX hj
  exact out_baseCausality hpre hX ht hq ⟨hgt, hht, hcta⟩ hi hj hpassed (hci) hsi hafter hlen

/-- A consumer's group, from its output barrier. -/
theorem cons_group (ht : ThreadFacts L X) {g k : Nat} {c : Consumer.D} (hg : g < L.threads)
    (hk : k ≤ (X.tr g).length) (hσ : Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    Consumer.outId L g - 10 < 2 ∧ Consumer.outId L g = Consumer.outId L g - 10 + 10 ∧
      (g % L.block) / 32 ∈ group (Consumer.outId L g - 10) := by
  have hrw := ht.role_warp hg hk hσ
  simp only [roleWarp] at hrw
  simp only [Consumer.outId, Consumer.tidOf] at hrw ⊢
  refine ⟨by omega, by omega, ?_⟩
  simp only [group, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A staging store of slice `n` happens before the proxy fence preceding its group's TMA store
of any later slice or the same slice. -/
theorem store_before_fence (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    {g s h i : Nat} {ew eh : Event}
    {c c' : Consumer.D} (hw : X.get (g, s) = some ew)
    (hσw : Frame.stateAt (code L) X g s = some (some (.inr (.cons c))))
    {a : Acc} {bs : List Byte} (hws : ew.kind = .wr a bs)
    (hti : X.get (h, i) = some eh)
    (hσh : Frame.stateAt (code L) X h i = some (some (.inr (.cons c'))))
    {ma : Nat} {sp : TensorStore.Spec} (hts : eh.kind = .tensorStore ma sp)
    (hcta : g / L.block = h / L.block) (hgrp : Consumer.outId L g = Consumer.outId L h)
    (hlt : Consumer.outBars L g ((X.tr g).take s) < Consumer.outBars L h ((X.tr h).take i)) :
    baseCausality L X (g, s) (h, i - 1) := by
  have hgt : g < L.threads := Frame.lt_of_get hX hw
  have hht : h < L.threads := Frame.lt_of_get hX hti
  obtain ⟨hq, hqid, hwg⟩ := cons_group ht hgt (idx_le hw) hσw
  set q := Consumer.outId L g - 10
  obtain ⟨-, -, htma, -⟩ := ht.cons_out hht hti hσh
  obtain ⟨-, -, -, pcf, hpos, hfence⟩ := htma ma sp hts
  rw [Consumer.outBars_eq, Consumer.outBars_eq, ← hgrp, hqid] at hlt
  have hil : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp hti).1
  obtain ⟨j, r, hjr, hpr, hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId (q + 10))
    (xs := (X.tr h).take i) hlt
  have hji : j < i := by
    have := (List.getElem?_eq_some_iff.mp hjr).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt hji] at hjr
  rw [List.take_take, Nat.min_eq_left hji.le] at hcj
  obtain ⟨rpc, rk⟩ := r
  have hbar : ∃ cnt, rk = .bar (q + 10) cnt := by
    cases rk <;> simp only [Execution.isBarId, Bool.false_eq_true, beq_iff_eq] at hpr
    case bar id' cnt m =>
      cases m
      · exact ⟨cnt, by rw [hpr]⟩
      · subst hpr
        exact (hX.noBarArrive Fact.out (h, j) _ _ _ hjr).elim
  obtain ⟨cnt, rfl⟩ := hbar
  have hjb : X.IsBarrier (h, j) (q + 10) cnt rpc := hjr
  obtain ⟨-, hcnt, -⟩ := out_warp hX ht hjb hht
  subst hcnt
  have hj1 : j ≠ i - 1 := by
    intro heq
    subst heq
    have : (X.tr h)[i - 1]? = some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := hfence
    rw [this] at hjr
    cases hjr
  refine before_passed hpre hX ht hagree hq hjb (by omega) (by omega) (by omega) hcta hgt hwg hw
    ?_ ?_
  · simp [Execution.isBarId, hws]
  · exact hcj.symm ▸ rfl

theorem countP_take_mono (p : Event → Bool) (es : List Event) {a b : Nat} (h : a ≤ b) :
    (es.take a).countP p ≤ (es.take b).countP p :=
  (List.take_sublist_take_left h).countP_le

/-- A trace prefix of the kernel has no `bar.arrive` event. -/
theorem no_arrive_take (hX : Consistent L kernel Prod mem0 X) (g s q : Nat) :
    ∀ ev ∈ (X.tr g).take s, ∀ c, ev.kind ≠ .bar q c .arrive := by
  intro ev hev c hk
  obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take hev)
  obtain ⟨pc, kd⟩ := ev
  simp only at hk
  subst hk
  exact hX.noBarArrive Fact.out (g, k) _ _ _ hk'

/-- A thread's event at `j` with the given count, by the `n`-th occurrence. -/
theorem nth_bar {es : List Event} {q n : Nat} (h : n < es.countP (Execution.isBarId (q + 10)))
    (hna : ∀ ev ∈ es, ∀ c, ev.kind ≠ .bar (q + 10) c .arrive) :
    ∃ j pc cnt, j < es.length ∧ es[j]? = some ⟨pc, .bar (q + 10) cnt⟩ ∧
      (es.take j).countP (Execution.isBarId (q + 10)) = n := by
  obtain ⟨j, r, hjr, hpr, hcj⟩ := MbarRing.Slot.exists_nth_countP _ (xs := es) (c := n) h
  obtain ⟨rpc, rk⟩ := r
  cases rk <;> simp only [Execution.isBarId, Bool.false_eq_true, beq_iff_eq] at hpr
  case bar id' cnt m =>
    subst hpr
    cases m
    · exact ⟨j, rpc, cnt, (List.getElem?_eq_some_iff.mp hjr).1, hjr, hcj⟩
    · exact (hna _ (List.mem_of_getElem? hjr) cnt rfl).elim

/-- The TMA store of slice `n'` has finished reading, observed by its leader's drain wait of any
slice `n ≥ n' + 2`, which happens before every staging store of slice `n`. -/
theorem tma_before_store (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    {g s h i : Nat} {ew eh : Event}
    {c c' : Consumer.D} (hw : X.get (g, s) = some ew)
    (hσw : Frame.stateAt (code L) X g s = some (some (.inr (.cons c))))
    {a : Acc} {bs : List Byte} (hws : ew.kind = .wr a bs)
    (hti : X.get (h, i) = some eh)
    (hσh : Frame.stateAt (code L) X h i = some (some (.inr (.cons c'))))
    {ma : Nat} {sp : TensorStore.Spec} (hts : eh.kind = .tensorStore ma sp)
    (hcta : g / L.block = h / L.block) (hgrp : Consumer.outId L g = Consumer.outId L h)
    (hlt : Consumer.outBars L h ((X.tr h).take i) + 3 ≤ Consumer.outBars L g ((X.tr g).take s)) :
    ∃ w, X.AsyncPresent (h, i) .readsDone ∧ BulkWaitsFor X .read (h, i) w ∧
      baseCausality L X w (g, s) := by
  have hgt : g < L.threads := Frame.lt_of_get hX hw
  have hht : h < L.threads := Frame.lt_of_get hX hti
  obtain ⟨hq, hqid, hwg⟩ := cons_group ht hgt (idx_le hw) hσw
  obtain ⟨hqh, hqid', hwh⟩ := cons_group ht hht (idx_le hti) hσh
  rw [← hgrp] at hqid' hwh hqh
  obtain ⟨hrelw, hstw, -, -, -, -⟩ := ht.cons_out hgt hw hσw
  obtain ⟨hrelh, -, htma, -, -, -⟩ := ht.cons_out hht hti hσh
  obtain ⟨si, i0, el, hsw, -⟩ := hstw a bs hws
  obtain ⟨st, hst, -⟩ := htma ma sp hts
  obtain ⟨hw1, -⟩ := hrelw
  obtain ⟨-, hh2⟩ := hrelh
  simp only [Consumer.D.outPhase, hsw] at hw1
  simp only [Consumer.D.outLag, hst] at hh2
  have hsi := si.isLt
  have hobg := Consumer.outBars_eq L g ((X.tr g).take s)
  have hobh := Consumer.outBars_eq L h ((X.tr h).take i)
  rw [hqid] at hobg
  rw [← hgrp, hqid] at hobh
  have hob1 : 1 ≤ Consumer.outBars L g ((X.tr g).take s) := by omega
  -- the writer's arrival of ordinal `ob - 1`, the slice's first barrier, which it passed
  have hsl : s < (X.tr g).length := (List.getElem?_eq_some_iff.mp hw).1
  obtain ⟨jg, pcg, cntg, hjgl, hjg, hcjg⟩ := nth_bar (q := Consumer.outId L g - 10)
    (es := (X.tr g).take s) (n := Consumer.outBars L g ((X.tr g).take s) - 1)
    (by rw [← hobg]; omega)
    (no_arrive_take hX _ _ _)
  have hjgs : jg < s := by simp only [List.length_take] at hjgl; omega
  rw [List.getElem?_take_of_lt hjgs] at hjg
  rw [List.take_take, Nat.min_eq_left hjgs.le] at hcjg
  have hjgb : X.IsBarrier (g, jg) (Consumer.outId L g - 10 + 10) cntg pcg := hjg
  obtain ⟨-, hcg, -⟩ := out_warp hX ht hjgb hgt
  subst hcg
  -- the leader's arrival of the same ordinal, preceded by its drain wait
  obtain ⟨ih, pch, hih, hcih⟩ := member_arrival hpre hX ht hq hjgb
    (show jg + 1 < (X.tr g).length by omega) (.of_all hagree _) hcta.symm hht hwh
  simp only at hcih
  have hihl : ih < (X.tr h).length := (List.getElem?_eq_some_iff.mp hih).1
  have hih' : X.get (h, ih) = some ⟨pch, .bar (Consumer.outId L g - 10 + 10) (some 128)⟩ := hih
  obtain ⟨dh, hσih⟩ := Frame.event_state ht.sound hX ht.tracked hih' (by simp)
  obtain ⟨ch, rfl⟩ := ht.bar_role hht hih' hσih rfl
  obtain ⟨hrelih, -, -, -, hbarih, hdrain⟩ := ht.cons_out hht hih' hσih
  have hobih := Consumer.outBars_eq L h ((X.tr h).take ih)
  rw [← hgrp, hqid] at hobih
  obtain ⟨hr1, hr2⟩ := hrelih
  have hA : ∃ k, ch.site = .barA k := by
    rcases hbarih _ (some 128) rfl with ⟨-, hid, -⟩ | ⟨⟨k, hk | hk⟩, -⟩
    · have h2 := hgrp
      have h3 := hqh
      simp only [Consumer.outId] at h2 h3 hid
      omega
    · exact ⟨k, hk⟩
    · exfalso
      simp only [Consumer.D.outPhase, hk] at hr1
      have := k.isLt
      omega
  obtain ⟨k, hk⟩ := hA
  simp only [Consumer.D.outLag, hk] at hr2
  obtain ⟨pcw, hpos, hwait⟩ := hdrain k hk
  -- the drain wait's commits equal the barrier's
  have hwl : ih - 1 < (X.tr h).length := by omega
  have hsplit : (X.tr h).take ih = (X.tr h).take (ih - 1) ++ [⟨pcw, .bulkWait .read 1⟩] := by
    have : ih = ih - 1 + 1 := by omega
    conv_lhs => rw [this]
    rw [List.take_add_one]
    have hw' : (X.tr h)[ih - 1]? = some ⟨pcw, .bulkWait .read 1⟩ := hwait
    rw [hw']
    rfl
  have hcw : commits ((X.tr h).take ih) = commits ((X.tr h).take (ih - 1)) := by
    rw [hsplit]
    simp [commits, List.countP_append, isCommit]
  have hbw : ((X.tr h).take ih).countP (Execution.isBarId (Consumer.outId L g - 10 + 10)) =
      ((X.tr h).take (ih - 1)).countP (Execution.isBarId (Consumer.outId L g - 10 + 10)) := by
    rw [hsplit]
    simp [List.countP_append, Execution.isBarId]
  -- the TMA store precedes the drain wait
  have hiw : i < ih - 1 := by
    by_contra hn
    have := countP_take_mono (Execution.isBarId (Consumer.outId L g - 10 + 10)) (X.tr h)
      (show ih - 1 ≤ i by omega)
    omega
  have hti' : X.get (h, i) = some ⟨eh.pc, .tensorStore ma sp⟩ := by
    rw [hti, ← hts]
  have hobs := observes_of_commits (X := X) (g := h) (w := ih - 1) hti' (r := 1) hiw (by omega)
  have hdone : X.AsyncPresent (h, i) .readsDone :=
    Step.BulkWait.stages_of_returned hX ⟨pcw, 1, hwait, hobs⟩
      (by show ih - 1 + 1 < (X.tr h).length; omega) .readsDone (by simp [GroupWaitStages, hti'])
  refine ⟨(h, ih - 1), hdone, ⟨pcw, 1, hwait, hobs⟩, ?_⟩
  have hsame : SameCta L h g := ⟨hht, hgt, hcta.symm⟩
  exact out_baseCausality hpre hX ht hq hsame hih' hjgb (by omega) (by rw [hcih]) (by omega)
    hjgs hsl

/-- A staging store happens before every staging store of its group in a later slice. -/
theorem store_before_store (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hagree : AllResponsesAgree L X)
    {g s g' s' : Nat} {ew ew' : Event}
    {c : Consumer.D} (hw : X.get (g, s) = some ew)
    (hσw : Frame.stateAt (code L) X g s = some (some (.inr (.cons c))))
    {a : Acc} {bs : List Byte} (hws : ew.kind = .wr a bs)
    (hw' : X.get (g', s') = some ew')
    (hcta : g / L.block = g' / L.block) (hgrp : Consumer.outId L g = Consumer.outId L g')
    (hlt : Consumer.outBars L g ((X.tr g).take s) < Consumer.outBars L g' ((X.tr g').take s')) :
    baseCausality L X (g, s) (g', s') := by
  have hgt : g < L.threads := Frame.lt_of_get hX hw
  have hgt' : g' < L.threads := Frame.lt_of_get hX hw'
  obtain ⟨hq, hqid, hwg⟩ := cons_group ht hgt (idx_le hw) hσw
  have hobg := Consumer.outBars_eq L g ((X.tr g).take s)
  have hobg' := Consumer.outBars_eq L g' ((X.tr g').take s')
  rw [hqid] at hobg
  rw [← hgrp, hqid] at hobg'
  have hsl : s' < (X.tr g').length := (List.getElem?_eq_some_iff.mp hw').1
  obtain ⟨j, pcj, cntj, hjl, hj, hcj⟩ := nth_bar (q := Consumer.outId L g - 10)
    (es := (X.tr g').take s') (n := Consumer.outBars L g ((X.tr g).take s)) (by omega)
    (no_arrive_take hX _ _ _)
  have hjs : j < s' := by simp only [List.length_take] at hjl; omega
  rw [List.getElem?_take_of_lt hjs] at hj
  rw [List.take_take, Nat.min_eq_left hjs.le] at hcj
  have hjb : X.IsBarrier (g', j) (Consumer.outId L g - 10 + 10) cntj pcj := hj
  obtain ⟨-, hcnt, -⟩ := out_warp hX ht hjb hgt'
  subst hcnt
  exact before_passed hpre hX ht hagree hq hjb (by omega) hjs hsl hcta hgt hwg hw
    (by simp [Execution.isBarId, hws]) (by rw [hcj, ← hobg])
end OutputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

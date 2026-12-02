-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Protocol.Values.Results
public import Kernels.InklingRelDecode.Proof.Protocol.Values.KvByte
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.BarRound
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
import Lemmas.Tcgen05.TcFence
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Protocol.Bar.Groups
import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Lemmas.Tcgen05.TcMmaF16Sum
import Lemmas.Tcgen05.TcMmaZeroMask
import Lemmas.Tcgen05.TcMmaRead
import Lemmas.Tcgen05.TcMmaResultLayout
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Kernels.InklingRelDecode.Proof.Softmax.PollStep
import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Epilogue.Strict.Lane
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap

/-! ## Protocol.Values.LdsSource -/

section

public section

/-! # The source of a score load is step 7 of the block of its round

The load of round `r` has the last QK step of block `r` before it (`ld_s_cand`), and a QK MMA of
block `r + 2` follows the load (`ld_s_late`). A write of the cell after the last step of block `r`
and before the load would be a QK step of block `r`, and a QK step is issued once per round. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A score load of round `r` takes its word from step 7 of block `r`.** -/
public theorem ld_s_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hG : SyncGuarded L kernel X)
    {t k0 a vals sh j src r} (he : X.get (t, k0) = some ⟨1265, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1)
    (hrs : ReadSource L X .ld src (t, k0) (tcDataCell L t sh a j))
    (hsm : X.MmaCell src (tcDataCell L t sh a j)) :
    ∃ g k7, src = (g, k7) ∧ g / L.block = t / L.block ∧ QkAt X g k7 7 ∧
      V5.pollRound 2462 ((X.tr g).take k7) = r + 1 := by
  have words : RoleBytes L X := fun h => Shared.role_bytes hp hX h
  obtain ⟨r0, hj64, lt, s1', s3, cellEq⟩ := ld_s_cell hp hX hf base he hj
  obtain ⟨⟨g, kw⟩, hw0, hwb0, r', b, s1c, cnt, parb, dst, sc, acc, mask, gw, q1⟩ :=
    ld_s_cand hp hX hf hu safe base rows init he hj 7
  have hr' : r' = r := by omega
  subst hr'
  simp only at q1 gw hwb0 hw0
  obtain ⟨b2, hdb, q1', q2', -⟩ := Mma.Export.qk_block hp hX hf base gw ⟨7, rfl⟩
  have hbb : b2 = b := by omega
  subst hbb
  have hmw : X.MmaCell (g, kw) (tcDataCell L t sh a j) := mma_of_write gw hw0
  obtain ⟨_, _, _, _, _, _, cw0, -⟩ := mma_write_cell hp hX hf base hmw
  have cw : t / L.block = g / L.block := by
    rw [cellEq] at cw0
    exact cw0
  have hwe : (g, kw) ≠ (t, k0) := fun h => by rw [h, he] at gw; cases gw
  have hbr : b2 = r' := by
    by_contra hne
    have big : r' / 2 < b2 / 2 := by omega
    have late := ld_s_late hp hX hf safe base rows init he lt s1 gw cw q2' (by omega) big
    have late' : ReadBefore L X .ld (t, k0) (g, kw) := Or.inl late
    exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep late' hwe).trans hwb0.tcStep)
  obtain ⟨hne, -, hsw, hmaster, -⟩ := readSource_ld.mp hrs
  rcases hmaster (g, kw) hw0 with h | h | h | ⟨-, -, -, a', v', sh', pc', hst⟩
  · exact ⟨g, kw, h.symm, cw.symm, ⟨dst, sc, acc, mask, gw⟩, by rw [q1, hbr]⟩
  · exfalso
    obtain ⟨hthr, -⟩ := mma_wb hp hX hf base hmw hsm
    have lt1 := mma_wb_lt hp hX hf base hG hmw hsm h
    obtain ⟨gs, ks⟩ := src
    simp only at hthr lt1
    subst hthr
    obtain ⟨pcs, ds, ss, as, ms, hes, cts, dls, dhs, -, -, kind⟩ := mma_write_cell hp hX hf base hsm
    rw [cellEq] at dls dhs
    dsimp only at dls dhs
    obtain ⟨j2, hpcs, -⟩ : ∃ j2 : Fin 8, pcs = Lib.qkIssue j2 ∧ True := by
      rcases kind with ⟨j2, hpcs, -⟩ | ⟨-, -, hd256, -⟩
      · exact ⟨j2, hpcs, trivial⟩
      · exfalso
        split_ifs at dls <;> omega
    obtain ⟨b', hd', q1s, q2s, -⟩ := Mma.Export.qk_block hp hX hf base hes ⟨j2, hpcs⟩
    have hmono := poll_round_mono (X := X) (g := g) lt1.le
    have par : b' % 2 = r' % 2 := by split_ifs at dls dhs <;> omega
    have hb'r : b' = r' := by
      by_contra hne'
      have big : r' / 2 < b' / 2 := by omega
      have late := ld_s_late hp hX hf safe base rows init he lt s1 hes cts q2s par big
      have late' : ReadBefore L X .ld (t, k0) (g, ks) := Or.inl late
      have hne2 : (g, ks) ≠ (t, k0) := fun h => by rw [h, he] at hes; cases hes
      exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep late' hne2).trans hsw.tcStep)
    have hqs : QkAt X g ks j2 := ⟨ds, ss, as, ms, by rw [← hpcs]; exact hes⟩
    have hqw : QkAt X g kw 7 := ⟨dst, sc, acc, mask, gw⟩
    have rr : V5.pollRound 2462 ((X.tr g).take kw) =
      V5.pollRound 2462 ((X.tr g).take ks) := by omega
    rcases Nat.lt_or_ge j2.val 7 with h7 | h7
    · obtain ⟨kk, ltk, d3, s3', a3, m3, getk, qk⟩ :=
        Mma.Export.qk_prior hp hX hf words hu gw rfl j2 h7
      have := qk_unique hp hX hf words ⟨d3, s3', a3, m3, getk⟩ hqs (by omega)
      omega
    · have : j2 = 7 := Fin.ext (by omega)
      subst this
      have := qk_unique hp hX hf words hqw hqs rr
      omega
  · exfalso
    have late' : ReadBefore L X .ld (t, k0) (g, kw) := Or.inl h
    exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep late' hwe).trans hwb0.tcStep)
  · cases get_tc_inj gw hst

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
end
end

/-! ## Protocol.Values.LdoSource -/

section

public section

/-! # The PV step an accumulator load reads

The accumulator load of round `r` polls the done slot with `r - 1` earlier polls, so it observes the
`r`-th done commit of the MMA lane, whose ordinal is at least `r` (the earlier commits have distinct
smaller ordinals); the last PV step of that ordinal is before the commit. A PV step of an ordinal
above `r` follows the load, so the ordinal is `r`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.MbarRing PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem Protocol.Scalar
open PTX.V5.Domain (commitsTo)
open PTX.V5.Core (countP_take_mono)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The `u`-th done commit of a lane has a PV ordinal above `u`.** -/
theorem done_ordinal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (words : RoleBytes L X) {c g ic : Nat} {sp}
    (hy : g < L.threads) (warp : g % L.block / 32 = 7)
    (he : X.get (g, ic) = some ⟨2548, .tc (.commit sp)⟩) :
    ((X.tr g).take ic).countP (commitsTo (Object.done.loc L c)) + 1 ≤
      V5.pollRound 2510 ((X.tr g).take ic) := by
  have pos := (Mma.Export.done_shuffles hp hX hf warp he).1
  have := Lib.count_le_tags (es := (X.tr g).take ic) (p := commitsTo (Object.done.loc L c))
    (n := V5.pollRound 2510 ((X.tr g).take ic) - 1)
    (fun j => V5.pollRound 2510 (((X.tr g).take ic).take j) - 1) ?_ ?_
  · omega
  · intro j e atJ kind
    obtain ⟨ji, atJ'⟩ := take_event atJ
    obtain ⟨sp', get⟩ := Protocol.P.done_receipt hp hX hf rows hy atJ' kind
    obtain ⟨pos', -⟩ := Mma.Export.done_shuffles hp hX hf warp get
    have mono : V5.pollRound 2510 ((X.tr g).take j) ≤ V5.pollRound 2510 ((X.tr g).take ic) :=
      (List.take_sublist_take_left ji.le).countP_le (p := V5.okPollAt 2510)
    have ne : V5.pollRound 2510 ((X.tr g).take j) ≠
      V5.pollRound 2510 ((X.tr g).take ic) := fun h => by
      have := Mma.Export.done_unique hp hX hf words warp get he h
      omega
    rw [List.take_take, Nat.min_eq_left ji.le]
    omega
  · intro j j' e f ekh ek ejh ej eq
    obtain ⟨ji, ek'⟩ := take_event ekh
    obtain ⟨ji', ej'⟩ := take_event ejh
    obtain ⟨sp1, get1⟩ := Protocol.P.done_receipt hp hX hf rows hy ek' ek
    obtain ⟨sp2, get2⟩ := Protocol.P.done_receipt hp hX hf rows hy ej' ej
    obtain ⟨p1, -⟩ := Mma.Export.done_shuffles hp hX hf warp get1
    obtain ⟨p2, -⟩ := Mma.Export.done_shuffles hp hX hf warp get2
    rw [List.take_take, List.take_take, Nat.min_eq_left ji.le, Nat.min_eq_left ji'.le] at eq
    exact Mma.Export.done_unique hp hX hf words warp get1 get2 (by omega)

/-- **An accumulator load of round `r` has the last PV step of ordinal `r` written before it.** -/
theorem ld_o_pv7 (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh r}
    (he : X.get (t, k0) = some ⟨2260, .tc (.ld a vals sh)⟩)
    (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1) :
    ∃ g kR, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧
      V5.pollRound 2510 ((X.tr g).take kR) = r ∧ WriteBefore L X (g, kR) (t, k0) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  obtain ⟨r0, -, s1', s2, -, -, rpos⟩ := Proof.Export.ld_round hp hX hf base he rfl (.inr rfl)
  have hr0 : r0 = r := by omega
  subst hr0
  have r1 := rpos rfl
  simp at s2
  have lt := Proof.Export.tc_data_lane hp hX hf he rfl
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t / L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  have lpos := Protocol.Scalar.count rows ht Object.done k0
  change V5.okPolls (Object.done.loc L (t / L.block)) ((X.tr t).take k0) =
    Object.done.visits (V5.pollRound 2239 ((X.tr t).take k0)) at lpos
  rw [s2] at lpos
  have vis : Object.done.visits r0 = (r0 + 1 - 1 - 0) / 1 := rfl
  obtain ⟨jp, pcj, pj, acq, scj, hjk, hwj, hq⟩ := UnitHandoff.exists_poll
    (m := Object.done.loc L (t / L.block)) (h := t) (f := k0) (c := r0 - 1)
    (by rw [lpos, vis]; omega)
  obtain ⟨hy, cy, wy⟩ := Protocol.KV.leader_warp (X := X) hp hc (by decide : 7 < 8)
  have O := notification hp hX hf rows init (c := t / L.block) (.inr rfl)
  obtain ⟨ic, pc', sp, rank, hget, hm, -, hcnt, -, -⟩ := O.observes hX
    (lane_reach hp hX hf safe rows init words hc lt rfl (.inr rfl)) hwj hq
  obtain ⟨sp', get2⟩ := Protocol.P.done_receipt (c := t / L.block) hp hX hf rows hy hget
    (by simp [commitsTo, hm])
  have ordl := done_ordinal hp hX hf rows words (c := t / L.block) hy wy get2
  obtain ⟨kR, ltk, d', s', a', m', gw, q⟩ := Mma.Export.done_history hp hX hf words hu get2
  have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  have hcnt' : ((X.tr (Protocol.KV.leader L X (t / L.block) 7)).take ic).countP
      (commitsTo (Object.done.loc L (t / L.block))) = r0 - 1 := hcnt
  simp only at ordl q
  have mono := countP_take_mono (commitsTo (Object.done.loc L (t / L.block)))
    (X.tr (Protocol.KV.leader L X (t / L.block) 7)) ltk.le
  have wb : WriteBefore L X (Protocol.KV.leader L X (t / L.block) 7, kR) (t, k0) :=
    .of_done (mma_done_lane hp hX hf safe rows init words hc (o := Object.done) (Or.inr rfl) lt
      rfl hwj hq gw rfl (mono.trans hcnt.le)
      (.single (.inl (po_of_source_not_access rfl hjk lent (by rw [hwj]; rfl)))))
  have ord : V5.pollRound 2510 ((X.tr (Protocol.KV.leader L X (t / L.block) 7)).take kR) = r0 := by
    have hge : r0 ≤
      V5.pollRound 2510 ((X.tr (Protocol.KV.leader L X (t / L.block) 7)).take ic) := by
      omega
    by_contra hne
    have big : r0 <
      V5.pollRound 2510 ((X.tr (Protocol.KV.leader L X (t / L.block) 7)).take kR) := by
      omega
    have rb := ld_pv_big hp hX hf safe base rows init he s1 gw cy.symm rfl big
    have ne : (Protocol.KV.leader L X (t / L.block) 7, kR) ≠ (t, k0) := fun h => by
      rw [h, he] at gw
      simp at gw
    exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep rb ne).trans wb.tcStep)
  exact ⟨_, kR, by rw [cy], ⟨d', s', a', m', gw⟩, ord, wb⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QkElems -/

section

public section

/-! # The B elements of the QK issues, named

The B element of a QK issue is the cache element of its block (the round of the issue), step and
position (`qk_b_elem`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX

/-- The step index of the QK issue at a program counter. -/
@[expose] def qkStep (pc : Nat) : Nat := [2483, 2486, 2488, 2490, 2492, 2494, 2496, 2498].idxOf pc

theorem qkStep_qkIssue : ∀ j : Fin 8, qkStep (Lib.qkIssue j) = j.val := by decide

/-- The step of the QK issue `i`. -/
@[expose]
def qkStepOf (X : Execution) (i : EvId) : Nat := ((X.get i).map (fun e => qkStep e.pc)).getD 0

/-- The B element of the QK issue `i` at row `row`, column `k`. -/
@[expose]
noncomputable def qkB (Q : Params) (L : Launch) (X : Execution) (i : EvId) (row k : Nat) : ℝ :=
  kvElem Q L (i.1 / L.block) (V5.pollRound 2462 ((X.tr i.1).take i.2) - 1) 0 (row / 64)
    (qkStepOf X i / 4) (16 * (qkStepOf X i % 4) + k) (row % 64)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The `Eb` hypothesis of `ld_s_real`.** -/
theorem qk_b_ideal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {i d s acc mask ops row k} (hq : QkIssue X i) (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (hrow : row < 128) (hk : k < 16) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row k = .ok (qkB Q L X i row k) := by
  obtain ⟨g, k0⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨pc', d', s', acc', mask', he', j, hj⟩ := hq
  obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  obtain ⟨b, -, hb, -⟩ := Mma.Export.qk_block hp hX hf base he ⟨j, hj⟩
  have := qk_b_elem hp hX hf rows init words hu nub form base he hops hj hrow hk hb
  simp only [qkB, qkStepOf, he, Option.map_some, Option.getD_some, hj, qkStep_qkIssue]
  rw [this]
  simp [hb]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QkA -/

section

public section

/-! # The A elements of a QK MMA are the query elements

The A byte of step `j` at row `row` and column `kk` is a byte of the word the prologue lane
`8 (row % 16) + 2 (j % 4) + kk / 8` stored (`qk_a_geom`), and that word holds the query elements
(`query_word_exact`), or zero for a row that does not load. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX

/-- The A element of the QK issue `i` at row `row`, column `k`: the query element, or zero for a
row that does not load. -/
@[expose]
noncomputable def qkA (Q : Params) (L : Launch) (X : Execution) (i : EvId) (row k : Nat) : ℝ :=
  open Classical in
  if Lib.QRowValid Q L (i.1 / L.block) row then
    Lib.qMat Q L (i.1 / L.block) row (16 * qkStepOf X i + k) else 0

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A byte of the A operand of a QK MMA** is the byte of the query element (or of zero). -/
theorem qk_a_byte (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k pc dst s acc mask ops} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) {j : Fin 8} (hj : pc = Lib.qkIssue j)
    {row kk byte : Nat} (hrow : row < 64) (hk : kk < 16) (hb : byte < 2) :
    (Lib.QRowValid Q L (g / L.block) row → ops.a[2 * (row * 16 + kk) + byte]? =
      some (some ((Value.float .bf16
        (Lib.qMat Q L (g / L.block) row (16 * j.val + kk))).byteAt byte))) ∧
    (¬ Lib.QRowValid Q L (g / L.block) row → ops.a[2 * (row * 16 + kk) + byte]? =
      some (some (Value.bits 32 (BitVec.ofNat 64 0), 2 * (kk % 2) + byte))) := by
  obtain ⟨b, -, -, -, -, desc⟩ := Mma.Export.qk_block hp hX hf base he ⟨j, hj⟩
  obtain ⟨-, hsa, -⟩ := desc j hj
  obtain ⟨-, hlo, -, b2, hd⟩ := Mma.Export.columns hp hX hf base he
  have ne : ∀ j j' : Fin 8, Lib.qkIssue j ≠ Lib.pvIssue j' := by decide
  obtain ⟨hat, hD⟩ : s.aTmem = none ∧ s.descriptor = Lib.qkDesc := by
    rcases hd with ⟨j', -, -, hat, hD⟩ | ⟨j', hpc, -⟩
    · exact ⟨hat, hD⟩
    · exact absurd (hj.symm.trans hpc) (ne j j')
  have hl := Lib.qk_a_addr hD hat hsa hrow hk hb
  obtain ⟨g1, k1, a1, bs1, i1, get1, cov, sz, -, ob⟩ :=
    query_byte hp hX hf (query_tile hp hX hf words) he hops hl
  obtain ⟨jw, loc, pair, zero⟩ := Prologue.Export.query_word_exact hp hX hf get1
  have lane := Prologue.Export.query_lane hp hX hf get1
  obtain ⟨-, ct, lo, hi⟩ := cov
  simp only [sz, loc] at ct lo hi
  simp only [wbyte, loc] at ob
  have al := hp.sharedAlignment
  generalize hO : TensorSwizzle.offset .b128 0 (((L.sharedBase + 196608) / 16 +
    (2 * (j.val % 4) + 512 * (j.val / 4))) * 16 + (128 * (row % 8) + 1024 * (row / 8) + 2 * kk) +
    byte) = O at lo hi ob
  obtain ⟨hi1, ht1, hw1, hb1⟩ := Lib.qk_a_geom (t := g1 % L.block) (i := i1.val) (w := jw.val)
    (b := O - (L.sharedBase + Lib.qSwz (g1 % L.block) + (196608 + 2048 * Lib.qGroup i1.val) +
      4 * jw.val)) al j.isLt hrow hk hb lane i1.isLt jw.isLt (by omega) (by omega)
  have hc : g1 / L.block = g / L.block := ct.symm.trans hlo
  have hrw : Lib.qTileRow (g1 % L.block) (i1.val / 2) = row := by
    unfold Lib.qTileRow
    generalize g1 % L.block = t at ht1
    omega
  have hv' : Lib.QValid Q L g1 (i1.val / 2) = Lib.QRowValid Q L (g / L.block) row := by
    unfold Lib.QValid
    rw [hrw, hc]
  have idx : O - (L.sharedBase + Lib.qSwz (g1 % L.block) + (196608 + 2048 * Lib.qGroup i1.val) +
      4 * jw.val) = 2 * (kk % 2) + byte := hb1
  rw [idx] at ob
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  swap
  · rw [ob, zero (by rw [hv']; exact hv) _ (by omega)]
  have pr := pair (by rw [hv']; exact hv) byte hb
  rw [ob]
  have pos := Lib.qElem_pos (Q := Q) (L := L) (g := g1) j.isLt hrow hk ht1
  rcases Nat.mod_two_eq_zero_or_one kk with h2 | h2
  · rw [h2, Nat.mul_zero, Nat.zero_add, pr.1,
      show 8 * i1.val + 2 * jw.val = 8 * (2 * (row / 16) + j.val / 4) + 2 * (kk % 8 / 2) +
        kk % 2 by omega, pos, hc]
  · rw [h2, Nat.mul_one, pr.2,
      show 8 * i1.val + 2 * jw.val + 1 = 8 * (2 * (row / 16) + j.val / 4) + 2 * (kk % 8 / 2) +
        kk % 2 by omega, pos, hc]

/-- **The `Ea` hypothesis of `ld_s_real`.** -/
theorem qk_a_ideal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {i d s acc mask ops row k} (hq : QkIssue X i) (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (hrow : row < 64) (hk : k < 16) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok (qkA Q L X i row k) := by
  obtain ⟨g, k0⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨pc', d', s', acc', mask', he', j, hj⟩ := hq
  obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  have byte := fun z (hz : z < 2) => qk_a_byte hp hX hf words base he hops hj hrow hk hz
  simp only [qkA, qkStepOf, he, Option.map_some, Option.getD_some, hj, qkStep_qkIssue]
  by_cases hv : Lib.QRowValid Q L (g / L.block) row
  · simp only [hv, ↓reduceIte]
    exact TcMma.element_of_bytes (Or.inr rfl) fun z hz => (byte z hz).1 hv
  · simp only [hv, ↓reduceIte]
    exact Lib.zero_elem (p := 2 * (k % 2)) (by omega) (by simpa using (byte 0 (by omega)).2 hv)
      ((byte 1 (by omega)).2 hv)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QkSum -/

section

public section

/-! # The real a QK step leaves is the sum of the steps of its block

Step `j` of a QK block accumulates on step `j - 1` of the same round (`qk_source`), and step 0
overwrites. So the real of step `j` is the sum over the steps `i ≤ j` of the sixteen products of
step `i`, all at one position of the one cell. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

private theorem result_inj {s s' : OperandSpec} {base row col row' col' : Nat} {cell : Cell}
    (hm : s.descriptor.m = 64) (hg : s.descriptor.group = .one) (hw : s.descriptor.ws = false)
    (hm' : s'.descriptor.m = 64) (hg' : s'.descriptor.group = .one)
    (hw' : s'.descriptor.ws = false) (hl : base / 2 ^ 16 = 0)
    (h : resultCell s base row col = some cell) (h' : resultCell s' base row' col' = some cell) :
    row = row' ∧ col = col' := by
  have hh : halfDatapath s.descriptor = true := by simp [halfDatapath, hm, hg, hw]
  have hh' : halfDatapath s'.descriptor = true := by simp [halfDatapath, hm', hg', hw']
  unfold resultCell at h h'
  dsimp only at h h'
  split at h <;> split at h'
  · rename_i c1 c2
    obtain ⟨-, -, r1, -⟩ := c1
    obtain ⟨-, -, r2, -⟩ := c2
    simp only [hm, hg, hm', hg', hl] at h h' r1 r2
    simp only [CtaGroup.size] at h h'
    have e := h.trans h'.symm
    simp at e
    omega
  all_goals simp at h h'

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A cell has one position in the MMAs that write it.** -/
theorem mma_pos_eq (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {x y : EvId} {cell : Cell} {d s acc mask row col d' s' acc' mask' row' col'}
    (hx : X.MmaIssue x d s acc mask) (hy : X.MmaIssue y d' s' acc' mask')
    (px : writeCell s d mask row col = some cell)
    (py : writeCell s' d' mask' row' col' = some cell) :
    x.1 = y.1 ∧ row = row' ∧ col = col' := by
  obtain ⟨p1, h1⟩ := hx
  obtain ⟨p2, h2⟩ := hy
  obtain ⟨_, dx, sx, ax, mx, _, dy, sy, ay, my, hx, hy, thr, hd, hdesc, hlo, hhi, hm, hg, hw, hl⟩ :=
    mma_acc_eq hp hX hf base ⟨d, s, acc, mask, row, col, ⟨p1, h1⟩, px⟩
      ⟨d', s', acc', mask', row', col', ⟨p2, h2⟩, py⟩
  have e1 := get_tc_inj h1 hx
  have e2 := get_tc_inj h2 hy
  simp only [TcKind.mma.injEq] at e1 e2
  obtain ⟨rfl, rfl, -, -⟩ := e1
  obtain ⟨rfl, rfl, -, -⟩ := e2
  exact ⟨thr, result_inj hm hg hw (hdesc ▸ hm) (hdesc ▸ hg) (hdesc ▸ hw) hl
    (writeCell_resultCell px) (hd ▸ writeCell_resultCell py)⟩

/-- A real of an MMA's result is in a cell the MMA writes. -/
theorem res_real_cell {a b : EvId → Nat → Nat → ℝ} {sv : EvId → Cell → ℝ} {i : EvId}
    {cell : Cell} {r : ℝ} (h : ResReal L X a b sv i cell r) : X.MmaCell i cell := by
  cases h with
  | overwrite issue position => exact ⟨_, _, _, _, _, _, issue, position⟩
  | accumulate issue position => exact ⟨_, _, _, _, _, _, issue, position⟩
  | stored issue position => exact ⟨_, _, _, _, _, _, issue, position⟩

/-- **A QK step issues its accumulator flag by its index**: step 0 overwrites, later steps
accumulate. -/
theorem qk_acc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k d s acc mask} {j : Fin 8}
    (he : X.get (g, k) = some ⟨Lib.qkIssue j, .tc (.mma d s acc mask)⟩) :
    acc = decide (j.val ≠ 0) := by
  obtain ⟨_, _, _, _, _, h⟩ := Mma.Export.qk_block hp hX hf base he ⟨j, rfl⟩
  exact (h j rfl).1

/-- **The real of a QK step is the sum of the products of the steps of its block**, up to it. -/
theorem qk_sum (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) {a b : EvId → Nat → Nat → ℝ} {sv : EvId → Cell → ℝ}
    {g : Nat} :
    ∀ n {k : Nat} {j : Fin 8} {cell : Cell} {r : ℝ}, j.val = n → QkAt X g k j →
      ResReal L X a b sv (g, k) cell r →
      ∃ ks : Nat → Nat, ks j.val = k ∧ ∃ row col,
        (∀ i : Fin 8, i.val ≤ j.val → QkAt X g (ks i.val) i ∧
          V5.pollRound 2462 ((X.tr g).take (ks i.val)) = V5.pollRound 2462 ((X.tr g).take k) ∧
          ∃ d s acc mask, X.MmaIssue (g, ks i.val) d s acc mask ∧
            writeCell s d mask row col = some cell) ∧
        r = ∑ i ∈ Finset.range (j.val + 1), ∑ kk ∈ Finset.range 16,
          a (g, ks i) row kk * b (g, ks i) col kk := by
  intro n
  induction n with
  | zero =>
    intro k j cell r hj hq h
    obtain ⟨d1, s1, a1, m1, e1⟩ := hq
    cases h with
    | overwrite issue position =>
      rename_i d s mask row col
      refine ⟨fun _ => k, rfl, row, col, fun i hi => ?_, by simp [hj]⟩
      have : i = j := Fin.ext (by omega)
      subst this
      exact ⟨⟨d1, s1, a1, m1, e1⟩, rfl, d, s, false, mask, issue, position⟩
    | accumulate issue position previous provenance =>
      obtain ⟨pc, e2⟩ := issue
      rw [e1] at e2
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2
      obtain ⟨-, -, -, rfl, -⟩ := e2
      have := qk_acc hp hX hf base e1
      simp [hj] at this
    | stored issue position written provenance =>
      obtain ⟨pc, e2⟩ := issue
      rw [e1] at e2
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2
      obtain ⟨-, -, -, rfl, -⟩ := e2
      have := qk_acc hp hX hf base e1
      simp [hj] at this
  | succ n ih =>
    intro k j cell r hj hq h
    obtain ⟨d1, s1, a1, m1, e1⟩ := hq
    have hacc := qk_acc hp hX hf base e1
    have hj1 : j.val ≠ 0 := by omega
    simp only [hj1, ne_eq, not_false_eq_true, decide_true] at hacc
    subst hacc
    let j' : Fin 8 := ⟨n, by omega⟩
    have hjj : j'.val + 1 = j.val := by simp [j']; omega
    cases h with
    | overwrite issue position =>
      obtain ⟨pc, e2⟩ := issue
      rw [e1] at e2
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2
      obtain ⟨-, -, -, hf', -⟩ := e2
      cases hf'
    | stored issue position written provenance =>
      rename_i d0 s0 mask0 row0 col0 source0
      have hrd : X.MmaReadCell (g, k) cell := ⟨d0, s0, mask0, row0, col0, issue,
        writeCell_resultCell position⟩
      exact (qk_nostore hp hX hf hu safe base rows init hG
        ⟨_, d1, s1, true, m1, e1, j, rfl⟩ hrd provenance written).elim
    | accumulate issue position previous provenance =>
      rename_i d0 s0 mask0 row0 col0 source0 r1
      have hrd : X.MmaReadCell (g, k) cell := ⟨d0, s0, mask0, row0, col0, issue,
        writeCell_resultCell position⟩
      obtain ⟨pc, e2⟩ := issue
      have e2' := e2
      rw [e1] at e2'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2'
      obtain ⟨-, rfl, rfl, -, rfl⟩ := e2'
      obtain ⟨kR, hsrc, hqR, hrR⟩ := qk_source hp hX hf hu base hG e1 hrd provenance
        (res_real_cell previous) hjj
      subst hsrc
      obtain ⟨ks, hks, row, col, facts, hsum⟩ := ih (j := j') rfl hqR previous
      obtain ⟨-, -, d2, s2, a2, m2, i2, p2⟩ := facts j' le_rfl
      obtain ⟨-, rfl, rfl⟩ := mma_pos_eq hp hX hf base ⟨pc, e2⟩ i2 position p2
      refine ⟨Function.update ks j.val k, Function.update_self .., row0, col0, fun i hi => ?_, ?_⟩
      · by_cases hij : i.val = j.val
        · have : i = j := Fin.ext hij
          subst this
          rw [Function.update_self]
          exact ⟨⟨d1, s1, true, m1, e1⟩, rfl, d1, s1, true, m1, ⟨pc, e2⟩, position⟩
        · rw [Function.update_of_ne hij]
          obtain ⟨q, rr, rest⟩ := facts i (by omega)
          exact ⟨q, rr.trans (hrR.trans rfl), rest⟩
      · have hj'v : j'.val = n := rfl
        rw [hj'v] at hsum
        rw [hsum, hj, Finset.sum_range_succ _ (n + 1)]
        have hc : ∀ i ∈ Finset.range (n + 1), ∑ kk ∈ Finset.range 16,
            a (g, Function.update ks (n + 1) k i) row0 kk *
              b (g, Function.update ks (n + 1) k i) col0 kk =
            ∑ kk ∈ Finset.range 16, a (g, ks i) row0 kk * b (g, ks i) col0 kk := fun i hi => by
          rw [Function.update_of_ne (by simp at hi; omega)]
        rw [Finset.sum_congr rfl hc, Function.update_self, add_comm]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
end
end

/-! ## Protocol.Values.LdSrc -/

section

public section

/-! # The word an accumulator load returns, from its source

An accumulator load (the round's or the epilogue's) takes its word from the last PV step of an
ordinal the caller names (`ld_src_pv7`: no other writer of the cell is the source), and the word is
the `ResReal` of that step (`ld_pv_real`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The MMA writers of the cell of an accumulator load are PV steps. -/
theorem pv_of_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {i : EvId} {cell : Cell}
    (hm : X.MmaCell i cell) (col : 256 ≤ cell.column) : PvIssue X i := by
  obtain ⟨pc, d, s, acc, mask, he, -, lo, hi, -, -, kind⟩ := mma_write_cell hp hX hf base hm
  rcases kind with ⟨j, -, hd, -⟩ | ⟨j, hpc, -⟩
  · omega
  · exact ⟨pc, d, s, acc, mask, he, j, hpc⟩

/-- **The source of an accumulator load is the last PV step the caller names.** `bound`: a PV step
written before the load is of an ordinal at most the step's; `late`: a rescale store of the load's
thread is before the step or after the load. -/
theorem ld_src_pv7 (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k0 pc a vals sh j}
    (hpc : pc = 2260 ∨ pc = 2607) (he : X.get (t, k0) = some ⟨pc, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) {g kR d7 s7 a7 m7}
    (gw : X.get (g, kR) = some ⟨Lib.pvIssue 7, .tc (.mma d7 s7 a7 m7)⟩)
    (cy : g / L.block = t / L.block) (wbw : WriteBefore L X (g, kR) (t, k0))
    (bound : ∀ {k2 j2 d2 s2 a2 m2},
      X.get (g, k2) = some ⟨Lib.pvIssue j2, .tc (.mma d2 s2 a2 m2)⟩ →
      WriteBefore L X (g, k2) (t, k0) →
      V5.pollRound 2510 ((X.tr g).take k2) ≤ V5.pollRound 2510 ((X.tr g).take kR))
    (late : ∀ {k2 a2 v2}, X.get (t, k2) = some ⟨2328, .tc (.st a2 v2 (.s16x32bx2 64))⟩ →
      StoreDoneBefore L X (t, k2) (g, kR) ∨ ReadBefore L X .ld (t, k0) (t, k2))
    {src : EvId} (hrs : ReadSource L X .ld src (t, k0) (tcDataCell L t sh a j)) :
    src = (g, kR) := by
  obtain ⟨kk, -, rfl, rfl, hj64, lt, cellEq⟩ := ld_o_cell hp hX hf base he hpc hj
  have wcell : X.MmaCell (g, kR) (tcDataCell L t (.s16x32bx2 64) (256 + kk * 2 ^ 21) j) := by
    rw [cellEq]
    exact pv_cell_write hp hX hf base gw cy hj64
  have col : 256 ≤ (tcDataCell L t (.s16x32bx2 64) (256 + kk * 2 ^ 21) j).column := by
    rw [cellEq]
    dsimp only
    omega
  have cyc : ∀ {x y : EvId}, Relation.TransGen (TcStep L X) x y →
      Relation.TransGen (TcStep L X) y x → False := fun h1 h2 =>
    tcStep_acyclic hX hG _ (h1.trans h2)
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨g2, k2⟩ := src
  obtain ⟨hne, hw, hwb, hmaster, -⟩ := readSource_ld.mp hrs
  have nld : ∀ {e : EvId} {pc d s acc mask},
      X.get e = some ⟨pc, .tc (.mma d s acc mask)⟩ → e ≠ (t, k0) :=
    fun {e} {pc d s acc mask} h hh => by
    rw [hh, he] at h
    simp at h
  rcases hmaster (g, kR) (.inl wcell) with h | h | h | ⟨-, -, -, a2, v2, sh2, pc2, hst⟩
  · exact h.symm
  · exfalso
    rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hsm | hsc
    · obtain ⟨hthr, -⟩ := mma_wb hp hX hf base wcell hsm
      have lt2 := mma_wb_lt hp hX hf base hG wcell hsm h
      simp only at hthr lt2
      subst hthr
      obtain ⟨pc2, d2, s2, acc2, mask2, he2, j2, hpc2⟩ := pv_of_cell hp hX hf base hsm col
      subst hpc2
      have le2 := bound he2 hwb
      have j8 := j2.isLt
      have atS : PvAt X g k2 j2 := ⟨d2, s2, acc2, mask2, he2⟩
      have atW : PvAt X g kR 7 := ⟨d7, s7, a7, m7, gw⟩
      rcases Nat.lt_or_ge (pvKey X g k2 j2) (pvKey X g kR 7) with hlt | hge
      · have := pv_key_lt hp hX hf words hu atW atS hlt
        omega
      · unfold pvKey at hge
        have jj : j2 = 7 := Fin.ext (by have h7 : (7 : Fin 8).val = 7 := rfl; omega)
        subst jj
        have := pv_unique hp hX hf words atS atW (by omega)
        omega
    · obtain ⟨a', vals', sh', jj, ⟨pcs, hy⟩, hlen, hc⟩ := hsc
      obtain ⟨lts, -, k1 | k1⟩ := st_write_cell hp hX hf base (x := (g2, k2))
        (cell := tcDataCell L t (.s16x32bx2 64) (256 + kk * 2 ^ 21) j)
        ⟨a', vals', sh', jj, ⟨pcs, hy⟩, hlen, hc⟩
      · obtain ⟨a1, v1, ba, w, j1, g1, ha1, hba, hj1, hc1⟩ := k1
        obtain ⟨-, c2, -⟩ := p_cols (L := L) (g := g2) (w := w) hba hj1
        rw [← ha1, ← hc1] at c2
        omega
      · obtain ⟨a2, v2, w, j2, g2', ha, hj2, hc2⟩ := k1
        rw [ha] at hc2
        have c1 := congrArg Cell.cta hc2
        rw [cell_split L t 256 64 kk j (by omega), cell_split L g2 256 64 w j2 (by omega)] at c1
        dsimp only at c1
        have cw : t = g2 := split_thread (L := L) (off := 64) (ba := 256) (by omega)
          (by omega) (by omega) lt lts c1 hc2
        subst cw
        have ne : (t, k2) ≠ (t, k0) := fun hh => by
          simp at hh
          rw [hh, he] at g2'
          simp at g2'
        rcases late g2' with sd | rb
        · exact cyc sd.tcStep h.tcStep
        · exact cyc (ReadBefore.tcStep rb ne) hwb.tcStep
  · have late : ReadBefore L X .ld (t, k0) (g, kR) := Or.inl h
    exact (cyc (ReadBefore.tcStep late (nld gw)) wbw.tcStep).elim
  · rw [gw] at hst
    simp at hst

/-- **An accumulator load whose source is a last PV step returns that step's real.** -/
theorem ld_pv_real (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hws : WritesSafe L X)
    (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    (words : RoleBytes L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) (W : Iface.PWords X)
    {pw : Nat → Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) {t k0 pc a vals sh j}
    (hpc : pc = 2260 ∨ pc = 2607) (he : X.get (t, k0) = some ⟨pc, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) {Φ : Nat → Nat → Prop}
    (hsrc : ∀ {src}, ReadSource L X .ld src (t, k0) (tcDataCell L t sh a j) →
      ∃ g kR, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧ Φ g kR ∧ src = (g, kR))
    (valid : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane)) :
    ∃ g kR r1, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧ Φ g kR ∧
      ResReal L X (pvA L X pw) (pvB Q L X) (svOf L X) (g, kR) (tcDataCell L t sh a j) r1 ∧
      vals[j]? = some (.float .f32 r1) := by
  have E := pv_elements hp hX hf hu safe base rows init hG hws ht hmd words nub form W hR
  have V := pv_vals hp hX hf hu safe base rows init hG hws ht hmd words nub form W P hR
  obtain ⟨kk, -, rfl, rfl, hj64, lt, cellEq⟩ := ld_o_cell hp hX hf base he hpc hj
  have col : 256 ≤ (tcDataCell L t (.s16x32bx2 64) (256 + kk * 2 ^ 21) j).column := by
    rw [cellEq]
    dsimp only
    omega
  have hl : LoadCell L X (t, k0) j (tcDataCell L t (.s16x32bx2 64) (256 + kk * 2 ^ 21) j) :=
    ⟨_, vals, _, ⟨pc, he⟩, hj, rfl⟩
  have hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      X.MmaCell i (tcDataCell L t (.s16x32bx2 64) (256 + kk * 2 ^ 21) j) →
      WriteBefore L X i (t, k0) → CompletedValues L Assumptions.all X i := by
    intro i d s acc mask hi hmc hwb hdi c ⟨d2, s2, a2, m2, r2, c2, hi2, hp2⟩
    obtain ⟨g, k⟩ := i
    obtain ⟨r, hr⟩ := results hp hX hf hu safe base rows init hG hws ht hmd E
      (pv_closed hp hX hf base) k g d2 s2 a2 m2 r2 c2 c (pv_of_cell hp hX hf base hmc col) hi2
      hp2 hdi
    exact ⟨_, hr⟩
  obtain ⟨src, value, hrs, hw, hdone⟩ :=
    ld_source_done hp hX hf hu safe base rows init hG hws ht hCV hl
  obtain ⟨g, kR, cy, pat, hΦ, hsrc'⟩ := hsrc hrs
  subst hsrc'
  obtain ⟨d7, s7, a7, m7, gw⟩ := pat
  rcases hw with hres | hst | hcp | hsh
  · obtain ⟨r1, hv, rr⟩ := result_real hp hX hf base hG V
      (fun hd hi hw hv => pv_link hp hX hf base hd hi hw hv) (pv_closed hp hX hf base) hres
      ⟨_, d7, s7, a7, m7, gw, 7, rfl⟩ (hdone (result_cell hres)) valid
    subst hv
    exact ⟨g, kR, r1, cy, ⟨d7, s7, a7, m7, gw⟩, hΦ, rr,
      LoadReadOk.f32 hX.tcRead.1 ⟨pc, he⟩ hl hrs (.inl hres)⟩
  · obtain ⟨a', vals', sh', j', ⟨pc', hst⟩, -⟩ := hst
    rw [gw] at hst
    simp at hst
  · obtain ⟨c, _, _, _, _, _, _, hp', -⟩ := hcp
    exact (Lib.no_cp hX _ _ hp').elim
  · obtain ⟨_, _, ⟨⟨sp, hp', -⟩, -⟩, -⟩ := hsh
    exact (Tmem.no_shift hX _ _ hp').elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.LdsReal -/

section

public section

/-! # The word a score load returns is the sum of the products of its block

The word of the score load of round `r` is the `ResReal` of step 7 of block `r` (`ld_s_source`,
`result_real`), which is the sum over the eight steps of the block of the sixteen products of the
step (`qk_sum`), at the one position of the cell. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A score load's word as a sum over the steps of a block.** `a` and `b` are the reals of the
operand elements of the QK issues. -/
public theorem ld_s_real (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    {a b : EvId → Nat → Nat → ℝ}
    (Ea : ∀ {i d s acc mask ops row k}, QkIssue X i → X.MmaIssue i d s acc mask →
      X.async.mmaDone i = true → X.async.mmaOperands i = some ops → row < 64 → k < 16 →
      Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok (a i row k))
    (Eb : ∀ {i d s acc mask ops row k}, QkIssue X i → X.MmaIssue i d s acc mask →
      X.async.mmaDone i = true → X.async.mmaOperands i = some ops → row < 128 → k < 16 →
      Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row k = .ok (b i row k))
    {t k0 ta vals sh j r} (he : X.get (t, k0) = some ⟨1265, .tc (.ld ta vals sh)⟩)
    (hj : j < vals.length) (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1) :
    ∃ (g : Nat) (ks : Nat → Nat) (row col : Nat), g / L.block = t / L.block ∧
      QkAt X g (ks 7) 7 ∧ V5.pollRound 2462 ((X.tr g).take (ks 7)) = r + 1 ∧
      (∀ i : Fin 8, QkAt X g (ks i.val) i ∧ V5.pollRound 2462 ((X.tr g).take (ks i.val)) = r + 1 ∧
        ∃ d s acc mask, X.MmaIssue (g, ks i.val) d s acc mask ∧
          writeCell s d mask row col = some (tcDataCell L t sh ta j)) ∧
      vals[j]? = some (.float .f32 (∑ i ∈ Finset.range 8, ∑ kk ∈ Finset.range 16,
        a (g, ks i) row kk * b (g, ks i) col kk)) := by
  obtain ⟨src, r0, hrs, hres, hdone, hv⟩ := ld_s_result hp hX hf hu safe base rows init hG hws
    ht hmd words nub form he hj
  obtain ⟨g, k7, rfl, hg, hq, hr⟩ := ld_s_source hp hX hf hu safe base rows init hG he hj s1 hrs
    (result_cell hres)
  obtain ⟨d, s, acc, mask, e7⟩ := id hq
  have E : ElementVals (QkIssue X) L X a b (fun _ _ => 0) (fun _ _ => True) :=
    { b := fun hd hi hdn ho hr' hk => Eb hd hi hdn ho hr' hk
      a := fun hd _ hi hdn ho hr' hk => Ea hd hi hdn ho hr' hk
      store := fun {i src cell old} hd hrd hs' hv' =>
        absurd (store_cell hv')
          (fun hc => qk_nostore hp hX hf hu safe base rows init hG hd hrd hs' hc) }
  have hqi : QkIssue X (g, k7) := ⟨_, d, s, acc, mask, e7, 7, rfl⟩
  obtain ⟨r1, hr1, rr⟩ := result_real hp hX hf base hG E
    (CellOk := fun _ => True) (fun _ _ _ _ => trivial) (qk_closed hp hX hf base) hres hqi hdone
    trivial
  obtain ⟨ks, hks, row, col, facts, hsum⟩ := qk_sum hp hX hf hu safe base rows init hG
    (a := a) (b := b) (sv := fun _ _ => 0) 7 (j := 7) rfl hq rr
  have f7 := facts 7 (by decide)
  refine ⟨g, ks, row, col, hg, ?_, ?_, fun i => ?_, ?_⟩
  · exact f7.1
  · have hk7 : ks 7 = k7 := hks
    rw [hk7]
    exact hr
  · have hi : i.val ≤ 7 := by have := i.isLt; omega
    have hk7 : ks 7 = k7 := hks
    exact ⟨(facts i hi).1, by rw [(facts i hi).2.1]; exact hr, (facts i hi).2.2⟩
  · rw [hv, show r0 = r1 from (Value.float.inj hr1).2, hsum]
    rfl

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
end
end

/-! ## Protocol.Values.PvSum -/

section

public section

/-! # The real of a PV step is the sum of the products of the steps of its ordinal

Step `j` of a PV ordinal accumulates on step `j - 1` of the same ordinal (`pv_source`); step `0`
overwrites (ordinal `1`) or accumulates on the last step of the ordinal before it, or on the
rescale store of its round. So the real of step `j` is the sum over the steps `i ≤ j` of the
sixteen products of step `i`, all at one position of the one cell, plus the real the ordinal starts
from (`PvBase`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- What the first step of PV ordinal `ord` starts from: nothing (ordinal `1`), the real of the
last step of the ordinal before it, or the word of the rescale store of its round. -/
@[expose]
def PvBase (L : Launch) (X : Execution) (a b : EvId → Nat → Nat → ℝ) (sv : EvId → Cell → ℝ)
    (g ord : Nat) (cell : Cell) (r0 : ℝ) : Prop :=
  (ord = 1 ∧ r0 = 0) ∨ (2 ≤ ord ∧ ((∃ kR, PvAt X g kR 7 ∧
    V5.pollRound 2510 ((X.tr g).take kR) = ord - 1 ∧ ResReal L X a b sv (g, kR) cell r0 ∧
      ∀ st, ¬ RescaleAt L X st (ord - 1) cell) ∨
    ∃ st, RescaleAt L X st (ord - 1) cell ∧ r0 = sv st cell))

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The real of a PV step is the sum of the products of the steps of its ordinal**, up to it. -/
theorem pv_sum (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hG : SyncGuarded L kernel X)
    (tie : RescaleLd X) {a b : EvId → Nat → Nat → ℝ} {sv : EvId → Cell → ℝ} {g : Nat} :
    ∀ n {k : Nat} {j : Fin 8} {cell : Cell} {r : ℝ}, j.val = n → PvAt X g k j →
      ResReal L X a b sv (g, k) cell r →
      ∃ ks : Nat → Nat, ks j.val = k ∧ ∃ row col,
        (∀ i : Fin 8, i.val ≤ j.val → PvAt X g (ks i.val) i ∧
          V5.pollRound 2510 ((X.tr g).take (ks i.val)) = V5.pollRound 2510 ((X.tr g).take k) ∧
          ∃ d s acc mask, X.MmaIssue (g, ks i.val) d s acc mask ∧
            writeCell s d mask row col = some cell) ∧
        ∃ r0, r = ∑ i ∈ Finset.range (j.val + 1), ∑ kk ∈ Finset.range 16,
          a (g, ks i) row kk * b (g, ks i) col kk + r0 ∧
          PvBase L X a b sv g (V5.pollRound 2510 ((X.tr g).take k)) cell r0 := by
  intro n
  induction n with
  | zero =>
    intro k j cell r hj hq h
    obtain ⟨d1, s1, a1, m1, e1⟩ := hq
    obtain ⟨b0, pb, hacc, -⟩ := Mma.Export.pv_acc hp hX hf base e1 ⟨j, rfl⟩
    have hacc := hacc j rfl
    have j0 : ¬ j.val ≠ 0 := by omega
    simp only [j0, false_or] at hacc
    obtain ⟨b1, -, pb1, hb1, -⟩ := Mma.Export.pv_block hp hX hf base e1 ⟨j, rfl⟩
    have hb : b1 = b0 := by omega
    subst hb
    cases h with
    | overwrite issue position =>
      rename_i d s mask row col
      refine ⟨fun _ => k, by simp, row, col, fun i hi => ?_, 0, by simp [hj], ?_⟩
      · have : i = j := Fin.ext (by omega)
        subst this
        exact ⟨⟨d1, s1, a1, m1, e1⟩, rfl, d, s, false, mask, issue, position⟩
      · left
        obtain ⟨pc, e2⟩ := issue
        rw [e1] at e2
        simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2
        obtain ⟨-, -, -, rfl, -⟩ := e2
        rw [pb]
        have : ¬ 2 ≤ b1 := by simpa using hacc
        exact ⟨by omega, rfl⟩
    | accumulate issue position previous provenance =>
      rename_i d0 s0 mask0 row0 col0 source0 r1
      have hrd : X.MmaReadCell (g, k) cell := ⟨d0, s0, mask0, row0, col0, issue,
        writeCell_resultCell position⟩
      obtain ⟨pc, e2⟩ := issue
      have e2' := e2
      rw [e1] at e2'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2'
      obtain ⟨-, rfl, rfl, ha1, rfl⟩ := e2'
      subst ha1
      obtain ⟨b2, hc⟩ := (pv_source hp hX hf hu safe base rows init hG tie e1 hrd provenance).2
        (by omega)
      rcases hc with ⟨kR, hs, pat, rr, hno⟩ | hres
      · rw [hs] at previous
        refine ⟨fun _ => k, by simp, row0, col0, fun i hi => ?_, r1, by simp [hj], ?_⟩
        · have : i = j := Fin.ext (by omega)
          subst this
          exact ⟨⟨d1, s1, true, m1, e1⟩, rfl, d1, s1, true, m1, ⟨pc, e2⟩, position⟩
        · exact .inr ⟨b2, .inl ⟨kR, pat, rr, previous, hno⟩⟩
      · exfalso
        obtain ⟨sa, sv', ssh, sj, sy, -⟩ := hres
        obtain ⟨dd, ss, aa, mm, row, col, ⟨pc', hm⟩, -⟩ := res_real_cell previous
        rw [sy] at hm
        simp at hm
    | stored issue position written provenance =>
      rename_i d0 s0 mask0 row0 col0 source0
      have hrd : X.MmaReadCell (g, k) cell := ⟨d0, s0, mask0, row0, col0, issue,
        writeCell_resultCell position⟩
      obtain ⟨pc, e2⟩ := issue
      have e2' := e2
      rw [e1] at e2'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2'
      obtain ⟨-, rfl, rfl, ha1, rfl⟩ := e2'
      subst ha1
      obtain ⟨b2, hc⟩ := (pv_source hp hX hf hu safe base rows init hG tie e1 hrd provenance).2
        (by omega)
      rcases hc with ⟨kR, hs, pat, rr, hno⟩ | hres
      · exfalso
        obtain ⟨sa, sv', ssh, sj, ⟨pc', sy⟩, -⟩ := written
        obtain ⟨dd, ss, aa, mm, hm⟩ := pat
        rw [hs] at sy
        rw [sy] at hm
        simp at hm
      · refine ⟨fun _ => k, by simp, row0, col0, fun i hi => ?_, sv source0 cell,
          by simp [hj], ?_⟩
        · have : i = j := Fin.ext (by omega)
          subst this
          exact ⟨⟨d1, s1, true, m1, e1⟩, rfl, d1, s1, true, m1, ⟨pc, e2⟩, position⟩
        · exact .inr ⟨b2, .inr ⟨source0, hres, rfl⟩⟩
  | succ n ih =>
    intro k j cell r hj hq h
    obtain ⟨d1, s1, a1, m1, e1⟩ := hq
    obtain ⟨b0, pb, hacc, -⟩ := Mma.Export.pv_acc hp hX hf base e1 ⟨j, rfl⟩
    have hacc := hacc j rfl
    have j1 : j.val ≠ 0 := by omega
    simp only [j1, ne_eq, not_false_eq_true, true_or, decide_true] at hacc
    subst hacc
    cases h with
    | overwrite issue position =>
      obtain ⟨pc, e2⟩ := issue
      rw [e1] at e2
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2
      obtain ⟨-, -, -, hf', -⟩ := e2
      cases hf'
    | stored issue position written provenance =>
      rename_i d0 s0 mask0 row0 col0 source0
      have hrd : X.MmaReadCell (g, k) cell := ⟨d0, s0, mask0, row0, col0, issue,
        writeCell_resultCell position⟩
      obtain ⟨pc, e2⟩ := issue
      have e2' := e2
      rw [e1] at e2'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2'
      obtain ⟨-, rfl, rfl, -, rfl⟩ := e2'
      obtain ⟨kR, j', hjj, hs, pat, hrR⟩ := (pv_source hp hX hf hu safe base rows init hG tie e1
        hrd provenance).1 (by omega)
      exfalso
      obtain ⟨sa, sv', ssh, sj, ⟨pc', sy⟩, -⟩ := written
      obtain ⟨dd, ss, aa, mm, hm⟩ := pat
      rw [hs] at sy
      rw [sy] at hm
      simp at hm
    | accumulate issue position previous provenance =>
      rename_i d0 s0 mask0 row0 col0 source0 r1
      have hrd : X.MmaReadCell (g, k) cell := ⟨d0, s0, mask0, row0, col0, issue,
        writeCell_resultCell position⟩
      obtain ⟨pc, e2⟩ := issue
      have e2' := e2
      rw [e1] at e2'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2'
      obtain ⟨-, rfl, rfl, -, rfl⟩ := e2'
      obtain ⟨kR, j', hjj, hs, pat, hrR⟩ := (pv_source hp hX hf hu safe base rows init hG tie e1
        hrd provenance).1 (by omega)
      subst hs
      obtain ⟨ks, hks, row, col, facts, r0, hsum, hbase⟩ := ih (j := j') (by omega) pat previous
      obtain ⟨-, -, d2, s2, a2, m2, i2, p2⟩ := facts j' le_rfl
      obtain ⟨-, rfl, rfl⟩ := mma_pos_eq hp hX hf base ⟨pc, e2⟩ i2 position p2
      rw [hrR] at hbase
      refine ⟨Function.update ks j.val k, Function.update_self .., row0, col0, fun i hi => ?_,
        r0, ?_, hbase⟩
      · by_cases hij : i.val = j.val
        · have : i = j := Fin.ext hij
          subst this
          rw [Function.update_self]
          exact ⟨⟨d1, s1, true, m1, e1⟩, rfl, d1, s1, true, m1, ⟨pc, e2⟩, position⟩
        · rw [Function.update_of_ne hij]
          obtain ⟨q, rr, rest⟩ := facts i (by omega)
          exact ⟨q, rr.trans hrR, rest⟩
      · have hj'v : j'.val = n := by omega
        rw [hj'v] at hsum
        rw [hsum, hj, Finset.sum_range_succ _ (n + 1)]
        have hc : ∀ i ∈ Finset.range (n + 1), ∑ kk ∈ Finset.range 16,
            a (g, Function.update ks (n + 1) k i) row0 kk *
              b (g, Function.update ks (n + 1) k i) col0 kk =
            ∑ kk ∈ Finset.range 16, a (g, ks i) row0 kk * b (g, ks i) col0 kk := fun i hi => by
          rw [Function.update_of_ne (by simp at hi; omega)]
        rw [Finset.sum_congr rfl hc, Function.update_self]
        ring

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.LdeReal -/

section

public section

/-! # The word the epilogue's load returns

The epilogue's load takes its word from the last PV step of the last ordinal (`ld_e_pv7`): the
other writers of the cell are earlier PV steps, and the rescale stores of rounds below the number
of blocks, all before that step. The word is the `ResReal` of that step. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- **No rescale store has a round of the last block or later.** -/
@[expose] def RescaleBound (Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ t k a vals sh, X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩ →
    V5.pollRound 1257 ((X.tr t).take k) ≤ Lib.blocksOf Q L (t / L.block)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **No rescale store has a round of the last block or later**, proved. -/
theorem rescale_bound (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : RescaleBound Q L X :=
  fun _ _ _ _ _ he => Softmax.Export.rescale_round_le hp hX hf he

/-- **The source of the epilogue's load is the last PV step of the last ordinal.** -/
theorem ld_e_src (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (RB : RescaleBound Q L X)
    {t k0 a vals sh j} (he : X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) {src : EvId}
    (hrs : ReadSource L X .ld src (t, k0) (tcDataCell L t sh a j)) :
    ∃ g kR, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧
      V5.pollRound 2510 ((X.tr g).take kR) = Lib.blocksOf Q L (t / L.block) ∧ src = (g, kR) := by
  obtain ⟨g, kR, cy, ⟨d7, s7, a7, m7, gw⟩, ordN, wbw⟩ := ld_e_pv7 hp hX hf hu rows init he
  refine ⟨g, kR, cy, ⟨d7, s7, a7, m7, gw⟩, ordN,
    ld_src_pv7 hp hX hf hu hG base (Or.inr rfl) he hj gw cy wbw ?_ ?_ hrs⟩
  · intro k2 j2 d2 s2 a2 m2 he2 _
    obtain ⟨-, -, -, -, -, -, warp, -⟩ := Mma.Export.pv_block hp hX hf base he2 ⟨j2, rfl⟩
    have le2 := Mma.Export.pv_ordinal_le hp hX hf warp he2
    rw [ordN, ← cy]
    exact le2
  · intro k2 a2 v2 g2'
    have tc : isTcColl ⟨2328, .tc (.st a2 v2 (.s16x32bx2 64))⟩ = true := rfl
    obtain ⟨rs, ws, s1s, -, -, -⟩ := Proof.Export.st_round hp hX hf base g2' tc (.inr rfl)
    have small : rs < Lib.blocksOf Q L (t / L.block) := by
      have := RB t k2 a2 v2 (.s16x32bx2 64) g2'
      omega
    exact .inl (store_pv_before hp hX hf safe base rows init g2' s1s gw cy.symm ordN small)

/-- **The epilogue's load returns the real of the last PV step of the last ordinal.** -/
theorem ld_e_real (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hws : WritesSafe L X)
    (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    (words : RoleBytes L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) (W : Iface.PWords X)
    {pw : Nat → Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) (RB : RescaleBound Q L X)
    {t k0 a vals sh j} (he : X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length)
    (valid : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane)) :
    ∃ g kR r1, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧
      V5.pollRound 2510 ((X.tr g).take kR) = Lib.blocksOf Q L (t / L.block) ∧
      ResReal L X (pvA L X pw) (pvB Q L X) (svOf L X) (g, kR) (tcDataCell L t sh a j) r1 ∧
      vals[j]? = some (.float .f32 r1) :=
  ld_pv_real hp hX hf hu safe hG base rows init hws ht hmd words nub form W P hR (Or.inr rfl) he hj
    (fun hrs => ld_e_src hp hX hf hu safe hG base rows init RB he hj hrs) valid

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.LdoReal -/

section

public section

/-! # The word an accumulator load of a round returns

The load of round `r` takes its word from the last PV step of ordinal `r` (`ld_o_pv7`): the other
writers of the cell are earlier PV steps, and the rescale stores of earlier rounds, all before it,
or later ones, after the load. The word is the `ResReal` of that step. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- Every accumulator load of a round precedes every rescale store of its round, in a thread. -/
@[expose] def LdBeforeSt (X : Execution) : Prop :=
  ∀ t kl k a' ov sh' a vals sh,
    X.get (t, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩ →
    X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩ →
    V5.pollRound 1257 ((X.tr t).take kl) = V5.pollRound 1257 ((X.tr t).take k) → kl < k

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The source of an accumulator load of round `r` is the last PV step of ordinal `r`.** -/
theorem ld_o_src (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (ord : LdBeforeSt X)
    {t k0 a vals sh j r} (he : X.get (t, k0) = some ⟨2260, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1) {src : EvId}
    (hrs : ReadSource L X .ld src (t, k0) (tcDataCell L t sh a j)) :
    ∃ g kR, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧
      V5.pollRound 2510 ((X.tr g).take kR) = r ∧ src = (g, kR) := by
  obtain ⟨g, kR, cy, ⟨d7, s7, a7, m7, gw⟩, ord7, wbw⟩ := ld_o_pv7 hp hX hf hu safe hG base rows
    init he s1
  have ht : t < L.threads := V5.Frame.lt_of_get hX he
  refine ⟨g, kR, cy, ⟨d7, s7, a7, m7, gw⟩, ord7,
    ld_src_pv7 hp hX hf hu hG base (Or.inl rfl) he hj gw cy wbw ?_ ?_ hrs⟩
  · intro k2 j2 d2 s2 a2 m2 he2 hwb
    by_contra big
    have rb := ld_pv_big hp hX hf safe base rows init he s1 he2 cy.symm rfl (by omega)
    have ne : (g, k2) ≠ (t, k0) := fun hh => by
      rw [hh, he] at he2
      simp at he2
    exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep rb ne).trans hwb.tcStep)
  · intro k2 a2 v2 g2'
    have tc : isTcColl ⟨2328, .tc (.st a2 v2 (.s16x32bx2 64))⟩ = true := rfl
    obtain ⟨rs, ws, s1s, -, -, -⟩ := Proof.Export.st_round hp hX hf base g2' tc (.inr rfl)
    by_cases small : rs < r
    · exact .inl (store_pv_before hp hX hf safe base rows init g2' s1s gw cy.symm ord7 small)
    · refine .inr (.inr ⟨TcMma.sameWarp_self ht, .inl (baseCausality_of_tc_po he rfl ?_
        (List.getElem?_eq_some_iff.mp g2').1), ⟨_, _, _, _, he⟩, ⟨_, _, _, _, g2'⟩⟩)
      rcases Nat.lt_or_ge r rs with gt | eq
      · by_contra le
        have mono : V5.pollRound 1257 ((X.tr t).take k2) ≤ V5.pollRound 1257 ((X.tr t).take k0) :=
          (List.take_sublist_take_left (Nat.le_of_not_lt le)).countP_le (p := V5.okPollAt 1257)
        omega
      · exact ord t k0 k2 _ _ _ _ _ _ he g2' (by omega)

/-- **An accumulator load of round `r` returns the real of the last PV step of ordinal `r`.** -/
theorem ld_o_real (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hws : WritesSafe L X)
    (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    (words : RoleBytes L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) (W : Iface.PWords X)
    {pw : Nat → Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) (ord : LdBeforeSt X)
    {t k0 a vals sh j r} (he : X.get (t, k0) = some ⟨2260, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1)
    (valid : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane)) :
    ∃ g kR r1, g / L.block = t / L.block ∧ PvAt X g kR 7 ∧
      V5.pollRound 2510 ((X.tr g).take kR) = r ∧
      ResReal L X (pvA L X pw) (pvB Q L X) (svOf L X) (g, kR) (tcDataCell L t sh a j) r1 ∧
      vals[j]? = some (.float .f32 r1) :=
  ld_pv_real hp hX hf hu safe hG base rows init hws ht hmd words nub form W P hR (Or.inl rfl) he hj
    (fun hrs => ld_o_src hp hX hf hu safe hG base rows init ord he hj s1 hrs) valid

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.LdsScore -/

section

public section

/-! # A score load returns the specification's score

The eight steps of a block sum the sixteen products each (`ld_s_real`); the A elements are the
query elements (`qk_a_ideal`) and the B elements the key elements of the block (`qk_b_ideal`), so
the sum is `score` of the row's token and head with the key of the column. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem Finset

theorem sum_blocks16 (f : ℕ → ℝ) : ∀ n,
    ∑ d ∈ range (16 * n), f d = ∑ i ∈ range n, ∑ kk ∈ range 16, f (16 * i + kk) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih,
      sum_range_succ (fun i => ∑ kk ∈ range 16, f (16 * i + kk)) n]

/-- **The sum of the products of a block's steps is the specification's score.** -/
theorem qk_score_sum (Q : Params) (L : Launch) (c row col r : Nat) :
    ∑ i ∈ range 8, ∑ kk ∈ range 16, Lib.qMat Q L c row (16 * i + kk) *
        kvElem Q L c r 0 (col / 64) (i / 4) (16 * (i % 4) + kk) (col % 64) =
      score Q ((L.ctaidOf c).get .z) (row / 6) ((L.ctaidOf c).get .y * 6 + row % 6)
        (128 * (Q.splits * r + (L.ctaidOf c).get .x) + col) := by
  have hy : ((L.ctaidOf c).get .y * 6 + row % 6) / group = (L.ctaidOf c).get .y := by
    unfold group
    omega
  unfold score
  rw [hy, show headDim = 16 * 8 by rfl, sum_blocks16]
  refine sum_congr rfl fun i hi => sum_congr rfl fun kk hk => ?_
  have hi8 := mem_range.mp hi
  have hk16 := mem_range.mp hk
  congr 1
  unfold kvElem Params.kVal Params.kvRow
  have e1 : (128 * (Q.splits * r + (L.ctaidOf c).get .x) + col) / 64 =
      2 * (Q.splits * r + (L.ctaidOf c).get .x) + col / 64 := by omega
  have e2 : (128 * (Q.splits * r + (L.ctaidOf c).get .x) + col) % 64 = col % 64 := by omega
  have e3 : 64 * (i / 4) + (16 * (i % 4) + kk) = 16 * i + kk := by omega
  rw [e1, e2, Nat.mul_zero, Nat.zero_add, add_assoc, e3]

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A score load returns the score.** The word of the load of round `r` at the TMEM cell of the
element `(row, col)` of the block's result is the specification's score of the row's token and head
with the key `col` of the block `splits r + x`, for a row that loads. -/
theorem ld_s_score (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    {t k0 ta vals sh j r} (he : X.get (t, k0) = some ⟨1265, .tc (.ld ta vals sh)⟩)
    (hj : j < vals.length) (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1) :
    ∃ row col, row < 64 ∧ col < 128 ∧ (tcDataCell L t sh ta j).cta = t / L.block ∧
      (tcDataCell L t sh ta j).lane = 32 * (row / 16) + row % 16 ∧
      (tcDataCell L t sh ta j).column = 128 * (r % 2) + col ∧
      (Lib.QRowValid Q L (t / L.block) row → vals[j]? = some (.float .f32
        (score Q ((L.ctaidOf (t / L.block)).get .z) (row / 6)
          ((L.ctaidOf (t / L.block)).get .y * 6 + row % 6)
          (128 * (Q.splits * r + (L.ctaidOf (t / L.block)).get .x) + col)))) := by
  obtain ⟨g, ks, row, col, hg, -, rd7, steps, hv⟩ := ld_s_real hp hX hf hu safe base rows init hG
    hws ht hmd words nub form
    (a := qkA Q L X) (b := qkB Q L X)
    (fun hq hi _ ho hr hk => qk_a_ideal hp hX hf words base hq hi ho hr hk)
    (fun hq hi _ ho hr hk => qk_b_ideal hp hX hf rows init words hu nub form base hq hi ho hr hk)
    he hj s1
  obtain ⟨⟨d7, s7, acc7, mask7, e7⟩, r7, d7', s7', acc7', mask7', ⟨pc7, e7'⟩, hw7⟩ := steps 7
  cases Option.some.inj (e7.symm.trans e7')
  obtain ⟨b, hdst, hb, -⟩ := Mma.Export.qk_block hp hX hf base e7 ⟨7, rfl⟩
  obtain ⟨hm, hlo, -, b2, hd⟩ := Mma.Export.columns hp hX hf base e7
  have ne : ∀ j j' : Fin 8, Lib.qkIssue j ≠ Lib.pvIssue j' := by decide
  have hD : s7.descriptor = Lib.qkDesc := by
    rcases hd with ⟨j', -, -, -, hD⟩ | ⟨j', hpc, -⟩
    · exact hD
    · exact absurd hpc (ne 7 j')
  have hbr : b = r := by omega
  obtain ⟨hr, hc, hcell⟩ := Lib.qk_cell hD (hbr ▸ hdst) hm hw7
  refine ⟨row, col, hr, hc, (by rw [hcell]; exact hlo.trans hg), (by rw [hcell]),
    (by rw [hcell]; simp [hdst, hbr]), fun hv' => ?_⟩
  rw [← hg] at hv' ⊢
  have step : ∀ i ∈ range 8, ∀ kk ∈ range 16, qkA Q L X (g, ks i) row kk *
      qkB Q L X (g, ks i) col kk = Lib.qMat Q L (g / L.block) row (16 * i + kk) *
        kvElem Q L (g / L.block) r 0 (col / 64) (i / 4) (16 * (i % 4) + kk) (col % 64) := by
    intro i hi kk _
    obtain ⟨⟨d1, s1, a1, m1, e1⟩, rd, -⟩ := steps ⟨i, mem_range.mp hi⟩
    have st : qkStepOf X (g, ks i) = i := by
      simp [qkStepOf, e1, qkStep_qkIssue]
    simp only [qkA, qkB, st, rd, hv', ↓reduceIte, Nat.add_sub_cancel]
  rw [hv, ← qk_score_sum Q L (g / L.block) row col r]
  congr 2
  exact sum_congr rfl fun i hi => sum_congr rfl (step i hi)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvWords -/

section

-- domain: valid-rows
public section

/-! # What the softmax role owes the accumulator

The probability words `pw` and the rescale factors `al` of a row are the fold's (`FoldWords`); the
words of a rescale store are its factor times the word of the accumulator load before it
(`RescaleAl`); a round without a rescale store covering a cell has factor one (`NoRescaleAl`).
`closedAcc` is the accumulator these give after `n` blocks. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem Lib.SoftRow Finset

/-- The coordinates of a CTA. -/
abbrev ctaZ (L : Launch) (c : Nat) : Nat := (L.ctaidOf c).get .z
abbrev ctaY (L : Launch) (c : Nat) : Nat := (L.ctaidOf c).get .y
abbrev ctaXc (L : Launch) (c : Nat) : Nat := (L.ctaidOf c).get .x

/-- **The probability words and the factors of a row are the fold's.** -/
structure FoldWords (Q : Params) (L : Launch) (pw : Nat → Nat → Nat → Nat → ℝ)
    (al : Nat → Nat → Nat → ℝ) : Prop where
  p : ∀ c row d b κ, Lib.QRowValid Q L c row → κ < 128 → pw c b row κ =
    if 128 * (Q.splits * b + ctaXc L c) + κ ∈
        blockKeys Q (ctaZ L c) (ctaXc L c) (row / 6) b then
      Lib.pExp (Q.scale * log2eF32) (Lib.mUseOf (Q.scale * log2eF32)
        (kBlk Q (ctaZ L c) (ctaXc L c) (row / 6) (ctaY L c * 6 + row % 6) d b)
        (kSt Q (ctaZ L c) (ctaXc L c) (row / 6) (ctaY L c * 6 + row % 6) d b))
        (keyPair Q (ctaZ L c) (row / 6) (ctaY L c * 6 + row % 6) d
          (128 * (Q.splits * b + ctaXc L c) + κ))
    else 0
  a : ∀ c row d b, Lib.QRowValid Q L c row → al c b row =
    stepAlpha (Q.scale * log2eF32)
      (kBlk Q (ctaZ L c) (ctaXc L c) (row / 6) (ctaY L c * 6 + row % 6) d b)
      (kSt Q (ctaZ L c) (ctaXc L c) (row / 6) (ctaY L c * 6 + row % 6) d b)

/-- **A rescale store of a row that loads writes its factor times the load's word.** -/
@[expose]
def RescaleAl (Q : Params) (L : Launch) (X : Execution) (al : Nat → Nat → Nat → ℝ) : Prop :=
  ∀ t k a vals sh kl a' ov sh' jj,
    Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a jj).lane) →
    X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩ →
    X.get (t, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩ →
    V5.pollRound 1257 ((X.tr t).take kl) = V5.pollRound 1257 ((X.tr t).take k) → jj < vals.length →
    ∃ x : ℝ, ov[jj]? = some (.float .f32 x) ∧ vals[jj]? = some (.float .f32
      (al (t / L.block) (V5.pollRound 1257 ((X.tr t).take k) - 1)
        (laneRow (tcDataCell L t sh a jj).lane) * x))

/-- **A cell no rescale store covers in a round that runs has the factor one in it.** -/
@[expose]
def NoRescaleAl (Q : Params) (L : Launch) (X : Execution) (al : Nat → Nat → Nat → ℝ) : Prop :=
  ∀ c b row col, c < L.grid → row < 64 → col < 128 → Lib.QRowValid Q L c row →
    0 < b → b < Q.numIters (ctaZ L c) (ctaXc L c) →
    (∀ st, ¬ RescaleAt L X st b ⟨c, 32 * (row / 16) + row % 16, 256 + col⟩) → al c b row = 1

/-- The accumulator of a row and column after `n` blocks. -/
@[expose] noncomputable def closedAcc (Q : Params) (L : Launch) (pw : Nat → Nat → Nat → Nat → ℝ)
    (al : Nat → Nat → Nat → ℝ) (c row col n : Nat) : ℝ :=
  clAcc (fun k => (keyPair Q (ctaZ L c) (row / 6) (ctaY L c * 6 + row % 6) col k).2)
    (fun b κ => pw c b row κ) (fun b => al c b row) Q.splits (ctaXc L c) n

/-- **The closed form is the fold's numerator** when the words are the fold's. -/
theorem closedAcc_eq {Q : Params} {L : Launch} {pw : Nat → Nat → Nat → Nat → ℝ}
    {al : Nat → Nat → Nat → ℝ} (F : FoldWords Q L pw al) {c row : Nat}
    (v : Lib.QRowValid Q L c row) (col n : Nat) :
    closedAcc Q L pw al c row col n = (kSt Q (ctaZ L c) (ctaXc L c) (row / 6)
      (ctaY L c * 6 + row % 6) col n).o :=
  clAcc_eq Q _ _ _ _ _ n (fun b _ κ hκ => F.p c row col b κ v hκ)
    (fun b _ => F.a c row col b v)

/-- The cache element of a PV step is the value of its key. -/
theorem pv_v_elem (Q : Params) (L : Launch) (c b i kk row col : Nat) (_hi : i < 8) (hk : kk < 16)
    (_hc : col < 128) :
    kvElem Q L c b 1 (i / 4) (col / 64) (col % 64) (16 * (i % 4) + kk) =
      (keyPair Q (ctaZ L c) (row / 6) (ctaY L c * 6 + row % 6) col
        (128 * (Q.splits * b + ctaXc L c) + (16 * i + kk))).2 := by
  have hy : (ctaY L c * 6 + row % 6) / group = ctaY L c := by
    unfold group
    omega
  unfold kvElem keyPair pair Params.vVal Params.kvRow
  rw [hy]
  have e1 : (128 * (Q.splits * b + ctaXc L c) + (16 * i + kk)) / 64 =
      2 * (Q.splits * b + ctaXc L c) + i / 4 := by omega
  have e2 : (128 * (Q.splits * b + ctaXc L c) + (16 * i + kk)) % 64 = 16 * (i % 4) + kk := by
    omega
  have e3 : headDim + col = 128 * 1 + 64 * (col / 64) + col % 64 := by
    show 128 + col = _
    omega
  simp only [e1, e2, add_assoc, e3]

/-- **The sum of the products of a PV block's steps** is the sum over its 128 keys. -/
theorem pv_block_sum (Q : Params) (L : Launch) (pw : Nat → Nat → Nat → Nat → ℝ) (c b row col : Nat)
    (hc : col < 128) :
    ∑ i ∈ range 8, ∑ kk ∈ range 16, pw c b row (16 * i + kk) *
        kvElem Q L c b 1 (i / 4) (col / 64) (col % 64) (16 * (i % 4) + kk) =
      ∑ κ ∈ range 128, pw c b row κ * (keyPair Q (ctaZ L c) (row / 6) (ctaY L c * 6 + row % 6)
        col (128 * (Q.splits * b + ctaXc L c) + κ)).2 := by
  rw [show (128 : Nat) = 16 * 8 from rfl, sum_blocks16 (fun κ => pw c b row κ * (keyPair Q
    (ctaZ L c) (row / 6) (ctaY L c * 6 + row % 6) col (128 * (Q.splits * b + ctaXc L c) + κ)).2) 8]
  refine sum_congr rfl fun i hi => sum_congr rfl fun kk hk => ?_
  rw [pv_v_elem Q L c b i kk row col (mem_range.1 hi) (mem_range.1 hk) hc]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.ScoreEv -/

section

-- domain: valid-rows
public section

/-! # The score loads of a lane return the specification's scores

The load of pc 1265 reads 64 cells of the lane's row, from the column of its half of the round's
score buffer (`ld_s_cell`), and `ld_s_score` says what the cell of a row and column holds. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A score load returns the lane's scores.** -/
theorem score_ev (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X) {g : Nat} :
    Lib.ScoreEv Q L g X := by
  intro k a vals sh he hv j hj
  obtain ⟨-, -, -, -, -, hl64⟩ := ld_static hp hX hf base he
  have hjl : j < vals.length := by omega
  obtain ⟨r, -, lt, s1, -, cellEq⟩ := ld_s_cell hp hX hf base he hjl
  obtain ⟨row, col, hr, hc, -, hlane, hcol, hval⟩ :=
    ld_s_score hp hX hf hu safe base rows init hG hws ht hmd words nub form he hjl s1
  rw [cellEq] at hlane hcol
  simp only [laneOf] at hlane hcol
  have hrow : row = Lib.softRow (g % L.block) := by
    unfold Lib.softRow
    clear cellEq
    omega
  have hcol' : col = 64 * (g % L.block / 16 % 2) + j := by
    clear cellEq
    by_cases h : g % L.block % 32 < 16 <;> simp only [h, ite_true, ite_false] at hcol <;> omega
  subst hrow hcol'
  rw [s1, Nat.add_sub_cancel]
  have := hval hv
  rw [this]
  simp only [Lib.laneScore, Lib.laneHead, Lib.laneKey, add_assoc]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvClosed -/

section

-- domain: valid-rows
public section

/-! # The PV accumulator is the closed form

By induction on the ordinal: the real of the last PV step of ordinal `n + 1` is the sum of the
products of block `n` plus the real the ordinal starts from. That is the real of step 7 of the
ordinal before (no rescale store covers the cell, the factor is one), or the word of the rescale
store of the round, the factor times the word of the load of the round, which is the real of step
7 of the ordinal before again (`ld_o_real`).
-/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem Lib.SoftRow Finset

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A rescale store has the static address and shape. -/
theorem rescale_static (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k a vals sh jj}
    (he : X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩) (hj : jj < vals.length) :
    ∃ w, sh = .s16x32bx2 64 ∧ a = 256 + w * 2 ^ 21 := by
  obtain ⟨-, -, k1 | k2⟩ := st_write_cell hp hX hf base (x := (t, k))
    (cell := tcDataCell L t sh a jj) ⟨a, vals, sh, jj, ⟨2328, he⟩, hj, rfl⟩
  · obtain ⟨a1, v1, ba, w, j1, g1, -⟩ := k1
    rw [he] at g1
    simp at g1
  · obtain ⟨a2, v2, w, j2, g2, ha, -⟩ := k2
    rw [he] at g2
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at g2
    obtain ⟨-, rfl, rfl, rfl⟩ := g2
    exact ⟨w, rfl, ha⟩

/-- **A rescale store and the load before it cover the same cell with one register.** -/
theorem st_ld_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t k kl a vals sh a' ov sh' jj}
    (hs : X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩)
    (hl : X.get (t, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩) (hj : jj < vals.length)
    (hj' : jj < ov.length) : tcDataCell L t sh a jj = tcDataCell L t sh' a' jj := by
  obtain ⟨w, rfl, rfl⟩ := rescale_static hp hX hf base hs hj
  obtain ⟨kk, -, rfl, rfl, hj64, -⟩ := ld_o_cell hp hX hf base hl (.inl rfl) hj'
  rw [cell_split L t 256 64 w jj (by omega), cell_split L t 256 64 kk jj (by omega)]

/-- **The cell a PV step writes**: lane of its row, column of its column in the accumulator. -/
theorem pv_result_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {g k d s acc mask row col cell} {j : Fin 8}
    (he : X.get (g, k) = some ⟨Lib.pvIssue j, .tc (.mma d s acc mask)⟩)
    (hw : writeCell s d mask row col = some cell) :
    row < 64 ∧ col < 128 ∧ cell = ⟨g / L.block, 32 * (row / 16) + row % 16, 256 + col⟩ := by
  obtain ⟨rfl, hD⟩ := pv_cols hp hX hf base he
  obtain ⟨hmask, lo, -⟩ := Mma.Export.columns hp hX hf base he
  obtain ⟨hr, hc, hcell⟩ := Lib.pv_cell hD hmask hw
  exact ⟨hr, hc, by rw [hcell, lo]⟩

/-- The accumulator after `n + 1` blocks from the one after `n`. -/
theorem closedAcc_succ (Q : Params) (L : Launch) (pw : Nat → Nat → Nat → Nat → ℝ)
    (al : Nat → Nat → Nat → ℝ) (c row col n : Nat) :
    closedAcc Q L pw al c row col (n + 1) =
      (∑ κ ∈ range 128, pw c n row κ * (keyPair Q (ctaZ L c) (row / 6)
        (ctaY L c * 6 + row % 6) col (128 * (Q.splits * n + ctaXc L c) + κ)).2) +
      al c n row * closedAcc Q L pw al c row col n := rfl

/-- **The last PV step of ordinal `n + 1` is the closed form** of its cell's row and column. -/
theorem pv_closed_form (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hws : WritesSafe L X)
    (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    (words : RoleBytes L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) (W : Iface.PWords X)
    {pw : Nat → Nat → Nat → Nat → ℝ} {al : Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r)
    (tie : RescaleLd X) (ord : LdBeforeSt X) (RA : RescaleAl Q L X al) (NR : NoRescaleAl Q L X al) :
    ∀ n {g k cell R}, PvAt X g k 7 → V5.pollRound 2510 ((X.tr g).take k) = n + 1 →
      n + 1 ≤ Lib.blocksOf Q L (g / L.block) →
      ResReal L X (pvA L X pw) (pvB Q L X) (svOf L X) (g, k) cell R →
      ∃ row col, row < 64 ∧ col < 128 ∧
        cell = ⟨g / L.block, 32 * (row / 16) + row % 16, 256 + col⟩ ∧
        (Lib.QRowValid Q L (g / L.block) row →
          R = closedAcc Q L pw al (g / L.block) row col (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g k cell R hat hn hlim hres
  obtain ⟨ks, hks, row, col, steps, r0, hsum, hbase⟩ :=
    pv_sum hp hX hf hu safe base rows init hG tie 7 rfl hat hres
  obtain ⟨-, -, d, s, acc, mask, hi7, hw7⟩ := steps 7 le_rfl
  obtain ⟨d0, s0, a0, m0, e0⟩ := hat
  have hk7 : ks (7 : Fin 8).val = k := hks
  rw [hk7] at hi7
  obtain ⟨pc7, e7⟩ := hi7
  have := Option.some.inj (e0.symm.trans e7)
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at this
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := this
  obtain ⟨hrow, hcol, hcell⟩ := pv_result_cell hp hX hf base e0 hw7
  have hgrid : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads, Nat.mul_comm] using V5.Frame.lt_of_get hX e0)
  refine ⟨row, col, hrow, hcol, hcell, fun valid => ?_⟩
  have blk : ∑ i ∈ range ((7 : Fin 8).val + 1), ∑ kk ∈ range 16,
      pvA L X pw (g, ks i) row kk * pvB Q L X (g, ks i) col kk =
      ∑ κ ∈ range 128, pw (g / L.block) n row κ * (keyPair Q (ctaZ L (g / L.block)) (row / 6)
        (ctaY L (g / L.block) * 6 + row % 6) col
          (128 * (Q.splits * n + ctaXc L (g / L.block)) + κ)).2 := by
    rw [← pv_block_sum Q L pw (g / L.block) n row col hcol]
    refine sum_congr rfl fun i hi => sum_congr rfl fun kk _ => ?_
    obtain ⟨⟨d1, s1, a1, m1, e1⟩, rd, -⟩ := steps ⟨i, mem_range.1 hi⟩ (by simp at hi ⊢; omega)
    have st : pvStepOf X (g, ks i) = i := by simp [pvStepOf, e1, pvStep_pvIssue]
    simp only [pvA, pvB, st, rd, hn, Nat.add_sub_cancel]
  rw [hsum, blk, closedAcc_succ]
  rw [hn] at hbase
  suffices hr0 : r0 = al (g / L.block) n row * closedAcc Q L pw al (g / L.block) row col n by
    rw [hr0]
  rcases hbase with ⟨h1, h0⟩ | ⟨h2, ⟨kR, pat, hord, rr, nost⟩ | ⟨st, hresc, hsv⟩⟩
  · obtain rfl : n = 0 := by omega
    rw [h0]
    simp [closedAcc, clAcc]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨row', col', -, -, hcell', hv'⟩ := ih n' (by omega) pat (by omega) (by omega) rr
    obtain ⟨-, hl, hcl⟩ := Cell.mk.inj (hcell.symm.trans hcell')
    obtain rfl : row = row' := by omega
    obtain rfl : col = col' := by omega
    have one := NR (g / L.block) (n' + 1) row col hgrid hrow hcol valid (by omega)
      (show n' + 1 < Lib.blocksOf Q L (g / L.block) by omega)
      (fun st hst => nost st (by rw [hcell]; simpa using hst))
    rw [hv' valid, one, one_mul]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, ks0⟩ := st
    obtain ⟨a, vals, sh, jj, hst, hjj, hcell2, hr2⟩ := hresc
    have r2 : V5.pollRound 1257 ((X.tr t).take ks0) = n' + 1 + 1 := by simpa using hr2
    obtain ⟨kl, -, a', ov, sh', hld, same⟩ := tie t ks0 a vals sh hst
    have cta : g / L.block = t / L.block := by
      have := rescale_cta hp hX hf base (st := (t, ks0)) (r := n' + 1) (cell := cell)
        ⟨a, vals, sh, jj, hst, hjj, hcell2, by omega⟩
      rw [hcell] at this
      exact this
    have hlane : laneRow (tcDataCell L t sh a jj).lane = row := by
      rw [← hcell2, hcell]
      show 16 * ((32 * (row / 16) + row % 16) / 32) + (32 * (row / 16) + row % 16) % 32 = row
      omega
    obtain ⟨x, hov, hvals⟩ := RA t ks0 a vals sh kl a' ov sh' jj (by rw [hlane, ← cta]; exact valid)
      hst hld same hjj
    have hovlen := (List.getElem?_eq_some_iff.mp hov).1
    have hce := st_ld_cell hp hX hf base hst hld hjj hovlen
    have vld : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh' a' jj).lane) := by
      rw [← hce, hlane, ← cta]
      exact valid
    obtain ⟨g', kR', r1, cy', pat', hord', rr', hovr⟩ := ld_o_real hp hX hf hu safe hG base rows
      init hws ht hmd words nub form W P hR ord hld hovlen (r := n' + 1) (by omega) vld
    have hx : x = r1 := by
      rw [hov] at hovr
      simpa using hovr
    obtain ⟨row', col', -, -, hcell', hv'⟩ := ih n' (by omega) pat' hord'
      (by rw [cy', ← cta]; omega) rr'
    obtain ⟨hg', hl, hcl⟩ := Cell.mk.inj (hcell.symm.trans (hcell2.trans (hce.trans hcell')))
    obtain rfl : row = row' := by omega
    obtain rfl : col = col' := by omega
    have hs := svOf_eq hp hX hf base (src := (t, ks0)) (cell := cell)
      (old := .float .f32 (al (t / L.block) (V5.pollRound 1257 ((X.tr t).take ks0) - 1)
        (laneRow (tcDataCell L t sh a jj).lane) * x))
      (r := al (t / L.block) (V5.pollRound 1257 ((X.tr t).take ks0) - 1)
        (laneRow (tcDataCell L t sh a jj).lane) * x)
      ⟨a, vals, sh, jj, ⟨2328, hst⟩, hvals, hcell2⟩ (by simp [valFloat, pure, Except.pure])
    rw [hsv, hs, hlane, r2, ← cta, hx, Nat.add_sub_cancel, hv' (hg' ▸ valid), ← hg']

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.SoftPw -/

section

-- domain: valid-rows
public section

/-! # The probability stores hold the fold's probabilities

Word `jj` of the store of pc 1009 of a row that loads is the pair of the fold's probabilities of the
keys `2 c` and `2 c + 1` of the round's block, `c` the cell's column in its score buffer. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem lane_row_cell (T : Nat) : laneRow (T / 32 % 4 * 32 + T % 32 % 16) = Lib.softRow T := by
  unfold laneRow Lib.softRow
  omega

theorem col_half (T r jj : Nat) :
    r % 2 * 128 + (if T % 32 < 16 then 0 else 32) + jj - 128 * (r % 2) =
      32 * (T / 16 % 2) + jj := by
  split_ifs <;> omega

/-- **A probability store of a valid row writes the fold's probabilities.** -/
theorem pw_store (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    {t k a vals sh jj r}
    (hv : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a jj).lane))
    (get : X.get (t, k) = some ⟨1009, .tc (.st a vals sh)⟩)
    (hr : V5.pollRound 1257 ((X.tr t).take k) = r + 1) (hj : jj < vals.length) :
    vals[jj]? = some (Value.pair
      (Value.float .bf16 (Lib.foldPw Q L (t / L.block) r (laneRow (tcDataCell L t sh a jj).lane)
        (2 * ((tcDataCell L t sh a jj).column - 128 * (r % 2)))))
      (Value.float .bf16 (Lib.foldPw Q L (t / L.block) r (laneRow (tcDataCell L t sh a jj).lane)
        (2 * ((tcDataCell L t sh a jj).column - 128 * (r % 2)) + 1)))) := by
  have lane := Export.tc_data_lane hp hX hf get (by rfl)
  obtain ⟨r', w, h1, -, -, sta⟩ := Export.st_round hp hX hf base get (by rfl) (Or.inl rfl)
  obtain rfl : r = r' := by omega
  simp only [tcStatic, Lib.opStatic, Lib.bcastOffset] at sta
  simp at sta
  obtain ⟨ha, hsh⟩ := sta
  have cs : tcDataCell L t sh a jj = ⟨t / L.block, t % L.block / 32 % 4 * 32 +
      laneOf L t % 16, r % 2 * 128 + (if laneOf L t < 16 then 0 else 32) + jj⟩ := by
    rw [ha, hsh]
    exact cell_split L t (r % 2 * 128) 32 ((Lib.word w).toNat % 4) jj (by omega)
  have hrow : laneRow (tcDataCell L t sh a jj).lane = Lib.softRow (t % L.block) := by
    rw [cs]
    exact lane_row_cell _
  have hcol : (tcDataCell L t sh a jj).column - 128 * (r % 2) =
      32 * (t % L.block / 16 % 2) + jj := by
    rw [cs]
    exact col_half _ _ _
  rw [hrow] at hv
  rw [hrow, hcol]
  obtain ⟨hl32, hlt, hw⟩ := Softmax.Export.pword_ev hp hX hf
    (fun g => Softmax.Export.bias_ev hp hX hf)
    (fun g => score_ev hp hX hf hu safe base rows init hG hws ht hmd words nub form) lane hv get
  rw [h1, Nat.add_sub_cancel] at hlt hw
  have e := hw jj (by omega)
  rw [Lib.lanePw_eq Q L t r (2 * jj) hp.splitsPos hp.scalePos hlt (by omega),
    Lib.lanePw_eq Q L t r (2 * jj + 1) hp.splitsPos hp.scalePos hlt (by omega)] at e
  have k1 : 64 * (t % L.block / 16 % 2) + 2 * jj = 2 * (32 * (t % L.block / 16 % 2) + jj) := by
    omega
  have k2 : 64 * (t % L.block / 16 % 2) + (2 * jj + 1) =
      2 * (32 * (t % L.block / 16 % 2) + jj) + 1 := by omega
  rw [k1, k2] at e
  exact e

/-- **The fold's words** `Lib.foldPw` and `Lib.foldAl` are the fold's, for every dimension. -/
theorem fold_words (Q : Params) (L : Launch) : FoldWords Q L (Lib.foldPw Q L) (Lib.foldAl Q L) := by
  refine ⟨fun c row d b κ _ _ => ?_, fun c row d b _ => ?_⟩
  · unfold Lib.foldPw
    rw [Lib.mUse_d Q _ _ _ _ 0 d b]
    rfl
  · unfold Lib.foldAl
    rw [Lib.alpha_d Q _ _ _ _ 0 d b]

/-- **The probability stores of the rows that load hold the fold's probabilities.** -/
theorem pwords_soft (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X) :
    PWords Q L X (Lib.foldPw Q L) := by
  unfold PWords
  intro t k a vals sh jj r hv get hr hj
  exact pw_store hp hX hf hu safe base rows init hG hws ht hmd words nub form hv get hr hj

/-- **A rescale store of a valid row writes the fold's factor times the loaded word.** -/
theorem rescale_al (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    (hov : ∀ t j a' ov sh', X.get (t, j) = some ⟨2260, .tc (.ld a' ov sh')⟩ →
      ∀ x ∈ ov, ∃ r : ℝ, x = .float .f32 r) :
    RescaleAl Q L X (Lib.foldAl Q L) := by
  unfold RescaleAl
  intro t k a vals sh kl a' ov sh' jj hv get hl hr hj
  have lane := Export.tc_data_lane hp hX hf get (by rfl)
  have cs := st_cell hp hX hf base get jj
  have hrow : laneRow (tcDataCell L t sh a jj).lane = Lib.softRow (t % L.block) := by
    rw [cs]
    exact lane_row_cell _
  rw [hrow] at hv ⊢
  obtain ⟨x, hx, hvals⟩ := Softmax.Export.rescale_ev hp hX hf
    (fun g => Softmax.Export.bias_ev hp hX hf)
    (fun g => score_ev hp hX hf hu safe base rows init hG hws ht hmd words nub form) lane hv
    (hov t) get hl hr hj
  exact ⟨x, hx, hvals⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.FinalOut -/

section

-- domain: valid-rows
public section

/-! # The epilogue's load returns the accumulator of the fold

The word is the real of the last PV step of the last ordinal (`ld_e_real`), the closed form of
its row and column after the CTA's blocks (`pv_closed_form`), which is the `o` of the row's
fold (`closedAcc_eq`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem Lib.SoftRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The word of the epilogue's load of a valid row is the `o` of the row's fold.** The row is
the tile row of the cell's lane, the dimension its column in the accumulator. -/
theorem final_out (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hws : WritesSafe L X)
    (ht : Tmem.One.Tmem1Facts L X 0) (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    (words : RoleBytes L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) (W : Iface.PWords X)
    {pw : Nat → Nat → Nat → Nat → ℝ} {al : Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r)
    (tie : RescaleLd X) (ord : LdBeforeSt X) (RA : RescaleAl Q L X al) (NR : NoRescaleAl Q L X al)
    (RB : RescaleBound Q L X) (F : FoldWords Q L pw al) (hs : 0 < Q.scale)
    {t k0 a vals sh j} (he : X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length)
    (valid : Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane)) :
    vals[j]? = some (.float .f32 (rowState Q (ctaZ L (t / L.block)) (ctaXc L (t / L.block))
      (laneRow (tcDataCell L t sh a j).lane / 6)
      (ctaY L (t / L.block) * 6 + laneRow (tcDataCell L t sh a j).lane % 6)
      ((tcDataCell L t sh a j).column - 256)).o) := by
  obtain ⟨g, kR, r1, cy, pat, ordN, rr, hv⟩ := ld_e_real hp hX hf hu safe hG base rows init hws ht
    hmd words nub form W P hR RB he hj valid
  obtain ⟨d7, s7, a7, m7, gw⟩ := pat
  obtain ⟨b, -, pb, hb1, -⟩ := Mma.Export.pv_block hp hX hf base gw ⟨7, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Lib.blocksOf Q L (t / L.block) = n + 1 :=
    ⟨Lib.blocksOf Q L (t / L.block) - 1, by omega⟩
  obtain ⟨row, col, hrow, hcol, hcell, hcl⟩ := pv_closed_form hp hX hf hu safe hG base rows init
    hws ht hmd words nub form W P hR tie ord RA NR n ⟨d7, s7, a7, m7, gw⟩
    (by omega) (by rw [cy]; omega) rr
  have e1 : laneRow (tcDataCell L t sh a j).lane = row := by
    rw [hcell]
    show 16 * ((32 * (row / 16) + row % 16) / 32) + (32 * (row / 16) + row % 16) % 32 = row
    omega
  have e2 : (tcDataCell L t sh a j).column - 256 = col := by
    rw [hcell]
    show 256 + col - 256 = col
    omega
  rw [e1] at valid ⊢
  rw [e2, hv, hcl (cy ▸ valid), cy]
  have hn' : Q.numIters (ctaZ L (t / L.block)) (ctaXc L (t / L.block)) = n + 1 := hn
  have hk := closedAcc_eq F valid col (n + 1)
  rw [hk, ← hn', ← kState_eq, rowState_eq Q hs]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.NoRescale -/

section

-- domain: complete
public section

/-! # A cell no rescale store covers in a round that runs has the factor one

In a round `b` with `0 < b < numIters` of a CTA that ran to completion, lane zero published the
round, so every data lane passed the round's last rendezvous (pc 1012); before it each lane either
skipped the rescale or made its rescale store. When the row's factor is not one, the decision does
not skip (`decision_false`), so the lane owning the cell stored it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A cell no rescale store of a round that runs covers has the factor one in it.** -/
theorem no_rescale_al (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    (hx : ∀ g, g < L.threads → ∃ pc, (X.tr g).getLast? = some ⟨pc, .exit⟩)
    (zero : ∀ c, NoUbLane X (c * L.block)) :
    ∀ c b row col, c < L.grid → row < 64 → col < 128 → Lib.QRowValid Q L c row → 0 < b →
      b < Q.numIters (ctaZ L c) (ctaXc L c) →
      (∀ st, ¬ RescaleAt L X st b ⟨c, 32 * (row / 16) + row % 16, 256 + col⟩) →
      Lib.foldAl Q L c b row = 1 := by
  intro c b row col hc hrow hcol valid hb hbn nost
  by_contra ne
  have blk : L.block = 256 := hp.block
  have hS := fun g k a vals sh (he : X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩) =>
    ld_s_fl hp hX hf hu safe base rows init hG hws ht hmd words nub form he
  have hB : ∀ g, Lib.BiasEv Q L g X := fun g => Softmax.Export.bias_ev hp hX hf
  have hSe : ∀ g, Lib.ScoreEv Q L g X := fun g =>
    score_ev hp hX hf hu safe base rows init hG hws ht hmd words nub form
  have pt : c * L.block < L.threads := by
    simp only [Launch.threads, blk]
    omega
  have pub : Softmax.Export.Published L X (c * L.block) b := by
    by_contra mis
    obtain ⟨-, noexit⟩ := Softmax.Export.prob_short hp hX hf (zero c) pt (by simp [blk])
      (by rw [Nat.mul_div_cancel _ (by omega : 0 < L.block)]; exact hbn) mis
    obtain ⟨pc, hl⟩ := hx _ pt
    rw [List.getLast?_eq_getElem?] at hl
    exact noexit _ pc hl
  obtain ⟨ka, arr, cnt⟩ := pub
  obtain ⟨u0, c0, hu0, bar⟩ := Softmax.Export.arrive_source hp hX arr
  obtain ⟨-, pr⟩ := Softmax.Export.arrival_polls hp hX hf arr
  have r0 : V5.pollRound 1257 ((X.tr (c * L.block)).take u0) = b + 1 := by
    have := Softmax.Export.poll_keep bar (by show 1012 ≠ 1257; omega)
    rw [← this, hu0, pr]
    simp only [cnt]
  obtain ⟨t, ht⟩ : ∃ t, t = c * 256 + 32 * (row / 16) + row % 16 + 16 * (col / 64) := ⟨_, rfl⟩
  have tl : t % L.block < 128 := by rw [blk]; omega
  have tc : t / L.block = c := by rw [blk]; omega
  have passed : u0 + 1 < (X.tr (c * L.block)).length := by
    have : ka < (X.tr (c * L.block)).length := (List.getElem?_eq_some_iff.mp arr).1
    omega
  obtain ⟨ih, c', bar_t, -, rt, -⟩ := peer_bar hp hX hf safe (Or.inr (Or.inr (Or.inr rfl))) bar
    passed (by simp [blk]) tl (by rw [tc, Nat.mul_div_cancel _ (by omega : 0 < L.block)])
  rw [r0] at rt
  have valid_t : Lib.QRowValid Q L (t / L.block) row := by rw [tc]; exact valid
  have ne_t : Lib.foldAl Q L (t / L.block) b row ≠ 1 := by rw [tc]; exact ne
  rcases Softmax.Export.bar21_run hp hX hf bar_t (by omega) with
    ⟨k2, a, b', c', recv, ok, g2, rnd2, skip⟩ | ⟨k2, e, g2, pc2, nu2, rnd2⟩
  · have := decision_false hp hX hf safe hS hB hSe g2 tl (by omega) hrow valid_t ne_t
    rw [skip] at this
    exact Bool.noConfusion this
  · obtain ⟨p2, kd⟩ := e
    change p2 = 2328 at pc2
    subst pc2
    obtain ⟨a, vals, sh, rfl⟩ := st_kind_2328 hp hX hf base g2 nu2
    have cs := st_cell hp hX hf base g2 (col % 64)
    have len := (Softmax.Export.rescale_store hp hX g2).1
    have hl : laneOf L t = t % 32 := by
      unfold laneOf
      rw [blk]
      omega
    have h1 : t % L.block / 32 % 4 * 32 + t % 32 % 16 = 32 * (row / 16) + row % 16 := by
      rw [blk]
      omega
    have h2 : 256 + (if t % 32 < 16 then 0 else 64) + col % 64 = 256 + col := by
      split_ifs <;> omega
    refine nost (t, k2) ⟨a, vals, sh, col % 64, g2, by omega, ?_,
      by show V5.pollRound 1257 ((X.tr t).take k2) = b + 1; omega⟩
    rw [cs, hl, tc, h1, h2]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.EpiOutWord -/

section

-- domain: valid-rows
public section

/-! # The output words the epilogue stores

The epilogue's load returns, in the registers `1763 + j`, the words `o` of the row's fold at the
columns `64 (tb / 16 % 2) + j` (`final_out` with the cell of the load); the products with the
reciprocal of the row sum are the words `oPart` the word stores write. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem Lib.SoftRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The words of the epilogue's load** of a valid row, from `final_out`. -/
theorem ld_out_vals (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (final : ∀ {t k0 a vals sh j}, X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      j < vals.length → Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane) →
      vals[j]? = some (.float .f32 (rowState Q (ctaZ L (t / L.block)) (ctaXc L (t / L.block))
        (laneRow (tcDataCell L t sh a j).lane / 6)
        (ctaY L (t / L.block) * 6 + laneRow (tcDataCell L t sh a j).lane % 6)
        ((tcDataCell L t sh a j).column - 256)).o))
    (hrow : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block))) {k a vals sh}
    (he : X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩) :
    ∀ j, j < 64 → vals[j]? = some (.float .f32 (rowState Q (ctaZ L (g / L.block))
      (ctaXc L (g / L.block)) (Lib.tokM (g % L.block))
      (ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6)
      (64 * (g % L.block / 16 % 2) + j)).o) := by
  intro j hj
  obtain ⟨-, -, -, -, -, hlen⟩ := ld_static hp hX hf base he
  obtain ⟨kk, -, rfl, rfl, -, -, hcell⟩ :=
    ld_o_cell hp hX hf base he (Or.inr rfl) (j := j) (by omega)
  have hb : L.block % 32 = 0 := by simp [hp.block]
  have e1 : laneRow (tcDataCell L g (.s16x32bx2 64) (256 + kk * 2 ^ 21) j).lane =
      Lib.rowM (g % L.block) := by
    rw [hcell]
    simp only [laneRow, Lib.rowM, laneOf]
    omega
  have e2 : (tcDataCell L g (.s16x32bx2 64) (256 + kk * 2 ^ 21) j).column - 256 =
      64 * (g % L.block / 16 % 2) + j := by
    rw [hcell]
    by_cases h : g % L.block % 32 < 16 <;> simp only [laneOf, h, ↓reduceIte] <;> omega
  have := final (j := j) he (by omega) (by rw [e1]; exact hrow)
  rw [e1, e2] at this
  exact this

/-- **An epilogue word store of a valid row writes the bytes of `outputWord`.** -/
theorem out_store (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (final : ∀ {t k0 a vals sh j}, X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      j < vals.length → Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane) →
      vals[j]? = some (.float .f32 (rowState Q (ctaZ L (t / L.block)) (ctaXc L (t / L.block))
        (laneRow (tcDataCell L t sh a j).lane / 6)
        (ctaY L (t / L.block) * 6 + laneRow (tcDataCell L t sh a j).lane % 6)
        ((tcDataCell L t sh a j).column - 256)).o))
    (hs : 0 < Q.scale) (hrow : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)))
    {l : ℝ}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (hlk : ∀ d, (Lib.SoftRow.kState Q (ctaZ L (g / L.block)) (ctaXc L (g / L.block))
      (Lib.tokM (g % L.block)) (ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6) d).l = l)
    {k j : Nat} {a : Acc} {bs : List Byte} (hj : j < 64)
    (he : X.get (g, k) = some ⟨2751 + j + j / 2, .wr a bs⟩) :
    bs = (if Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) = 0 then b32 0
      else Value.float .f32 (oPart Q (ctaZ L (g / L.block)) (ctaXc L (g / L.block))
        (Lib.tokM (g % L.block)) (ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6)
        (64 * (g % L.block / 16 % 2) + j))).toBytes := by
  have wait := epi_wait_of (g := g) hp hX hf
  have hpair := pairs_win (o := fun j' => (rowState Q (ctaZ L (g / L.block))
      (ctaXc L (g / L.block)) (Lib.tokM (g % L.block))
      (ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6)
      (64 * (g % L.block / 16 % 2) + j')).o) entry wait
    (fun k a vals sh he' j' hj' => ld_out_vals hp hX hf base final hrow he' j' hj')
  rw [store_word hX hpair hj he]
  unfold wordV
  by_cases hb : Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) = 0
  · have hb' : Lib.blocksOf Q L (g / L.block) = 0 := hb
    simp [hb, hb']
  · have hb' : ¬ Lib.blocksOf Q L (g / L.block) = 0 := hb
    simp only [hb, hb', decide_false, Bool.false_eq_true, ↓reduceIte]
    have := Lib.epiOut_eq Q hp.splitsPos hs (ctaZ L (g / L.block)) (ctaXc L (g / L.block))
      (Lib.tokM (g % L.block)) (ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6)
      (64 * (g % L.block / 16 % 2) + j)
    rw [hlk] at this
    unfold Lib.epiOutWord at this
    rw [mul_comm] at this
    rw [this]

/-- **An epilogue word store of a launch without a block writes the zero word.** -/
theorem out_store_zero (hX : Consistent L kernel Assumptions.all m X) {v : Value}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g true) {k j : Nat} {a : Acc} {bs : List Byte} (hj : j < 64)
    (he : X.get (g, k) = some ⟨2751 + j + j / 2, .wr a bs⟩) : bs = (b32 0).toBytes := by
  have := store_word (b := true) (sc := 0) (o := fun _ => 0) hX
    (fun t ht h1 h2 m hm => by simpa [pairV] using pairs_win_zero entry wait t ht h1 h2 m hm) hj he
  simpa [wordV] using this

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.EpiRest -/

section

-- domain: complete
public section

/-! # The output and LSE words of the specification are stored

Coverage and agreement: every word of `OPart` and `LsePart` that the specification names has a
store of a data lane at its location, and every epilogue store that overlaps one of its bytes
writes that byte of the word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX.V5.Core (b32)
open PTX PTX.Proof Lib.SoftRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem pick_thread {Q : Params} {L : Launch} {m : Mem0} (hp : Pre Q L m) {r s tok h d : Nat}
    (hr : r < Q.b) (hs : s < Q.splits) (ht : tok < Q.qLen r) (hh : h < 12) (hd : d < 128) :
    ∃ g, g < L.threads ∧ g % L.block < 128 ∧ ctaZ L (g / L.block) = r ∧
      ctaXc L (g / L.block) = s ∧ ctaY L (g / L.block) = h / 6 ∧
      Lib.tokM (g % L.block) = tok ∧ Lib.rowM (g % L.block) % 6 = h % 6 ∧
      g % L.block / 16 % 2 = d / 64 := by
  have h10 := hp.qLenLe r hr
  have hb := hp.block
  have hbp := hp.bPos
  set c := s * (2 * Q.b) + (h / 6) * Q.b + r with hc
  have hcg : c < L.grid := by
    rw [hp.grid]
    have : (s + 1) * (2 * Q.b) ≤ Q.splits * 2 * Q.b := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [kvHeads]
    have h2 : h / 6 < 2 := by omega
    have h3 : (h / 6) * Q.b + r < 2 * Q.b := by nlinarith
    nlinarith
  have hco := Lib.coordinates hp hcg
  obtain ⟨row, hrd⟩ : ∃ row, row = 6 * tok + h % 6 := ⟨_, rfl⟩
  obtain ⟨tb, htd⟩ : ∃ tb, tb = 32 * (row / 16) + row % 16 + 16 * (d / 64) := ⟨_, rfl⟩
  have hrow : row < 60 := by omega
  have htb : tb < 128 := by omega
  have hc' : c = Q.b * (2 * s + h / 6) + r := by rw [hc]; ring
  have h2 : h / 6 < 2 := by omega
  have hcb : c / Q.b = 2 * s + h / 6 := by
    rw [hc', Nat.mul_add_div hbp, Nat.div_eq_of_lt hr]; rfl
  have hz : c % Q.b = r := by rw [hc', Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hx : c / (kvHeads * Q.b) = s := by
    have : c = (kvHeads * Q.b) * s + ((h / 6) * Q.b + r) := by
      simp only [kvHeads]; rw [hc]; ring
    rw [this, Nat.mul_add_div (by simp only [kvHeads]; omega), Nat.div_eq_of_lt]
    · rfl
    · simp only [kvHeads]; nlinarith
  have hy : c / Q.b % kvHeads = h / 6 := by
    simp only [kvHeads]; rw [hcb]; omega
  have gb : (c * L.block + tb) / L.block = c := by rw [hb]; omega
  have gm : (c * L.block + tb) % L.block = tb := by rw [hb]; omega
  have rowEq : Lib.rowM tb = row := by
    clear gb gm hy hx hz hcb hco hc hc' hcg
    have e1 : tb / 32 = row / 16 := by omega
    have e2 : tb % 16 = row % 16 := by omega
    unfold Lib.rowM; rw [e1, e2]; omega
  refine ⟨c * L.block + tb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Launch.threads]; rw [hb]; omega
  · rw [gm]; exact htb
  · rw [gb]; simp only [ctaZ, hco, Dim3.get]; exact hz
  · rw [gb]; simp only [ctaXc, hco, Dim3.get]; exact hx
  · rw [gb]; simp only [ctaY, hco, Dim3.get]; exact hy
  · rw [gm]; unfold Lib.tokM; rw [rowEq]; omega
  · rw [gm, rowEq]; omega
  · rw [gm]; omega

/-- The row state of the lane `g` at the dimension `d`. -/
@[expose] noncomputable def rowK (Q : Params) (L : Launch) (g d : Nat) : Lib.SoftFold.St :=
  kState Q (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) (Lib.tokM (g % L.block))
    (ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6) d

/-- The number of blocks of the CTA of the lane `g`. -/
abbrev cellIters (Q : Params) (L : Launch) (g : Nat) : Nat :=
  Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block))

/-- **The entry of the epilogue**: at pc 2562 of a data lane whose row loads, with a block,
register 1915 holds the row sum, and (a positive sum) register 1914 the carried maximum and
register 498 the scale of the logarithm; the row sum does not depend on the column. Without a
block register 1915 holds the zero bits. -/
structure EpiEntryFacts (Q : Params) (L : Launch) (X : Execution) : Prop where
  sum : ∀ g, g < L.threads → g % L.block < 128 →
    Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)) → 0 < cellIters Q L g →
    ∀ t, Iface.LaneState L X g t → t.pc = 2562 →
      t.regs 1915 = some (.float .f32 (rowK Q L g 0).l)
  scale : ∀ g, g < L.threads → g % L.block < 128 →
    Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)) → 0 < cellIters Q L g →
    ∀ t, Iface.LaneState L X g t → t.pc = 2562 → 0 < (rowK Q L g 0).l →
      t.regs 1914 = some (.float .f32 (rowK Q L g 0).m.toReal) ∧
        t.regs 498 = some (.float .f32 (Q.scale * log2eF32))
  column : ∀ g, g < L.threads → g % L.block < 128 →
    Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)) → 0 < cellIters Q L g →
    ∀ d, (rowK Q L g d).l = (rowK Q L g 0).l
  empty : ∀ g, g < L.threads → g % L.block < 128 →
    Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)) → cellIters Q L g = 0 →
    ∀ t, Iface.LaneState L X g t → t.pc = 2562 →
      t.regs 1915 = some (.bits 32 (BitVec.ofNat 64 0))

theorem kState_l_nonneg (hs : 0 < Q.scale) (r s tok h d : Nat) : 0 ≤ (kState Q r s tok h d).l := by
  have pos : 0 < Q.scale * log2eF32 := mul_pos hs Lib.SoftRow.log2e_pos
  unfold kState
  by_cases hf : (kBlocks Q r s tok h d).flatten = []
  · rw [(Lib.SoftFold.fold_empty _ pos _ hf).1]
  · exact (Lib.SoftFold.fold_normalized _ pos _ hf).2.le

/-- The row the picked thread loads. -/
theorem pick_valid (hp : Pre Q L m) {g r tok h : Nat} (hr : r < Q.b) (ht : tok < Q.qLen r)
    (hz : ctaZ L (g / L.block) = r) (htok : Lib.tokM (g % L.block) = tok)
    (hrm : Lib.rowM (g % L.block) % 6 = h % 6) :
    Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)) := by
  have h10 := hp.qLenLe r hr
  unfold Lib.tokM at htok
  refine ⟨by omega, ?_⟩
  have : (L.ctaidOf (g / L.block)).get .z = r := hz
  rw [this, htok]
  exact ht

private theorem toBytes_get {v : Value} (hb : v.bytes = 4) {j : Nat} (hj : j < 4) :
    v.toBytes[j]? = some (v.byteAt j) := by
  simp [Value.toBytes, hb, hj]

private theorem site_of {pc : Nat} (h : pc ∈ Shared.outputSites) : Shared.IsStoreSite pc := by
  simp only [Shared.outputSites, List.mem_cons, List.mem_map, List.mem_range] at h
  rcases h with rfl | ⟨j, hj, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨⟨j, hj⟩, rfl⟩

private theorem out_bytes (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (final : ∀ {t k0 a vals sh j}, X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      j < vals.length → Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane) →
      vals[j]? = some (.float .f32 (rowState Q (ctaZ L (t / L.block)) (ctaXc L (t / L.block))
        (laneRow (tcDataCell L t sh a j).lane / 6)
        (ctaY L (t / L.block) * 6 + laneRow (tcDataCell L t sh a j).lane % 6)
        ((tcDataCell L t sh a j).column - 256)).o))
    (hs : 0 < Q.scale) (EF : EpiEntryFacts Q L X) {g r s tok h d : Nat} (hg : g < L.threads)
    (lane : g % L.block < 128) (hz : ctaZ L (g / L.block) = r) (hx : ctaXc L (g / L.block) = s)
    (hy : ctaY L (g / L.block) = h / 6) (htok : Lib.tokM (g % L.block) = tok)
    (hrm : Lib.rowM (g % L.block) % 6 = h % 6) (hbit : g % L.block / 16 % 2 = d / 64)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)))
    {k j : Nat} {a : Acc} {bs : List Byte} (hj : j = d % 64)
    (he : X.get (g, k) = some ⟨2751 + j + j / 2, .wr a bs⟩) :
    bs = (if Q.numIters r s = 0 then b32 0
      else Value.float .f32 (oPart Q r s tok h d)).toBytes := by
  have hnr : cellIters Q L g = Q.numIters r s := by
    show Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) = _
    rw [hz, hx]
  by_cases hn : Q.numIters r s = 0
  · simp only [hn, ↓reduceIte]
    have hb0 : Lib.blocksOf Q L (g / L.block) = 0 := by
      show Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) = 0
      rw [hz, hx]; exact hn
    have wait : EpiWait L X g true := by simpa [hb0] using epi_wait_of (g := g) hp hX hf
    exact out_store_zero hX (EF.empty g hg lane hv (by rw [hnr]; exact hn)) wait (by omega) he
  have hnp : 0 < cellIters Q L g := by rw [hnr]; omega
  have := out_store hp hX hf base final hs hv (EF.sum g hg lane hv hnp)
    (fun d' => EF.column g hg lane hv hnp d') (j := j) (by omega) he
  have e1 : h / 6 * 6 + h % 6 = h := by omega
  have e2 : 64 * (d / 64) + d % 64 = d := by omega
  rw [hz, hx, htok, hy, hrm, hbit, hj, e1, e2] at this
  exact this

private theorem oloc_pick {g r s tok h d j : Nat} (hz : ctaZ L (g / L.block) = r)
    (hx : ctaXc L (g / L.block) = s) (hy : ctaY L (g / L.block) = h / 6)
    (htok : Lib.tokM (g % L.block) = tok) (hrm : Lib.rowM (g % L.block) % 6 = h % 6)
    (hbit : g % L.block / 16 % 2 = d / 64) (hj : j = d % 64) :
    oLoc Q ((L.ctaidOf (g / L.block)).get .x)
      (Q.qStart ((L.ctaidOf (g / L.block)).get .z) + Lib.tokM (g % L.block))
      ((L.ctaidOf (g / L.block)).get .y * 6 + Lib.rowM (g % L.block) % 6)
      (64 * (g % L.block / 16 % 2) + j) = oLoc Q s (Q.qStart r + tok) h d := by
  have e1 : h / 6 * 6 + h % 6 = h := by omega
  have e2 : 64 * (d / 64) + d % 64 = d := by omega
  change oLoc Q (ctaXc L (g / L.block)) (Q.qStart (ctaZ L (g / L.block)) + _)
    (ctaY L (g / L.block) * 6 + _) _ = _
  rw [hz, hx, hy, htok, hrm, hbit, hj, e1, e2]

/-- **Every word of `OPart` is stored, and every epilogue store that overlaps one of its bytes
writes that byte of it.** -/
theorem out_rest (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hc : Complete L X) (hcl : ∀ g, ¬ ClcCanceled L X g)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (final : ∀ {t k0 a vals sh j}, X.get (t, k0) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      j < vals.length → Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a j).lane) →
      vals[j]? = some (.float .f32 (rowState Q (ctaZ L (t / L.block)) (ctaXc L (t / L.block))
        (laneRow (tcDataCell L t sh a j).lane / 6)
        (ctaY L (t / L.block) * 6 + laneRow (tcDataCell L t sh a j).lane % 6)
        ((tcDataCell L t sh a j).column - 256)).o))
    (hs : 0 < Q.scale) (EF : EpiEntryFacts Q L X) :
    ∀ r < Q.b, ∀ s < Q.splits, ∀ tok < Q.qLen r, ∀ h < heads, ∀ d < headDim,
      StoredWord X (oLoc Q s (Q.qStart r + tok) h d)
        (if Q.numIters r s = 0 then b32 0 else Value.float .f32 (oPart Q r s tok h d)) := by
  intro r hr s hs' tok ht h hh d hd
  obtain ⟨g, hg, lane, hz, hx, hy, htok, hrm, hbit⟩ := pick_thread hp hr hs' ht
    (by simpa [heads] using hh) (by simpa [headDim] using hd)
  have hv := pick_valid hp hr ht hz htok hrm
  obtain ⟨c1, -⟩ := Epilogue.Export.store_visit hp hX hc (hcl g) hg lane hv
  obtain ⟨k, a, bs, he⟩ := c1 ⟨d % 64, by omega⟩
  dsimp only at he
  obtain ⟨-, vt, sz, loc⟩ := Export.store_address hp hX hf he (Or.inr ⟨⟨d % 64, by omega⟩, rfl⟩)
  have hloc : a.loc = oLoc Q s (Q.qStart r + tok) h d := by
    rcases loc with ⟨j', hpc, hl⟩ | ⟨hpc, -, -⟩
    · have hj' : j'.val = d % 64 := by omega
      rw [hl]
      exact oloc_pick hz hx hy htok hrm hbit hj'
    · omega
  refine ⟨⟨_, 2751 + d % 64 + d % 64 / 2, a, bs, he, hloc, sz⟩, ?_⟩
  intro j' hj' i pc a' bs' he' site cov'
  obtain ⟨gi, ki⟩ := i
  have ca : a.Covers ((oLoc Q s (Q.qStart r + tok) h d).at j') := by
    simp [Acc.Covers, Loc.InRange, Loc.at, hloc, sz, hj']
  have site0 : Shared.IsStoreSite (2751 + d % 64 + d % 64 / 2) := .inr ⟨⟨d % 64, by omega⟩, rfl⟩
  obtain ⟨hgg, hfp⟩ := Shared.store_pair hp hX hf he he' site0 (site_of site) ca cov'
  subst hgg
  obtain ⟨-, vt', sz', loc'⟩ := Export.store_address hp hX hf he' (site_of site)
  have hl0 : a'.loc = oLoc Q s (Q.qStart r + tok) h d := hfp.1.symm.trans hloc
  rcases loc' with ⟨jj, hpc', hl'⟩ | ⟨hpc', -, hl'⟩
  · have eq : oLoc Q ((L.ctaidOf (g / L.block)).get .x)
        (Q.qStart ((L.ctaidOf (g / L.block)).get .z) + Lib.tokM (g % L.block))
        ((L.ctaidOf (g / L.block)).get .y * 6 + Lib.rowM (g % L.block) % 6)
        (64 * (g % L.block / 16 % 2) + jj.val) = oLoc Q s (Q.qStart r + tok) h d :=
      hl'.symm.trans hl0
    have hjj : jj.val = d % 64 := by
      have hh2 := congrArg Loc.addr eq
      have hh3 := congrArg Loc.addr (oloc_pick (Q := Q) (j := d % 64) hz hx hy htok hrm hbit rfl)
      simp only [oLoc] at hh2 hh3
      omega
    rw [hpc'] at he'
    have hbs := out_bytes hp hX hf base final hs EF hg lane hz hx hy htok hrm hbit hv hjj he'
    have hb : (if Q.numIters r s = 0 then b32 0 else Value.float .f32 (oPart Q r s tok h d)).bytes
        = 4 := by
      by_cases hn : Q.numIters r s = 0 <;> simp [hn, Value.bytes, FloatFmt.bytes, b32]
    unfold wbyte
    rw [hl0]
    simp only [Loc.at, Nat.add_sub_cancel_left]
    rw [hbs]
    exact toBytes_get hb hj'
  · exfalso
    have bx := (Lib.coordinate_bounds hp hg).1
    have bz := (Lib.coordinate_bounds hp hg).2.2
    have by1 := (Lib.coordinate_bounds hp hg).2.1
    have r0 := Lib.rowM_lt (g % L.block)
    have r1 := Lib.lseLoc_range (Q := Q) _ _ ((L.ctaidOf (g / L.block)).get .y * 6 +
      Lib.rowM (g % L.block) % 6) bx (Lib.token_lt hp bz vt')
      (by simp only [heads, kvHeads] at *; omega)
    have r2 := Lib.oLoc_range (Q := Q) s (Q.qStart r + tok) h d hs' (Lib.token_lt hp hr ht) hh hd
    rw [hl'.symm.trans hl0] at r1
    have ap := hp.oApartLse
    unfold Apart at ap
    omega

/-- A launch without a block has no key, so the row sum is zero. -/
theorem rowSum_empty (hp : Pre Q L m) {r s tok h : Nat} (hn : Q.numIters r s = 0) :
    rowSum Q r s tok h = 0 := by
  classical
  have none : keys Q r s tok = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k member
    obtain ⟨_, i, hi, _⟩ := (Lib.numIters_spec hp.splitsPos).mp (Finset.mem_filter.mp member).2.1
    omega
  simp [rowSum, none]

private theorem lse_bytes (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hs : 0 < Q.scale) (EF : EpiEntryFacts Q L X)
    {g r s tok h : Nat} (hg : g < L.threads) (lane : g % L.block < 128)
    (hz : ctaZ L (g / L.block) = r) (hx : ctaXc L (g / L.block) = s)
    (hy : ctaY L (g / L.block) = h / 6) (htok : Lib.tokM (g % L.block) = tok)
    (hrm : Lib.rowM (g % L.block) % 6 = h % 6)
    (hv : Lib.QRowValid Q L (g / L.block) (Lib.rowM (g % L.block)))
    {k : Nat} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some ⟨2682, .wr a bs⟩) :
    bs = (if rowSum Q r s tok h = 0 then (FVal.inf true).toValue .f32
      else Value.float .f32 (lsePart Q r s tok h)).toBytes := by
  have hnr : cellIters Q L g = Q.numIters r s := by
    show Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) = _
    rw [hz, hx]
  by_cases hn : Q.numIters r s = 0
  · simp only [rowSum_empty hp hn, ↓reduceIte]
    have hb0 : Lib.blocksOf Q L (g / L.block) = 0 := by
      show Q.numIters (ctaZ L (g / L.block)) (ctaXc L (g / L.block)) = 0
      rw [hz, hx]; exact hn
    have wait : EpiWait L X g true := by simpa [hb0] using epi_wait_of (g := g) hp hX hf
    exact lse_out_store_zero hX (EF.empty g hg lane hv (by rw [hnr]; exact hn)) wait
      setp_zero_bits he
  have hnp : 0 < cellIters Q L g := by rw [hnr]; omega
  have := lse_out_store (g := g) hX hp.splitsPos hs (z := ctaZ L (g / L.block))
    (x := ctaXc L (g / L.block)) (tok := Lib.tokM (g % L.block))
    (h := ctaY L (g / L.block) * 6 + Lib.rowM (g % L.block) % 6) (l := (rowK Q L g 0).l)
    (mr := (rowK Q L g 0).m.toReal) (kState_l_nonneg hs _ _ _ _ _) (EF.sum g hg lane hv hnp)
    (fun t ht hpc hpos => EF.scale g hg lane hv hnp t ht hpc hpos) (epi_wait_of hp hX hf) rfl
    (fun _ => rfl) he
  have e1 : h / 6 * 6 + h % 6 = h := by omega
  rw [hz, hx, htok, hy, hrm, e1] at this
  exact this

private theorem lseloc_pick {g r s tok h : Nat} (hz : ctaZ L (g / L.block) = r)
    (hx : ctaXc L (g / L.block) = s) (hy : ctaY L (g / L.block) = h / 6)
    (htok : Lib.tokM (g % L.block) = tok) (hrm : Lib.rowM (g % L.block) % 6 = h % 6) :
    lseLoc Q ((L.ctaidOf (g / L.block)).get .x)
      (Q.qStart ((L.ctaidOf (g / L.block)).get .z) + Lib.tokM (g % L.block))
      ((L.ctaidOf (g / L.block)).get .y * 6 + Lib.rowM (g % L.block) % 6) =
      lseLoc Q s (Q.qStart r + tok) h := by
  have e1 : h / 6 * 6 + h % 6 = h := by omega
  change lseLoc Q (ctaXc L (g / L.block)) (Q.qStart (ctaZ L (g / L.block)) + _)
    (ctaY L (g / L.block) * 6 + _) = _
  rw [hz, hx, hy, htok, hrm, e1]

/-- **Every word of `LsePart` is stored, and every epilogue store that overlaps one of its bytes
writes that byte of it.** -/
theorem lse_rest (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hc : Complete L X) (hcl : ∀ g, ¬ ClcCanceled L X g)
    (hs : 0 < Q.scale) (EF : EpiEntryFacts Q L X) :
    ∀ r < Q.b, ∀ s < Q.splits, ∀ tok < Q.qLen r, ∀ h < heads,
      StoredWord X (lseLoc Q s (Q.qStart r + tok) h)
        (if rowSum Q r s tok h = 0 then (FVal.inf true).toValue .f32
          else Value.float .f32 (lsePart Q r s tok h)) := by
  intro r hr s hs' tok ht h hh
  obtain ⟨g, hg, lane, hz, hx, hy, htok, hrm, hbit⟩ := pick_thread hp hr hs' ht
    (by simpa [heads] using hh) (d := 0) (by omega)
  have hv := pick_valid hp hr ht hz htok hrm
  obtain ⟨-, c2⟩ := Epilogue.Export.store_visit hp hX hc (hcl g) hg lane hv
  obtain ⟨k, a, bs, he⟩ := c2 (by omega)
  obtain ⟨-, vt, sz, loc⟩ := Export.store_address hp hX hf he (Or.inl rfl)
  have hloc : a.loc = lseLoc Q s (Q.qStart r + tok) h := by
    rcases loc with ⟨j', hpc, -⟩ | ⟨-, -, hl⟩
    · omega
    · rw [hl]; exact lseloc_pick hz hx hy htok hrm
  refine ⟨⟨_, 2682, a, bs, he, hloc, sz⟩, ?_⟩
  intro j' hj' i pc a' bs' he' site cov'
  obtain ⟨gi, ki⟩ := i
  have ca : a.Covers ((lseLoc Q s (Q.qStart r + tok) h).at j') := by
    simp [Acc.Covers, Loc.InRange, Loc.at, hloc, sz, hj']
  have site0 : Shared.IsStoreSite 2682 := .inl rfl
  obtain ⟨hgg, hfp⟩ := Shared.store_pair hp hX hf he he' site0 (site_of site) ca cov'
  subst hgg
  obtain ⟨-, vt', sz', loc'⟩ := Export.store_address hp hX hf he' (site_of site)
  have hl0 : a'.loc = lseLoc Q s (Q.qStart r + tok) h := hfp.1.symm.trans hloc
  rcases loc' with ⟨jj, hpc', hl'⟩ | ⟨hpc', -, hl'⟩
  · exfalso
    have bx := (Lib.coordinate_bounds hp hg).1
    have bz := (Lib.coordinate_bounds hp hg).2.2
    have by1 := (Lib.coordinate_bounds hp hg).2.1
    have r0 := Lib.rowM_lt (g % L.block)
    have r1 := Lib.oLoc_range (Q := Q) _ _ ((L.ctaidOf (g / L.block)).get .y * 6 +
      Lib.rowM (g % L.block) % 6) (64 * (g % L.block / 16 % 2) + jj.val) bx
      (Lib.token_lt hp bz vt') (by simp only [heads, kvHeads] at *; omega)
      (by have := jj.isLt; simp only [headDim]; omega)
    have r2 := Lib.lseLoc_range (Q := Q) s (Q.qStart r + tok) h hs' (Lib.token_lt hp hr ht) hh
    rw [hl'.symm.trans hl0] at r1
    have ap := hp.oApartLse
    unfold Apart at ap
    omega
  · rw [hpc'] at he'
    have hbs := lse_bytes hp hX hf hs EF hg lane hz hx hy htok hrm hv he'
    have hb : (if rowSum Q r s tok h = 0 then (FVal.inf true).toValue .f32
        else Value.float .f32 (lsePart Q r s tok h)).bytes = 4 := by
      by_cases hn : rowSum Q r s tok h = 0
      · simp [hn]
        decide
      · simp [hn, Value.bytes, FloatFmt.bytes]
    unfold wbyte
    rw [hl0]
    simp only [Loc.at, Nat.add_sub_cancel_left]
    rw [hbs]
    exact toBytes_get hb hj'

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

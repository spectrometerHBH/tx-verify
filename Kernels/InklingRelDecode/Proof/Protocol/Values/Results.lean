-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Protocol.Values.KvByte
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.BarRound
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
import Lemmas.Tcgen05.TcProgramOrder
import Lemmas.Tcgen05.TcFence
import Lemmas.Tcgen05.TcMmaSource
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
import Lemmas.Tcgen05.TcMmaF16Sum
import Mathlib.Tactic.IntervalCases
import Lemmas.Tcgen05.TcMmaACell
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Lemmas.Tcgen05.TcMmaRead

/-! ## Protocol.Values.PvB -/

section

public section

/-! # The B element of a PV MMA is the value it names

The B operand of step `j` of the PV MMA of ordinal `b` (block `b - 1`) has, at row `r` (the output
column) and column `kk` (the token), the cache element of the V head column `64 (r / 64) + r % 64`
at the token row `16 (j % 4) + kk` of slab half `j / 4` of block `b - 1`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem pv_b_elem (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k pc dst s acc mask ops} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) {j : Fin 8} (hj : pc = Lib.pvIssue j)
    {row kk b : Nat} (hrow : row < 128) (hk : kk < 16)
    (hb : V5.pollRound 2510 ((X.tr g).take k) = b) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row kk =
        .ok (kvElem Q L (g / L.block) (b - 1) 1 (j.val / 4) (row / 64) (row % 64)
          (16 * (j.val % 4) + kk)) := by
  obtain ⟨b', -, hp', h1, -⟩ := Mma.Export.pv_block hp hX hf base he ⟨j, hj⟩
  have eb : b = b' := by omega
  subst eb
  obtain ⟨b3, p3, hbd⟩ := Mma.Export.pv_desc hp hX hf base he ⟨j, hj⟩
  have e3 : b = b3 := by omega
  subst e3
  obtain ⟨-, -, -, b2, hd⟩ := Mma.Export.columns hp hX hf base he
  have ne : ∀ j j' : Fin 8, Lib.pvIssue j ≠ Lib.qkIssue j' := by decide
  have hD : s.descriptor = Lib.pvDesc := by
    rcases hd with ⟨j', hpc, -⟩ | ⟨j', -, -, -, hd⟩
    · exact absurd (hj.symm.trans hpc) (ne j j')
    · exact hd
  have hdesc := hbd j hj
  obtain ⟨c, σ, n, isV, h, hh, x, y, l0, hcg, hg, hl0, hc0, hs0, hn3, hn, hV, hH, hhh, hx, hy,
    ⟨bar, hwl⟩, hel⟩ := kv_b_fact hp hX hf rows init words hu nub form base he hops hrow hk
  have hgc : g / L.block = c := by
    have := (KV.leader_warp (X := X) (L := L) (m := m) hp hcg (by omega : 7 < 8)).2.1
    rwa [← hg] at this
  obtain ⟨cta, hloc⟩ := Lib.pv_b_addr (rw := row) (kk := kk) (byte := 0) hD hdesc hrow hk
    (by omega)
  obtain rfl := Option.some.inj (hl0.symm.trans hloc)
  have al := hp.sharedAlignment
  have rng := Lib.b128_range 0 (((L.sharedBase + 98304 + 32768 * ((b - 1) % 3)) / 16 +
    128 * j.val) * 16 + (2 * (row % 64) + 16384 * (row / 64) + 128 * kk) + 0)
  have jb := j.isLt
  have hσ : σ.val = (b - 1) % 3 := by
    unfold Iface.InSlot at hs0
    dsimp only at hs0
    have := σ.isLt
    omega
  have used := KV.pv_empty_count hp hX hf words hu base he ⟨j, hj⟩ hb hσ
  rw [hgc] at used
  have hn' : n = b - 1 := by
    have := hn.trans used
    omega
  rw [hn'] at hwl hel
  have hcta : cta = c := hc0
  subst hcta
  have est : ((L.sharedBase + 98304 + 32768 * ((b - 1) % 3)) / 16 + 128 * j.val) * 16 =
      L.sharedBase + 98304 + 32768 * σ.val + 2048 * j.val := by omega
  rw [est] at hwl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := Lib.pv_b_geom al jb hrow hk (by omega) hV hH hhh hx hy
    (by omega) hwl
  exact hgc ▸ hel

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvOrder -/

section

public section

/-! # The order of a PV MMA against the accumulator load and the rescale store of a round

A PV MMA of ordinal `b` (its `b`-th poll of the probability slot) follows the accumulator load and
the rescale store of every round `r < b`, and every PV MMA of ordinal at most `r` is done before
the load of round `r`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.MbarRing PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A PV MMA of ordinal `b > r` follows the accumulator load of round `r`.** -/
public theorem ld_pv_big (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh r gq kq jp}
    {d s acc mask b}
    (he : X.get (t, k0) = some ⟨2260, .tc (.ld a vals sh)⟩)
    (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1)
    (gw : X.get (gq, kq) = some ⟨Lib.pvIssue jp, .tc (.mma d s acc mask)⟩)
    (cw : t / L.block = gq / L.block) (pb : V5.pollRound 2510 ((X.tr gq).take kq) = b)
    (big : r < b) : ReadBefore L X .ld (t, k0) (gq, kq) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t / L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  have hg := V5.Frame.lt_of_get hX gw
  obtain ⟨lead, -⟩ := mma_leader hp hX hf gw
  have lead2 : Protocol.KV.leader L X (t / L.block) 7 = gq := by rw [cw]; exact lead
  have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 r)) kq
  change V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L (gq / L.block)) ((X.tr gq).take kq) =
    (Object.prob (MbarRow.slot2 r)).visits (V5.pollRound 2510 ((X.tr gq).take kq)) at cnt
  rw [pb, ← cw] at cnt
  have vis : (Object.prob (MbarRow.slot2 r)).visits b = (b + 2 - 1 - r % 2) / 2 := rfl
  have hk : kq < (X.tr gq).length := (List.getElem?_eq_some_iff.mp gw).1
  have lt := Proof.Export.tc_data_lane hp hX hf he rfl
  have := ld_before_mma hp hX hf safe base rows init words hc he (.inr rfl) lt rfl s1
    (k := kq) (by rw [lead2]; exact hk) (by rw [lead2, cnt, vis]; omega)
  rw [lead2] at this
  exact .inl this

/-- **A PV MMA of ordinal `b ≤ r` is done before the accumulator load of round `r`.** -/
public theorem ld_pv_small (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh r gq kq jp}
    {d s acc mask b}
    (he : X.get (t, k0) = some ⟨2260, .tc (.ld a vals sh)⟩)
    (s1 : V5.pollRound 1257 ((X.tr t).take k0) = r + 1)
    (gw : X.get (gq, kq) = some ⟨Lib.pvIssue jp, .tc (.mma d s acc mask)⟩)
    (cw : t / L.block = gq / L.block) (pb : V5.pollRound 2510 ((X.tr gq).take kq) = b)
    (small : b ≤ r) : WriteBefore L X (gq, kq) (t, k0) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t / L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  have hg := V5.Frame.lt_of_get hX gw
  obtain ⟨lead, -⟩ := mma_leader hp hX hf gw
  have lead2 : Protocol.KV.leader L X (t / L.block) 7 = gq := by rw [cw]; exact lead
  obtain ⟨-, -, -, -, -, -, warp, -⟩ := Mma.Export.pv_block hp hX hf base gw ⟨jp, rfl⟩
  have pv : Lib.pvIssue jp ∈ [2530, 2533, 2535, 2537, 2539, 2541, 2543, 2545] := by
    fin_cases jp <;> decide
  obtain ⟨r0, -, s1', s2, -, -, rpos⟩ := Proof.Export.ld_round hp hX hf base he rfl (.inr rfl)
  have r1 := rpos rfl
  have lt := Proof.Export.tc_data_lane hp hX hf he rfl
  have hr0 : r0 = r := by omega
  subst hr0
  simp at s2
  have lpos := Protocol.Scalar.count rows ht Object.done k0
  change V5.okPolls (Object.done.loc L (t / L.block)) ((X.tr t).take k0) =
    Object.done.visits (V5.pollRound 2239 ((X.tr t).take k0)) at lpos
  rw [s2] at lpos
  have vis : Object.done.visits r0 = (r0 + 1 - 1 - 0) / 1 := rfl
  obtain ⟨jp', pcj, pj, acq, scj, hjk, hwj, hq⟩ := UnitHandoff.exists_poll
    (m := Object.done.loc L (t / L.block)) (h := t) (f := k0) (c := b - 1)
    (by rw [lpos, vis]; omega)
  have few := pv_commits_before hp hX hf rows words (c := t / L.block) hg gw pv warp pb
  have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  exact .inl (.inl (mma_done_lane hp hX hf safe rows init words hc (o := Object.done)
    (Or.inr rfl) lt rfl hwj hq gw (by rw [← lead2, cw]) (by dsimp only; omega)
    (.single (.inl (po_of_source_not_access rfl hjk lent (by rw [hwj]; rfl))))))

/-- Every rescale store follows an accumulator load of its own round in its thread. -/
@[expose] def RescaleLd (X : Execution) : Prop :=
  ∀ t k a vals sh, X.get (t, k) = some ⟨2328, .tc (.st a vals sh)⟩ →
    ∃ kl < k, ∃ a' ov sh', X.get (t, kl) = some ⟨2260, .tc (.ld a' ov sh')⟩ ∧
      V5.pollRound 1257 ((X.tr t).take kl) = V5.pollRound 1257 ((X.tr t).take k)

/-- **A PV MMA of ordinal `b > r` follows the rescale store of round `r`.** -/
public theorem store_pv_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t sk a vals sh r gq kq jp}
    {d s acc mask b}
    (hy : X.get (t, sk) = some ⟨2328, .tc (.st a vals sh)⟩)
    (rd : V5.pollRound 1257 ((X.tr t).take sk) = r + 1)
    (gw : X.get (gq, kq) = some ⟨Lib.pvIssue jp, .tc (.mma d s acc mask)⟩)
    (cw : t / L.block = gq / L.block) (pb : V5.pollRound 2510 ((X.tr gq).take kq) = b)
    (big : r < b) : StoreDoneBefore L X (t, sk) (gq, kq) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX hy
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t / L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  have hg := V5.Frame.lt_of_get hX gw
  obtain ⟨lead, -⟩ := mma_leader hp hX hf gw
  have lead2 : Protocol.KV.leader L X (t / L.block) 7 = gq := by rw [cw]; exact lead
  have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 r)) kq
  change V5.okPolls ((Object.prob (MbarRow.slot2 r)).loc L (gq / L.block)) ((X.tr gq).take kq) =
    (Object.prob (MbarRow.slot2 r)).visits (V5.pollRound 2510 ((X.tr gq).take kq)) at cnt
  rw [pb, ← cw] at cnt
  have vis : (Object.prob (MbarRow.slot2 r)).visits b = (b + 2 - 1 - r % 2) / 2 := rfl
  have hk : kq < (X.tr gq).length := (List.getElem?_eq_some_iff.mp gw).1
  have lt := Proof.Export.tc_data_lane hp hX hf hy rfl
  have := store_before_mma hp hX hf safe base rows init words hc hy (.inr rfl) lt rfl rd
    (k := kq) (by rw [lead2]; exact hk) (by rw [lead2, cnt, vis]; omega)
  rw [lead2] at this
  exact this

/-- **A PV MMA of ordinal `b ≤ r` is written before the rescale store of round `r`.** -/
public theorem pv_store_small (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (hG : SyncGuarded L kernel X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (tie : RescaleLd X)
    {t sk a vals sh r gq kq jp} {d s acc mask b}
    (hy : X.get (t, sk) = some ⟨2328, .tc (.st a vals sh)⟩)
    (rd : V5.pollRound 1257 ((X.tr t).take sk) = r + 1)
    (gw : X.get (gq, kq) = some ⟨Lib.pvIssue jp, .tc (.mma d s acc mask)⟩)
    (cw : t / L.block = gq / L.block) (pb : V5.pollRound 2510 ((X.tr gq).take kq) = b)
    (small : b ≤ r) : WriteBefore L X (gq, kq) (t, sk) := by
  obtain ⟨kl, lk, a', ov, sh', he, same⟩ := tie t sk a vals sh hy
  have ht := V5.Frame.lt_of_get hX hy
  have wl := ld_pv_small hp hX hf safe base rows init he (r := r) (by omega) gw cw pb small
  have lenq : sk < (X.tr t).length := (List.getElem?_eq_some_iff.mp hy).1
  have ldst : ReadBefore L X .ld (t, kl) (t, sk) := .inr ⟨TcMma.sameWarp_self ht,
    .inl (baseCausality_of_tc_po he rfl lk lenq), ⟨_, _, _, _, he⟩, ⟨_, _, _, _, hy⟩⟩
  have ne : (t, sk) ≠ (t, kl) := fun h => by simp at h; omega
  rcases pv_store_order hp hX hf safe base rows init (gq, kq) (t, sk) _ d _ s acc mask _ _ gw
    ⟨jp, rfl⟩ hy cw.symm with h | h
  · exact .inl (.inl h)
  · exact absurd ((h.tcStep.trans (wl.tcStep.trans (ldst.tcStep ne)))) (tcStep_acyclic hX hG _)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvAStore -/

section

public section

/-! # The source of a PV MMA's A read is a probability store

Every cell of the A operand (lane `32 q + l`, column `ba + c`) is written by the probability store
of the data thread `32 q + l` (columns `ba … ba + 31`) or `32 q + l + 16` (columns `ba + 32 …`) of
round `b - 1`: the MMA lane's polls observe lane zero's publication of a round at least `b - 1`,
the peers of lane zero's rendezvous at pc 1012 are the data threads, and every round up to the
rendezvous's has its store before it (`Softmax.Export.store_of_round`). The QK MMA that also
writes the cell is not the source: it is done before the store (`qk_store_round`), and the
source is the latest write before the read. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma Protocol.Scalar
open PTX.V5.Core (countP_take_mono)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The data thread of a lane and a column of the probability tile. -/
theorem thread_of_cell (L : Launch) (hb : L.block = 256) (c q l col0 : Nat) (hq : q < 4)
    (hl : l < 16) (hc : col0 < 64) :
    ∃ h jj, h % L.block < 128 ∧ h / L.block = c ∧ jj < 32 ∧
      h % L.block / 32 % 4 * 32 + laneOf L h % 16 = 32 * q + l ∧
      (if laneOf L h < 16 then 0 else 32) + jj = col0 := by
  unfold laneOf
  simp only [hb]
  by_cases h32 : col0 < 32
  · exact ⟨c * 256 + 32 * q + l, col0, by omega, by omega, h32, by omega, by
      split_ifs <;> omega⟩
  · exact ⟨c * 256 + 32 * q + l + 16, col0 - 32, by omega, by omega, by omega, by omega, by
      split_ifs <;> omega⟩

/-- An event at pc 1009 without undefined behaviour is a `tcgen05.st`. -/
theorem st_kind (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {g j : Nat} {k : Kind}
    (he : X.get (g, j) = some ⟨1009, k⟩) (nu : ∀ f, k ≠ .ub f) :
    ∃ a vals sh, k = .tc (.st a vals sh) := by
  have hd := Lib.tcdata_event hX he nu
  have hd' : V5.Domain.isTcData ⟨1009, k⟩ = true := by rw [hd]; simp [Lib.dataPcs]
  obtain ⟨kk, rfl⟩ : ∃ kk, k = .tc kk := by
    cases k <;> first | exact ⟨_, rfl⟩ | simp [V5.Domain.isTcData] at hd'
  have tc : isTcColl ⟨1009, .tc kk⟩ = true := by
    cases kk <;> simp [V5.Domain.isTcData, isTcColl] at hd' ⊢
  obtain ⟨i, w, -, -, -, sta⟩ := Export.st_round hp hX hf base he tc (.inl rfl)
  cases kk <;> simp [tcStatic, Lib.opStatic] at sta ⊢

/-- **A PV MMA's A read has a probability store as its source.** -/
public theorem pv_a_store (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) {r : EvId} {cell : Cell}
    (hr : X.MmaACell r cell) :
    ∃ src a vals sh j, ReadSource L X .a src r cell ∧
      X.get src = some ⟨1009, .tc (.st a vals sh)⟩ ∧ j < vals.length ∧
      cell = tcDataCell L src.1 sh a j ∧
      V5.pollRound 1257 ((X.tr src.1).take src.2) = V5.pollRound 2510 ((X.tr r.1).take r.2) ∧
      src.1 / L.block = r.1 / L.block := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨src, hsrc, -⟩ := a_read_source hp hX hf hu safe base rows init hG hWrites ht hmd hr
  obtain ⟨g, kp⟩ := r
  obtain ⟨d, s, acc, mask, index, b0, ⟨pc, he⟩, hac⟩ := id hr
  obtain ⟨hmask, lo, hi, bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, -, -, none, -⟩ := qk
    simp [aCell, none] at hac
  obtain ⟨j, hpcj, hd256, -, hdesc⟩ := pv
  obtain ⟨b, -, pb, one, p2462, ⟨j', hat⟩, warp, -⟩ :=
    Mma.Export.pv_block hp hX hf base he ⟨j, hpcj⟩
  have hj8 := j'.isLt
  obtain ⟨hcta, hlo, hhi⟩ := mma_a_range hp hX hf base he hat hr
  simp only at hcta
  obtain ⟨c1, c2, c3, c4⟩ := a_cell_form hdesc hat (by omega) (lo.trans hi.symm) hac
  have hg := V5.Frame.lt_of_get hX he
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 hg
  have lent : kp < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have cz : g / L.block * L.block / L.block = g / L.block := by simp [hp.block]
  have lp : g / L.block * L.block % L.block < 128 := by rw [Nat.mul_mod_left]; omega
  obtain ⟨lead, -⟩ := mma_leader hp hX hf he
  simp only at lead
  have cnt := Protocol.Scalar.count rows hg (Object.prob (MbarRow.slot2 (b - 1))) kp
  change V5.okPolls ((Object.prob (MbarRow.slot2 (b - 1))).loc L (g / L.block)) ((X.tr g).take kp) =
    (Object.prob (MbarRow.slot2 (b - 1))).visits (V5.pollRound 2510 ((X.tr g).take kp)) at cnt
  rw [pb] at cnt
  have vis : (Object.prob (MbarRow.slot2 (b - 1))).visits b = (b + 2 - 1 - (b - 1) % 2) / 2 := rfl
  have hk : kp < (X.tr (Protocol.KV.leader L X (g / L.block) 7)).length := by
    rw [lead]; exact lent
  have polls : (b - 1) / 2 + 1 ≤ V5.okPolls ((Object.prob (MbarRow.slot2 (b - 1))).loc L
      (g / L.block)) ((X.tr (Protocol.KV.leader L X (g / L.block) 7)).take kp) := by
    rw [lead, cnt, vis]; omega
  obtain ⟨ia, l, tx, n, rel, sc, arr, hn, -⟩ := arrival_to_mma hp hX hf rows init words hc hk polls
  obtain ⟨u, cb, hu1, bar⟩ := Softmax.Export.arrive_source hp hX arr
  obtain ⟨-, pn⟩ := Softmax.Export.arrival_polls hp hX hf arr
  subst hu1
  rw [poll_keeps 1257 bar] at pn
  have passed : u + 1 < (X.tr (g / L.block * L.block)).length :=
    (List.getElem?_eq_some_iff.mp arr).1
  obtain ⟨hh, jj, h1, h2, h3, h4, h5⟩ := thread_of_cell L hp.block (g / L.block) (index / 32 / 16)
    (index / 32 % 16) (8 * j'.val + index % 32 / 4) (by omega) (by omega) (by omega)
  obtain ⟨ih, cb', hbar, -, p1, -⟩ := peer_bar hp hX hf safe (t := g / L.block * L.block)
    (h := hh) (Or.inr (Or.inr (Or.inr rfl))) bar passed lp h1 (by rw [h2, cz])
  rw [pn] at p1
  obtain ⟨k, kd, hkb, hy0, hclean, hrd⟩ := Softmax.Export.store_of_round hp hX hf hbar
    (noUbUpto hX hbar (fun _ => nofun) (Nat.le_succ _)) p1 (r := b - 1) (by omega)
  obtain ⟨sa, svals, ssh, rfl⟩ := st_kind hp hX hf base hy0 hclean
  have hy := hy0
  have tcst : isTcColl ⟨1009, .tc (.st sa svals ssh)⟩ = true := rfl
  obtain ⟨i1, w1, s1, -, -, sta⟩ := Export.st_round hp hX hf base hy tcst (.inl rfl)
  have haddr := pst_address sta
  have i1eq : i1 = b - 1 := by omega
  subst i1eq
  obtain ⟨i2, k2, -, hs2⟩ := st_static hp hX hf base hy
  rcases hs2 with ⟨h0, -⟩ | ⟨-, -, hsh, hlen⟩
  · omega
  subst hsh
  have hcst : cell = tcDataCell L hh (.s16x32bx2 32) sa jj := by
    have hsp := cell_split L hh (sa % 2 ^ 21) 32 (sa / 2 ^ 21) jj (by omega)
    rw [show sa % 2 ^ 21 + sa / 2 ^ 21 * 2 ^ 21 = sa by omega] at hsp
    rw [hsp]
    have hceq : cell = ⟨cell.cta, cell.lane, cell.column⟩ := rfl
    rw [hceq]
    simp only [Cell.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
  have hwst : TmemWrite L X (hh, k) cell :=
    .inr (.inl ⟨sa, svals, .s16x32bx2 32, jj, ⟨1009, hy⟩, by omega, hcst⟩)
  have sdb := store_before_mma hp hX hf safe base rows init words hc hy (.inl rfl) h1 h2 hrd hk
    polls
  rw [lead] at sdb
  have cyc : ∀ {x y : EvId}, Relation.TransGen (TcStep L X) x y →
      Relation.TransGen (TcStep L X) y x → False := fun h1 h2 =>
    tcStep_acyclic hX hG _ (h1.trans h2)
  obtain ⟨hne, hw, hwb, h4', hlive⟩ := readSource_a.mp hsrc
  have hnotmma : ∀ {e : EvId} {pc' d' s' a' m'}, X.get e = some ⟨pc', .tc (.mma d' s' a' m')⟩ →
      e ≠ (hh, k) := by
    intro e pc' d' s' a' m' h heq
    rw [heq, hy] at h
    simp at h
  rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hm | hs
  · exfalso
    obtain ⟨pcw, dw, sw, aw, mw, gw, cw, l1, h1', -, -, kw⟩ := mma_write_cell hp hX hf base hm
    rcases kw with ⟨jq, hpq, hdq, -⟩ | ⟨-, -, hd, -⟩
    swap
    · omega
    obtain ⟨b2, hd2, q1, -⟩ := Mma.Export.qk_block hp hX hf base gw ⟨jq, hpq⟩
    obtain ⟨gq, ks⟩ := src
    simp only at cw
    have cta : gq / L.block = g / L.block := by rw [← cw, hcta]
    have thr : g = gq := mma_thread hp hX hf he gw cta.symm
    subst thr
    have hlt : ks < kp :=
      tcStep_same_thread (tcStep_acyclic hX hG) hwb.tcStep rfl (by rw [he]; rfl)
    have mono := countP_take_mono (V5.okPollAt 2462) (X.tr g) hlt.le
    change V5.pollRound 2462 _ ≤ V5.pollRound 2462 _ at mono
    have par : b2 % 2 = (b - 1) % 2 := by omega
    obtain ⟨b3, r3, pb3, s3, -, o⟩ := qk_store_round hp hX hf safe base rows init gw ⟨jq, hpq⟩ hy
      (show g / L.block = hh / L.block by rw [h2]) (by omega)
    simp only at pb3 s3 q1
    have hb3 : b3 = b2 := by omega
    have hr3 : r3 = b - 1 := by omega
    subst hb3 hr3
    rcases o with ⟨-, dn⟩ | ⟨lt3, -⟩
    swap
    · omega
    rcases h4' (hh, k) hwst with h | h | h | h | h | h
    · exact hnotmma gw h.symm
    · exact cyc dn.tcStep h.tcStep
    · exact hnotmma he h.symm
    · exact cyc h.tcStep sdb.tcStep
    · exact cyc h.tcBefore.tcStep sdb.tcStep
    · exact cyc h.tcBefore.tcStep sdb.tcStep
  · obtain ⟨lts, -, h1s | h2s⟩ := st_write_cell hp hX hf base hs
    · obtain ⟨a', vals', ba, w, j2, gs, rfl, hba, hj2, hc2⟩ := h1s
      obtain ⟨i3, k3, -, hs3⟩ := st_static hp hX hf base gs
      rcases hs3 with ⟨h0, -⟩ | ⟨-, -, -, hlen2⟩
      · omega
      obtain ⟨c1', c2', c3'⟩ := p_cols (L := L) (g := src.1) (w := w) hba hj2
      rw [← hc2] at c1' c2' c3'
      have cta2 : src.1 / L.block = g / L.block := by rw [← c3', hcta]
      have tcs : isTcColl ⟨1009, .tc (.st (ba + w * 2 ^ 21) vals' (.s16x32bx2 32))⟩ = true :=
        rfl
      obtain ⟨rs, wst2, s1s, -, s3s, sta2⟩ := Export.st_round hp hX hf base gs tcs (.inl rfl)
      have haddr2 := pst_address sta2
      refine ⟨src, _, vals', _, j2, hsrc, gs, by omega, hc2, ?_, cta2⟩
      have rlt : rs < b := by
        by_contra hge
        have few := pv_scores_before hp hX hf rows words (c := g / L.block)
          (s := MbarRow.slot2 rs) hg warp p2462 (by show rs % 2 = (b - 1) % 2; omega)
        simp only [ite_true] at s3s
        have dn := mma_before_pst hp hX hf safe rows init words he gs lts cta2.symm s1s s3s
          (by omega)
        exact cyc dn.tcStep hwb.tcStep
      have rge : b - 1 ≤ rs := by
        rcases h4' (hh, k) hwst with h | h | h | h | h | h
        · subst h
          simp only at s1s
          omega
        · have hthr : (hh, k).1 = src.1 :=
            (ss_one hp hX hf base (x := (hh, k)) (y := src) (cell := cell)
              ⟨_, _, _, jj, ⟨1009, hy⟩, by omega, hcst⟩
              ⟨_, _, _, j2, ⟨1009, gs⟩, by omega, hc2⟩).2
          have lt := tcStep_same_thread (tcStep_acyclic hX hG) h.tcStep hthr
            (by rw [gs]; rfl)
          have mono := countP_take_mono (V5.okPollAt 1257) (X.tr hh) lt.le
          change V5.pollRound 1257 _ ≤ V5.pollRound 1257 (List.take src.2 (X.tr hh)) at mono
          have e1 : src.1 = hh := hthr.symm
          rw [e1] at s1s
          simp only at mono
          omega
        · exact absurd (h ▸ hy) (by rw [he]; simp)
        · exact (cyc h.tcStep sdb.tcStep).elim
        · exact (cyc h.tcBefore.tcStep sdb.tcStep).elim
        · exact (cyc h.tcBefore.tcStep sdb.tcStep).elim
      show V5.pollRound 1257 _ = V5.pollRound 2510 ((X.tr g).take kp)
      omega
    · obtain ⟨a', vals', w, j2, gs, rfl, hj2, hc2⟩ := h2s
      obtain ⟨c1', c2', c3'⟩ := o_cols (L := L) (g := src.1) (w := w) hj2
      rw [← hc2] at c1'
      omega

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Values.QkSource -/

section

public section

/-! # The source of a QK step's accumulator is the step before it

A QK step `j` of a lane reads the cell the step `j - 1` of the same round wrote. The source of the
read is that step: any other write of the cell is a QK step of the lane between the two, and a QK
step is issued once per round (`qk_once`), so no step of the round lies between them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- Lane `g` issued QK step `j` at its position `k`. -/
@[expose] def QkAt (X : Execution) (g k : Nat) (j : Fin 8) : Prop :=
  ∃ d s acc mask, X.get (g, k) = some ⟨Lib.qkIssue j, .tc (.mma d s acc mask)⟩

private theorem qk_pc_ne : ∀ j j' : Fin 8, Lib.qkIssue j ≠ Lib.pvIssue j' := by
  decide +kernel

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem poll_round_mono {g k k' : Nat} (h : k ≤ k') :
    V5.pollRound 2462 ((X.tr g).take k) ≤ V5.pollRound 2462 ((X.tr g).take k') :=
  (List.take_sublist_take_left h).countP_le (p := V5.okPollAt 2462)

/-- **A QK step is the only one of its round**: two issues of step `j` in one round coincide. -/
theorem qk_unique (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {g k1 k2 : Nat} {j : Fin 8}
    (h1 : QkAt X g k1 j) (h2 : QkAt X g k2 j)
    (hr : V5.pollRound 2462 ((X.tr g).take k1) =
      V5.pollRound 2462 ((X.tr g).take k2)) : k1 = k2 := by
  obtain ⟨_, _, _, _, e1⟩ := h1
  obtain ⟨_, _, _, _, e2⟩ := h2
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · have := Mma.Export.qk_once hp hX hf words e1 e2 rfl h
    omega
  · exact h
  · have := Mma.Export.qk_once hp hX hf words e2 e1 rfl h
    omega

/-- **Two MMAs writing one cell are of one lane and one accumulator**, of the fixed QK/PV shape. -/
theorem mma_acc_eq (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {x y : EvId} {cell : Cell} (cx : X.MmaCell x cell) (cy : X.MmaCell y cell) :
    ∃ px dx sx ax mx py dy sy ay my, X.get x = some ⟨px, .tc (.mma dx sx ax mx)⟩ ∧
      X.get y = some ⟨py, .tc (.mma dy sy ay my)⟩ ∧ x.1 = y.1 ∧ dx = dy ∧
      sx.descriptor = sy.descriptor ∧ sx.lowCta = sy.lowCta ∧ sx.highCta = sy.highCta ∧
      sx.descriptor.m = 64 ∧ sx.descriptor.group = .one ∧ sx.descriptor.ws = false ∧
      dx / 2 ^ 16 = 0 := by
  obtain ⟨px, dx, sx, ax, mx, hx, ctx, dlx, dhx, lox, hix, kx⟩ := mma_write_cell hp hX hf base cx
  obtain ⟨py, dy, sy, ay, my, hy, cty, dly, dhy, loy, hiy, ky⟩ := mma_write_cell hp hX hf base cy
  have thr : x.1 = y.1 := mma_thread hp hX hf hx hy (ctx.symm.trans cty)
  have hd : dx = dy ∧ sx.descriptor = sy.descriptor ∧ sx.descriptor.m = 64 ∧
      sx.descriptor.group = .one ∧ sx.descriptor.ws = false ∧ dx < 512 := by
    rcases kx with ⟨-, -, hdx, ex⟩ | ⟨-, -, hdx, ex⟩ <;>
      rcases ky with ⟨-, -, hdy, ey⟩ | ⟨-, -, hdy, ey⟩ <;> rw [ex, ey] <;>
      first | exact ⟨by omega, rfl, rfl, rfl, rfl, by omega⟩ | (exfalso; omega)
  obtain ⟨hdd, hdesc, hm, hg, hw, hlt⟩ := hd
  exact ⟨px, dx, sx, ax, mx, py, dy, sy, ay, my, hx, hy, thr, hdd, hdesc,
    by rw [lox, loy, thr], by rw [hix, hiy, thr], hm, hg, hw, Nat.div_eq_of_lt (by omega)⟩

/-- **Two MMAs of one CTA writing a cell, the first earlier in the lane, are ordered writes.** -/
theorem mma_wb (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {x y : EvId} {cell : Cell} (cx : X.MmaCell x cell) (cy : X.MmaCell y cell) :
    x.1 = y.1 ∧ (x.2 < y.2 → WriteBefore L X x y) := by
  obtain ⟨px, dx, sx, ax, mx, py, dy, sy, ay, my, hx, hy, thr, hd, hdesc, hlo, hhi, -⟩ :=
    mma_acc_eq hp hX hf base cx cy
  refine ⟨thr, fun hlt =>
    .inl (Before.of_mma_po ⟨_, hx⟩ ⟨_, hy⟩ (V5.Frame.lt_of_get hX hx) thr hlt ?_)⟩
  exact ⟨hd, by rw [hdesc], by rw [hdesc], hlo, hhi⟩

/-- **A write of a cell before another, both MMAs of a CTA, is earlier in the lane.** -/
theorem mma_wb_lt (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) (hG : SyncGuarded L kernel X)
    {x y : EvId} {cell : Cell} (cx : X.MmaCell x cell) (cy : X.MmaCell y cell)
    (hwb : WriteBefore L X x y) : x.2 < y.2 := by
  obtain ⟨thr, fwd⟩ := mma_wb hp hX hf base cx cy
  obtain ⟨-, bwd⟩ := mma_wb hp hX hf base cy cx
  rcases Nat.lt_trichotomy x.2 y.2 with h | h | h
  · exact h
  · have e : x = y := Prod.ext thr h
    subst e
    exact (writeBefore_asymm hX hG hwb hwb).elim
  · exact (writeBefore_asymm hX hG hwb (bwd h)).elim

/-- A Tensor Memory write by an MMA event is an MMA write. -/
theorem mma_of_write {x : EvId} {cell : Cell} {pc d s acc mask}
    (hx : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩) (hw : TmemWrite L X x cell) :
    X.MmaCell x cell := by
  rcases hw with mc | ⟨a, v, sh, i, ⟨pc', hst⟩, -⟩ | ⟨c, cta, ix, ln, ⟨pc', hcp⟩, -⟩ |
    ⟨sp, ⟨pc', hsh⟩, -⟩
  · exact mc
  · cases get_tc_inj hx hst
  · cases get_tc_inj hx hcp
  · cases get_tc_inj hx hsh

/-- **The source of a QK step's accumulator read is the step before it.** -/
theorem qk_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) (hG : SyncGuarded L kernel X)
    {g kp : Nat} {cell : Cell} {src : EvId} {d s mask} {j j' : Fin 8}
    (he : X.get (g, kp) = some ⟨Lib.qkIssue j, .tc (.mma d s true mask)⟩)
    (hrd : X.MmaReadCell (g, kp) cell) (hs : ReadSource L X .acc src (g, kp) cell)
    (hsm : X.MmaCell src cell) (hj' : j'.val + 1 = j.val) :
    ∃ kR, src = (g, kR) ∧ QkAt X g kR j' ∧
      V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take kp) := by
  have words : RoleBytes L X := fun h => Shared.role_bytes hp hX h
  obtain ⟨kR, ltR, ⟨dR, sR, aR, mR, getR⟩, qR, wr, wb⟩ :=
    qk_prev_step hp hX hf hu base hrd he rfl j' hj'
  have hmR : X.MmaCell (g, kR) cell := mma_of_write getR wr
  have hmp : X.MmaCell (g, kp) cell := mma_read_write hp hX hf base hrd
  obtain ⟨hne, -, hsw, hmaster, -⟩ := readSource_acc.mp hs
  rcases hmaster (g, kR) wr with h | h | h | h
  · exact ⟨kR, h.symm, ⟨dR, sR, aR, mR, getR⟩, qR⟩
  · exact absurd (congrArg Prod.snd h) (by simp; omega)
  · exfalso
    have lt1 := mma_wb_lt hp hX hf base hG hmR hsm h
    have lt2 := mma_wb_lt hp hX hf base hG hsm hmp hsw
    obtain ⟨hthr, -⟩ := mma_wb hp hX hf base hsm hmp
    obtain ⟨ks, hks⟩ : ∃ ks, src = (g, ks) := ⟨src.2, Prod.ext hthr rfl⟩
    subst hks
    simp only at lt1 lt2
    obtain ⟨pcs, ds, ss, as, ms, hes, -, dls, dhs, -, -, kind⟩ := mma_write_cell hp hX hf base hsm
    obtain ⟨pcp, dp, sp, ap, mp, hep, -, dlp, dhp, -, -, kindp⟩ := mma_write_cell hp hX hf base hmp
    have hpe : pcp = Lib.qkIssue j := (Event.mk.inj (Option.some.inj (hep.symm.trans he))).1
    obtain ⟨j2, hpcs⟩ : ∃ j2, pcs = Lib.qkIssue j2 := by
      rcases kindp with ⟨-, -, hdp, -⟩ | ⟨j3, hpv, -⟩
      · rcases kind with ⟨j2, h2, -⟩ | ⟨-, -, hd, -⟩
        · exact ⟨j2, h2⟩
        · exfalso
          omega
      · exact absurd (hpe.symm.trans hpv) (qk_pc_ne _ _)
    have rks : V5.pollRound 2462 ((X.tr g).take ks) = V5.pollRound 2462 ((X.tr g).take kp) := by
      have := poll_round_mono (X := X) (g := g) lt1.le
      have := poll_round_mono (X := X) (g := g) lt2.le
      omega
    have hqs : QkAt X g ks j2 := ⟨ds, ss, as, ms, by rw [← hpcs]; exact hes⟩
    have hqp : QkAt X g kp j := ⟨d, s, true, mask, he⟩
    have hqr : QkAt X g kR j' := ⟨dR, sR, aR, mR, getR⟩
    rcases Nat.lt_trichotomy j2.val j.val with h1 | h1 | h1
    · rcases Nat.lt_or_ge j2.val j'.val with h2 | h2
      · obtain ⟨kk, ltk, d3, s3, a3, m3, getk, qk⟩ :=
          Mma.Export.qk_prior hp hX hf words hu getR rfl j2 h2
        have := qk_unique hp hX hf words ⟨d3, s3, a3, m3, getk⟩ hqs (by omega)
        omega
      · have : j2 = j' := Fin.ext (by omega)
        subst this
        have := qk_unique hp hX hf words hqr hqs (by omega)
        omega
    · have : j2 = j := Fin.ext h1
      subst this
      have := qk_unique hp hX hf words hqs hqp rks
      omega
    · obtain ⟨kk, ltk, d3, s3, a3, m3, getk, qk⟩ :=
        Mma.Export.qk_prior hp hX hf words hu hes hpcs j h1
      have := qk_unique hp hX hf words ⟨d3, s3, a3, m3, getk⟩ hqp (by omega)
      omega
  · exfalso
    exact writeBefore_asymm hX hG wb (.inl h)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
end
end

/-! ## Protocol.Values.Results -/

section

public section

/-! # The values of the MMAs' results

A completed MMA read its operands, so its ideal arithmetic gives a single-precision number at every
cell it writes when its operand elements and its old value are numbers (`eval_mma`). The old value
is an earlier MMA's result of the lane, completed before it, or the word of a rescale store; so one
induction along the lane gives every result (`results`). Only the typing is proved, never the
values: the operand elements and the stored words are the facts `Elements`, and they do not depend
on the loads (a lane that read a non-number at a floating instruction is dead, and a dead lane
stores nothing). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- **The numbers the MMAs read**: the elements of every completed MMA's operands, and the words of
the stores that an accumulating MMA reads. -/
structure Elements (Dom : EvId → Prop) (L : Launch) (X : Execution) : Prop where
  /-- The B elements (the K and V tiles). -/
  b : ∀ {i d s acc mask ops row k}, Dom i → X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true →
    X.async.mmaOperands i = some ops → row < 128 → k < 16 →
    ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row k = .ok y
  /-- The A elements of a QK MMA (the query tile). -/
  q : ∀ {i d s acc mask ops row k}, Dom i → X.MmaIssue i d s acc mask → s.aTmem = none →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → row < 64 → k < 16 →
    ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok x
  /-- The A elements of a PV MMA (the probabilities). -/
  p : ∀ {i d s acc mask ops row k a}, Dom i → X.MmaIssue i d s acc mask → s.aTmem = some a →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → row < 64 → k < 16 →
    ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok x
  /-- The word of a store that is the source of an accumulating MMA's read (not any store of the
  cell: a QK step reads cells that an earlier round's probability store wrote too). -/
  store : ∀ {i src cell old}, Dom i → X.MmaReadCell i cell → ReadSource L X .acc src i cell →
    StoreValue L X src cell old → ∃ r : ℝ, valFloat .f32 old = .ok r

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A completed MMA recorded its operands. -/
theorem operands_of_done (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    (hd : X.async.mmaDone i = true) : ∃ ops, X.async.mmaOperands i = some ops := by
  obtain ⟨-, ⟨-, hstarted⟩, -, -⟩ := hX.tma
  have hst := hstarted i hd
  cases h : X.async.mmaOperands i with
  | none => simp [AsyncCopy.Snapshot.mmaStarted, h] at hst
  | some ops => exact ⟨ops, rfl⟩

/-- **The ideal value of a QK or PV MMA**, from its operand elements and its old value. -/
theorem eval_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {Dom : EvId → Prop} (E : Elements Dom L X) {g k d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat}
    {row col : Nat} {cell : Cell} (hdom : Dom (g, k))
    (hi : X.MmaIssue (g, k) d s acc mask)
    (hpos : writeCell s d mask row col = some cell) (hd : X.async.mmaDone (g, k) = true)
    {ops : AsyncCopy.MmaOperands} (hops : X.async.mmaOperands (g, k) = some ops)
    {old : Option Value} {prev : ℝ}
    (hprev : Assumption.idealMmaAccumulator .f32 acc old = .ok prev) :
    ∃ r : ℝ, eval Assumptions.all s.descriptor acc ops.a ops.b old row col =
      .ok (.float .f32 r) := by
  obtain ⟨pc, he⟩ := id hi
  obtain ⟨hv, hla, hlb⟩ := hX.mma_observation_shape hi hops
  obtain ⟨hrow, hcol⟩ := resultCell_rowcol (writeCell_resultCell hpos)
  obtain ⟨hk, hA⟩ : (s.descriptor.kind = .f16 .bf16 .f32 ∧ s.descriptor.ws = false ∧
      s.descriptor.negateA = false ∧ s.descriptor.negateB = false ∧ s.descriptor.m = 64 ∧
      s.descriptor.n = 128) ∧ ∀ r k, r < 64 → k < 16 →
      ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a r k = .ok x := by
    obtain ⟨-, -, -, b, ⟨j, -, -, hat, hdesc⟩ | ⟨j, -, -, hat, hdesc⟩⟩ :=
      Mma.Export.columns hp hX hf base he
    · exact ⟨by rw [hdesc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun r k hr hk => E.q hdom hi hat hd hops hr hk⟩
    · exact ⟨by rw [hdesc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun r k hr hk => E.p hdom hi hat hd hops hr hk⟩
  obtain ⟨hkind, hws', hna, hnb, hm64, hn128⟩ := hk
  have hr64 : row < 64 := hm64 ▸ hrow
  have hc128 : col < 128 := hn128 ▸ hcol
  have hxs : ∀ k, k < 16 → ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k =
      .ok x := fun k hk' => hA row k hr64 hk'
  have hys : ∀ k, k < 16 → ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k =
      .ok y := fun k hk' => E.b hdom hi hd hops hc128 hk'
  choose! x hx using hxs
  choose! y hy using hys
  exact ⟨_, eval_sum16 (name := _) (sc := _) rfl hkind
    (by rw [hkind]; exact List.mem_singleton.mpr rfl) hv hws' hna hnb
    (by rw [hla]; simp [Operand.bytes, Operand.rows, Operand.extent, hws'])
    (by rw [hlb]; simp [Operand.bytes, Operand.rows, Operand.extent]) hrow hcol hx hy hprev⟩

/-- **Every cell of a completed MMA has a single-precision value.** -/
theorem results (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) {Dom : EvId → Prop} (E : Elements Dom L X)
    (closed : ∀ i j cell, Dom i → X.MmaReadCell i cell → X.MmaCell j cell →
      WriteBefore L X j i → Dom j) :
    ∀ k g d s acc mask row col cell, Dom (g, k) → X.MmaIssue (g, k) d s acc mask →
      writeCell s d mask row col = some cell → X.async.mmaDone (g, k) = true →
      ∃ r : ℝ, Result L Assumptions.all X (g, k) cell (.float .f32 r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g d s acc mask row col cell hdom hi hpos hd
  obtain ⟨ops, hops⟩ := operands_of_done hX hd
  obtain ⟨pc, he⟩ := id hi
  cases acc
  · obtain ⟨r, hr⟩ := eval_cell hp hX hf base E hdom hi hpos hd hops (old := none) (prev := 0) rfl
    exact ⟨r, .overwrite hi hpos hops hr⟩
  have hrd : X.MmaReadCell (g, k) cell := ⟨d, s, mask, row, col, hi, writeCell_resultCell hpos⟩
  have hc : X.MmaCell (g, k) cell := ⟨d, s, true, mask, row, col, hi, hpos⟩
  have hcell : ∀ {i : EvId} {d' s' a' m'}, X.MmaIssue i d' s' a' m' → X.MmaCell i cell →
      WriteBefore L X i (g, k) → i.1 = g ∧ i.2 < k := by
    intro i d' s' a' m' hi' hmc hwb
    obtain ⟨pc', he'⟩ := id hi'
    have cta := (Tmem.mma_cells hp hX hf base (.inl hmc)).1.symm.trans
      (Tmem.mma_cells hp hX hf base (.inl hc)).1
    have hg := Tmem.mma_thread hp hX hf he' he cta
    exact ⟨hg, tcStep_same_thread (tcStep_acyclic hX hG) hwb.tcStep hg (by rw [he]; rfl)⟩
  have cand : ∃ w, TmemWrite L X w cell ∧ WriteBefore L X w (g, k) := by
    by_cases hfirst : ∃ d s mask, X.get (g, k) = some ⟨Lib.pvIssue 0, .tc (.mma d s true mask)⟩
    · obtain ⟨d', s', mask', e⟩ := hfirst
      exact Tmem.acc_first hp hX hf hu base hrd e
    · exact Tmem.acc_prev hp hX hf hu base hrd fun d s mask e => hfirst ⟨d, s, mask, e⟩
  have hcv : ∀ i d' s' a' m', X.MmaIssue i d' s' a' m' → X.MmaCell i cell →
      WriteBefore L X i (g, k) → CompletedValues L Assumptions.all X i := by
    intro i d' s' a' m' hi' hmc hwb hdi c' ⟨d2, s2, a2, m2, r2, c2, hi2, hp2⟩
    have hDi := closed _ _ _ hdom hrd hmc hwb
    obtain ⟨hg, hlt⟩ := hcell hi' hmc hwb
    obtain ⟨gi, ki⟩ := i
    obtain ⟨r, hr⟩ := ih ki hlt gi d2 s2 a2 m2 r2 c2 c' hDi hi2 hp2 hdi
    exact ⟨_, hr⟩
  obtain ⟨src, -, hsrc, -⟩ := Tmem.acc_source hp hX hf safe base rows init hG hws ht hmd hcv
    hd hrd cand
  obtain ⟨-, hsw, hswb, -⟩ := id hsrc
  rcases tmemWrite_of_no_copy (Lib.no_cp hX) (Tmem.no_shift hX) hsw with hm | hs
  · obtain ⟨d', s', a', m', r', c', hi', hp'⟩ := id hm
    obtain ⟨hg, hlt⟩ := hcell hi' hm hswb
    have hds := Tmem.acc_mma_done hp hX hf base hG hd hrd hsrc hm
    obtain ⟨gs, ks⟩ := src
    simp only at hg hlt
    subst hg
    obtain ⟨r1, hr1⟩ := ih ks hlt gs d' s' a' m' r' c' cell
      (closed _ _ _ hdom hrd hm hswb) hi' hp' hds
    obtain ⟨r, hr⟩ := eval_cell hp hX hf base E hdom hi hpos hd hops (old := some (.float .f32 r1))
      (prev := r1) rfl
    exact ⟨r, .accumulate hi hpos hops hr1 hsrc hr⟩
  · obtain ⟨old, hv⟩ := Tmem.store_value hs
    obtain ⟨r1, h1⟩ := E.store hdom hrd hsrc hv
    obtain ⟨r, hr⟩ := eval_cell hp hX hf base E hdom hi hpos hd hops (old := some old)
      (prev := r1) (by simpa [Assumption.idealMmaAccumulator] using h1)
    exact ⟨r, .accumulateStored hi hpos hops hv hsrc hr⟩

/-- **Every derived value of a completed MMA's cell is a single-precision number.** -/
theorem result_float (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (hG : SyncGuarded L kernel X) {Dom : EvId → Prop} (E : Elements Dom L X)
    (closed : ∀ i j cell, Dom i → X.MmaReadCell i cell → X.MmaCell j cell →
      WriteBefore L X j i → Dom j)
    {i : EvId} {cell : Cell} {v : Value} (h : Result L Assumptions.all X i cell v) :
    Dom i → X.async.mmaDone i = true → ∃ r : ℝ, v = .float .f32 r := by
  induction h with
  | overwrite issue position reads arithmetic =>
    intro hdom hd
    obtain ⟨r, hr⟩ := eval_cell hp hX hf base E hdom issue position hd reads (old := none)
      (prev := 0) rfl
    exact ⟨r, Except.ok.inj (arithmetic.symm.trans hr)⟩
  | accumulate issue position reads previous provenance arithmetic ih =>
    intro hdom hd
    rename_i i0 d0 s0 mask0 row0 col0 cell0 ops0 value0 source0 old0
    have hrd : X.MmaReadCell i0 cell0 := ⟨d0, s0, mask0, row0, col0, issue,
      writeCell_resultCell position⟩
    obtain ⟨d1, s1, a1, m1, r1, c1, hi1, hp1⟩ : ∃ d s acc mask row col,
        X.MmaIssue source0 d s acc mask ∧ writeCell s d mask row col = some cell0 := by
      cases previous with
      | overwrite issue' position' => exact ⟨_, _, _, _, _, _, issue', position'⟩
      | accumulate issue' position' => exact ⟨_, _, _, _, _, _, issue', position'⟩
      | accumulateStored issue' position' => exact ⟨_, _, _, _, _, _, issue', position'⟩
    have hm : X.MmaCell source0 cell0 := ⟨d1, s1, a1, m1, r1, c1, hi1, hp1⟩
    have hds := Tmem.acc_mma_done hp hX hf base hG hd hrd provenance hm
    obtain ⟨-, -, hswb, -⟩ := id provenance
    obtain ⟨r2, hr2⟩ := ih (closed _ _ _ hdom hrd hm hswb) hds
    subst hr2
    obtain ⟨r, hr⟩ := eval_cell hp hX hf base E hdom issue position hd reads
      (old := some (.float .f32 r2)) (prev := r2) rfl
    exact ⟨r, Except.ok.inj (arithmetic.symm.trans hr)⟩
  | accumulateStored issue position reads previous provenance arithmetic =>
    intro hdom hd
    rename_i i0 d0 s0 mask0 row0 col0 cell0 ops0 value0 source0 old0
    have hrd : X.MmaReadCell i0 cell0 := ⟨d0, s0, mask0, row0, col0, issue,
      writeCell_resultCell position⟩
    obtain ⟨r1, h1⟩ := E.store hdom hrd provenance previous
    obtain ⟨r, hr⟩ := eval_cell hp hX hf base E hdom issue position hd reads (old := some old0)
      (prev := r1) (by simpa [Assumption.idealMmaAccumulator] using h1)
    exact ⟨r, Except.ok.inj (arithmetic.symm.trans hr)⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.StoreElement -/

section

public section

/-! # The store a MMA's accumulator read takes its word from

The source of an accumulator read that is a store is the rescale store (pc 2328): a probability
store (pc 1009) writes columns below 256, which only QK steps read, and a QK step that accumulates
has its block's previous step as a write before it, so by the rounds (`qk_store_round`) a store
before the step is before the previous step too. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A probability store is not the source of a QK step's accumulator read.** -/
theorem pst_not_acc_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (hG : SyncGuarded L kernel X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    {i src : EvId} {cell : Cell} {a vals sh}
    (hrd : X.MmaReadCell i cell) (hs : ReadSource L X .acc src i cell)
    (hy : X.get src = some ⟨1009, .tc (.st a vals sh)⟩)
    (hcell : ∃ ba w j, (ba = 0 ∨ ba = 128) ∧ a = ba + w * 2 ^ 21 ∧ j < 32 ∧
      cell = tcDataCell L src.1 (.s16x32bx2 32) a j) : False := by
  obtain ⟨g, kp⟩ := i
  have cyc : ∀ {x y : EvId}, Relation.TransGen (TcStep L X) x y →
      Relation.TransGen (TcStep L X) y x → False := fun h1 h2 =>
    tcStep_acyclic hX hG _ (h1.trans h2)
  obtain ⟨ba, w, j, hba, rfl, hj, hc⟩ := hcell
  obtain ⟨c1, c2, c3⟩ := p_cols (L := L) (g := src.1) (w := w) hba hj
  rw [← hc] at c1 c2 c3
  have hmc := mma_read_write hp hX hf base hrd
  obtain ⟨pc1, d1, s1, acc1, mask1, he1, cta, lo, hi, -, -, kind⟩ :=
    mma_write_cell hp hX hf base hmc
  obtain ⟨d0, s0, mask0, row, col, ⟨pc0, he0⟩, -⟩ := id hrd
  rw [he1] at he0
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he0
  rcases kind with ⟨jq, hpc, hd, -⟩ | ⟨jp, -, hd, -⟩
  swap
  · omega
  obtain ⟨kR, lt, ⟨j', d', s', a', m', get0⟩, pe, hw0, hwb0⟩ :=
    qk_prev hp hX hf hu base hrd he1 hpc
  have hd1 : d1 = ba := by omega
  obtain ⟨b, hbd, q1, -⟩ := Mma.Export.qk_block hp hX hf base he1 ⟨jq, hpc⟩
  obtain ⟨b', hbd', q1', -⟩ := Mma.Export.qk_block hp hX hf base get0 ⟨j', rfl⟩
  have hbb : b' = b := by omega
  have hd2 : d' = ba := by rw [hbd', hbb, ← hbd, hd1]
  have hmod : (ba + w * 2 ^ 21) % 2 ^ 21 = ba := by omega
  have ctax : (g, kp).1 / L.block = src.1 / L.block := by rw [← c3]; exact cta.symm
  obtain ⟨bx, r, pb, s1', -, o1⟩ := qk_store_round hp hX hf safe base rows init he1 ⟨jq, hpc⟩ hy
    ctax (by rw [hmod, hd1])
  obtain ⟨bx', r', pb', s2', -, o0⟩ := qk_store_round hp hX hf safe base rows init get0 ⟨j', rfl⟩ hy
    ctax (by rw [hmod, hd2])
  simp only at pb pb' s1' s2' q1 q1'
  have hrr : r' = r := by omega
  have hbx : bx' = bx := by omega
  subst hbx
  subst hrr
  obtain ⟨hne, -, hwb, h4, -⟩ := readSource_acc.mp hs
  rcases h4 (g, kR) hw0 with h | h | h | h
  · rw [h, hy] at get0
    simp at get0
  · simp only [Prod.mk.injEq, true_and] at h
    omega
  · rcases o1 with ⟨-, dn⟩ | ⟨l1, -⟩
    · exact cyc dn.tcStep hwb.tcStep
    · rcases o0 with ⟨l0, -⟩ | ⟨-, sd⟩
      · omega
      · exact cyc sd.tcStep h.tcStep
  · exact cyc h.tcStep hwb0.tcStep

/-- **The `store` field of `Elements`**: the word of a store that is the source of an accumulator
read is an f32 number, given that the rescale store writes them. -/
theorem store_element (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (hG : SyncGuarded L kernel X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    {i src : EvId} {cell : Cell} {old : Value} (hrd : X.MmaReadCell i cell)
    (hs : ReadSource L X .acc src i cell) (hv : StoreValue L X src cell old)
    (W : ∀ {a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) :
    ∃ r : ℝ, valFloat .f32 old = .ok r := by
  obtain ⟨a, vals, sh, j, ⟨pc, hst⟩, hj, hc⟩ := hv
  have hlen : j < vals.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨-, -, h1 | h2⟩ := st_write_cell hp hX hf base (x := src) (cell := cell)
    ⟨a, vals, sh, j, ⟨pc, hst⟩, hlen, hc⟩
  · obtain ⟨a', vals', ba, w, j', g1, ha, hba, hj', hc'⟩ := h1
    exact (pst_not_acc_source hp hX hf hu hG safe base rows init hrd hs g1
      ⟨ba, w, j', hba, ha, hj', hc'⟩).elim
  · obtain ⟨a', vals', w, j', g2, -⟩ := h2
    rw [hst] at g2
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at g2
    obtain ⟨rfl, rfl, rfl, -⟩ := g2
    obtain ⟨r, hr⟩ := W hst _ (List.mem_of_getElem? hj)
    exact ⟨r, by rw [hr]; rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PElement -/

section

public section

/-! # The A elements of a PV MMA are numbers

The source of the A read is a probability store (`Tmem.pv_a_store`), whose word is a pair of bf16
numbers (`Iface.PWords`); the two bytes of an element are the two bytes of one half of the word
(`aCell_pair`, `AReadOk`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An A element of a PV MMA, with its probability store**: the element of step `j` at
`(row, kk)` is the half of the word `j2` of the store of the round of the ordinal, which sits at
the cell of the element. -/
theorem p_element_at (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (W : Iface.PWords X)
    {g k d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {j : Fin 8}
    {ops : AsyncCopy.MmaOperands} {row kk : Nat}
    (he : X.get (g, k) = some ⟨Lib.pvIssue j, .tc (.mma d s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) (hrow : row < 64) (hk : kk < 16) :
    ∃ (b : Nat) (src : EvId) (a' : Nat) (vals : List Value) (sh : TcShape) (j2 : Nat) (x y : ℝ),
      V5.pollRound 2510 ((X.tr g).take k) = b ∧
      X.get src = some ⟨1009, .tc (.st a' vals sh)⟩ ∧
      vals[j2]? = some (.pair (.float .bf16 x) (.float .bf16 y)) ∧
      V5.pollRound 1257 ((X.tr src.1).take src.2) = b ∧ src.1 / L.block = g / L.block ∧
      (tcDataCell L src.1 sh a' j2).lane = 32 * (row / 16) + row % 16 ∧
      (tcDataCell L src.1 sh a' j2).column = 128 * ((b - 1) % 2) + 8 * j.val + kk / 2 ∧
      Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row kk =
        .ok (if kk % 2 = 0 then x else y) := by
  obtain ⟨-, lo, hi', bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j', hpc, -⟩ := qk
    have ne : ∀ j j' : Fin 8, Lib.pvIssue j ≠ Lib.qkIssue j' := by decide
    exact absurd hpc (ne j j')
  obtain ⟨j', hpcj, -, -, hdesc⟩ := pv
  obtain ⟨b, hb, -, hA⟩ := Mma.Export.pv_acc hp hX hf base he ⟨j, rfl⟩
  have hat := hA j rfl
  have j8 := j.isLt
  have hb' : 2 * (row * 16 + kk) < Operand.bytes .a s.descriptor := by
    rw [hdesc]
    show 2 * (row * 16 + kk) < 2048
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hsh⟩ := Mma.Export.issue_shape hp hX hf base he
  obtain ⟨⟨cell, pos⟩, hac⟩ : ∃ c, aCell s (2 * (row * 16 + kk)) = some c := by
    rcases hsh .a _ hb' with ⟨loc, hl⟩ | ⟨-, hc⟩
    · rw [byteLoc_a_tmem (by rw [hat]; rfl)] at hl
      cases hl
    · exact hc
  obtain ⟨hac1, hp2, hp4⟩ := aCell_pair hac
  obtain ⟨-, hlane, hcol, -, hpos'⟩ := a_cell_form hdesc hat (by omega) (lo.trans hi'.symm) hac
  have hr0 : X.MmaACell (g, k) cell := ⟨d, s, acc, mask, _, pos, ⟨_, he⟩, hac⟩
  obtain ⟨src, a', vals, sh, j2, hsrc, hy, hj, hcl, hround, hcta⟩ :=
    pv_a_store hp hX hf hu safe base rows init hG hWrites ht hmd hr0
  obtain ⟨x, y, hv⟩ := W hy vals[j2] (List.getElem_mem hj)
  have hwr : Wrote L Assumptions.all X src cell vals[j2] :=
    .inr (.inl ⟨a', vals, sh, j2, ⟨1009, hy⟩, List.getElem?_eq_getElem hj, hcl⟩)
  have hby : vals[j2].bytes = 4 := by rw [hv]; rfl
  have hb0 := hX.tcRead.2 _ _ _ _ _ _ _ ⟨d, s, acc, mask, ⟨_, he⟩, hac⟩ hsrc hwr hops
    (by omega)
  have hb1 := hX.tcRead.2 _ _ _ _ _ _ _ ⟨d, s, acc, mask, ⟨_, he⟩, hac1⟩ hsrc hwr hops
    (by omega)
  rw [hv] at hb0 hb1
  have e1 : 2 * (row * 16 + kk) / 32 = row := by omega
  have e2 : 2 * (row * 16 + kk) % 32 % 4 = 2 * (kk % 2) := by omega
  have e3 : 2 * (row * 16 + kk) % 32 / 4 = kk / 2 := by omega
  have e4 : 2 * (row * 16 + kk) / 32 / 16 = row / 16 := by omega
  rw [e4, e1] at hlane
  rw [e3] at hcol
  have hpos : pos = 2 * (kk % 2) := by rw [hpos']; omega
  have e00 : (Value.pair (.float .bf16 x) (.float .bf16 y)).byteAt 0 =
      (Value.float .bf16 x).byteAt 0 := rfl
  have e01 : (Value.pair (.float .bf16 x) (.float .bf16 y)).byteAt 1 =
      (Value.float .bf16 x).byteAt 1 := rfl
  have e10 : (Value.pair (.float .bf16 x) (.float .bf16 y)).byteAt 2 =
      (Value.float .bf16 y).byteAt 0 := rfl
  have e11 : (Value.pair (.float .bf16 x) (.float .bf16 y)).byteAt 3 =
      (Value.float .bf16 y).byteAt 1 := rfl
  refine ⟨b, src, a', vals, sh, j2, x, y, hb, hy, by rw [List.getElem?_eq_getElem hj, hv],
    hround.trans hb, hcta, by rw [← hcl]; omega, by rw [← hcl]; omega, ?_⟩
  rcases (by omega : pos = 0 ∨ pos = 2) with rfl | rfl
  · have : kk % 2 = 0 := by omega
    simp only [this, ↓reduceIte]
    refine element_of_bytes (.inr rfl) fun z hz => ?_
    interval_cases z
    · simpa [e00] using hb0
    · simpa [e01] using hb1
  · have : ¬ kk % 2 = 0 := by omega
    simp only [this, ↓reduceIte]
    refine element_of_bytes (.inr rfl) fun z hz => ?_
    interval_cases z
    · simpa [e10] using hb0
    · simpa [e11] using hb1

/-- **The A elements field of `Elements` for the PV MMAs**: every A element of a completed PV MMA
is a number, given that the probability store writes pairs of numbers. -/
theorem p_element (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (W : Iface.PWords X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {a : Nat}
    {ops : AsyncCopy.MmaOperands} {row kk : Nat} (hi : X.MmaIssue i d s acc mask)
    (hat : s.aTmem = some a) (hops : X.async.mmaOperands i = some ops) (hrow : row < 64)
    (hk : kk < 16) :
    ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row kk = .ok x := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨_, _, _, _, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, -, -, none, -⟩ := qk
    rw [none] at hat
    cases hat
  obtain ⟨j, hpcj, -⟩ := pv
  subst hpcj
  obtain ⟨_, _, _, _, _, _, x, y, _, _, _, _, _, _, _, he'⟩ :=
    p_element_at hp hX hf hu safe base rows init hG hWrites ht hmd W he hops hrow hk
  exact ⟨_, he'⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvSource -/

section

public section

/-! # The source of a PV step's accumulator

The PV steps of a lane are in program order by their key `8 b + j` (ordinal `b`, step `j`): one
issue per key (`pv_once`). The accumulator read of the step with key `n + 1` has the step with key
`n` before it, and its source is that step, or the rescale store of the round before its block when
that store writes the cell (the step `0` of an ordinal at least `2`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- Lane `g` issued PV step `j` at its position `k`. -/
@[expose] def PvAt (X : Execution) (g k : Nat) (j : Fin 8) : Prop :=
  ∃ d s acc mask, X.get (g, k) = some ⟨Lib.pvIssue j, .tc (.mma d s acc mask)⟩

/-- The key of a PV step: its ordinal and its index. -/
@[expose] def pvKey (X : Execution) (g k : Nat) (j : Fin 8) : Nat :=
  8 * V5.pollRound 2510 ((X.tr g).take k) + j.val

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A PV step is issued once per ordinal.** -/
theorem pv_unique (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {g k1 k2 : Nat} {j : Fin 8}
    (h1 : PvAt X g k1 j) (h2 : PvAt X g k2 j)
    (hr : V5.pollRound 2510 ((X.tr g).take k1) =
      V5.pollRound 2510 ((X.tr g).take k2)) : k1 = k2 := by
  obtain ⟨_, _, _, _, e1⟩ := h1
  obtain ⟨_, _, _, _, e2⟩ := h2
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · have := Mma.Export.pv_once hp hX hf words e1 e2 rfl h
    omega
  · exact h
  · have := Mma.Export.pv_once hp hX hf words e2 e1 rfl h
    omega

/-- **The PV steps of a lane are in program order of their keys.** -/
theorem pv_key_lt (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X) {g k k' : Nat}
    {j j' : Fin 8} (h : PvAt X g k j) (h' : PvAt X g k' j')
    (lt : pvKey X g k' j' < pvKey X g k j) : k' < k := by
  by_contra not
  have mono : V5.pollRound 2510 ((X.tr g).take k) ≤ V5.pollRound 2510 ((X.tr g).take k') :=
    (List.take_sublist_take_left (Nat.le_of_not_lt not)).countP_le (p := V5.okPollAt 2510)
  obtain ⟨d, s, a, mk, e⟩ := h
  have j8 := j.isLt
  have j8' := j'.isLt
  unfold pvKey at lt
  obtain ⟨-, -, prior, -⟩ := Mma.Export.pv_prior hp hX hf words hu e rfl
  have hb : V5.pollRound 2510 ((X.tr g).take k') = V5.pollRound 2510 ((X.tr g).take k) := by omega
  have hj : j'.val < j.val := by omega
  obtain ⟨kR, ltk, d2, s2, a2, m2, g2, q2⟩ := prior j' hj
  have := pv_unique hp hX hf words ⟨d2, s2, a2, m2, g2⟩ h' (by omega)
  omega

/-- **Of the PV steps writing a cell, none lies between two adjacent keys**: the step before a
step is the only write of the lane between its two neighbours' sources. -/
theorem pv_between (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (hu : NoUbOutside L X) {g kc kp ks : Nat}
    {jc jp js : Fin 8} (hc : PvAt X g kc jc) (hp' : PvAt X g kp jp) (hs : PvAt X g ks js)
    (key : pvKey X g kc jc + 1 = pvKey X g kp jp) (l1 : kc ≤ ks) (l2 : ks < kp) : ks = kc := by
  have a1 : ¬ pvKey X g ks js < pvKey X g kc jc := fun h =>
    absurd (pv_key_lt hp hX hf words hu hc hs h) (by omega)
  have a2 : ¬ pvKey X g kp jp < pvKey X g ks js := fun h =>
    absurd (pv_key_lt hp hX hf words hu hs hp' h) (by omega)
  have a3 : pvKey X g ks js ≠ pvKey X g kp jp := fun h => by
    unfold pvKey at h
    have jj : js = jp := Fin.ext (by have := js.isLt; have := jp.isLt; omega)
    subst jj
    have := pv_unique hp hX hf words hs hp' (by omega)
    omega
  have eq : pvKey X g ks js = pvKey X g kc jc := by omega
  unfold pvKey at eq
  have jj : js = jc := Fin.ext (by have := js.isLt; have := jc.isLt; omega)
  subst jj
  exact pv_unique hp hX hf words hs hc (by omega)

/-- The rescale store `st` of round `r` writes `cell`. -/
@[expose] def RescaleAt (L : Launch) (X : Execution) (st : EvId) (r : Nat) (cell : Cell) : Prop :=
  ∃ a vals sh jj, X.get st = some ⟨2328, .tc (.st a vals sh)⟩ ∧ jj < vals.length ∧
    cell = tcDataCell L st.1 sh a jj ∧ V5.pollRound 1257 ((X.tr st.1).take st.2) = r + 1

private theorem pv_ne_qk_PvSource : ∀ j j' : Fin 8, Lib.pvIssue j ≠ Lib.qkIssue j'
    := by decide +kernel

/-- A PV issue writes the accumulator at column 256 with the PV descriptor. -/
theorem pv_cols (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {g k d s acc mask} {j : Fin 8}
    (he : X.get (g, k) = some ⟨Lib.pvIssue j, .tc (.mma d s acc mask)⟩) :
    d = 256 ∧ s.descriptor = Lib.pvDesc := by
  obtain ⟨_, _, _, _, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j', hpc, -⟩ := qk
    exact absurd hpc (pv_ne_qk_PvSource j j')
  · obtain ⟨j', -, hd, -, hD⟩ := pv
    exact ⟨hd, hD⟩

/-- A rescale store writes the cells of its own CTA. -/
theorem rescale_cta (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {st : EvId} {r : Nat} {cell : Cell}
    (h : RescaleAt L X st r cell) : cell.cta = st.1 / L.block := by
  obtain ⟨a, vals, sh, jj, hy, hj, hc, -⟩ := h
  obtain ⟨-, -, k1 | k2⟩ := st_write_cell hp hX hf base (x := st) (cell := cell)
    ⟨a, vals, sh, jj, ⟨2328, hy⟩, hj, hc⟩
  · obtain ⟨a1, v1, ba, w, j1, g1, -⟩ := k1
    rw [hy] at g1
    simp at g1
  · obtain ⟨a2, v2, w, j2, g2, ha, hj2, hc2⟩ := k2
    have := (o_cols (L := L) (g := st.1) (w := w) hj2).2.2
    rw [← ha] at this
    rw [hc2]
    exact this

/-- **The source of a PV step's accumulator read**: a step `j > 0` has the step `j - 1` of its
ordinal; step `0` of an ordinal `b ≥ 2` has the last step of ordinal `b - 1` (when no rescale store
of round `b - 1` writes the cell) or that rescale store. -/
theorem pv_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (hG : SyncGuarded L kernel X)
    (tie : RescaleLd X) {g kp : Nat} {cell : Cell} {src : EvId} {d s mask} {j : Fin 8}
    (he : X.get (g, kp) = some ⟨Lib.pvIssue j, .tc (.mma d s true mask)⟩)
    (hrd : X.MmaReadCell (g, kp) cell) (hs : ReadSource L X .acc src (g, kp) cell) :
    (0 < j.val → ∃ kR j', j'.val + 1 = j.val ∧ src = (g, kR) ∧ PvAt X g kR j' ∧
      V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2510 ((X.tr g).take kp)) ∧
    (j.val = 0 → 2 ≤ V5.pollRound 2510 ((X.tr g).take kp) ∧
      ((∃ kR, src = (g, kR) ∧ PvAt X g kR 7 ∧
        V5.pollRound 2510 ((X.tr g).take kR) = V5.pollRound 2510 ((X.tr g).take kp) - 1 ∧
        ∀ st, ¬ RescaleAt L X st (V5.pollRound 2510 ((X.tr g).take kp) - 1) cell) ∨
      RescaleAt L X src (V5.pollRound 2510 ((X.tr g).take kp) - 1) cell)) := by
  have words : RoleBytes L X := fun h => Shared.role_bytes hp hX h
  obtain ⟨b, hd256, pb, hb1, -, -, warp, hacc⟩ := Mma.Export.pv_block hp hX hf base he ⟨j, rfl⟩
  obtain ⟨-, -, prior, last⟩ := Mma.Export.pv_prior hp hX hf words hu he rfl
  have cyc : ∀ {x y : EvId}, Relation.TransGen (TcStep L X) x y →
      Relation.TransGen (TcStep L X) y x → False := fun h1 h2 =>
    tcStep_acyclic hX hG _ (h1.trans h2)
  rw [pb]
  -- the candidate: the step just before this one in key order
  obtain ⟨jc, kc, hcAt, hkc, key, hbc, hj7⟩ : ∃ (jc : Fin 8) (kc : Nat), PvAt X g kc jc ∧ kc < kp ∧
      pvKey X g kc jc + 1 = pvKey X g kp j ∧
      V5.pollRound 2510 ((X.tr g).take kc) = (if 0 < j.val then b else b - 1) ∧
      (j.val = 0 → jc = 7) := by
    rcases Nat.eq_zero_or_pos j.val with h0 | hpos
    · have b2 : 2 ≤ b := by
        rcases hacc j rfl rfl with h | h <;> omega
      obtain ⟨kR, lt, d2, s2, a2, m2, g2, q2⟩ := last (by rw [pb]; exact b2)
      refine ⟨7, kR, ⟨d2, s2, a2, m2, g2⟩, lt, ?_, (by simp [h0, pb] at q2 ⊢; omega),
        fun _ => rfl⟩
      unfold pvKey
      rw [q2, pb]
      omega
    · let jc : Fin 8 := ⟨j.val - 1, by have := j.isLt; omega⟩
      obtain ⟨kR, lt, d2, s2, a2, m2, g2, q2⟩ := prior jc (by simp [jc]; omega)
      refine ⟨jc, kR, ⟨d2, s2, a2, m2, g2⟩, lt, ?_, (by simp [hpos, pb] at q2 ⊢; omega),
        fun h => by omega⟩
      unfold pvKey
      rw [q2, pb]
      simp [jc]
      omega
  obtain ⟨dc, sc, ac, mc, hgc⟩ := hcAt
  obtain ⟨hdc, hDc⟩ := pv_cols hp hX hf base hgc
  obtain ⟨-, hDp⟩ := pv_cols hp hX hf base he
  obtain ⟨hwc, hwbc⟩ := step_candidate hp hX hf base hrd he hgc hkc (hdc.trans hd256.symm)
    (hDc.trans hDp.symm)
  obtain ⟨hne, hw, hwb, hmaster, -⟩ := readSource_acc.mp hs
  have hmp : X.MmaCell (g, kp) cell := mma_read_write hp hX hf base hrd
  have hmc : X.MmaCell (g, kc) cell := mma_of_write hgc hwc
  have hcm : (g, kc) = src ∨ WriteBefore L X (g, kc) src := by
    rcases hmaster (g, kc) hwc with h | h | h | h
    · exact .inl h
    · simp only [Prod.mk.injEq, true_and] at h
      omega
    · exact .inr h
    · exact absurd (hwbc.tcStep) (fun hc => cyc hc (WriteBefore.tcStep (.inl h)))
  obtain ⟨pcc, dcc, scc, accc, maskc, hec, ctc, hl1, hh1, -, -, -⟩ :=
    mma_write_cell hp hX hf base hmc
  have e := Option.some.inj (hgc.symm.trans hec)
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e
  obtain ⟨-, rfl, -, -, -⟩ := e
  have col256 : 256 ≤ cell.column := by omega
  have ctp : cell.cta = g / L.block := by
    obtain ⟨-, -, -, -, -, -, ct, -⟩ := mma_write_cell hp hX hf base hmp
    exact ct
  obtain ⟨gs, ks⟩ := src
  have main : (gs, ks) = (g, kc) ∨ ∃ r, RescaleAt L X (gs, ks) r cell ∧ r < b ∧
      V5.pollRound 2510 ((X.tr g).take kc) ≤ r := by
    rcases tmemWrite_of_no_copy (Lib.no_cp hX) (no_shift hX) hw with hsm | hst
    · left
      obtain ⟨hthr, -⟩ := mma_wb hp hX hf base hsm hmp
      have lt2 := mma_wb_lt hp hX hf base hG hsm hmp hwb
      simp only at hthr lt2
      subst hthr
      have lt1 : kc ≤ ks := by
        rcases hcm with h | h
        · simp only [Prod.mk.injEq, true_and] at h
          omega
        · exact Nat.le_of_lt (mma_wb_lt hp hX hf base hG hmc hsm h)
      obtain ⟨pcs, ds, ss, as, ms, hes, -, hl2, hh2, -, -, kind⟩ :=
        mma_write_cell hp hX hf base hsm
      obtain ⟨js, hpcs⟩ : ∃ js : Fin 8, pcs = Lib.pvIssue js := by
        rcases kind with ⟨j2, -, hd2, -⟩ | ⟨j2, h2, -⟩
        · omega
        · exact ⟨j2, h2⟩
      subst hpcs
      have := pv_between hp hX hf words hu ⟨dc, sc, ac, mc, hgc⟩ ⟨d, s, true, mask, he⟩
        ⟨ds, ss, as, ms, hes⟩ key lt1 lt2
      rw [this]
    · right
      obtain ⟨a, vals, sh, jj, ⟨pcs, hy⟩, hlen, hc⟩ := hst
      obtain ⟨-, -, k1 | k2⟩ := st_write_cell hp hX hf base (x := (gs, ks)) (cell := cell)
        ⟨a, vals, sh, jj, ⟨pcs, hy⟩, hlen, hc⟩
      · exfalso
        obtain ⟨a1, v1, ba, w, j1, g1, ha1, hb1, hj1, hc1⟩ := k1
        obtain ⟨-, c2, -⟩ := p_cols (L := L) (g := gs) (w := w) hb1 hj1
        rw [← ha1, ← hc1] at c2
        omega
      · obtain ⟨a2, v2, w, j2, g2, ha2, hj2, hc2⟩ := k2
        have e := Option.some.inj (hy.symm.trans g2)
        simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at e
        obtain ⟨rfl, -, -, -⟩ := e
        have tc : isTcColl ⟨2328, .tc (.st a vals sh)⟩ = true := rfl
        obtain ⟨r, w', s1, -, -, -⟩ := Proof.Export.st_round hp hX hf base hy tc (.inr rfl)
        have hres : RescaleAt L X (gs, ks) r cell := ⟨a, vals, sh, jj, hy, hlen, hc, s1⟩
        have cw : gs / L.block = g / L.block := (rescale_cta hp hX hf base hres).symm.trans ctp
        have hlt : r < b := by
          by_contra hge
          have wbp := pv_store_small hp hX hf safe hG base rows init tie hy s1 he cw pb
            (by omega)
          exact cyc wbp.tcStep hwb.tcStep
        refine ⟨r, hres, hlt, ?_⟩
        by_contra hgt
        have sd := store_pv_before hp hX hf safe base rows init hy s1 hgc cw rfl (by omega)
        rcases hcm with h | h
        · rw [← h, hgc] at hy
          simp at hy
        · exact cyc sd.tcStep h.tcStep
  have b2 : j.val = 0 → 2 ≤ b := fun h0 => by
    rcases hacc j rfl rfl with h | h <;> omega
  rcases main with h | ⟨r, hres, hlt, hle⟩
  · rw [h] at hmaster
    refine ⟨fun hpos => ?_, fun h0 => ?_⟩
    · simp only [hpos, ite_true] at hbc
      refine ⟨kc, jc, ?_, h, ⟨dc, sc, ac, mc, hgc⟩, hbc⟩
      unfold pvKey at key
      omega
    · have np : ¬ 0 < j.val := by omega
      simp only [np, ite_false] at hbc
      refine ⟨b2 h0, Or.inl ⟨kc, h, ?_, hbc, ?_⟩⟩
      · have := hj7 h0
        subst this
        exact ⟨dc, sc, ac, mc, hgc⟩
      · rintro ⟨gt, kt⟩ ⟨sa, sv, ssh, sj, sy, sjl, scell, srd⟩
        have cwt : gt / L.block = g / L.block :=
          (rescale_cta hp hX hf base ⟨sa, sv, ssh, sj, sy, sjl, scell, srd⟩).symm.trans ctp
        have hwr : TmemWrite L X (gt, kt) cell := .inr (.inl ⟨sa, sv, ssh, sj, ⟨2328, sy⟩, sjl,
          scell⟩)
        have sd := store_pv_before hp hX hf safe base rows init sy srd he cwt pb
          (show b - 1 < b by omega)
        have wb := pv_store_small hp hX hf safe hG base rows init tie sy srd hgc cwt rfl
          (by omega)
        rcases hmaster _ hwr with h1 | h1 | h1 | h1
        · rw [h1, hgc] at sy
          simp at sy
        · rw [h1, he] at sy
          simp at sy
        · exact cyc wb.tcStep h1.tcStep
        · exact cyc (WriteBefore.tcStep (.inl h1)) sd.tcStep
  · refine ⟨fun hpos => ?_, fun h0 => ?_⟩
    · exfalso
      simp only [hpos, ite_true] at hbc
      omega
    · have np : ¬ 0 < j.val := by omega
      simp only [np, ite_false] at hbc
      refine ⟨b2 h0, Or.inr ?_⟩
      have : r = b - 1 := by omega
      rw [← this]
      exact hres

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QkResults -/

section

public section

/-! # The results of the QK MMAs are numbers

The QK MMAs read the query tile and the K tile, and accumulate onto an earlier QK MMA's result:
the rescale store and the probability store are never the source of their accumulator (the cells
they write are the O columns, and the probability store is excluded by the order of the rounds).
So the induction of `results` over the QK MMAs alone needs neither the probability words nor the
rescale words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- The issues of the QK MMAs. -/
@[expose] def QkIssue (X : Execution) (i : EvId) : Prop :=
  ∃ pc d s acc mask, X.get i = some ⟨pc, .tc (.mma d s acc mask)⟩ ∧ ∃ j : Fin 8, pc = Lib.qkIssue j

private theorem qk_ne_pv : ∀ j j' : Fin 8, Lib.qkIssue j ≠ Lib.pvIssue j' := by decide +kernel

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A QK MMA's accumulator is never read from a store.** -/
theorem qk_nostore (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) {i src : EvId} {cell : Cell} (hd : QkIssue X i)
    (hrd : X.MmaReadCell i cell) (hs : ReadSource L X .acc src i cell)
    (hst : StoreCell L X src cell) : False := by
  obtain ⟨a, vals, sh, j, ⟨pc, hst⟩, hlen, hc⟩ := hst
  have hmc := mma_read_write hp hX hf base hrd
  obtain ⟨pc1, d1, s1, acc1, mask1, he1, -, lo, hi1, -, -, kind⟩ :=
    mma_write_cell hp hX hf base hmc
  obtain ⟨pc', d', s', a', m', he', j', hpc'⟩ := hd
  have hpc : pc' = pc1 := (Event.mk.inj (Option.some.inj (he'.symm.trans he1))).1
  rcases kind with ⟨jq, -, hd1, -⟩ | ⟨jp, hpcj, -⟩
  swap
  · exact qk_ne_pv _ _ (hpc'.symm.trans (hpc.trans hpcj))
  obtain ⟨-, -, h1 | h2⟩ := st_write_cell hp hX hf base (x := src) (cell := cell)
    ⟨a, vals, sh, j, ⟨pc, hst⟩, hlen, hc⟩
  · obtain ⟨a', vals', ba, w, j', g1, ha, hba, hj', hc'⟩ := h1
    exact pst_not_acc_source hp hX hf hu hG safe base rows init hrd hs g1
      ⟨ba, w, j', hba, ha, hj', hc'⟩
  · obtain ⟨a', vals', w, j', g2, ha, hj', hc'⟩ := h2
    have := (o_cols (L := L) (g := src.1) (w := w) hj').1
    rw [← ha, ← hc'] at this
    have hc2 := hc
    rw [hc'] at hc2
    omega

/-- **The elements of the QK MMAs** are numbers, and their accumulator is never a store word. -/
theorem qk_elements (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X) :
    Elements (QkIssue X) L X := by
  refine
    { b := fun _ hi _ hops hrow hk => elements_b hp hX hf rows init words hu nub form base hi hops
        hrow hk
      q := fun _ hi hat _ hops hrow hk => elements_q hp hX hf (query_tile hp hX hf words) base hi
        hat hops hrow hk
      p := fun hd hi hat _ _ _ _ => ?_
      store := fun {i src cell old} hd hrd hs hv => ?_ }
  · obtain ⟨pc, he⟩ := hi
    obtain ⟨pc', d', s', a', m', he', j, hpc'⟩ := hd
    have hpc : pc' = pc := (Event.mk.inj (Option.some.inj (he'.symm.trans he))).1
    obtain ⟨-, lo, hi', bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
    · obtain ⟨j, -, -, none, -⟩ := qk
      rw [none] at hat
      cases hat
    · obtain ⟨j', hpcj, -⟩ := pv
      exact absurd (hpc'.symm.trans (hpc.trans hpcj)) (qk_ne_pv _ _)
  · exfalso
    obtain ⟨a, vals, sh, j, hT, hj, hc⟩ := hv
    exact qk_nostore hp hX hf hu safe base rows init hG hd hrd hs
      ⟨a, vals, sh, j, hT, (List.getElem?_eq_some_iff.mp hj).1, hc⟩

/-- The cells of a QK MMA's accumulator are written by QK MMAs only. -/
theorem qk_closed (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) :
    ∀ i j cell, QkIssue X i → X.MmaReadCell i cell → X.MmaCell j cell →
      WriteBefore L X j i → QkIssue X j := by
  intro i j cell hd hrd hmc _
  have hmc0 := mma_read_write hp hX hf base hrd
  obtain ⟨pc1, d1, s1, acc1, mask1, he1, -, lo, hi1, -, -, kind⟩ :=
    mma_write_cell hp hX hf base hmc0
  obtain ⟨pc', d', s', a', m', he', j', hpc'⟩ := hd
  have hpc : pc' = pc1 := (Event.mk.inj (Option.some.inj (he'.symm.trans he1))).1
  obtain ⟨pc2, d2, s2, acc2, mask2, he2, -, lo2, hi2, -, -, kind2⟩ :=
    mma_write_cell hp hX hf base hmc
  rcases kind with ⟨jq, -, hd1, -⟩ | ⟨jp, hpcj, -⟩
  swap
  · exact absurd (hpc'.symm.trans (hpc.trans hpcj)) (qk_ne_pv _ _)
  rcases kind2 with ⟨jq2, hq2, hd2, -⟩ | ⟨jp2, -, hd2, -⟩
  · exact ⟨pc2, d2, s2, acc2, mask2, he2, jq2, hq2⟩
  · omega


/-- **Every cell a completed QK MMA writes has a single-precision value.** -/
theorem qk_results (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X) :
    ∀ k g d s acc mask row col cell, QkIssue X (g, k) → X.MmaIssue (g, k) d s acc mask →
      writeCell s d mask row col = some cell → X.async.mmaDone (g, k) = true →
      ∃ r : ℝ, Result L Assumptions.all X (g, k) cell (.float .f32 r) :=
  results hp hX hf hu safe base rows init hG hws ht hmd
    (qk_elements hp hX hf hu safe base rows init hG words nub form) (qk_closed hp hX hf base)

/-- **Every value a QK MMA leaves in a cell is a single-precision number.** -/
theorem qk_float (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    {i : EvId} {cell : Cell} {v : Value} (h : Result L Assumptions.all X i cell v)
    (hq : QkIssue X i) (hd : X.async.mmaDone i = true) : ∃ r : ℝ, v = .float .f32 r :=
  result_float hp hX hf base hG (qk_elements hp hX hf hu safe base rows init hG words nub form)
    (qk_closed hp hX hf base) h hq hd

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvElems -/

section

public section

/-! # The elements of the PV MMAs

The A element of step `j` at `(row, kk)` of the PV MMA of ordinal `b` is the probability of the key
`16 j + kk` of the round `b - 1` (`pw`, the value the probability stores of that round write: the
hypothesis `PWords`), and the B element at `(row, kk)` is the cache element of the V head column
`row` at the token row `16 (j % 4) + kk` of the slab half `j / 4` of block `b - 1`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

/-- The issues of the PV MMAs. -/
@[expose] def PvIssue (X : Execution) (i : EvId) : Prop :=
  ∃ pc d s acc mask, X.get i = some ⟨pc, .tc (.mma d s acc mask)⟩ ∧ ∃ j : Fin 8, pc = Lib.pvIssue j

/-- The step index of the PV issue at a program counter. -/
@[expose] def pvStep (pc : Nat) : Nat := [2530, 2533, 2535, 2537, 2539, 2541, 2543, 2545].idxOf pc

theorem pvStep_pvIssue : ∀ j : Fin 8, pvStep (Lib.pvIssue j) = j.val := by decide

/-- The step of the PV issue `i`. -/
@[expose]
def pvStepOf (X : Execution) (i : EvId) : Nat := ((X.get i).map (fun e => pvStep e.pc)).getD 0

/-- The tile row of a Tensor Memory lane of the half datapath. -/
@[expose] def laneRow (l : Nat) : Nat := 16 * (l / 32) + l % 32

/-- The value `pw cta round row key` of the probability of a key (of the block of a round) in the
row of the tile: what the pair words of the probability stores of that round hold, for the rows
that load (`QRowValid`). -/
@[expose]
def PWords (Q : Params) (L : Launch) (X : Execution) (pw : Nat → Nat → Nat → Nat → ℝ) : Prop :=
  ∀ t k a vals sh jj r, Lib.QRowValid Q L (t / L.block) (laneRow (tcDataCell L t sh a jj).lane) →
    X.get (t, k) = some ⟨1009, .tc (.st a vals sh)⟩ →
    V5.pollRound 1257 ((X.tr t).take k) = r + 1 → jj < vals.length →
    vals[jj]? = some (Value.pair
      (Value.float .bf16 (pw (t / L.block) r (laneRow (tcDataCell L t sh a jj).lane)
        (2 * ((tcDataCell L t sh a jj).column - 128 * (r % 2)))))
      (Value.float .bf16 (pw (t / L.block) r (laneRow (tcDataCell L t sh a jj).lane)
        (2 * ((tcDataCell L t sh a jj).column - 128 * (r % 2)) + 1))))

/-- The A element of the PV issue `i` at row `row`, column `k`. -/
@[expose]
def pvA (L : Launch) (X : Execution) (pw : Nat → Nat → Nat → Nat → ℝ) (i : EvId) (row k : Nat) :
    ℝ :=
  pw (i.1 / L.block) (V5.pollRound 2510 ((X.tr i.1).take i.2) - 1) row (16 * pvStepOf X i + k)

/-- The B element of the PV issue `i` at row `row`, column `k`. -/
@[expose]
noncomputable def pvB (Q : Params) (L : Launch) (X : Execution) (i : EvId) (row k : Nat) : ℝ :=
  kvElem Q L (i.1 / L.block) (V5.pollRound 2510 ((X.tr i.1).take i.2) - 1) 1 (pvStepOf X i / 4)
    (row / 64) (row % 64) (16 * (pvStepOf X i % 4) + k)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem pv_ne_qk_PvElems : ∀ j j' : Fin 8, Lib.pvIssue j ≠ Lib.qkIssue j'
    := by decide +kernel

/-- **The `Ea` hypothesis for the PV MMAs.** -/
theorem pv_a_ideal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (W : Iface.PWords X)
    {pw : Nat → Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {row kk : Nat} (hq : PvIssue X i)
    (hi : X.MmaIssue i d s acc mask) (hops : X.async.mmaOperands i = some ops)
    (hrow : row < 64) (hk : kk < 16) (valid : Lib.QRowValid Q L (i.1 / L.block) row) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row kk = .ok (pvA L X pw i row kk) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨pc', d', s', acc', mask', he', j, hj⟩ := hq
  obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  subst hj
  obtain ⟨b, src, a', vals, sh, j2, x, y, hb, hy, hv, hr, hc, hlane, hcol, hel⟩ :=
    p_element_at hp hX hf hu safe base rows init hG hWrites ht hmd W he hops hrow hk
  obtain ⟨b1, -, pb1, hb1, -⟩ := Mma.Export.pv_block hp hX hf base he ⟨j, rfl⟩
  have hbb : b1 = b := by omega
  subst hbb
  have hP := P src.1 src.2 a' vals sh j2 (b1 - 1) (by
    rw [hlane, hc]
    have e0 : laneRow (32 * (row / 16) + row % 16) = row := by unfold laneRow; omega
    rw [e0]
    exact valid) hy (by omega)
    (List.getElem?_eq_some_iff.mp hv).1
  rw [hv] at hP
  simp only [Option.some.injEq, Value.pair.injEq, Value.float.injEq, true_and] at hP
  obtain ⟨hx, hy'⟩ := hP
  rw [hlane, hcol, hc] at hx hy'
  have e0 : laneRow (32 * (row / 16) + row % 16) = row := by unfold laneRow; omega
  have e1 : 128 * ((b1 - 1) % 2) + 8 * j.val + kk / 2 - 128 * ((b1 - 1) % 2) =
      8 * j.val + kk / 2 := by omega
  rw [e0, e1] at hx hy'
  have st : pvStepOf X (g, k) = j.val := by
    simp [pvStepOf, he, pvStep_pvIssue]
  have key : pvA L X pw (g, k) row kk =
      if kk % 2 = 0 then x else y := by
    unfold pvA
    rw [st]
    simp only []
    rw [pb1]
    by_cases h2 : kk % 2 = 0
    · simp only [h2, ↓reduceIte]
      rw [hx, show 16 * j.val + kk = 2 * (8 * j.val + kk / 2) by omega]
    · simp only [h2, ↓reduceIte]
      rw [hy', show 16 * j.val + kk = 2 * (8 * j.val + kk / 2) + 1 by omega]
  rw [key]
  exact hel

/-- **The `Eb` hypothesis for the PV MMAs.** -/
theorem pv_b_ideal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {i d s acc mask ops row k} (hq : PvIssue X i) (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (hrow : row < 128) (hk : k < 16) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row k = .ok (pvB Q L X i row k) := by
  obtain ⟨g, k0⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨pc', d', s', acc', mask', he', j, hj⟩ := hq
  obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  subst hj
  obtain ⟨b, -, hb, -⟩ := Mma.Export.pv_block hp hX hf base he ⟨j, rfl⟩
  have := pv_b_elem hp hX hf rows init words hu nub form base he hops rfl hrow hk hb
  have st : pvStepOf X (g, k0) = j.val := by simp [pvStepOf, he, pvStep_pvIssue]
  simp only [pvB, st]
  rw [this]
  simp [hb]

/-- The cells of a PV MMA's accumulator are written by PV MMAs only. -/
theorem pv_closed (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) :
    ∀ i j cell, PvIssue X i → X.MmaReadCell i cell → X.MmaCell j cell →
      WriteBefore L X j i → PvIssue X j := by
  intro i j cell hd hrd hmc _
  have hmc0 := mma_read_write hp hX hf base hrd
  obtain ⟨pc1, d1, s1, acc1, mask1, he1, -, lo, hi1, -, -, kind⟩ :=
    mma_write_cell hp hX hf base hmc0
  obtain ⟨pc', d', s', a', m', he', j', hpc'⟩ := hd
  have hpc : pc' = pc1 := (Event.mk.inj (Option.some.inj (he'.symm.trans he1))).1
  obtain ⟨pc2, d2, s2, acc2, mask2, he2, -, lo2, hi2, -, -, kind2⟩ :=
    mma_write_cell hp hX hf base hmc
  rcases kind with ⟨jq, hq1, hd1, -⟩ | ⟨jp, hpcj, hd1, -⟩
  · exact absurd (hpc'.symm.trans (hpc.trans hq1)) (pv_ne_qk_PvElems _ _)
  rcases kind2 with ⟨jq2, -, hd2, -⟩ | ⟨jp2, hp2, -⟩
  · omega
  · exact ⟨pc2, d2, s2, acc2, mask2, he2, jp2, hp2⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.LdsWord -/

section

public section

/-! # The words a score load returns are numbers

The cells of a score load are written by QK MMAs and by the probability store of earlier rounds. The
latest write before the load is a QK MMA: a probability store before the load is of an earlier round
than the load's, and the QK MMA that the load's poll observed is of a later block, written after it.
The QK results are numbers (`qk_float`), so the word the load returns is one. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A derived MMA result is one of a cell the MMA writes. -/
theorem result_cell {i : EvId} {cell : Cell} {v : Value}
    (h : Result L Assumptions.all X i cell v) : X.MmaCell i cell := by
  cases h with
  | overwrite issue position => exact ⟨_, _, _, _, _, _, issue, position⟩
  | accumulate issue position => exact ⟨_, _, _, _, _, _, issue, position⟩
  | accumulateStored issue position => exact ⟨_, _, _, _, _, _, issue, position⟩

/-- **A score load's word is a QK result**: its source and the number the source holds. -/
public theorem ld_s_result (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) {t k0 a vals sh j}
    (he : X.get (t, k0) = some ⟨1265, .tc (.ld a vals sh)⟩) (hj : j < vals.length) :
    ∃ src r, ReadSource L X .ld src (t, k0) (tcDataCell L t sh a j) ∧
      Result L Assumptions.all X src (tcDataCell L t sh a j) (.float .f32 r) ∧
      X.async.mmaDone src = true ∧ vals[j]? = some (.float .f32 r) := by
  have hl : LoadCell L X (t, k0) j (tcDataCell L t sh a j) := ⟨a, vals, sh, ⟨1265, he⟩, hj, rfl⟩
  obtain ⟨rl, hj64, lt, s1, s3, cellEq⟩ := ld_s_cell hp hX hf base he hj
  have qk_of : ∀ i, X.MmaCell i (tcDataCell L t sh a j) → QkIssue X i := by
    intro i hmc
    obtain ⟨pc1, d1, s1', acc1, mask1, he1, -, lo, hi1, -, -, kind⟩ :=
      mma_write_cell hp hX hf base hmc
    rcases kind with ⟨jq, hq, -⟩ | ⟨jp, -, hd1, -⟩
    · exact ⟨pc1, d1, s1', acc1, mask1, he1, jq, hq⟩
    · rw [cellEq] at lo hi1
      dsimp only at lo hi1
      split_ifs at lo hi1 <;> omega
  have hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask → X.MmaCell i (tcDataCell L t sh a j) →
      WriteBefore L X i (t, k0) → CompletedValues L Assumptions.all X i := by
    intro i d s acc mask hi hmc hwb hdi c ⟨d2, s2, a2, m2, r2, c2, hi2, hp2⟩
    obtain ⟨g, k⟩ := i
    obtain ⟨r, hr⟩ := qk_results hp hX hf hu safe base rows init hG hws ht
      hmd words nub form k g d2 s2 a2 m2 r2 c2 c
      (qk_of _ hmc) hi2 hp2 hdi
    exact ⟨_, hr⟩
  obtain ⟨src, value, hrs, hw, hdone⟩ :=
    ld_source_done hp hX hf hu safe base rows init hG hws ht hCV hl
  rcases hw with hres | hst | hcp | hsh
  · have hmc := result_cell hres
    obtain ⟨r, hv⟩ := qk_float hp hX hf hu safe base rows init hG words nub form hres
      (qk_of _ hmc) (hdone hmc)
    subst hv
    exact ⟨src, r, hrs, hres, hdone hmc, LoadReadOk.f32 hX.tcRead.1 ⟨1265, he⟩ hl hrs (.inl hres)⟩
  · exfalso
    obtain ⟨a', vals', sh', j', ⟨pc, hst⟩, hj', hc'⟩ := hst
    have hlen : j' < vals'.length := (List.getElem?_eq_some_iff.mp hj').1
    have hsc : StoreCell L X src (tcDataCell L t sh a j) :=
      ⟨a', vals', sh', j', ⟨pc, hst⟩, hlen, hc'⟩
    obtain ⟨-, -, h1 | h2⟩ := st_write_cell hp hX hf base hsc
    swap
    · obtain ⟨a2, vals2, w2, j2, g2, ha, hj2, hc2⟩ := h2
      have := (o_cols (L := L) (g := src.1) (w := w2) hj2).1
      rw [← ha, ← hc2, cellEq] at this
      dsimp only at this
      split_ifs at this <;> omega
    obtain ⟨a1, vals1, ba, w1, j1, hy, ha, hba, hj1, hc1⟩ := h1
    obtain ⟨r1, r2, s1', s2', par, ord⟩ := ld_s_pst hp hX hf safe base he hj hsc
    obtain ⟨hne, -, hwb, hstab, -⟩ := readSource_ld.mp hrs
    rcases ord with ⟨early, -⟩ | ⟨late, hrb⟩
    swap
    · exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep hrb hne).trans hwb.tcStep)
    obtain ⟨w, hw0, hwb0, rc, b, s1c, cnt, parb, dst, sc, acc, mask, gw, q1⟩ :=
      ld_s_cand hp hX hf hu safe base rows init he hj 0
    have hrc : rc = r1 := by omega
    subst hrc
    have hwe : w ≠ (t, k0) := fun h => by rw [h, he] at gw; cases gw
    rcases hstab w hw0 with heq | hws0 | hrb0
    · rw [heq, hy] at gw
      have := (Event.mk.inj (Option.some.inj gw)).1
      exact absurd this.symm (by decide : Lib.qkIssue 0 ≠ 1009)
    · rcases tmemWrite_of_no_copy (Lib.no_cp hX) (Tmem.no_shift hX) hw0 with hm | hs'
      swap
      · obtain ⟨ax, vx, shx, jx, ⟨pcx, hx⟩, -⟩ := hs'
        rw [hx] at gw
        cases gw
      obtain ⟨pc1, d1, s1'', acc1, mask1, he1, cw, lo, hi1, -, -, kind⟩ :=
        mma_write_cell hp hX hf base hm
      have he0 := he1.symm.trans gw
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
      obtain ⟨-, rfl, -, -, -⟩ := he0
      obtain ⟨c1, c2, c3⟩ := p_cols (L := L) (g := src.1) (w := w1) hba hj1
      rw [← ha, ← hc1] at c1 c2 c3
      rcases kind with ⟨jq, -, hd1, -⟩ | ⟨jp, -, hd1, -⟩
      swap
      · omega
      have hmod : (ba + w1 * 2 ^ 21) % 2 ^ 21 = ba := by omega
      obtain ⟨b', r'', q1', s2'', -, o⟩ := qk_store_round hp hX hf safe base rows init
        (x := w) (y := src) gw ⟨0, rfl⟩ hy
        (cw.symm.trans c3) (by rw [ha, hmod]; omega)
      rcases o with ⟨h1', -⟩ | ⟨-, sd⟩
      · omega
      · exact tcStep_acyclic hX hG _ (sd.tcStep.trans hws0.tcStep)
    · have hrb1 : ReadBefore L X .ld (t, k0) w := hrb0
      exact tcStep_acyclic hX hG _ ((ReadBefore.tcStep hrb1 hwe).trans hwb0.tcStep)
  · obtain ⟨c, _, _, _, _, _, _, hp', -⟩ := hcp
    exact (Lib.no_cp hX _ _ hp').elim
  · obtain ⟨_, _, ⟨⟨sp, hp', -⟩, -⟩, -⟩ := hsh
    exact (Tmem.no_shift hX _ _ hp').elim

/-- **Every word a score load returns is a single-precision number.** -/
public theorem ld_s_word (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X) {t k0 a vals sh j}
    (he : X.get (t, k0) = some ⟨1265, .tc (.ld a vals sh)⟩) (hj : j < vals.length) :
    ∃ r : ℝ, vals[j]? = some (.float .f32 r) :=
  let ⟨_, r, _, _, _, h⟩ := ld_s_result hp hX hf hu safe base rows init hG hws ht hmd words nub form
    he hj
  ⟨r, h⟩

/-- **Every word a score load returns is a typed number** (`SK.fl`). -/
public theorem ld_s_fl (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X) {t k0 a vals sh}
    (he : X.get (t, k0) = some ⟨1265, .tc (.ld a vals sh)⟩) : ∀ x ∈ vals, SK.fl.Has x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨r, hr⟩ := ld_s_word hp hX hf hu safe base rows init hG hws ht hmd words nub form he hj
  rw [List.getElem?_eq_getElem hj] at hr
  rw [Option.some.inj hr]
  exact has_float_fl r

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.LdoWord -/

section

public section

/-! # The words an accumulator load returns are numbers

The cells of the load of pc 2260 are written by PV MMAs and by the rescale store of earlier rounds
(a probability store writes the score columns). The MMAs before the load have numbers as results,
given the elements they read, and the stored words are numbers by hypothesis: both are claims
about events with a tcgen05 path to the load. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every word an accumulator load returns is a single-precision number**, given the elements
the MMAs before it read and the words of the rescale stores before it. -/
public theorem ld_o_word (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) {t k0 pc a vals sh j}
    (he : X.get (t, k0) = some ⟨pc, .tc (.ld a vals sh)⟩) (hpc : pc = 2260 ∨ pc = 2607)
    (hj : j < vals.length)
    (E : Elements (fun i => Relation.TransGen (TcStep L X) i (t, k0)) L X)
    (hW : ∀ src, Relation.TransGen (TcStep L X) src (t, k0) → ∀ {a vals sh},
      X.get src = some ⟨2328, .tc (.st a vals sh)⟩ → ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) :
    ∃ r : ℝ, vals[j]? = some (.float .f32 r) := by
  have closed : ∀ i j cell, Relation.TransGen (TcStep L X) i (t, k0) → X.MmaReadCell i cell →
      X.MmaCell j cell → WriteBefore L X j i → Relation.TransGen (TcStep L X) j (t, k0) :=
    fun _ _ _ h _ _ hwb => hwb.tcStep.trans h
  have hl : LoadCell L X (t, k0) j (tcDataCell L t sh a j) := ⟨a, vals, sh, ⟨pc, he⟩, hj, rfl⟩
  obtain ⟨kk, -, -, -, -, -, cellEq⟩ := ld_o_cell hp hX hf base he hpc hj
  have hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask → X.MmaCell i (tcDataCell L t sh a j) →
      WriteBefore L X i (t, k0) → CompletedValues L Assumptions.all X i := by
    intro i d s acc mask hi hmc hwb hdi c ⟨d2, s2, a2, m2, r2, c2, hi2, hp2⟩
    obtain ⟨g, k⟩ := i
    obtain ⟨r, hr⟩ := results hp hX hf hu safe base rows init hG hws ht hmd E closed k g d2 s2 a2
      m2 r2 c2 c hwb.tcStep hi2 hp2 hdi
    exact ⟨_, hr⟩
  obtain ⟨src, value, hrs, hw, hdone⟩ :=
    ld_source_done hp hX hf hu safe base rows init hG hws ht hCV hl
  obtain ⟨hne, -, hwb, -, -⟩ := readSource_ld.mp hrs
  rcases hw with hres | hst | hcp | hsh
  · obtain ⟨r, hv⟩ := result_float hp hX hf base hG E closed hres hwb.tcStep
      (hdone (result_cell hres))
    subst hv
    exact ⟨r, LoadReadOk.f32 hX.tcRead.1 ⟨pc, he⟩ hl hrs (.inl hres)⟩
  · obtain ⟨a', vals', sh', j', ⟨pc, hst⟩, hj', hc'⟩ := hst
    have hlen : j' < vals'.length := (List.getElem?_eq_some_iff.mp hj').1
    have hsc : StoreCell L X src (tcDataCell L t sh a j) :=
      ⟨a', vals', sh', j', ⟨pc, hst⟩, hlen, hc'⟩
    obtain ⟨-, -, h1 | h2⟩ := st_write_cell hp hX hf base hsc
    · exfalso
      obtain ⟨a1, vals1, ba, w1, j1, hy, ha, hba, hj1, hc1⟩ := h1
      obtain ⟨c1, c2, -⟩ := p_cols (L := L) (g := src.1) (w := w1) hba hj1
      rw [← ha, ← hc1, cellEq] at c1 c2
      dsimp only at c1 c2
      split_ifs at c1 c2 <;> omega
    · obtain ⟨a2, vals2, w2, j2, g2, -⟩ := h2
      obtain rfl : pc = 2328 := (Event.mk.inj (Option.some.inj (hst.symm.trans g2))).1
      obtain ⟨r, hr⟩ := hW src hwb.tcStep hst _ (List.mem_of_getElem? hj')
      rw [hr] at hj'
      exact ⟨r, LoadReadOk.f32 hX.tcRead.1 ⟨pc, he⟩ hl hrs
        (.inr (.inl ⟨a', vals', sh', j', ⟨2328, hst⟩, hj', hc'⟩))⟩
  · obtain ⟨c, _, _, _, _, _, _, hp', -⟩ := hcp
    exact (Lib.no_cp hX _ _ hp').elim
  · obtain ⟨_, _, ⟨⟨sp, hp', -⟩, -⟩, -⟩ := hsh
    exact (Tmem.no_shift hX _ _ hp').elim

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.ResultReal -/

section

public section

/-! # The real an MMA result is

The value form of `results`: when every operand element and every stored word the MMAs of `Dom`
read is a known real (`ElementVals`), each derived result is the `.float .f32` of the real that
`ResReal` builds along the derivation: the sum of the sixteen products of the issue, plus the
accumulator's real (zero for an overwrite). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma PTX.Kernels.InklingRelDecode.Proof Tmem

/-- **The reals of the operand elements and of the stored accumulator words**: `a i row k` and
`b i col k` are the elements of the issue `i` (the A element of a QK or PV MMA, the B element),
`sv src cell` the real of the word the store `src` left in `cell`. The A element is known only for
the rows `Ok i row` of the issue. -/
structure ElementVals (Dom : EvId → Prop) (L : Launch) (X : Execution)
    (a b : EvId → Nat → Nat → ℝ) (sv : EvId → Cell → ℝ) (Ok : EvId → Nat → Prop) : Prop where
  b : ∀ {i d s acc mask ops row k}, Dom i → X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → row < 128 → k < 16 →
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row k = .ok (b i row k)
  a : ∀ {i d s acc mask ops row k}, Dom i → Ok i row → X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → row < 64 → k < 16 →
    Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok (a i row k)
  store : ∀ {i src cell old}, Dom i → X.MmaReadCell i cell → ReadSource L X .acc src i cell →
    StoreValue L X src cell old → valFloat .f32 old = .ok (sv src cell)

/-- The real of a result cell: the products of the issue, plus the accumulator's real. -/
inductive ResReal (L : Launch) (X : Execution) (a b : EvId → Nat → Nat → ℝ)
    (sv : EvId → Cell → ℝ) : EvId → Cell → ℝ → Prop where
  | overwrite {i d s mask row col cell} (issue : X.MmaIssue i d s false mask)
      (position : writeCell s d mask row col = some cell) :
      ResReal L X a b sv i cell (∑ k ∈ Finset.range 16, a i row k * b i col k)
  | accumulate {i d s mask row col cell source r} (issue : X.MmaIssue i d s true mask)
      (position : writeCell s d mask row col = some cell)
      (previous : ResReal L X a b sv source cell r)
      (provenance : ReadSource L X .acc source i cell) :
      ResReal L X a b sv i cell (∑ k ∈ Finset.range 16, a i row k * b i col k + r)
  | stored {i d s mask row col cell source} (issue : X.MmaIssue i d s true mask)
      (position : writeCell s d mask row col = some cell) (written : StoreCell L X source cell)
      (provenance : ReadSource L X .acc source i cell) :
      ResReal L X a b sv i cell (∑ k ∈ Finset.range 16, a i row k * b i col k + sv source cell)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A store's value in a cell is a write of the cell. -/
theorem store_cell {st : EvId} {cell : Cell} {v : Value} (h : StoreValue L X st cell v) :
    StoreCell L X st cell :=
  let ⟨a, vals, sh, j, hT, hj, hc⟩ := h
  ⟨a, vals, sh, j, hT, (List.getElem?_eq_some_iff.mp hj).1, hc⟩

/-- **The sum of products** an MMA's cell holds, from the reals of its operand elements. -/
theorem eval_real (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k d s acc mask row col cell} (hi : X.MmaIssue (g, k) d s acc mask)
    (hpos : writeCell s d mask row col = some cell) {ops : AsyncCopy.MmaOperands}
    (hops : X.async.mmaOperands (g, k) = some ops) {x y : Nat → ℝ}
    (hx : row < 64 → ∀ k', k' < 16 →
      Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k' = .ok (x k'))
    (hy : col < 128 → ∀ k', k' < 16 →
      Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col k' = .ok (y k'))
    {old : Option Value} {prev : ℝ}
    (hprev : Assumption.idealMmaAccumulator .f32 acc old = .ok prev) :
    eval Assumptions.all s.descriptor acc ops.a ops.b old row col =
      .ok (.float .f32 (∑ k' ∈ Finset.range 16, x k' * y k' + prev)) := by
  obtain ⟨pc, he⟩ := id hi
  obtain ⟨hv, hla, hlb⟩ := hX.mma_observation_shape hi hops
  obtain ⟨hrow, hcol⟩ := resultCell_rowcol (writeCell_resultCell hpos)
  obtain ⟨-, -, -, bc, hcols⟩ := Mma.Export.columns hp hX hf base he
  have shape : s.descriptor.kind = .f16 .bf16 .f32 ∧ s.descriptor.ws = false ∧
      s.descriptor.negateA = false ∧ s.descriptor.negateB = false ∧ s.descriptor.m = 64 ∧
      s.descriptor.n = 128 := by
    rcases hcols with ⟨-, -, -, -, hd⟩ | ⟨-, -, -, -, hd⟩ <;> rw [hd] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hkind, hws', hna, hnb, hm64, hn128⟩ := shape
  exact eval_sum16 (name := _) (sc := _) rfl hkind
    (by rw [hkind]; exact List.mem_singleton.mpr rfl) hv hws' hna hnb
    (by rw [hla]; simp [Operand.bytes, Operand.rows, Operand.extent, hws'])
    (by rw [hlb]; simp [Operand.bytes, Operand.rows, Operand.extent]) hrow hcol
    (hx (hm64 ▸ hrow)) (hy (hn128 ▸ hcol)) hprev

/-- **Every derived result is the `.float .f32` of its `ResReal`.** -/
theorem result_real (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (hG : SyncGuarded L kernel X) {Dom : EvId → Prop} {a b : EvId → Nat → Nat → ℝ}
    {sv : EvId → Cell → ℝ} {Ok : EvId → Nat → Prop} (E : ElementVals Dom L X a b sv Ok)
    {CellOk : Cell → Prop}
    (link : ∀ {i d s acc mask row col cell}, Dom i → X.MmaIssue i d s acc mask →
      writeCell s d mask row col = some cell → CellOk cell → Ok i row)
    (closed : ∀ i j cell, Dom i → X.MmaReadCell i cell → X.MmaCell j cell →
      WriteBefore L X j i → Dom j)
    {i : EvId} {cell : Cell} {v : Value} (h : Result L Assumptions.all X i cell v) :
    Dom i → X.async.mmaDone i = true → CellOk cell →
      ∃ r : ℝ, v = .float .f32 r ∧ ResReal L X a b sv i cell r := by
  induction h with
  | overwrite issue position reads arithmetic =>
    rename_i i0 d0 s0 mask0 row0 col0 cell0 ops0 value0
    intro hdom hd hok
    obtain ⟨g0, k0⟩ := i0
    have ev := eval_real hp hX hf base issue position reads
      (x := a (g0, k0) row0) (y := b (g0, k0) col0)
      (fun hr k' hk => E.a hdom (link hdom issue position hok) issue hd reads hr hk)
      (fun hc k' hk => E.b hdom issue hd reads hc hk) (old := none) (prev := 0) rfl
    exact ⟨_, by simpa using Except.ok.inj (arithmetic.symm.trans ev), .overwrite issue position⟩
  | accumulate issue position reads previous provenance arithmetic ih =>
    rename_i i0 d0 s0 mask0 row0 col0 cell0 ops0 value0 source0 old0
    intro hdom hd hok
    obtain ⟨g0, k0⟩ := i0
    have hrd : X.MmaReadCell (g0, k0) cell0 := ⟨d0, s0, mask0, row0, col0, issue,
      writeCell_resultCell position⟩
    have hm := result_cell previous
    have hds := Tmem.acc_mma_done hp hX hf base hG hd hrd provenance hm
    obtain ⟨-, -, hswb, -⟩ := id provenance
    obtain ⟨r1, hr1, rr⟩ := ih (closed _ _ _ hdom hrd hm hswb) hds hok
    subst hr1
    have ev := eval_real hp hX hf base issue position reads
      (x := a (g0, k0) row0) (y := b (g0, k0) col0)
      (fun hr k' hk => E.a hdom (link hdom issue position hok) issue hd reads hr hk)
      (fun hc k' hk => E.b hdom issue hd reads hc hk) (old := some (.float .f32 r1))
      (prev := r1) rfl
    exact ⟨_, Except.ok.inj (arithmetic.symm.trans ev), .accumulate issue position rr provenance⟩
  | accumulateStored issue position reads previous provenance arithmetic =>
    rename_i i0 d0 s0 mask0 row0 col0 cell0 ops0 value0 source0 old0
    intro hdom hd hok
    obtain ⟨g0, k0⟩ := i0
    have hrd : X.MmaReadCell (g0, k0) cell0 := ⟨d0, s0, mask0, row0, col0, issue,
      writeCell_resultCell position⟩
    have h1 := E.store hdom hrd provenance previous
    have ev := eval_real hp hX hf base issue position reads
      (x := a (g0, k0) row0) (y := b (g0, k0) col0)
      (fun hr k' hk => E.a hdom (link hdom issue position hok) issue hd reads hr hk)
      (fun hc k' hk => E.b hdom issue hd reads hc hk) (old := some old0)
      (prev := sv source0 cell0) (by simpa [Assumption.idealMmaAccumulator] using h1)
    exact ⟨_, Except.ok.inj (arithmetic.symm.trans ev), .stored issue position
      (store_cell previous) provenance⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.PvVals -/

section

public section

/-! # The elements and the stored words of the PV MMAs as reals

`pv_elements` is the typing record of the PV MMAs (their elements and the rescale words are
numbers), `pv_vals` the value record: the A element is the probability `pw`, the B element the cache
element, and the real of a rescale word `sv` is the one its store word is. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The real of the word store `src` leaves in `cell`. -/
@[expose] noncomputable def svOf (L : Launch) (X : Execution) (src : EvId) (cell : Cell) : ℝ :=
  Classical.epsilon fun r => ∃ old, StoreValue L X src cell old ∧ valFloat .f32 old = .ok r

/-- **A store leaves one word in a cell.** -/
theorem storeValue_unique (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {src : EvId} {cell : Cell} {o1 o2 : Value}
    (h1 : StoreValue L X src cell o1) (h2 : StoreValue L X src cell o2) : o1 = o2 := by
  obtain ⟨a1, v1, sh1, j1, ⟨pc1, g1⟩, e1, c1⟩ := h1
  obtain ⟨a2, v2, sh2, j2, ⟨pc2, g2⟩, e2, c2⟩ := h2
  have e := Option.some.inj (g1.symm.trans g2)
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at e
  obtain ⟨-, rfl, rfl, rfl⟩ := e
  have hs1 := st_write_cell hp hX hf base (x := src) (cell := cell)
    ⟨a1, v1, sh1, j1, ⟨pc1, g1⟩, (List.getElem?_eq_some_iff.mp e1).1, c1⟩
  have hs2 := st_write_cell hp hX hf base (x := src) (cell := cell)
    ⟨a1, v1, sh1, j2, ⟨pc1, g1⟩, (List.getElem?_eq_some_iff.mp e2).1, c2⟩
  have hj : j1 = j2 := by
    obtain ⟨-, -, k1 | k1⟩ := hs1
    · obtain ⟨a', v', ba, w, j', gg, ha, hba, hj', hc'⟩ := k1
      rw [g1] at gg
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at gg
      obtain ⟨-, rfl, rfl, rfl⟩ := gg
      subst ha
      have col := congrArg Cell.column (c1.symm.trans c2)
      rw [cell_split L src.1 ba 32 w j1 (by omega), cell_split L src.1 ba 32 w j2 (by omega)]
        at col
      simp only at col
      omega
    · obtain ⟨a', v', w, j', gg, ha, hj', hc'⟩ := k1
      rw [g1] at gg
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.st.injEq] at gg
      obtain ⟨-, rfl, rfl, rfl⟩ := gg
      subst ha
      have col := congrArg Cell.column (c1.symm.trans c2)
      rw [cell_split L src.1 256 64 w j1 (by omega), cell_split L src.1 256 64 w j2 (by omega)]
        at col
      simp only at col
      omega
  subst hj
  rw [e1] at e2
  exact Option.some.inj e2

theorem svOf_eq (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {src : EvId} {cell : Cell} {old : Value} {r : ℝ}
    (hv : StoreValue L X src cell old) (hr : valFloat .f32 old = .ok r) :
    svOf L X src cell = r := by
  have hex : ∃ r', ∃ old', StoreValue L X src cell old' ∧ valFloat .f32 old' = .ok r' :=
    ⟨r, old, hv, hr⟩
  obtain ⟨old', hv', hr'⟩ := Classical.epsilon_spec hex
  obtain rfl := storeValue_unique hp hX hf base hv' hv
  exact (Except.ok.inj (hr'.symm.trans hr))

private theorem pv_a_some (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {i : EvId} {d s acc mask}
    (hd : PvIssue X i) (hi : X.MmaIssue i d s acc mask) : ∃ a, s.aTmem = some a := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨pc', d', s', acc', mask', he', j, hj⟩ := hd
  obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  subst hj
  obtain ⟨b, -, -, hA⟩ := Mma.Export.pv_acc hp hX hf base he ⟨j, rfl⟩
  exact ⟨_, hA j rfl⟩

/-- **The typing record of the PV MMAs**: their elements are numbers, and so are the words of the
rescale stores they read. -/
theorem pv_elements (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    (W : Iface.PWords X)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) : Elements (PvIssue X) L X :=
  { b := fun hd hi _ ho hrow hk =>
      ⟨_, pv_b_ideal hp hX hf rows init words hu nub form base hd hi ho hrow hk⟩
    q := fun hd hi hat _ _ _ _ => by
      obtain ⟨a, ha⟩ := pv_a_some hp hX hf base hd hi
      rw [ha] at hat
      cases hat
    p := fun _ hi hat _ ho hrow hk =>
      p_element hp hX hf hu safe base rows init hG hws ht hmd W hi hat ho hrow hk
    store := fun {i src cell old} _ hrd hs hv =>
      store_element hp hX hf hu hG safe base rows init hrd hs hv hR }

/-- The row of a PV issue is valid when the row of the cell it writes is. -/
theorem pv_link (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {i : EvId} {d s acc mask row col cell}
    (hq : PvIssue X i) (hi : X.MmaIssue i d s acc mask)
    (hw : writeCell s d mask row col = some cell)
    (hv : Lib.QRowValid Q L cell.cta (laneRow cell.lane)) :
    Lib.QRowValid Q L (i.1 / L.block) row := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨pc', d', s', acc', mask', he', j, hj⟩ := hq
  obtain ⟨rfl, -⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  subst hj
  obtain ⟨rfl, hD⟩ := pv_cols hp hX hf base he
  obtain ⟨hmask, lo, -⟩ := Mma.Export.columns hp hX hf base he
  obtain ⟨hr, -, hcell⟩ := Lib.pv_cell hD hmask hw
  have e0 : laneRow (32 * (row / 16) + row % 16) = row := by unfold laneRow; omega
  rw [hcell] at hv
  dsimp only at hv
  rw [lo, e0] at hv
  exact hv

/-- **The value record of the PV MMAs**: the A element is the probability `pw`, the B element the
cache element, the real of a stored word `svOf`. -/
theorem pv_vals (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (words : RoleBytes L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) (form : Iface.KvCopyForm Q L X)
    (W : Iface.PWords X) {pw : Nat → Nat → Nat → Nat → ℝ} (P : PWords Q L X pw)
    (hR : ∀ {src a vals sh}, X.get src = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) :
    ElementVals (PvIssue X) L X (pvA L X pw) (pvB Q L X) (svOf L X)
      (fun i row => Lib.QRowValid Q L (i.1 / L.block) row) :=
  { b := fun hd hi _ ho hrow hk =>
      pv_b_ideal hp hX hf rows init words hu nub form base hd hi ho hrow hk
    a := fun hd hv hi _ ho hrow hk =>
      pv_a_ideal hp hX hf hu safe base rows init hG hws ht hmd W P hd hi ho hrow hk hv
    store := fun {i src cell old} _ hrd hs hv => by
      obtain ⟨r, hr⟩ := store_element hp hX hf hu hG safe base rows init hrd hs hv hR
      rw [hr, svOf_eq hp hX hf base hv hr] }

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

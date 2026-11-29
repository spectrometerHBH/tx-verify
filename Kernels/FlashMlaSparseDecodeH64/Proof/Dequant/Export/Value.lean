-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows.Dequant
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.DqValue
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Dequant
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.ChunkLoc
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DataSound
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.FollowD
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part043
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part044
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part045
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part046
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part047
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part048
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part049
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part050
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part051
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part052
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part053
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part054
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part055
import Kernels.FlashMlaSparseDecodeH64.Flow.Code.Part056
import Lemmas.Flow.RoleStep
import Lemmas.Flow.StoreSrc
import Lemmas.Kernel.FrameU
import Lemmas.Kernel.UbLast
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantLane
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Objs
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Pred
import Lemmas.Flow.CountTake

public section
-- Merged from WrSite.lean
/-! # A dequantizer lane's write is its chunk store `(r, s)`

A write of a lane of warps 8-11 at a pc of its code is at the pc `dqStorePc r s` of a chunk store
`(r, s)` and writes the 16 bytes at `dqChunk (g % 128) r s` of a dequantized tile of its CTA
(`dequant_wrSite`): the pc of the event is the site's, and the site's location is
`Dequant.store_loc`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow Dequant.Data

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A dequant lane's write is a chunk store**: its pc and its chunk. -/
theorem dequant_wrSite (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.DequantAt L g pc) :
    ∃ (b : Fin 2) (r : Fin 4) (s : Fin 8), pc = dqStorePc r s ∧
      MemRow.WsAcc L (g / L.block) ((Region.dequant b).lo + MemRow.dqChunk (g % 128) r s) 16 a := by
  obtain ⟨hw1, hw2, hlo, hhi⟩ := hat
  have hub : ∀ f, Kind.wr a bs ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc ⟨hlo, hhi⟩
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site with
  | store r s =>
    rcases hk with ⟨a', bs', hk, hl, hs⟩ | ⟨f, hk⟩
    · simp only [Kind.wr.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [Dequant.store_loc hp] at hl
      refine ⟨Dequant.slotF sb, r, s, ?_, hl, hs⟩
      exact hpc.trans (store_pc r s)
    · cases hk
  | lenA | lenB => rcases hk with ⟨_, _, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | scale r => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | raw r s => rcases hk with ⟨_, _, hk, -⟩ | ⟨_, hk⟩ <;> cases hk
  | wq | wraw | wsv => rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
  | smr => obtain ⟨_, hk⟩ := hk; cases hk
  | fpx | arrD | arrF | bar | exit => cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Value.lean
/-! # The chunk a dequantizer lane stores

`dq_store_value`: on valid data (`DqValid`), the bytes a lane of warps 8–11 stores at chunk
`(r, s)` (pc `dqStorePc r s`) are those of `dequantChunk x b`, where `x` is the raw word its last
load at `dqRawPc r s` read and `b` is byte `2 s + [lane % 8 ≥ 4]` of the sixteen scale bytes its
last four loads at `dqScalePc r` read, all rebuilt from the bytes read (`Iface/DqValue.lean`).

The proof runs the data thread machine `threadD` privately: on valid data it follows the lane
wherever the control machine does (`followD`, by induction from `Follow`: the control state at
each prefix is the erased data state, `control_of_data`, and the data step exists by
`dataNext_ok`), and its words are the trace's last loads (`Dequant.Data.InvD`). At the store, the
source register holds the chunk of the data facts (`dF`), and the store writes its bytes
(`fires_st_srcBytes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Dequant
open Dequant.Data

/-- The store's instruction: a one-source weak shared store of the chunk register. -/
private def StoreOk (a : MemAccess) (src : Nat) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧ a.srcs = [.reg src] ∧ a.elem.width = 128

private theorem stc {pc src : Nat} {a : MemAccess} (h : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hk : StoreOk a src := by exact ⟨rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl⟩) :
    ∃ a, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧ StoreOk a src := ⟨a, h, hk⟩

private theorem store_code (r : Fin 4) (s : Fin 8) :
    ∃ a, kernel.code[dqStorePc r s]? = some ⟨none, .mem a⟩ ∧ StoreOk a (chunkReg r s) := by
  fin_cases r <;> fin_cases s
  exacts [
    stc Flow.code_2752, stc Flow.code_2776, stc Flow.code_2800, stc Flow.code_2824,
    stc Flow.code_2848, stc Flow.code_2872, stc Flow.code_2896, stc Flow.code_2919,
    stc Flow.code_2977, stc Flow.code_3001, stc Flow.code_3025, stc Flow.code_3049,
    stc Flow.code_3073, stc Flow.code_3097, stc Flow.code_3121, stc Flow.code_3144,
    stc Flow.code_3202, stc Flow.code_3226, stc Flow.code_3250, stc Flow.code_3274,
    stc Flow.code_3298, stc Flow.code_3322, stc Flow.code_3346, stc Flow.code_3369,
    stc Flow.code_3427, stc Flow.code_3451, stc Flow.code_3475, stc Flow.code_3499,
    stc Flow.code_3523, stc Flow.code_3547, stc Flow.code_3571, stc Flow.code_3594]

private theorem hiSel_tab : ∀ t < 384,
    Arith32.scmpi .gt .u (Arith32.andi (BitVec.ofNat 64 t) 7) 3 = !decide (t % 8 < 4) := by
  decide +kernel

private theorem selByte_eq (hp : Pre P L m) (sc s : Nat) :
    selByte L g sc s = byteAt sc (2 * s + if g % 8 < 4 then 0 else 1) := by
  have h := hiSel_tab (g % 384) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 384)] at h
  have he : hiSel L g = !decide (g % 8 < 4) := by
    rw [← h, hiSel, Control.r55W, tw, tidOf_eq hp]
  unfold selByte
  rw [he]
  by_cases h4 : g % 8 < 4 <;> simp [h4]

private theorem site_store {x : Site} {r s : Nat} (hr : r < 4) (hs : s < 8)
    (h : x.pc = dqStorePc r s) : x = .store ⟨r, hr⟩ ⟨s, hs⟩ := by
  cases x with
  | store r' s' =>
    have := r'.isLt; have := s'.isLt
    rw [store_pc] at h
    unfold dqStorePc at h
    obtain ⟨h1, h2⟩ : r'.val = r ∧ s'.val = s := by split_ifs at h <;> omega
    subst h1 h2; rfl
  | raw r' s' =>
    exact absurd (by rw [store_pc, ← h, raw_pc]) (store_ne_raw ⟨r, hr⟩ r' ⟨s, hs⟩ s')
  | scale r' =>
    exact absurd (by rw [store_pc, ← h, scale_pc]) (store_ne_scale ⟨r, hr⟩ r' ⟨s, hs⟩)
  | _ => simp only [Site.pc, dqStorePc] at h; split_ifs at h <;> omega

end Dequant

open Dequant Dequant.Data in
/-- **The chunk a dequantizer lane stores** (valid data): the bytes of chunk `(r, s)` are those
of `dequantChunk x b`, with `x` the raw word the lane's last load at `dqRawPc r s` read and `b`
byte `2 s + [lane % 8 ≥ 4]` of the scale bytes its last four loads at `dqScalePc r` read. -/
theorem dq_store_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : 8 ≤ warp L g ∧ warp L g < 12) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) {r s : Nat} (hr : r < 4) (hs : s < 8)
    (hpc : e.pc = dqStorePc r s) (hv : DqValid X g k) :
    ∀ a bs, e.kind = .wr a bs → bs = (dequantChunk (rawWordOf (lastAt X g k (dqRawPc r s) 1))
      (byteAt (scaleWordOf (lastAt X g k (dqScalePc r) 4))
        (2 * s + if g % 8 < 4 then 0 else 1))).toBytes := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hg := Frame.lt_of_get hX he
  obtain ⟨st, hst, hI, -⟩ := followD hp hX hFw hw he (by
    obtain ⟨σk, hσk, -⟩ := ev_at hp hX hFw he hub
    exact ⟨σk, hσk⟩) hv k le_rfl
  have hsD := fun g (_ : g < L.threads) => threadD_sound (P := P) (L := L) (g := g) hp
  have hpc' := Frame.event_pcU hsD hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := Frame.fired_siteU hsD hX he hst hub
  obtain ⟨q, n⟩ := st
  rcases deq_slot hFw hw hg hst with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q = .inl b := hb
    obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
    rw [control_of_data hst] at hσ
    cases hσ
    have hrange : 2606 ≤ e.pc ∧ e.pc < 3611 := by rw [hpc]; unfold dqStorePc; split_ifs <;> omega
    obtain ⟨d, n', h, -⟩ := dequant_state hp hJ hi hev hpcσ hrange
    cases h
  obtain rfl : q = .inr ⟨.inl .dequant, d⟩ := hd
  have hsite : d.c.site = .store ⟨r, hr⟩ ⟨s, hs⟩ := site_store hr hs (hpc'.symm.trans hpc)
  obtain ⟨-, hsub, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L g d) at hF
  have hF' := ((holds_append _ _ _).mp hF).2
  simp only [dF, hsite, holds_append] at hF'
  obtain ⟨-, hreg, -⟩ := hF'
  have hel : d.c.el = 0 := by
    have h1 : d.c.el < Control.elems d.c.site := hinv
    rw [hsite] at h1; simpa [Control.elems] using h1
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b, w, hb'⟩, hk', hsem', hsrc', hw'⟩ :=
    store_code ⟨r, hr⟩ ⟨s, hs⟩
  change kernel.code[d.c.site.pc]? = _ at hcode
  rw [hsite, store_pc, hc'] at hcode
  cases hcode
  obtain ⟨acc, hacc⟩ := fires_st_srcBytes hr' hs' hb' hk' hsem' hsrc'
    (by rw [hw']; exact dequantChunk_width _ _) (hsub.trans hel) hreg hf hub
  rw [hk] at hacc
  cases hacc
  rw [chunkVal, selByte_eq hp, hI d rfl |>.ws ⟨r, hr⟩ ⟨s, hs⟩ (by rw [hsite]; simp [Done]),
    hI d rfl |>.sc ⟨r, hr⟩ (by rw [hsite]; simp [InRow])]
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Chunks.lean
/-! # A dequant lane's arrival on `dequantReady` follows its 32 chunk stores

A lane's block is `wraw`, `wsv`, the four rows (a scale load, then per row the eight raw loads and
the eight chunk stores, interleaved), the proxy fence `fpx`, the arrival `arrD` on `dequantReady`
and the arrival `arrF` on `rawFree`. The number of stores a site has passed in its block is
`doneN`; a state with `n` stores passed follows the stores `0 .. n - 1` of the block, in the
order `8 r + s`, in the lane's trace (`chunk_walk`, the walk of `deq_pred` backwards as in
`Dequant/Export/QPoll.lean`), and no arrival on any object lies between them and the state.
So (`dequant_chunks`) an arrival on `dequantReady s` is preceded by the lane's chunk store `(r, q)`
into `dequant s`, with no arrival on `dequantReady s` between: the store's count of arrivals before
it is the arrival's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The chunk stores a site has passed in its block. -/
private def doneN : Dequant.Site → Nat
  | .scale r => 8 * r.val
  | .raw r s => 8 * r.val + (s.val - 1)
  | .store r s => 8 * r.val + s.val
  | .fpx => 32
  | .arrD => 32
  | _ => 0

/-- A site is a store site (1) or not (0). -/
private def isSt : Dequant.Site → Nat
  | .store _ _ => 1
  | _ => 0

private theorem rawNext_done :
    ∀ (r : Fin 4) (s : Fin 8), doneN (Dequant.Control.rawNext r s) = doneN (.raw r s) := by
  decide

private theorem storeNext_done :
    ∀ (r : Fin 4) (s : Fin 8), doneN (Dequant.Control.storeNext r s) = doneN (.store r s) + 1 := by
  decide

/-- The stores passed after a step, the slot kept, and the step not an arrival of the block. -/
private theorem succ_done {d' d : Dequant.Control.D} {f : Event}
    (h : Dequant.Control.succ P L g d' f = some (some d)) (hpos : 0 < doneN d.site) :
    d'.site ≠ .arrD ∧ d'.site ≠ .arrF ∧ d.sb = d'.sb ∧
      doneN d.site = doneN d'.site + isSt d'.site := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d'
  cases site
  case arrD =>
    simp only [Dequant.Control.succ, Option.some.injEq] at h
    subst h
    simp [doneN] at hpos
  all_goals
    simp only [Dequant.Control.succ, Dequant.Control.poll, Dequant.Control.dataRd,
      Dequant.Control.afterSmr, Dequant.Control.afterA, Dequant.Control.loopEntry,
      Dequant.Control.advance, Dequant.Control.scaleNext, Code.ncNext] at h
    repeat' split at h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals subst h
    all_goals
      try simp only [rawNext_done, storeNext_done] at hpos ⊢
      simp [doneN, isSt] at hpos ⊢

/-- Outside the arrivals' sites, an event is in no arrival class. -/
private theorem no_arrive {d : Dequant.Control.D} {f : Event} (hk : Dequant.EvK L g d f)
    (h1 : d.site ≠ .arrD) (h2 : d.site ≠ .arrF) (l : Loc) :
    Dequant.cls (.arrive l) f = false := by
  obtain ⟨pc, kd⟩ := f
  have hna : ∀ m tx n rel sc, kd ≠ .arrive m tx n rel sc := by
    intro m tx n rel sc hkd
    subst hkd
    obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
    cases site <;>
      simp_all [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv]
  cases kd with
  | arrive m tx n rel sc => exact absurd rfl (hna m tx n rel sc)
  | wait m par ok acq sc => cases ok <;> simp [Dequant.cls, Dequant.kindOf]
  | _ => simp [Dequant.cls, Dequant.kindOf]

/-- The chunk store at a store site: a 16-byte write of the chunk in the slot's tile. -/
private theorem store_ev (hp : Pre P L m) {r : Fin 4} {s : Fin 8} {d : Dequant.Control.D}
    {f : Event} (hs : d.site = .store r s) (hk : Dequant.EvK L g d f)
    (hub : ∀ fl, f.kind ≠ .ub fl) :
    ∃ ac bs, f.kind = .wr ac bs ∧ MemRow.WsAcc L (g / L.block)
      ((Region.dequant (Dequant.slotF d.sb)).lo + MemRow.dqChunk (g % 128) r s) 16 ac := by
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  simp only at hs
  subst hs
  simp only [Dequant.EvK, Dequant.StoreEv] at hk
  rcases hk with ⟨a, bs, hk, hl, hz⟩ | ⟨fl, hk⟩
  · rw [PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.store_loc hp] at hl
    exact ⟨a, bs, hk, hl, hz⟩
  · exact (hub fl hk).elim

/-- **The walk**: a state at index `i ≤ k` of a lane with an event at `k`, with `n` stores passed
in its block, follows the block's stores `(r, q)`, `8 r + q < n`, in the slot's tile, with no
arrival between them and the state. -/
private theorem chunk_walk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    ∀ i, i ≤ k → ∀ (d : Dequant.Control.D) (n : Cls → Nat),
      Frame.stateAt (thread P L) X g i = some (some (.inr ⟨.inl .dequant, d⟩, n)) →
      ∀ (r : Fin 4) (q : Fin 8), 8 * r.val + q.val < doneN d.site →
      ∃ j < i, ∃ pcw ac bs, X.get (g, j) = some ⟨pcw, .wr ac bs⟩ ∧
        2606 ≤ pcw ∧ pcw < 3611 ∧ MemRow.WsAcc L (g / L.block)
          ((Region.dequant (Dequant.slotF d.sb)).lo + MemRow.dqChunk (g % 128) r q) 16 ac ∧
        ∀ l, ((X.tr g).take j).countP (Dequant.cls (.arrive l)) =
          ((X.tr g).take i).countP (Dequant.cls (.arrive l)) := by
  intro i
  induction i with
  | zero =>
    intro _ d n hs
    obtain ⟨i', hi'⟩ := deq_pred_index hs
    omega
  | succ i ih =>
    intro hik d n hs r q hlt
    have hpos : 0 < doneN d.site := by omega
    obtain ⟨f, hf, hub⟩ := deq_earlier_ev hX he (by omega : i < k)
    have hsite : d.site ≠ .smr := by
      intro h
      rw [h] at hpos
      simp [doneN] at hpos
    obtain ⟨d', n', hs', hsucc⟩ := deq_pred hFw hg hf hs hsite
    obtain ⟨hD, hF, hsb, hdone⟩ := succ_done hsucc hpos
    obtain ⟨hpc, hk⟩ := deq_ev hp hX hFw hf hub hs'
    have hcnt : ∀ l, ((X.tr g).take (i + 1)).countP (Dequant.cls (.arrive l)) =
        ((X.tr g).take i).countP (Dequant.cls (.arrive l)) :=
      fun l => countP_take_succ_false hf (no_arrive hk hD hF l)
    by_cases hold : 8 * r.val + q.val < doneN d'.site
    · obtain ⟨j, hj, pcw, ac, bs, hget, h1, h2, hw, hc⟩ := ih (by omega) d' n' hs' r q hold
      exact ⟨j, by omega, pcw, ac, bs, hget, h1, h2, by rw [hsb]; exact hw,
        fun l => (hc l).trans (hcnt l).symm⟩
    · obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d'
      simp only at hold hdone hsb hk hpc hD hF
      generalize doneN d.site = N at hpos hlt hdone
      cases site <;> simp only [isSt, doneN] at hdone hold <;> try omega
      rename_i r' s'
      have hr : r = r' := Fin.ext (by have := r'.isLt; have := q.isLt; have := s'.isLt; omega)
      have hq : q = s' := Fin.ext (by have := r'.isLt; have := q.isLt; have := s'.isLt; omega)
      subst hr hq
      obtain ⟨a, bs, hkind, hw⟩ := store_ev hp (g := g) rfl hk hub
      obtain ⟨pcf, kf⟩ := f
      simp only at hkind hpc
      subst hkind
      refine ⟨i, by omega, pcf, a, bs, hf, ?_, ?_, by rw [hsb]; exact hw, fun l => (hcnt l).symm⟩
      · rw [hpc]
        simp only [Dequant.Site.pc, Dequant.rowBase]
        split_ifs <;> omega
      · rw [hpc]
        have := r.isLt
        have := q.isLt
        simp only [Dequant.Site.pc, Dequant.rowBase]
        split_ifs <;> omega

/-- **A dequant lane's arrival on `dequantReady s` follows each of its 32 chunk stores**: the
store `(r, q)` of the block into the tile `dequant s` of the lane's CTA, with the arrivals on
`dequantReady s` before the store as many as before the arrival. -/
theorem dequant_chunks (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {ia pc c : Nat} {s : Fin 2} {sc : MbarScope}
    (hw : 8 ≤ warp L g ∧ warp L g < 12)
    (he : X.get (g, ia) = some ⟨pc, .arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc⟩)
    (r : Fin 4) (q : Fin 8) :
    ∃ j < ia, ∃ pcw ac bs, X.get (g, j) = some ⟨pcw, .wr ac bs⟩ ∧ DequantAt L g pcw ∧
      MemRow.WsAcc L (g / L.block) ((Region.dequant s).lo + MemRow.dqChunk (g % 128) r q) 16 ac ∧
      arrivals (mbarLoc L c (.dequantReady s)) ((X.tr g).take j) =
        arrivals (mbarLoc L c (.dequantReady s)) ((X.tr g).take ia) := by
  have hg := Frame.lt_of_get hX he
  have hin := wg2_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  simp only [Dequant.inRole, decide_eq_true_eq] at hin
  have hub : ∀ fl, Kind.arrive (mbarLoc L c (.dequantReady s)) 0 1 true sc ≠ .ub fl :=
    fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := dequant_state hp hJ hi hev hpc
    ⟨hin.1, Nat.lt_succ_of_le hin.2⟩
  obtain ⟨site, el, ac, l0, l1, cnt', sb, pb⟩ := d
  cases site
  case arrD =>
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    have h1 := hk.1.trans (Dequant.ready_loc hp sb)
    simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h1
    have hs := MbarFam.dequantReady.inj (MbarFam.off_inj h1.2)
    obtain ⟨j, hj, pcw, a, bs, hget, hl, hh, hw', hc⟩ :=
      chunk_walk hp hX hFw hg he ia le_rfl _ _ hσ r q (by simp [doneN]; omega)
    refine ⟨j, hj, pcw, a, bs, hget, ⟨hw.1, hw.2, hl, hh⟩, ?_, ?_⟩
    · simp only at hw'
      rw [hs]
      exact hw'
    · rw [wg2_arrivals hp hX hFw hw, wg2_arrivals hp hX hFw hw]
      exact hc _
  case arrF =>
    exfalso
    simp only [Dequant.EvK, Kind.arrive.injEq] at hk
    have h1 := hk.1.trans (Dequant.free_loc hp sb)
    simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff] at h1
    cases MbarFam.off_inj h1.2.2
  all_goals
    exfalso
    simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv] at hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

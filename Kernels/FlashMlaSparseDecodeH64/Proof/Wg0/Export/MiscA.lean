-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

import Lemmas.V5.Step.OutRun

import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
public import Lemmas.Protocol.Region
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbOut
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepLd2
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Hw.Tcgen05.TcFence
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Lemmas.Hw.Tmem.PairProtocol
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepAll
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefNext
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

-- domain: consistent
public section

/-! # Warpgroup 0's tensor stores: their footprints

An output tensor store of a lane of warpgroup 0 (chunk `c`, the lane's warp `w`) reads only the
8192 bytes at `65536 + 16384 w + wg0OutOff c` of the lane's CTA (`wg0_store_read`, from the O
map's box `wg0_tensorStore_slot`), all of them below the mbarriers (`wg0_store_below`); it writes
global memory only (`store_writeLoc_global`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The source box of an output tensor store**: byte `(x, y, j)` of chunk `c`'s store of a lane
of warpgroup 0 is read from the 8192 bytes at `65536 + 16384 w + wg0OutOff c` of its CTA. -/
theorem wg0_store_read (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.Wg0At L g e.pc) {a : Nat} {s : TensorStore.Spec}
    (hk : e.kind = .tensorStore a s) {x y j : Nat} {l : Loc}
    (hl : TensorStore.readLoc s x y j = some l) :
    ∃ c < 4, e.pc = [1358, 1516, 1673, 1831].getD c 0 ∧ l.space = .shared ∧
      l.cta = g / L.block ∧
      L.sharedBase + (65536 + 16384 * MbarRow.warp L g + MemRow.wg0OutOff c) ≤ l.addr ∧
      l.addr < L.sharedBase + (65536 + 16384 * MbarRow.warp L g + MemRow.wg0OutOff c) + 8192 := by
  obtain ⟨c, hc, hpc, hslot⟩ := wg0_tensorStore_slot hp hX hFw he hat hk
  unfold TensorStore.readLoc at hl
  obtain ⟨slot, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨h, hh, q, hq, el, hel, b, hb, hloc⟩ := hslot slot
  have hx := MemRow.swz_lt (t := h) hq
  rw [hloc]
  refine ⟨c, hc, hpc, rfl, rfl, ?_, ?_⟩ <;> simp only [wsLoc] <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # What a block has seen when an event of warpgroup 0 fires

At an event of lane `g` at pc `pc` (a pc of warpgroup 0's code, `103 ≤ pc`) the block in progress
(`w0Fin` of the trace before the event) has events at pcs at most `pc` only (`w0_bound`), and, when
`pc` is past the exchange load (`572 < pc ≤ 1122`) or past the epilogue's row-sum load
(`1157 < pc < 1840`), an event at pc 572 resp. 1157 (`w0_seen`). From the data machine's state
(`FollowW`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The block in progress at an event**: bounded by its pc, with the loads it has passed. -/
theorem w0_boundSeen (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hge : 103 ≤ e.pc)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    (∀ a ∈ (w0Fin ((X.tr g).take k)).2, 103 ≤ a.pc → a.pc ≤ e.pc) ∧
    (572 < e.pc → e.pc ≤ 1122 → ∃ f ∈ (w0Fin ((X.tr g).take k)).2, f.pc = 572) ∧
    (1157 < e.pc → e.pc < 1840 → ∃ f ∈ (w0Fin ((X.tr g).take k)).2, f.pc = 1157) := by
  obtain ⟨st, hst, hslot, hpre, hI, -, hBS⟩ :=
    followW hp hX hFw hw he hub (w0_scale_rd hp) hv k le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  have h2 : e.pc = d.c.site.pc := hpc'
  obtain ⟨hB, hS1, hS2⟩ := hBS d rfl
  exact ⟨fun a ha h => h2 ▸ hB a ha h, fun h h' => hS1 (h2 ▸ h) (h2 ▸ h'),
    fun h h' => hS2 (h2 ▸ h) (h2 ▸ h')⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's output tensor stores: their box origin

A tensor store of a lane of warps 0 and 1 of warpgroup 0 is a tile store of the output map
whose box starts at column `128 w + col` (`col` of its chunk), head `0`, the query row and batch
of the lane's CTA (`wg0_storeOrigin`; a later warp does not store). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The origin of an output tensor store**: a store of a lane of warps 0 and 1 is a tile store
(no gather rows) of the origin `(128 w + col, 0, %ctaid.x, %ctaid.y)` with `col` of its chunk
(`0, 64, 256, 320`); the chunk is the store's pc's (`1358, 1516, 1673, 1831`). -/
theorem wg0_storeOrigin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.Wg0At L g e.pc) {a : Nat} {s : TensorStore.Spec}
    (hk : e.kind = .tensorStore a s) (hw2 : MbarRow.warp L g < 2) :
    s.rows = none ∧ ∃ c < 4, e.pc = [1358, 1516, 1673, 1831].getD c 0 ∧ BoxOrigin s.origin
      [128 * MbarRow.warp L g + [0, 64, 256, 320].getD c 0, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨hw4, hr⟩ := hat
  have hw : MbarRow.warp L g = warpOf L g := by
    simp only [MbarRow.warp, warpOf, tidOf_x_eq hp, tidOf_eq hp]
  have hwt : (warpW L g).toNat = MbarRow.warp L g := by
    have := warpOf_lt hp (g := g)
    simp only [warpW, BitVec.toNat_ofNat]
    rw [hw]
    omega
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hr
  obtain ⟨st, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hpc hk
  cases st
  case otma c =>
    rcases hE with ⟨a', s', hk', -, -, -, -, -, hor⟩ | ⟨f, hf⟩
    · cases hk'
      obtain ⟨hrows, hor⟩ := hor (by omega)
      refine ⟨hrows, c.val, c.isLt, ?_, ?_⟩
      · show Wg0.Site.pc (.otma c) = _
        fin_cases c <;> rfl
      rw [← hwt]
      fin_cases c <;> exact hor
    · cases hf
  all_goals simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv, RdAt, WrAt,
    GenWrAt, GWrAt] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The LSE store's lane has an index below 64

The LSE store (pc 1178) is entered from the row-sum read only for a thread index word below 64
(`Wg0.lse_pred`), so the store of a followed lane writes row `64 (s_q ctaid.y + ctaid.x) + t`
with `t < 64`: the LSE output holds it (`MemRow.wg0Lse_in`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The site at pc 1178 is the LSE store. -/
private theorem site_lse {s : Wg0.Site} (h : s.pc = 1178) : s = .lse := by
  cases s
  case lse => rfl
  all_goals exfalso
  all_goals simp only [Wg0.Site.pc] at h
  all_goals try omega
  case sld arm k => cases arm <;> fin_cases k <;> simp at h
  case ost2 c k => fin_cases c <;> simp [Wg0.ost2Base] at h <;> omega
  all_goals (rename_i c; fin_cases c <;> simp at h)

/-- **The LSE store's lane**: a global write of warpgroup 0 at the LSE store's pc is made by a
lane whose thread index (mod 128) is below 64. -/
theorem wg0_lseLane (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} {a : Acc}
    {bs : List Byte} (he : X.get (g, k) = some e) (hat : Wg0At L g e.pc)
    (hk : e.kind = .wr a bs) (hpc : e.pc = 1178) : (L.tidOf g).x % 128 < 64 := by
  have hg := V5.Frame.lt_of_get hX he
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, n, rfl, -, -, hw⟩ := wg0_state hJ hi hev hpcσ ⟨hlo, hhi⟩
  have hs : d.site = .lse := site_lse (by rw [← hpc]; exact hpcσ.symm)
  rcases wg0_pred_pre hFw (noUbBefore_of_get hX he) hw hg hkl.le hσ with
      ⟨t', -, d', n', e', -, -, hS⟩ | h
  · obtain ⟨-, hc⟩ := Wg0.lse_pred hS hs
    have ht := tidOf_lt hp g
    have h4 : Wg0.Control.r5W L g = W (tidOf L g % 128) := andi_W_low (k := 7) ht (by decide)
    have h5 : pw 64 = W 64 := by simp only [pw, leNat_eq, pow_zero, Nat.div_one]; rfl
    rw [h4, h5, scmp_ge_W (by omega) (by omega)] at hc
    have := of_decide_eq_false hc
    show tidOf L g % 128 < 64
    omega
  · rw [hs] at h; cases h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The columns of the score loads

The score loads of a lane of warpgroup 0 at pcs 278 and 283 read the Tensor Memory column 400,
those at pcs 280 and 285 the column 432 (`sld arm k` loads column `400 + 32 k`). With the arm of
`w0_sld_arm`: the high half is loaded at pcs 278 (column 400) and 285 (column 432), the low half
at pcs 280 (column 432) and 283 (column 400). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A score load's event**: an event of a lane of warpgroup 0 at pc 278, 280, 283 or 285 is a
Tensor Memory load of the column 400 (pcs 278 and 283) or 432 (pcs 280 and 285). -/
theorem wg0_sldKind (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285) :
    ∃ (a : Nat) (vals : List Value), e.kind = .tc (.ld a vals .s32x32b) ∧
      ((e.pc = 278 ∨ e.pc = 283) → a = 400) ∧ ((e.pc = 280 ∨ e.pc = 285) → a = 432) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' (by omega)
  have hE2 := hE.2
  have hsp : d.site.pc = e.pc := hpc'.symm
  have hs := Wg0.site_sld_of_pc d.site (by omega)
  unfold Wg0.EvK at hE2
  have key : ∀ (b : Bool) (k' : Fin 2), d.site = .sld b k' →
      ∃ (a : Nat) (vals : List Value), e.kind = .tc (.ld a vals .s32x32b) ∧
        a = 400 + 32 * k'.val := by
    intro b k' hk'
    rw [hk'] at hE2
    rcases hE2 with ⟨v, hv⟩ | ⟨f, hf⟩
    · exact ⟨_, v, hv, rfl⟩
    · exact absurd hf (hub f)
  rcases hs with h | h | h | h <;> obtain ⟨a, v, hv, ha⟩ := key _ _ h <;>
    simp [h, Wg0.Site.pc] at hsp ha <;> exact ⟨a, v, hv, by omega, by omega⟩

/-- **The column of a score load**: a Tensor Memory load event of a lane of warpgroup 0 at pc 278
or 283 reads the column 400, at pc 280 or 285 the column 432. -/
theorem wg0_sldCol (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩)
    (hpc : pc = 278 ∨ pc = 280 ∨ pc = 283 ∨ pc = 285) :
    ((pc = 278 ∨ pc = 283) → a = 400) ∧ ((pc = 280 ∨ pc = 285) → a = 432) := by
  obtain ⟨a', v', hk, h1, h2⟩ := wg0_sldKind hp hX hFw he (fun _ h => by cases h) hpc
  simp only [Kind.tc.injEq, TcKind.ld.injEq] at hk
  obtain ⟨rfl, -, -⟩ := hk
  exact ⟨h1, h2⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The exchange load is before every later event of its lane

The vote at pc 578 is no memory access, so the exchange load at pc 572 before it is in program
order before the vote, and the vote before every later event of the lane: the exchange load is
below every later event in the order of the tcgen05 proofs (`w0_tc_572`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The vote is no memory access.** -/
theorem w0_vote_noAcc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 578) : e.acc = none := by
  obtain ⟨d, -, ⟨hpc', hk⟩, -⟩ := wg0_at hp hX hFw he hub (by omega)
  have hs : d.site = .vote := Wg0.site_vote_of_pc (hpc'.symm.trans hpc)
  obtain ⟨pc, kd⟩ := e
  simp only [Wg0.EvK, hs] at hk
  rcases hk with ⟨p, r, hk⟩ | ⟨f, hk⟩ <;> simp [Event.acc, hk]

/-- **The exchange load is below every later event of its lane** (a path of `TcStep` edges),
given the valid prefix through the load. -/
theorem w0_tc_572 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {kt k : Nat} {f : Event}
    (hf : X.get (g, kt) = some f) (hpc : f.pc = 572)
    (hv : W0Valid P.scale ((X.tr g).take (kt + 1))) (hk : kt < k) (hkl : k < (X.tr g).length) :
    Relation.TransGen (TcMma.TcStep L X) (g, kt) (g, k) := by
  obtain ⟨e', he'⟩ : ∃ e', X.get (g, kt + 1) = some e' :=
    ⟨_, (List.getElem?_eq_getElem (by omega : kt + 1 < (X.tr g).length) : (X.tr g)[kt + 1]? = _)⟩
  have hacc : (X.get (g, kt + 1)).bind Event.acc = none := by
    rw [he']
    by_cases hub : ∀ u, e'.kind ≠ .ub u
    · exact w0_vote_noAcc hp hX hFw he' hub (Wg0.w0_next_572 hp hX hFw hw hf hpc he' hub hv)
    · obtain ⟨u, hu⟩ := not_forall.mp hub
      obtain ⟨pc, kd⟩ := e'
      obtain rfl : kd = .ub u := not_not.mp hu
      rfl
  have h1 : po X (g, kt) (g, kt + 1) :=
    po_of_not_access (e := (g, kt)) (f := (g, kt + 1)) rfl (by simp) (by simp; omega) hacc
  rcases Nat.eq_or_lt_of_le (show kt + 1 ≤ k by omega) with rfl | hlt
  · exact .single (.inl (.single (.inl h1)))
  · exact .head (.inl (.single (.inl h1)))
      (.single (.inl (.single (.inl (po_of_source_not_access rfl hlt hkl hacc)))))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # A row-maximum word is a finite number or negative infinity

A valid block's exchange word (`W0Ok.pm`) is a clean four-byte word that reads as a finite
number (`W0Fin`), or the negative infinity bit pattern. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- A value that the ideal rule reads as a real number reads as a finite number. -/
theorem w0Fin_of_readEReal {v : Value} {r : ℝ}
    (h : PTX.Assumption.readEReal .f32 v = some (.ok (r : EReal))) : W0Fin v := by
  by_cases hf : ∃ y : ℝ, v = .float .f32 y
  · obtain ⟨y, rfl⟩ := hf
    exact ⟨y, by simp [valFloat, pure, Except.pure]⟩
  have hv : valFloat .f32 v = bitsAsFloat .f32 v := by
    cases v with
    | float f y =>
      by_cases hff : f = .f32
      · subst hff; exact absurd ⟨y, rfl⟩ hf
      · simp [valFloat, hff]
    | _ => rfl
  have hr : PTX.Assumption.readEReal .f32 v =
      PTX.Assumption.readEReal.ofDatum (classify .f32 v) := by
    cases v with
    | float f y =>
      by_cases hff : f = .f32
      · subst hff; exact absurd ⟨y, rfl⟩ hf
      · simp [PTX.Assumption.readEReal, hff]
    | _ => rfl
  rw [hr] at h
  unfold W0Fin
  rw [hv]
  unfold bitsAsFloat
  cases hc : classify .f32 v with
  | error e => rw [hc] at h; simp [PTX.Assumption.readEReal.ofDatum] at h
  | ok f =>
    rw [hc] at h
    cases f with
    | zero neg => exact ⟨0, rfl⟩
    | fin q => exact ⟨q, rfl⟩
    | inf neg =>
      exfalso
      simp only [PTX.Assumption.readEReal.ofDatum, pure, Except.pure, Option.some.injEq,
        Except.ok.injEq] at h
      split_ifs at h with hn
      · exact EReal.coe_ne_bot r h.symm
      · exact EReal.coe_ne_top r h.symm
    | nan n => simp [PTX.Assumption.readEReal.ofDatum] at h

/-- **A word of the kind the score-word predicate is valid for `W0Ok.pm`.** -/
theorem w0Ok_pm_of_has {v : Value} (h : ScoreWord v) :
    V5.Core.Clean v ∧ (W0Fin v ∨ v = w0NegInf) := by
  rcases h with ⟨hc, r, hr⟩ | rfl
  · exact ⟨hc, Or.inl (w0Fin_of_readEReal hr)⟩
  · exact ⟨clean_negInf, Or.inr rfl⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The row-maximum exchange's places

A lane of warpgroup 0 at pc 566 or 1155 writes the four bytes of its own word of `rowMax`
(`221184 + 4 t`), at pc 572 or 1157 it reads the four bytes of its partner's (`221184 + (4 t ^^^
256)`): the kind of the event and its exact place, from the shape table. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem peer_site {s : Wg0.Site}
    (h : s.pc = 566 ∨ s.pc = 572 ∨ s.pc = 1155 ∨ s.pc = 1157) :
    s = .mst ∨ s = .mld ∨ s = .est ∨ s = .eld := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The exchange's place**: the event at pc 566 or 1155 of lane `g` is a write of its own word
of `rowMax`, the event at 572 or 1157 a read of its partner's. -/
theorem wg0_peerPlace (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hat : MbarRow.Wg0At L g e.pc)
    (hs : e.pc = 566 ∨ e.pc = 572 ∨ e.pc = 1155 ∨ e.pc = 1157) :
    ((e.pc = 566 ∨ e.pc = 1155) → ∃ a bs, e.kind = .wr a bs ∧
      MemRow.WsAcc L (g / L.block) (221184 + 4 * (L.tidOf g).x) 4 a) ∧
    ((e.pc = 572 ∨ e.pc = 1157) → ∃ a bs, e.kind = .rd a bs ∧
      MemRow.WsAcc L (g / L.block) (221184 + (4 * (L.tidOf g).x ^^^ 256)) 4 a) := by
  have ht : tidOf L g < 128 := MemRow.wg0_tid hat.1
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he hub hat.2
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hs
  subst hpc
  rcases peer_site hs with rfl | rfl | rfl | rfl
  · refine ⟨fun _ => ?_, fun h => by simp [Wg0.Site.pc] at h⟩
    rcases hE with ⟨a, bs, hk, hl, hw⟩ | ⟨f, hf⟩
    · change a.loc = (smLoc L g (Wg0.Control.r13W L g) 221184).at 0 at hl
      exact ⟨a, bs, hk, by rw [hl, Wg0.r13_loc hp ht, Wg0.wsLoc_at]; rfl, hw⟩
    · exact absurd hf (hub f)
  · refine ⟨fun h => by simp [Wg0.Site.pc] at h, fun _ => ?_⟩
    rcases hE with ⟨a, bs, hk, hl, hw⟩ | ⟨f, hf⟩
    · change a.loc = (smLoc L g (Wg0.Control.r14W L g) 221184).at 0 at hl
      exact ⟨a, bs, hk, by rw [hl, Wg0.r14_loc hp ht, Wg0.wsLoc_at]; rfl, hw⟩
    · exact absurd hf (hub f)
  · refine ⟨fun _ => ?_, fun h => by simp [Wg0.Site.pc] at h⟩
    rcases hE with ⟨a, bs, hk, hl, hw⟩ | ⟨f, hf⟩
    · change a.loc = (smLoc L g (Wg0.Control.r13W L g) 221184).at 0 at hl
      exact ⟨a, bs, hk, by rw [hl, Wg0.r13_loc hp ht, Wg0.wsLoc_at]; rfl, hw⟩
    · exact absurd hf (hub f)
  · refine ⟨fun h => by simp [Wg0.Site.pc] at h, fun _ => ?_⟩
    rcases hE with ⟨a, bs, hk, hl, hw⟩ | ⟨f, hf⟩
    · change a.loc = (smLoc L g (Wg0.Control.r14W L g) 221184).at 0 at hl
      exact ⟨a, bs, hk, by rw [hl, Wg0.r14_loc hp ht, Wg0.wsLoc_at]; rfl, hw⟩
    · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # One LSE store per lane

A lane of warpgroup 0 makes its LSE store (pc 1178) once: the machine's place at the site `lse`
is fixed by the launch's length words, and grows strictly along the lane at an event that counts
(`place_lt`), so two events at pc 1178 of one lane are one event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- **The state at the LSE store**: site `lse`, the launch's length words. -/
private theorem lse_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) {i : Nat} {a : Acc}
    {bs : List Byte} (h : X.get (y, i) = some ⟨1178, .wr a bs⟩) :
    ∃ (d : Wg0.Control.D) (n : Cls → Nat),
      threadStateAt P L X y i = some (some (.inr ⟨.inl .wg0, d⟩, n)) ∧
      d.site = .lse ∧ d.l0 = lenWA P L (y / L.block) ∧ d.l1 = lenWB P L (y / L.block) := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX h
  have hub : ∀ f, (⟨1178, .wr a bs⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw h hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc
    ⟨by show 103 ≤ 1178; omega, by show 1178 < 1842; omega⟩
  have hpc' : 1178 = d.site.pc := hpc
  have hsite : d.site = .lse := Wg0.Data.site_pc_1178 hpc'.symm
  have hL := w0_bst hFw hnu hw hy hσ
  rcases hL with ⟨d0, n0, h0, -⟩ | ⟨d0, n0, h0, -, hL, -⟩
  · simp at h0
  · simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h0
    obtain ⟨rfl, -⟩ := h0
    obtain ⟨-, -, h1, h2⟩ := hL
    have hn : 2 ≤ d.site.lens := by rw [hsite]; simp [Wg0.Site.lens]
    exact ⟨d, n, hσ, hsite, h1 (by omega), h2 hn⟩

/-- **A lane's LSE store is one event**: two events of a lane at pc 1178 are the same event. -/
theorem w0_lse_once (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) {i i' : Nat} {a a' : Acc}
    {bs bs' : List Byte} (h : X.get (y, i) = some ⟨1178, .wr a bs⟩)
    (h' : X.get (y, i') = some ⟨1178, .wr a' bs'⟩) : i = i' := by
  have hy : y < L.threads := V5.Frame.lt_of_get hX h
  obtain ⟨d, n, hσ, hs, hl0, hl1⟩ := lse_state hp hX hFw hnu hw h
  obtain ⟨d', n', hσ', hs', hl0', hl1'⟩ := lse_state hp hX hFw hnu hw h'
  have hpl : Wg0.place d = Wg0.place d' := by
    simp only [Wg0.place, hs, hs', Wg0.regPlace, Wg0.Site.reg, Wg0.elOff, hl0, hl0', hl1, hl1']
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · have := place_lt hFw hw hy (noUbBefore_of_get hX h') h (by simp [Event.counts]) hlt hσ hσ'
    omega
  · exact heq
  · have := place_lt hFw hw hy (noUbBefore_of_get hX h) h' (by simp [Event.counts]) hgt hσ' hσ
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's block of a Tensor Memory store

-- domain: consistent

Warpgroup 0's Tensor Memory stores are the rescale arm's (`rst c`, pcs 814/915/1016/1117) of some
block `r` of the loop. At such a store the lane has polled `qk_done` once per block up to `r`
(the poll at 272 of block `r` included) and arrived on `so_ready` once per block before `r` (the
arrival at 1122 of block `r` comes later): `wg0_stBlock`, read off the reference invariant's
counts at the site (`Wg0.acq_qk`, `Wg0.arr_so`). The machine steps from `rst c` to its wait
`rstw c` (`tcgen05.wait::st`), so a lane with any later event that is not undefined behaviour
has its store's wait as its next event (`wg0_stWait`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A site whose event is a Tensor Memory store is a rescale store. -/
private theorem st_site {g : Nat} {w : BitVec 64} {d : Wg0.Control.D} {e : Event} {a : Nat}
    {vals : List Value} {sh : TcShape} (h : Wg0.EvK P L g w d e)
    (hk : e.kind = .tc (.st a vals sh)) : ∃ c, d.site = .rst c := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp [Wg0.EvK, Wg0.PollEv, Wg0.ArrEv, GWrAt, RdAt, WrAt, GenWrAt, Wg0.NcEv,
    Wg0.TcLdEv, Wg0.TcStEv, hk] at h ⊢

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The block of a store of warpgroup 0**: at a store of block `r` the lane's successful polls
of `qkDone j` are the uses of slot `j` among blocks `0 … r`, its arrivals on `soReady j` those
among blocks `0 … r - 1`. -/
theorem wg0_stBlock {h k pc a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨pc, .tc (.st a vals sh)⟩) (hat : MbarRow.Wg0At L h pc) :
    ∃ r, ∀ j : Fin 2,
      okPolls (mbarLoc L (h / L.block) (.qkDone j)) ((X.tr h).take k) = ringUses 2 j (r + 1) ∧
      arrivals (mbarLoc L (h / L.block) (.soReady j)) ((X.tr h).take k) = ringUses 2 j r := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pc, .tc (.st a vals sh)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, ⟨-, hk⟩, -⟩ := wg0_at hp hX hFw he hub ⟨hlo, hhi⟩
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  obtain ⟨c, hs⟩ := st_site hk rfl
  simp only [Wg0.RefCore, hs, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hc
  obtain ⟨r, -, hq, ha⟩ := hc
  dsimp only at hq ha
  refine ⟨r, fun j => ⟨?_, ?_⟩⟩
  · rw [show mbarLoc L (h / L.block) (.qkDone j) = loc L h (.qkDone j) from rfl,
      wg0_okPolls hp hX hFw hw, hq, Wg0.acq_qk hp]
    have := j.isLt
    unfold Wg0.use Wg0.ind ringUses
    split_ifs <;> omega
  · rw [show mbarLoc L (h / L.block) (.soReady j) = loc L h (.soReady j) from rfl,
      wg0_arrivals hp hX hFw hw, ha, Wg0.arr_so hp]

/-- **A store's wait follows it**: a lane of warpgroup 0 with an event past its store that is not
undefined behaviour has the store's `tcgen05.wait::st` as its next event. -/
theorem wg0_stWait {h k e pc a : Nat} {vals : List Value} {sh : TcShape} {f : Event}
    (hst : X.get (h, k) = some ⟨pc, .tc (.st a vals sh)⟩) (hat : MbarRow.Wg0At L h pc)
    (hf : X.get (h, e) = some f) (hu : ∀ fl, f.kind ≠ .ub fl) (hke : k < e) :
    ∃ pc', X.get (h, k + 1) = some ⟨pc', .tc .waitSt⟩ := by
  have hub : ∀ f, (⟨pc, .tc (.st a vals sh)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hst hub
  obtain ⟨d, n, rfl, -, ⟨-, hk⟩, -⟩ := wg0_state hJ hi hev hpc ⟨hat.2.1, hat.2.2⟩
  obtain ⟨c, hs⟩ := st_site hk rfl
  have hlen : e < (X.tr h).length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨f', hf'⟩ : ∃ f', X.get (h, k + 1) = some f' :=
    ⟨_, List.getElem?_eq_getElem (l := X.tr h) (by omega)⟩
  have hu' : ∀ fl, f'.kind ≠ .ub fl := by
    intro fl hfl
    obtain ⟨pc'', kd⟩ := f'
    simp only at hfl
    subst hfl
    have hle := ubLast hX hf' hf
    obtain rfl : e = k + 1 := by omega
    rw [hf] at hf'
    cases hf'
    exact hu fl rfl
  have hn : (frag P L h .wg0).next d ⟨pc, .tc (.st a vals sh)⟩ =
      some (some { d with site := .rstw c }) := by
    show Wg0.Control.succ P L h (warpW L h) d _ = _
    unfold Wg0.Control.succ
    rw [hs]
  have hσ' : threadStateAt P L X h (k + 1) =
      some (some (.inr ⟨.inl .wg0, { d with site := .rstw c }⟩,
        V5.SiteMachine.bump cls n ⟨pc, .tc (.st a vals sh)⟩)) := by
    rw [threadState_succ (P := P) (L := L) hst, hσ]
    show (thread P L h).next _ _ = _
    rw [next_frag, hn]
    rfl
  obtain ⟨σ', hσ'', hJ', hi', hev', hpc'⟩ := ev_at hp hX hFw hf' hu'
  rw [hσ'] at hσ''
  obtain rfl := Option.some.inj (Option.some.inj hσ'')
  have hr : 103 ≤ f'.pc ∧ f'.pc < 1842 := by
    rw [hpc']
    show 103 ≤ Wg0.Site.pc (.rstw c) ∧ Wg0.Site.pc (.rstw c) < 1842
    fin_cases c <;> decide
  obtain ⟨d', n', ⟨⟩, -, ⟨-, hk'⟩, -⟩ := wg0_state hJ' hi' hev' hpc' hr
  simp only [Wg0.EvK] at hk'
  obtain ⟨pc', kd⟩ := f'
  rcases hk' with hk' | ⟨fl, hk'⟩
  · simp only at hk'
    subst hk'
    exact ⟨pc', hf'⟩
  · exact absurd hk' (hu' fl)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A store of warpgroup 0 is of a block below the CTA's block count

The rescale arm's stores are in the loop, where the lane's block `r` is below `rounds`, the CTA's
block count (`blocksOf`, `Wg0.rounds_blocks`): `wg0_stBlock_lt` is `wg0_stBlock` with the bound. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A site whose event is a Tensor Memory store is a rescale store. -/
private theorem st_site' {g : Nat} {w : BitVec 64} {d : Wg0.Control.D} {e : Event} {a : Nat}
    {vals : List Value} {sh : TcShape} (h : Wg0.EvK P L g w d e)
    (hk : e.kind = .tc (.st a vals sh)) : ∃ c, d.site = .rst c := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp [Wg0.EvK, Wg0.PollEv, Wg0.ArrEv, GWrAt, RdAt, WrAt, GenWrAt, Wg0.NcEv,
    Wg0.TcLdEv, Wg0.TcStEv, hk] at h ⊢

/-- **The block of a store of warpgroup 0 is below the block count.** -/
theorem wg0_stBlock_lt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h k pc a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨pc, .tc (.st a vals sh)⟩) (hat : MbarRow.Wg0At L h pc) :
    ∃ r, r < blocksOf P L (h / L.block) ∧ ∀ j : Fin 2,
      okPolls (mbarLoc L (h / L.block) (.qkDone j)) ((X.tr h).take k) = ringUses 2 j (r + 1) ∧
      arrivals (mbarLoc L (h / L.block) (.soReady j)) ((X.tr h).take k) = ringUses 2 j r := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, (⟨pc, .tc (.st a vals sh)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨d, hR, ⟨-, hk⟩, -⟩ := wg0_at hp hX hFw he hub ⟨hlo, hhi⟩
  obtain ⟨hc, hL, -⟩ := hR (wg0_take_noUb hX he)
  obtain ⟨c, hs⟩ := st_site' hk rfl
  simp only [Wg0.RefCore, hs, Wg0.Site.reg, Wg0.Site.idx, Wg0.RefAt] at hc
  obtain ⟨r, ⟨-, -, hrR, -⟩, hq, ha⟩ := hc
  dsimp only at hq ha
  have hlens : 2 ≤ d.site.lens := by rw [hs]; simp [Wg0.Site.lens]
  have hrb := Wg0.rounds_blocks hL hlens
  simp only [Wg0.Control.D.words] at hrR
  refine ⟨r, by rw [← hrb]; exact hrR, fun j => ⟨?_, ?_⟩⟩
  · rw [show mbarLoc L (h / L.block) (.qkDone j) = loc L h (.qkDone j) from rfl,
      wg0_okPolls hp hX hFw hw, hq, Wg0.acq_qk hp]
    have := j.isLt
    unfold Wg0.use Wg0.ind ringUses
    split_ifs <;> omega
  · rw [show mbarLoc L (h / L.block) (.soReady j) = loc L h (.soReady j) from rfl,
      wg0_arrivals hp hX hFw hw, ha, Wg0.arr_so hp]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The use of a validity read

The per-use index of warpgroup 0's validity read at pc 289 (`vm`, the ring region `tokenValid`):
a read of block `r` is the lane's word of slot `s = r % 4` (as in `MemRow.Wg0Rd`), after the
block's successful poll of `coordReady s` at 264 and before its arrival on `coordFree s` at 571
(place 2 of the block), so the lane has made `u + 1` successful polls of `coordReady s` and
`u = r / 4` arrivals on `coordFree s` (`wg0_vmUse`), read off the reference invariant's counts
(`Wg0.acq_ready`, `Wg0.arr_free`) and the ledger's (`wg0_okPolls`, `wg0_arrivals`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The site at pc 289 is the validity read. -/
private theorem vm_of_pc {s : Wg0.Site} (h : s.pc = 289) : s = .vm := by
  cases s with
  | sld a k => revert a k h; decide
  | pst k | pld k => revert k h; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c
    | otma c => revert c h; decide
  | ost2 c k => revert c k h; decide
  | _ => revert h; decide

/-- **The use of a validity read**: a shared read of warpgroup 0 at pc 289 is the lane's word
of a slot `s`, with `u + 1` successful polls of `coordReady s` and `u` arrivals on `coordFree s`
before it. -/
theorem wg0_vmUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.Wg0At L g pc) (h289 : pc = 289) :
    ∃ s : Fin 4, MemRow.WsAcc L (g / L.block)
        (221696 + 8 * s.val + 4 * ((L.tidOf g).x / 32 / 2)) 4 a ∧
      ∃ u, okPolls (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u + 1 ∧
        arrivals (mbarLoc L (g / L.block) (.coordFree s)) ((X.tr g).take k) = u := by
  obtain ⟨hw4, hr⟩ := hat
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw4
  have hm : MemRow.MemEvent ⟨pc, .rd a bs⟩ := .inl ⟨a, bs, rfl⟩
  obtain ⟨d, hR, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (Wg0.memEvent_noUb hm) hr
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hpc
  subst h289
  obtain rfl := vm_of_pc hpc.symm
  simp only [Wg0.RefCore, Wg0.RefAt, Wg0.Site.reg, Wg0.Site.idx, Wg0.Control.D.words] at hc
  obtain ⟨r, ⟨-, -, -, -, -, hv, -⟩, hq, ha⟩ := hc
  dsimp only at hq ha
  have hr4 : r % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨a', bs', hk, hws⟩ := Wg0.rdAt_ws hm hE (Wg0.vm_loc hp ht (d := ⟨.vm, el, a0, l0, l1,
    cnt, bi, vs, pv, sl, ps, vt⟩) hv hr4)
  cases hk
  refine ⟨⟨r % 4, hr4⟩, by simpa [tidOf] using hws, r / 4, ?_, ?_⟩
  · show okPolls (MbarRow.loc L g (.coordReady ⟨r % 4, hr4⟩)) _ = _
    rw [wg0_okPolls hp hX hFw hw4, hq, Wg0.acq_ready hp]
    simp [Wg0.use, Wg0.ind, ringUses_here rfl hr4]
  · show arrivals (MbarRow.loc L g (.coordFree ⟨r % 4, hr4⟩)) _ = _
    rw [wg0_arrivals hp hX hFw hw4, ha, Wg0.arr_free hp]
    simp [Wg0.use, Wg0.ind, ringUses_here rfl hr4]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The peer reads of a block are the trace's events, in order

`w0Pf` of the block in progress at a prefix `N` lists the reads at the peer pc `477 + 5 k0` of
the block; entry `i` is the trace's event at an index `j < N` of the same block whose own prefix
has exactly `i` such reads before it (`w0Pf_nth`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **Entry `i` of the block's peer reads is an event of the trace** with `i` such reads of its
block before it. -/
theorem w0Pf_nth (X : Execution) (g k0 : Nat) : ∀ N i x,
    (Wg0.Data.w0Pf (w0Scan ((X.tr g).take N)).2 k0)[i]? = some x →
    ∃ j, j < N ∧ X.get (g, j) = some x ∧
      w0Closed ((X.tr g).take j) = w0Closed ((X.tr g).take N) ∧
      (Wg0.Data.w0Pf (w0Scan ((X.tr g).take j)).2 k0).length = i := by
  intro N
  induction N with
  | zero => intro i x hi; simp [w0Scan, Wg0.Data.w0Pf] at hi
  | succ N ih =>
    intro i x hi
    by_cases hN : N < (X.tr g).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr g)[N]? = some e := ⟨_, List.getElem?_eq_getElem hN⟩
      have hsp : (X.tr g).take (N + 1) = (X.tr g).take N ++ [e] := by
        rw [List.take_add_one, he]; rfl
      have hcs : w0Closed ((X.tr g).take (N + 1)) =
          w0Closed ((X.tr g).take N) + if e.pc = w0ArrSPc then 1 else 0 := by
        rw [hsp]; unfold w0Closed; rw [List.countP_append]; simp
      by_cases h1 : e.pc = w0ArrSPc
      · simp only [hsp, w0Scan_snoc, h1, ↓reduceIte, Wg0.Data.w0Pf, List.filter_nil] at hi
        simp at hi
      · simp only [h1, ↓reduceIte, add_zero] at hcs
        have hcs2 : w0Closed ((X.tr g).take N ++ [e]) = w0Closed ((X.tr g).take N) := by
          rw [← hsp]; exact hcs
        simp only [hsp, w0Scan_snoc, h1, ite_false] at hi ⊢
        rw [Wg0.Data.w0Pf_snoc] at hi
        by_cases hc : e.pc = 477 + 5 * k0 ∧ (w0RdVal e).isSome = true
        · simp only [hc, and_self, ↓reduceIte] at hi
          by_cases hlt : i < (Wg0.Data.w0Pf (w0Scan ((X.tr g).take N)).2 k0).length
          · rw [List.getElem?_append_left hlt] at hi
            obtain ⟨j, hj, hget, hcl, hlen⟩ := ih i x hi
            exact ⟨j, by omega, hget, by omega, hlen⟩
          · rw [List.getElem?_append_right (by omega)] at hi
            have hi0 : i - (Wg0.Data.w0Pf (w0Scan ((X.tr g).take N)).2 k0).length = 0 := by
              by_contra hne
              have : ([e] : List Event)[i - (Wg0.Data.w0Pf (w0Scan ((X.tr g).take N)).2 k0).length]?
                  = none := by
                rw [List.getElem?_eq_none_iff]; simp; omega
              rw [this] at hi; cases hi
            rw [hi0] at hi
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            have hlen : i = (Wg0.Data.w0Pf (w0Scan ((X.tr g).take N)).2 k0).length := by omega
            refine ⟨N, by omega, ?_, by omega, hlen.symm⟩
            exact he
        · simp only [hc, ↓reduceIte, List.append_nil] at hi
          obtain ⟨j, hj, hget, hcl, hlen⟩ := ih i x hi
          exact ⟨j, by omega, hget, by omega, hlen⟩
    · have hsp : (X.tr g).take (N + 1) = (X.tr g).take N := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [hsp] at hi ⊢
      obtain ⟨j, hj, hget, hcl, hlen⟩ := ih i x hi
      exact ⟨j, by omega, hget, hcl, hlen⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's `tcgen05` events

`tmemRow_wg0`: a `tcgen05` event of warpgroup 0 is a fence, a wait, a `32x32b` load at column
`400 + 32 k` or `64 c`, a store at column `64 c`, or the deallocation at pc 1840 (the shape table
`Wg0/Ev.lean`, through `wg0_at`). `wg0_deallocOps`: the deallocation is warp 0's, frees column
0 and 512 columns (the moved constants of pcs 1838–1839, in the shape table), as the thread's
third paired operation (the ledger's count `Wg0.TmemAt`); `wg0_exitOps`: a lane of warp 0 exits
after three. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Wg0`**. -/
theorem tmemRow_wg0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Wg0 P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) hr
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  unfold TmemRow.Wg0Tc
  cases s <;> simp [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, GWrAt, RdAt, WrAt, GenWrAt, Wg0.NcEv,
    Wg0.PollEv, Wg0.ArrEv, hk] at hE
  case tcfa | rsf | efa => subst hE; exact .inl hk
  case tcfb | rsfb => subst hE; exact .inr (.inl hk)
  case sldw | rldw | oldw => subst hE; exact .inr (.inr (.inl hk))
  case rstw => subst hE; exact .inr (.inr (.inr (.inl hk)))
  case sld kk =>
    obtain ⟨vals, rfl⟩ := hE; exact .inr (.inr (.inr (.inr (.inl ⟨kk, vals, hk⟩))))
  case rld cc | old cc =>
    obtain ⟨vals, rfl⟩ := hE; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨cc, vals, hk⟩)))))
  case rst cc =>
    obtain ⟨vals, rfl⟩ := hE
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨cc, vals, hk⟩))))))
  case dealloc =>
    obtain rfl := hE
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hpc, _, _, hk⟩))))))

variable {g k : Nat} {e : Event}

/-- **Warpgroup 0's deallocation**: warp 0's, of column 0 and 512 columns, its thread's third
paired operation. -/
theorem wg0_deallocOps (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hat : MbarRow.Wg0At L g e.pc)
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (hk : e.kind = .tc (.resource grp dst act)) :
    MbarRow.warp L g = 0 ∧ act = .dealloc 0 512 ∧ Tmem.Pair.tmemOps ((X.tr g).take k) = 2 := by
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, hT, hE⟩ := wg0_tmem hp hX hFw he (fun _ h => by rw [hk] at h; cases h) hr
  have hs := Wg0.tmemOp_site hE (by simp [Tmem.Pair.isTmemOp, hk])
  simp only [Wg0.TmemAt, hs, ↓reduceIte] at hT
  obtain ⟨h0, h2⟩ := hT
  obtain ⟨-, hE⟩ := hE
  simp only [Wg0.EvK, hs, hk, Kind.tc.injEq, TcKind.resource.injEq, reduceCtorEq,
    exists_false, or_false] at hE
  exact ⟨(warpW_zero hp).1 h0, hE.2.2, h2⟩

/-- **A lane of warp 0 exits after its three paired operations.** -/
theorem wg0_exitOps (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (hw : MbarRow.warp L g = 0) : Tmem.Pair.tmemOps ((X.tr g).take k) = 3 :=
  exit_tmem hp hX hFw he hw

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The events of a block after one of its events

The events of the block in progress after the event at index `j` up to the index `K0`, no event
at pc 1122 between: all at pcs at least `lo` when the event after `j` is (`w0_tail`), so the block
at `K0` is the block at `j` with the event and these appended, and its finished blocks are those
at `j`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The tail of a block**: `ex` the events of the prefix of length `K0` after the event `e` at
index `j` (pc 201 or more, not at 1122), no event at pc 1122 up to `K0`, the event after `e` at
pc `lo` or more. -/
theorem w0_tail (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4)
    {j K0 lo : Nat} (hv : W0Valid P.scale ((X.tr g).take K0)) {e : Event}
    (he : X.get (g, j) = some e) (hge : 201 ≤ e.pc) (he1 : e.pc ≠ 1122) (hlo : 201 ≤ lo)
    (hnext : ∀ e', X.get (g, j + 1) = some e' → (∀ u, e'.kind ≠ .ub u) → lo ≤ e'.pc) (hjK : j < K0)
    (hK : K0 < (X.tr g).length)
    (hfirst : ∀ q, j < q → q < K0 → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    ∃ ex, (∀ f ∈ ex, lo ≤ f.pc ∧ f.pc ≠ 1122) ∧
      (w0Fin ((X.tr g).take K0)).2 = (w0Fin ((X.tr g).take j)).2 ++ [e] ++ ex ∧
      (w0Fin ((X.tr g).take K0)).1 = (w0Fin ((X.tr g).take j)).1 := by
  set ex := ((X.tr g).take K0).drop (j + 1) with hex
  have hexpc : ∀ f ∈ ex, lo ≤ f.pc ∧ f.pc ≠ 1122 := by
    intro f hf
    obtain ⟨q, hq, hqf⟩ := List.mem_iff_getElem.mp hf
    have hq0 := hq
    simp only [hex, List.length_drop, List.length_take] at hq
    have hlt : j + 1 + q < K0 := by omega
    have hget : X.get (g, j + 1 + q) = some f := by
      have h1 : (ex)[q]? = some f := by rw [List.getElem?_eq_getElem hq0, hqf]
      rw [hex, List.getElem?_drop, List.getElem?_take_of_lt hlt] at h1
      exact h1
    have hlt1 : j + 1 < (X.tr g).length := by omega
    obtain ⟨e', he'⟩ : ∃ e', X.get (g, j + 1) = some e' :=
      ⟨_, (List.getElem?_eq_getElem hlt1 : (X.tr g)[j + 1]? = _)⟩
    have hl := hnext e' he' (noUb_kind_of_lt hX he' (by omega) hK)
    have hm := w0_pc_mono hp hX hFw hw hv q (by omega) he' hget
      (noUb_kind_of_lt hX hget hlt hK) (by omega)
      (fun q' hq' ev hev => hfirst (j + 1 + q') (by omega) (by omega) ev hev)
    exact ⟨by omega, hfirst _ (by omega) hlt f hget⟩
  have htk : (X.tr g).take K0 = (X.tr g).take j ++ [e] ++ ex := by
    have h1 : ((X.tr g).take K0).take (j + 1) = (X.tr g).take (j + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (X.tr g).take (j + 1) = (X.tr g).take j ++ [e] := by
      have : (X.tr g)[j]? = some e := he
      rw [List.take_add_one, this]; rfl
    conv_lhs => rw [← List.take_append_drop (j + 1) ((X.tr g).take K0), h1, h2]
  have he2 : e.pc ≠ w0ArrLPc := by unfold w0ArrLPc; omega
  have he3 : e.pc ≠ w0ArrSPc := by unfold w0ArrSPc; exact he1
  have hext : ∀ f ∈ ex, f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc := fun f hf => by
    have := hexpc f hf
    unfold w0ArrSPc w0ArrLPc
    omega
  refine ⟨ex, hexpc, ?_, ?_⟩
  · rw [htk, w0Fin_ext _ _ hext, w0Fin_snoc_snd _ _ he3]
  · rw [htk, w0Fin_ext _ _ hext, w0Fin_snoc]
    simp [he3, he2]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # What a block has read before an event of its body

An event of a lane of warpgroup 0 at a pc of the body of a block (`w0Body`) has behind it, in the
block in progress, events at the pcs `w0Must` names: a group of pcs is seen when some event of the
block is at one of them (the two score loads of an arm, the mask word, the peer pairs before it,
the exchange word). The facts follow the events one by one from `w0_prev_pc`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

/-- The groups of the peer pairs `0` to `n - 1`. -/
@[expose]
def w0PldGroups (n : Nat) : List (List Nat) := (List.range n).map fun i => [477 + 5 * i]

/-- The groups of pcs a block has behind an event at the body pc `p`: each group has an event of
the block at one of its pcs. -/
@[expose]
def w0Must (p : Nat) : List (List Nat) :=
  if p = 278 then [[278]] else if p = 280 then [[278], [280]]
  else if p = 283 then [[283]] else if p = 285 then [[283], [285]]
  else if p = 286 ∨ p = 287 then [[280, 283], [278, 285]]
  else if p = 289 then [[280, 283], [278, 285], [289]]
  else if 403 ≤ p ∧ p ≤ 475 then [[280, 283], [278, 285], [289]]
  else if 477 ≤ p ∧ p ≤ 512 then
    [[280, 283], [278, 285], [289]] ++ w0PldGroups ((p - 477) / 5 + 1)
  else if 566 ≤ p ∧ p ≤ 571 then [[280, 283], [278, 285], [289]] ++ w0PldGroups 8
  else if p = 572 then [[280, 283], [278, 285], [289]] ++ w0PldGroups 8 ++ [[572]]
  else if p = 578 then [[280, 283], [278, 285], [289]] ++ w0PldGroups 8 ++ [[572], [578]]
  else if 704 ≤ p ∧ p ≤ 1121 then [[578]]
  else []

private theorem must_tbl : ∀ p ∈ w0BodyPcs, p ≠ 1122 →
    ∀ f ∈ w0Prev p, f ≠ 1122 ∧ ∀ grp ∈ w0Must p,
      p ∈ grp ∨ (w0Body f = true ∧ ∃ g' ∈ w0Must f, ∀ x ∈ g', x ∈ grp) := by
  decide +kernel

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The groups behind an event of the body**: the event at index `i ≤ k` of a lane of
warpgroup 0 with a valid trace through `k`, at a pc of the body, has an event at one of the pcs
of each group of `w0Must` in the block in progress through it. -/
theorem w0_must (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} (hal : LaneAlive X g k) (hw : warp L g < 4)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    ∀ i, i ≤ k → ∀ e, X.get (g, i) = some e → w0Body e.pc = true → e.pc ≠ 1122 →
      ∀ grp ∈ w0Must e.pc, ∃ ev ∈ (w0Scan ((X.tr g).take (i + 1))).2, ev.pc ∈ grp := by
  intro i
  induction i with
  | zero =>
    intro _ e he hb _
    exfalso
    have hr : 103 ≤ e.pc ∧ e.pc < 1842 := by
      simp only [w0Body, w0BodyPcs, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hb
      omega
    exact Wg0.w0_not_first hp hX hFw he (hal 0 e he (by omega)) hr
  | succ j ih =>
    intro hjk e he hb hn1 grp hgrp
    have hvj : W0Valid P.scale ((X.tr g).take (j + 1)) := Wg0.W0Valid.take_le hv hjk
    obtain ⟨f, hf, hfp⟩ := w0_prev_pc hp hX hFw hw he (hal (j + 1) e he hjk) hb hvj
    have hne : e.pc ≠ w0ArrSPc := hn1
    have hsc : (w0Scan ((X.tr g).take (j + 1 + 1))).2 =
        (w0Scan ((X.tr g).take (j + 1))).2 ++ [e] := by
      rw [trace_take_succ he, w0Scan_snoc]
      simp [hne]
    rw [hsc]
    have hbody : e.pc ∈ w0BodyPcs := by
      simpa [w0Body] using hb
    obtain ⟨hf1, htb⟩ := must_tbl e.pc hbody hn1 f.pc hfp
    rcases htb grp hgrp with h | ⟨hfb, g', hg', hsub⟩
    · exact ⟨e, by simp, h⟩
    · obtain ⟨ev, hev, hevp⟩ := ih (by omega) f hf hfb hf1 g' hg'
      exact ⟨ev, by simp [hev], hsub _ hevp⟩

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The arrival that closes a block keeps warpgroup 0's trace valid

The closing arrival (pc 1122) follows the fence at pc 1120 (`w0_prev_pc`), which has the vote
behind it (`w0_must`), so the block in progress is voted and its words are valid (`W0Now`); the
new block in progress is empty. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The core of the cut clause**: the closing arrival after a block with a vote keeps a trace
valid. -/
theorem w0Core_cut {sc : ℝ} {l : List Event} {e : Event} (hpc : e.pc = 1122)
    (hvote : ∃ ev ∈ (w0Fin l).2, ev.pc = 578) (h : W0Valid sc l) : W0Valid sc (l ++ [e]) := by
  obtain ⟨ev, hev, hevp⟩ := hvote
  have hok : W0Ok sc (w0Words (w0Fin l).2) := h.now.2 ⟨ev, hev, hevp⟩
  have hfin : w0Fin (l ++ [e]) = ((w0Fin l).1 ++ [(w0Fin l).2], []) := by
    rw [w0Fin_snoc]; simp [hpc, w0ArrSPc]
  have hscan : (w0Scan (l ++ [e])).2 = [] := by
    rw [w0Scan_snoc]; simp [hpc, w0ArrSPc]
  have hn : W0Now sc (l ++ [e]) := by
    refine ⟨?_, ?_⟩
    · rw [hfin]
      intro seg hs
      rcases List.mem_append.mp hs with h1 | h1
      · exact h.now.1 seg h1
      · simp only [List.mem_singleton] at h1; rw [h1]; exact hok
    · rw [hfin]; rintro ⟨a, ha, -⟩; cases ha
  have hea : W0Early sc (l ++ [e]) := by
    unfold W0Early; rw [hfin]; exact Or.inl rfl
  have hsk : w0SkWord (l ++ [e]) = w0SkWord l := w0SkWord_snoc_quiet (by omega)
  have hraw : w0SkRaw (l ++ [e]) = w0SkRaw l := w0SkRaw_snoc_quiet (by omega)
  have hep : W0EpiOk sc (l ++ [e]) := by
    obtain ⟨h1, -, -, h4⟩ := h.epi
    refine ⟨by rw [hsk]; exact h1, Or.inl ?_, Or.inl ?_, by rw [hraw]; exact h4⟩
    · rw [hscan]; simp [w0EpiPe, w0Last]
    · rw [hscan]; simp [w0EpiO, w0Last]
  exact h.snoc hn hea hep

/-- **The closing arrival keeps the trace valid** (the lane's events up to it are no undefined
behaviour). -/
theorem w0Valid_snoc_cut_alive (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat}
    (hal : ∀ j f, X.get (g, j) = some f → j ≤ k → ∀ x, f.kind ≠ .ub x)
    (hw : warp L g < 4) {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 1122)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => exact (Wg0.w0_not_first hp hX hFw he (hal 0 e he (by omega)) (by omega)).elim
    | succ j => exact ⟨j, rfl⟩
  have hb : w0Body e.pc = true := by rw [hpc]; decide
  obtain ⟨f, hf, hfp⟩ := w0_prev_pc hp hX hFw hw he (hal (j + 1) e he le_rfl) hb h
  rw [hpc] at hfp
  have hf1120 : f.pc = 1120 := by simpa [w0Prev] using hfp
  have hfb : w0Body f.pc = true := by rw [hf1120]; decide
  have hm := w0_must hp hX hFw hal hw h j (by omega) f hf hfb (by omega)
  rw [hf1120] at hm
  obtain ⟨ev, hev, hevp⟩ := hm [578] (by decide)
  rw [trace_take_succ he]
  refine w0Core_cut hpc ⟨ev, ?_, by simpa using hevp⟩ h
  rw [w0Fin_snd]; exact hev

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The sink load of warpgroup 0 reads the head's float word

The `.nc` read at pc 156 returns the four bytes of the head's word of the sink array: the bits of
a finite `f32` (`Pre.paramSink`), read as `rebuild 3 bs = b32 bits`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The sink load's word** (pc 156): the bits of a finite `f32`, the bytes it read. -/
theorem wg0_sink_word_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} (hal : LaneUbFree X g k) {e : Event}
    (he : X.get (g, k) = some e)
    (hat : Wg0At L g e.pc) (hpc : e.pc = 156) {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .nc a bs) :
    ∃ (bits : Nat) (q : ℚ), bits < 2 ^ 32 ∧ f32Value bits = some q ∧
      rebuild 3 bs = .ok (b32 bits) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hg := V5.Frame.lt_of_get hX he
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, n, rfl, -, hE, hw⟩ := wg0_state hJ hi hev hpcσ ⟨hlo, hhi⟩
  obtain ⟨t, ins, o, hat', hinv, hc', hf⟩ :=
    thread_fired_site hp hX he hσ hub
  have hs3 : d.site = .sink ∨ d.site = .lenA ∨ d.site = .lenB := by
    have hK := hE.2
    unfold Wg0.EvK at hK
    revert hK
    generalize d.site = s
    intro hK
    cases s <;> simp [Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv, RdAt, WrAt,
      GenWrAt, GWrAt, hk] at hK ⊢
  have hs : d.site = .sink := by
    rcases hs3 with h | h | h
    · exact h
    all_goals
      exfalso
      have h2 : e.pc = Wg0.Site.pc d.site := hpcσ
      rw [h] at h2
      simp [Wg0.Site.pc] at h2
      omega
  rcases wg0_pred_pre hFw hal hw hg hkl.le hσ with ⟨-, -, d', -, e', -, -, hS⟩ | h
  · obtain ⟨-, hptr, -⟩ := Wg0.sink_pred hS hs
    obtain ⟨x, hx⟩ := len_ptr hptr
    obtain ⟨bs', hr⟩ := Wg0.sink_read hp hx hs hat' hinv hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    have hm := hp.paramSink
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    obtain ⟨s, bits, -, hlt, hb, hq⟩ := hmem (tidOf L g % 64) (Nat.mod_lt _ (by norm_num))
    obtain ⟨q, hq', -⟩ := Option.map_eq_some_iff.mp hq
    exact ⟨bits, q, hlt, hq', rebuild_word hX he hr fun j hj => by
      simpa [Nat.add_assoc] using hb j hj⟩
  · rw [hs] at h; cases h

/-- The raw sink word, the bits of a finite `f32`, reads as a number. -/
theorem sink_raw_rd {bits : Nat} {q : ℚ} (hb : bits < 2 ^ 32) (hq : f32Value bits = some q) :
    Rd (b32 bits) ((q : ℝ) : EReal) := by
  refine ⟨⟨rfl, (fun _ _ _ h => by cases h), fun w x h => ?_⟩,
    V5.Step.readEReal_of_valFloat (V5.Core.valFloat_b32 hq (by omega)), Or.inl ⟨_, rfl⟩⟩
  simp only [b32, Value.bits.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bits < 2 ^ 64 by omega)]
  exact hb

/-- The scaled sink word of the bits of a finite `f32` reads as the scaled real. -/
theorem w0SkOf_rd_val {bits : Nat} {q : ℚ} (hb : bits < 2 ^ 32) (hq : f32Value bits = some q)
    {bs : List (Option Byte)} (hr : rebuild 3 bs = .ok (b32 bits)) :
    Rd (SinkScale.word ((rebuild 3 bs).toOption.getD (.pred false)))
      ((q : ℝ) * sinkLog2Factor) := by
  have hc : f32Value 1069066811 = some (12102203 / 8388608 : ℚ) := by decide +kernel
  have hx := rd_read (sink_raw_rd hb hq)
  have hy := V5.Step.readEReal_of_valFloat (V5.Core.valFloat_b32 hc (by norm_num))
  have hm := SinkScale.outcome_eq_product hx hy (V5.Step.mulEReal_coe _ _)
  have hv : ((q : ℝ) * ((12102203 / 8388608 : ℚ) : ℝ)) = (q : ℝ) * sinkLog2Factor := by
    simp only [sinkLog2Factor]
    push_cast
    ring
  rw [hr]
  simp only [Except.toOption, Option.getD_some, SinkScale.word]
  rw [hm, V5.Step.erealValue_coe, V5.Core.f32, hv]
  exact ⟨clean_float _, readEReal_float _, Or.inl ⟨_, rfl⟩⟩

/-- **The core of the sink clause**: the sink events keep a trace valid (pc 103: `-inf`; pc 156:
the scaled word of the sink input), given the typing of the sink load's word (`hpay`). -/
theorem w0Core_sink {sc : ℝ} (hsc : 0 < sc) {l : List Event} {e : Event}
    (hpc : e.pc = 103 ∨ e.pc = 156)
    (hpay : e.pc = 156 → ∀ (a : Acc) (bs : List (Option Byte)), e.kind = .nc a bs →
      ∃ (bits : Nat) (q : ℚ), bits < 2 ^ 32 ∧ f32Value bits = some q ∧
        rebuild 3 bs = .ok (b32 bits))
    (h : W0Valid sc l) : W0Valid sc (l ++ [e]) := by
  have hw : W0QuietW e := by
    rcases hpc with h | h <;> exact ⟨by simp [w0ArrSPc, w0ArrLPc, h], by simp [h], by simp [h],
      by simp [h], by simp [h], by simp [h], fun k _ => by omega⟩
  have hq : W0QuietE e := by
    rcases hpc with h | h <;> exact ⟨by simp [h], by simp [w0OPcs, h]⟩
  rcases hpc with h103 | h156
  · refine h.snoc_sk hsc hw hq (Or.inl ?_) fun v hv => ?_
    · simp [Wg0.Data.w0SkWord_snoc, w0SkOf, h103, w0NegInf]
    · have : w0SkRaw (l ++ [e]) = w0SkRaw l := by
        simp [w0SkRaw, List.filterMap_append, w0SkRawOf, h103]
      rw [this] at hv
      obtain ⟨-, -, -, hr⟩ := h.epi
      exact hr v hv
  · by_cases hn : ∃ a bs, e.kind = .nc a bs
    · obtain ⟨a, bs, hk⟩ := hn
      obtain ⟨bits, q, hb, hq', hr⟩ := hpay h156 a bs hk
      refine h.snoc_sk hsc hw hq (Or.inr ?_) fun v hv => ?_
      · simp only [Wg0.Data.w0SkWord_snoc, w0SkOf, h156, hk]
        exact ⟨_, w0SkOf_rd_val hb hq' hr⟩
      · simp only [w0SkRaw, List.filterMap_append, w0SkRawOf, h156, hk, ↓reduceIte,
          List.filterMap_cons, List.filterMap_nil, List.getLast?_append] at hv
        simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hv
        subst hv
        rw [hr]
        exact ⟨_, sink_raw_rd hb hq'⟩
    · have h1 : w0SkOf e = none := by
        unfold w0SkOf
        simp only [h156, ↓reduceIte, show (156 : Nat) ≠ 103 by omega]
        split
        · exact absurd ⟨_, _, ‹e.kind = _›⟩ hn
        · rfl
      have h2 : w0SkRawOf e = none := by
        unfold w0SkRawOf
        simp only [h156, ↓reduceIte]
        split
        · exact absurd ⟨_, _, ‹e.kind = _›⟩ hn
        · rfl
      refine h.snoc_sk hsc hw hq ?_ fun v hv => ?_
      · rw [Wg0.Data.w0SkWord_snoc, h1, Option.getD_none]
        exact h.epi.1
      · have : w0SkRaw (l ++ [e]) = w0SkRaw l := by
          simp [w0SkRaw, List.filterMap_append, h2]
        rw [this] at hv
        obtain ⟨-, -, -, hr⟩ := h.epi
        exact hr v hv

/-- **The sink events keep a trace valid** (pc 103: `-inf`; pc 156: the scaled word of the
sink input), from the lane's events before `k` being no undefined behaviour. -/
theorem w0Valid_snoc_sink_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} (hal : LaneUbFree X g k) {e : Event}
    (he : X.get (g, k) = some e)
    (hat : Wg0At L g e.pc) (hpc : e.pc = 103 ∨ e.pc = 156)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  exact w0Core_sink hp.scalePos hpc
    (fun h156 _ _ hk => wg0_sink_word_pre hp hX hFw hal he hat h156 hk) h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The sink word of a lane reads as the reference's

At a late event of a lane of warpgroup 0 (pc 157 or later) the sink word of the events before it
reads as `w0SinkE`: `-inf` for a null pointer, else the head's `f32` word times the multiplier
`0x3FB8AA3B`, exactly (`wg0_sink_rd`; the trace order is `w0_sink_order`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Assumption MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The sink word at a late event reads as the reference's** (valid trace): at an event of a
lane of warpgroup 0 at pc 157 or later, the sink word of the events before it reads as
`w0SinkE` of the lane's head. -/
theorem wg0_sink_rd (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv0 : W0Trace P X g)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hge : 157 ≤ e.pc) :
    Rd (w0SkWord ((X.tr g).take k)) (w0SinkE P (w0Head L g)) := by
  have hh : w0Head L g = tidOf L g % 64 := by
    simp only [w0Head, tidOf_x_eq hp, tidOf_eq hp]
  have hlt : w0Head L g < 64 := by rw [hh]; exact Nat.mod_lt _ (by norm_num)
  have hm := hp.paramSink
  rcases w0_sink_order hp hX hFw hnu hw hv0 he hge with ⟨hn, hsk⟩ | ⟨j, f, x, a, bs, hj, hf,
    h156, hk, hx, hsk⟩
  · rw [hn] at hm
    have hs : P.sink (w0Head L g) = none := hm.2 _ hlt
    simp only [w0SinkE, hs]
    rw [hsk]
    exact Wg0.Data.rd_negInf
  · obtain ⟨x', a', bs', hx', hk', hr⟩ := wg0_sink_reads hp hX hFw hnu hf
      ⟨hw, by omega, by omega⟩ h156
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    obtain ⟨s, bits, hs, hb, hbytes, hq⟩ := hmem (w0Head L g) hlt
    obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hk')
    have hrb : rebuild 3 bs = .ok (b32 bits) := rebuild_word hX hf hr fun i hi => by
      simpa [hh, Nat.add_assoc] using hbytes i hi
    have hv := w0SkOf_rd_val hb hq' hrb
    simp only [w0SkOf, h156, hk, ↓reduceIte] at hsk
    simp only [show ¬ ((156 : Nat) = 103) by norm_num, ↓reduceIte] at hsk
    simp only [w0SinkE, hs]
    rw [← Option.some.inj hsk]
    exact hv

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's performed poll of `svDone`

A successful poll at pc 1184 of a lane of CTA `c` is on the slot of the CTA's last block, with that
block's parity, after the lane's `(R - 1) / 2 + 1` successful polls of `qkDone` of that slot
(`wg0_svPoll`; the trace form of `wg0_svWait`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- **A performed poll of `svDone j` of CTA `c` at pc 1184** is on the slot of the CTA's last block
with its parity, after that slot's uses of `qkDone`. -/
theorem wg0_svPoll (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {jw c p : Nat} {j : Fin 2} {acq : Bool} {sc : MbarScope}
    (he : X.get (y, jw) = some ⟨1184, .wait (mbarLoc L c (.svDone j)) p true acq sc⟩) :
    y / L.block = c ∧ j = slot2 (blocksOf P L c - 1) ∧
      p % 2 = (blocksOf P L c - 1) / 2 % 2 ∧
      okPolls (mbarLoc L c (.qkDone j)) ((X.tr y).take jw) = (blocksOf P L c - 1) / 2 + 1 ∧
      ∀ b : Fin 2, okPolls (mbarLoc L c (.qkDone b)) ((X.tr y).take jw) =
        ringUses 2 b.val (blocksOf P L c) := by
  have hub : ∀ f, Kind.wait (mbarLoc L c (.svDone j)) p true acq sc ≠ .ub f :=
    fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, ⟨hpc, hk⟩, hw⟩ := wg0_state hJ hi hev hpc' ⟨by simp, by simp⟩
  have hc : (fun c => n (.wg0 c)) = fun c => ((X.tr y).take jw).countP (Wg0.cls c) :=
    funext fun c => state_count hσ (.wg0 c)
  have hR' := hR (state_ub hX hσ he)
  rw [hc] at hR'
  obtain ⟨hc, hL, -⟩ := hR' (wg0_take_noUb hX he)
  have hP := wg0_okPolls hp hX hFw hw jw
  rcases Wg0.evK_wait_site hk rfl with hs | hs | hs <;> rw [hs] at hpc <;>
    simp only [Wg0.Site.pc] at hpc <;> (try omega)
  have hb := Wg0.rounds_blocks hL (by rw [hs]; decide)
  unfold Wg0.EvK at hk; unfold Wg0.RefCore Wg0.RefAt at hc; rw [hs] at hk hc
  simp only [Wg0.Site.reg, Wg0.Site.idx, Nat.reduceEqDiff, ↓reduceIte] at hc
  obtain ⟨⟨hsl, hps⟩, hn', -⟩ := hc
  rcases hk with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk; obtain ⟨hl, hq, -⟩ := hk
    obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
    simp only [Wg0.Control.D.words] at hsl hps hb; subst hsl hps
    obtain ⟨hcy, hf⟩ := by simpa only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff,
      true_and] using hl.trans (Wg0.sv_loc hp (slot2 (Wg0.rounds l0 l1 - 1)))
    have hj : j = slot2 (Wg0.rounds l0 l1 - 1) := MbarFam.svDone.inj (MbarFam.off_inj hf)
    subst hcy hj
    have h2 : ∀ b : Fin 2, okPolls (mbarLoc L (y / L.block) (.qkDone b)) ((X.tr y).take jw) =
        ringUses 2 b.val (Wg0.rounds l0 l1) := fun b => by
      have h3 := (hP (loc L y (.qkDone b))).trans (hn' _)
      rw [Wg0.acq_qk hp, Wg0.use_lt (i := 0) (k := 2) (by decide)] at h3
      simpa only [loc, Wg0.Control.D.words] using h3
    refine ⟨rfl, by rw [hb], ?_, ?_, fun b => by rw [← hb]; exact h2 b⟩
    · rw [hq, Wg0.parW_W (Nat.mod_lt _ (by decide)), hb]
      exact Nat.mod_mod _ _
    · rw [← hb, h2]
      simp only [slot2, ringUses]
      have := blocksOf_pos hp (y / L.block)
      omega
  · cases hk

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The proxy fence before warpgroup 0's softmax-ready arrival

An arrival of a lane of warpgroup 0 at pc 1122 is the event after its proxy fence
(`wg0_fenceArr`), by one step back along the machine (`wg0_back`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ### The backward walk -/

/-- **One step back**: the state before a state with `Q` is related to it by `R`. -/
private theorem wg0_back (hFw : Follow P L X) (hnu : NoUbInner L X) {y : Nat}
    (hw : warp L y < 4) (hy : y < L.threads) {t : Nat} (ht : t < (X.tr y).length)
    {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    {Q : Wg0.Control.D → Prop} {R : Wg0.Control.D → Wg0.Control.D → Prop} (hQ : Q d)
    (hinit : ∀ d1 : Wg0.Control.D, d1.site = .smr → ¬ Q d1)
    (hstep : ∀ {d0 d1 : Wg0.Control.D} {e : Event},
      (frag P L y .wg0).next d0 e = some (some d1) → Q d1 → R d0 d1) :
    ∃ t', t = t' + 1 ∧ ∃ (d' : Wg0.Control.D) (n' : Cls → Nat),
      threadStateAt P L X y t' = some (some (.inr ⟨.inl .wg0, d'⟩, n')) ∧ R d' d := by
  rcases wg0_pred_pre hFw (LaneUbFree.of_inner hnu hw ht) hw hy ht.le hσ with
      ⟨t', rfl, d', n', e, -, hs', hS⟩ | hsm
  · exact ⟨t', rfl, d', n', hs', hstep hS hQ⟩
  · exact absurd hQ (hinit _ hsm)

/-! ### The proxy fence before the softmax-ready arrival -/

private theorem site_arrS (s : Wg0.Site) (h : s.pc = 1122) : s = .arrS := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The event before a softmax-ready arrival is a proxy fence**: an arrival of a lane of warpgroup
0 at pc 1122 is the event after a `fence.proxy.async.shared::cta`. -/
theorem wg0_fenceArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h ia tx cnt : Nat} {l : Loc} {rel : Bool}
    {sc : MbarScope} (hw : warp L h < 4)
    (he : X.get (h, ia) = some ⟨1122, .arrive l tx cnt rel sc⟩) :
    ∃ jf, ia = jf + 1 ∧
      X.IsProxyFence (h, jf) (.async (some (.shared .cta))) none := by
  have hg := V5.Frame.lt_of_get hX he
  have hil : ia < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hr : 103 ≤ 1122 ∧ (1122 : Nat) < 1842 := by omega
  have hub : ∀ f, (⟨1122, .arrive l tx cnt rel sc⟩ : Event).kind ≠ .ub f := fun _ h => by
    cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, -, -⟩ := wg0_state hJ hi hev hpc hr
  have hs : d.site = .arrS := site_arrS _ hpc.symm
  obtain ⟨t', ht', d', n', hσ', hs'⟩ := wg0_back hFw (noUbInner hX) hw hg hil hσ
    (Q := fun d => d.site = .arrS) (R := fun d0 _ => d0.site = .fpx) hs
    (fun d1 h1 h2 => by rw [h1] at h2; cases h2)
    (fun hS hq => Wg0.pred_arrS (P := P) (L := L) (g := h) (w := warpW L h) hS hq)
  obtain ⟨e', he'⟩ : ∃ e', X.get (h, t') = some e' :=
    ⟨_, List.getElem?_eq_getElem (l := X.tr h) (i := t') (by omega)⟩
  have hub' := noUb_kind_of_lt hX he' (by omega) hil
  obtain ⟨σ', hσ'', hJ', hi', hev', hpc'⟩ := ev_at hp hX hFw he' hub'
  rw [hσ'] at hσ''
  cases hσ''
  have hpc2 : e'.pc = 1120 := by
    rw [show e'.pc = Wg0.Site.pc d'.site from hpc', hs']
    rfl
  obtain ⟨d1, n1, h1, -, hE, -⟩ := wg0_state hJ' hi' hev' hpc' (by omega)
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1
  obtain ⟨rfl, -⟩ := h1
  have hk := hE.2
  unfold Wg0.EvK at hk
  rw [hs'] at hk
  obtain ⟨pce, ke⟩ := e'
  exact ⟨t', ht', pce, by rw [he']; simp only at hk; rw [hk]⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The element of a peer load is the parity of the reads before it

A peer load of a lane of warpgroup 0 (pc `477 + 5 k0`) reads the 8 bytes of element `el < 2` of
its slot of the exchange (`204800 + 4096 w + 16 l + 512 k0 + 8 el`), and `el` is the parity of
the number of reads at that pc earlier in the block (`w0Pf` of the block in progress): the first
read of a block is element 0, the second element 1 (the data machine's `InvW.par`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The element of a peer load** (valid rows). -/
theorem w0_pld_el (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : MbarRow.warp L g < 4)
    {j k0 : Nat} {e : Event} (hv : W0Valid P.scale ((X.tr g).take j)) (hk0 : k0 < 8)
    (he : X.get (g, j) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc = 477 + 5 * k0) :
    ∃ a bs el, e.kind = .rd a bs ∧ el < 2 ∧
      MemRow.WsAcc L (g / L.block) (204800 + 4096 * (tidOf L g / 32) + 16 * (tidOf L g % 32) +
        512 * k0 + 8 * el) 8 a ∧
      (w0Pf (w0Fin ((X.tr g).take j)).2 k0).length % 2 = el := by
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ :=
    followW hp hX hFw hw he hub (w0_scale_rd hp) hv j le_rfl
  have hσc := control_of_data hst
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσc
  cases hσc
  obtain ⟨q0, n⟩ := st
  obtain ⟨d', n', hσe, -, hE, -⟩ := wg0_state hJ hi hev hpc' (by omega)
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    exfalso
    simp only [eraseThread, V5.SiteMachine.eraseSum, Prod.mk.injEq] at hσe
    obtain ⟨h1, -⟩ := hσe
    cases h1
  · obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
    obtain ⟨hIW, hOk, -⟩ := hI d rfl
    have hdd : d' = d.c := by
      simp only [eraseThread, V5.SiteMachine.eraseSum, eraseValuePart, eraseFrag, wg0Erase,
        Prod.mk.injEq] at hσe
      obtain ⟨h1, -⟩ := hσe
      simpa using h1.symm
    subst hdd
    have hs : d.c.site = Site.pld ⟨k0, hk0⟩ :=
      Wg0.site_pc_inj (by rw [show d.c.site.pc = e.pc from hpc'.symm, hpc]; rfl)
    have hE2 := hE.2
    unfold Wg0.EvK at hE2
    rw [hs] at hE2
    obtain ⟨hel, hE'⟩ := hE2
    have hk' : ∃ a bs, e.kind = .rd a bs := by
      rcases hE' with ⟨a, bs, hk, -⟩ | ⟨f, hf⟩
      · exact ⟨a, bs, hk⟩
      · exact absurd hf (hub f)
    obtain ⟨a, bs, hk, hw'⟩ :=
      Wg0.rdAt_ws (.inl hk') hE' (Wg0.r17_loc hp (MemRow.wg0_tid hw) hk0)
    refine ⟨a, bs, d.c.el, hk, hel, hw', ?_⟩
    rw [w0Fin_snd]
    have hpar := hIW.par ⟨k0, hk0⟩
    simp only at hpar
    by_cases h1 : d.c.el = 1
    · rw [h1]; exact hpar.mpr ⟨hs, h1⟩
    · have h0 : d.c.el = 0 := by omega
      rw [h0]
      have := mt hpar.mp (fun h => h1 h.2)
      omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's `.nc` reads are allocated

Warpgroup 0's `.nc` reads are the sink's load (pc 156: word `t % 64`, entered only with the sink
pointer set, `Wg0.sink_pred`) and the two length loads (pcs 168 and 181: the row's words, their
pointers set by the launch facts); `Pre` allocates their bytes (`paramSink`, `paramTopkLen`,
`paramExtraTopkLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Warpgroup 0's `.nc` reads are reads of the launch words** (pcs 156, 168, 181): the sink's
head word, the row's top-k length word, the row's extra length word; only the lane's events before
the read are assumed to be no undefined behaviour. -/
theorem wg0_nc_reads_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} (hal : LaneUbFree X g k) {e : Event}
    (he : X.get (g, k) = some e) (hat : Wg0At L g e.pc) {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .nc a bs) :
    (∃ x, P.sinkBase = some x ∧ e.pc = 156 ∧ ReadsLaunchWord e (x + 4 * (tidOf L g % 64)) bs) ∨
    (∃ x, P.topkLenBase = some x ∧ e.pc = 168 ∧ ReadsLaunchWord e (x + 4 * ctaidY L g) bs) ∨
    (∃ x, P.extraTopkLenBase = some x ∧ e.pc = 181 ∧
      ReadsLaunchWord e (x + 4 * ctaidY L g) bs) := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hg := V5.Frame.lt_of_get hX he
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, n, rfl, -, hE, hw⟩ := wg0_state hJ hi hev hpcσ ⟨hlo, hhi⟩
  obtain ⟨t, ins, o, hat', hinv, hc', hf⟩ :=
    thread_fired_site hp hX he hσ hub
  have hs : d.site = .sink ∨ d.site = .lenA ∨ d.site = .lenB := by
    have hK := hE.2
    unfold Wg0.EvK at hK
    revert hK
    generalize d.site = s
    intro hK
    cases s <;> simp [Wg0.TcLdEv, Wg0.TcStEv, Wg0.NcEv, Wg0.PollEv, Wg0.ArrEv, RdAt, WrAt,
      GenWrAt, GWrAt, hk] at hK ⊢
  have hpc' : e.pc = Wg0.Site.pc d.site := hpcσ
  rcases hs with hs | hs | hs
  · rcases wg0_pred_pre hFw hal hw hg hkl.le hσ with ⟨-, -, d', -, e', -, -, hS⟩ | h
    · obtain ⟨-, hptr, -⟩ := Wg0.sink_pred hS hs
      obtain ⟨x, hx⟩ := len_ptr hptr
      obtain ⟨bs', hr⟩ := Wg0.sink_read hp hx hs hat' hinv hc' hf
      obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
      exact .inl ⟨x, hx, by simpa [hs, Wg0.Site.pc] using hpc', hr⟩
    · rw [hs] at h; cases h
  · rcases w0_bst_pre hFw hal hw hg hσ with ⟨_, _, h, -⟩ | ⟨d', n', h, -, hL, -⟩
    · cases h
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨x, hx⟩ := len_ptr (hL.1 hs)
      obtain ⟨bs', hr⟩ := Wg0.topk_read hp hx hs hat' hinv hc' hf
      obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
      exact .inr (.inl ⟨x, hx, by simpa [hs, Wg0.Site.pc] using hpc', hr⟩)
  · rcases w0_bst_pre hFw hal hw hg hσ with ⟨_, _, h, -⟩ | ⟨d', n', h, -, hL, -⟩
    · cases h
    · simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨x, hx⟩ := len_ptr (hL.2.1 hs)
      obtain ⟨bs', hr⟩ := Wg0.extra_read hp hx hs hat' hinv hc' hf
      obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
      exact .inr (.inr ⟨x, hx, by simpa [hs, Wg0.Site.pc] using hpc', hr⟩)

/-- **Warpgroup 0's `.nc` read covers allocated bytes only.** -/
theorem wg0_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : Wg0At L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hrow := (ctaid_lt hp g).2
  rcases wg0_nc_reads_pre hp hX hFw (noUbBefore_of_noUb hnu) he hat hk with
    ⟨x, hx, -, hr⟩ | ⟨x, hx, -, hr⟩ | ⟨x, hx, -, hr⟩
  · exact sink_alloc hp (Nat.mod_lt _ (by norm_num)) hx hk hr l hc
  · exact len_alloc_topk hp hrow hx hk hr l hc
  · exact len_alloc_extra hp hrow hx hk hr l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: complete
public section

/-! # Every store of the exchange belongs to a closed block

A lane of warpgroup 0 that exits does so past the epilogue's code (pc 3611). A store at pc 566
leaves the block's pcs only through the arrival at pc 1122 (`w0_loop_stays`), so a lane that
exits has a closing event after each of its stores at pc 566 (`w0_closed_of_exit`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- **The exit of a lane of warpgroup 0 is at pc 3611.** -/
theorem w0_exit_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {k pc : Nat}
    (hx : X.get (y, k) = some ⟨pc, .exit⟩) (h103 : 103 ≤ pc) : pc = 3611 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hx (fun _ h => by cases h)
  have h := state_role hJ hi
  rw [← hpc] at h
  simp only at h
  cases h with
  | wg0 d n hR _ hpcd _ =>
    obtain ⟨-, hK⟩ : Wg0.Ev P L y (warpW L y) d ⟨pc, .exit⟩ := hev
    have hs := Wg0.evK_exit hK rfl
    rw [hpcd, hs]
    rfl
  | startup _ _ _ _ _ _ hr => omega
  | head _ _ _ _ _ _ hw' => simp only [warp] at hw hw'; omega
  | idle _ _ _ hw' => simp only [warp] at hw; simp only [warpOf, tidOf] at hw'; omega
  | index _ _ _ hw' => simp only [warp] at hw hw'; omega
  | mma _ _ _ _ _ hw' => simp only [warp] at hw hw'; omega
  | tma _ _ _ _ _ hw' => simp only [warp] at hw hw'; omega
  | dequant _ _ _ hw' => simp only [warp] at hw hw'; omega

/-- **Every event of a block's pcs (566 to 1121) of a lane that exits has a closing event after
it** (an event at pc 1122): the pcs of the block stay at most 1121 until then, and the exit is
past them. -/
theorem w0_closed_of_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) (hv : W0Trace P X y) {pcx : Nat}
    (hlast : (X.tr y).getLast? = some ⟨pcx, .exit⟩) (h103 : 103 ≤ pcx) :
    ∀ j f, X.get (y, j) = some f → 566 ≤ f.pc → f.pc ≤ 1121 →
      ∃ K c, j < K ∧ X.get (y, K) = some c ∧ c.pc = 1122 := by
  intro j f hf hpc1 hpc2
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hlast
  have hpx := w0_exit_pc hp hX hFw hw hxy h103
  have hjl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp hf).1
  by_contra hno
  push Not at hno
  have hst := Wg0.w0_loop_stays hp hX hFw hw hv hf hpc1 hpc2
    ((X.tr y).length - 1 - j) (f' := ⟨pcx, .exit⟩) (by
      have : j + ((X.tr y).length - 1 - j) = (X.tr y).length - 1 := by omega
      rw [this]; exact hxy) (fun _ h => by cases h)
    (fun q hq ev hev => by
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · rw [Nat.add_zero, hf] at hev
        cases hev
        omega
      · exact hno (j + q) ev (by omega) hev)
  simp only at hst
  omega

/-- **A lane that exits has a next event after every event that is not the exit.** -/
theorem w0_not_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L y < 4) {pcx j : Nat} {f : Event}
    (hlast : (X.tr y).getLast? = some ⟨pcx, .exit⟩) (h103 : 103 ≤ pcx)
    (hf : X.get (y, j) = some f) (hne : f.pc ≠ 3611) : ∃ e', X.get (y, j + 1) = some e' := by
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hlast
  have hpx := w0_exit_pc hp hX hFw hw hxy h103
  have hjl : j < (X.tr y).length := (List.getElem?_eq_some_iff.mp hf).1
  have hj : j + 1 < (X.tr y).length := by
    by_contra hge
    have hj' : j = (X.tr y).length - 1 := by omega
    rw [hj'] at hf
    rw [hxy] at hf
    cases hf
    exact hne hpx
  exact ⟨_, (List.getElem?_eq_getElem hj : (X.tr y)[j + 1]? = _)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The words a peer store writes

The register a peer store `k` (pc `403 + 10 k`) reads holds the 128-bit pack of the block's low
words `4 k .. 4 k + 3`, the first word lowest. The pack widens,
shifts and merges four `halfB` words, and `coreF_pack` joins the two pairs. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

/-- The pack of two pairs of words is the pair of the pairs. -/
theorem coreF_pack {op : Op} {r1 r2 d : Nat} {ty : DType} {a b c e : Value}
    (hop : op = .move ⟨.pack, ty, [some d], [.reg r1, .reg r2]⟩) (hty : ty.width = 128)
    (hne : r1 ≠ r2) (ha : a.bytes = 4) (hb : b.bytes = 4) (hc : c.bytes = 4) (he : e.bytes = 4) :
    coreF op [r1, r2] [.pair a b, .pair c e] = .ok (.pair (.pair a b) (.pair c e)) := by
  subst hop
  have hl1 : lk [r1, r2] [.pair a b, .pair c e] r1 = .pair a b := by
    simp [lk]
  have h21 : (r2 == r1) = false := beq_false_of_ne (Ne.symm hne)
  have hl2 : lk [r1, r2] [.pair a b, .pair c e] r2 = .pair c e := by
    simp [lk, List.lookup, h21]
  have h8 : (Value.pair a b).bytes = 8 := by simp [Value.bytes, ha, hb]
  have h8' : (Value.pair c e).bytes = 8 := by simp [Value.bytes, hc, he]
  simp [coreF, coreW, oVal, hl1, hl2, hty, h8, h8', joinValue, pure, Except.pure, bind,
    Except.bind]

private theorem peerPackValue_of_halves (src temp dst : Nat) (V : Nat → Value)
    (h0 : halfB (V src) = true) (h1 : halfB (V (src + 1)) = true)
    (h2 : halfB (V (src + 2)) = true) (h3 : halfB (V (src + 3)) = true) :
    peerPackValue src temp dst V = .pair (.pair (V src) (V (src + 1)))
      (.pair (V (src + 2)) (V (src + 3))) := by
  have lo : okVal (.bits 32 0) (mergeE (temp + 6) [temp + 4, temp + 5]
      [PkUp (temp + 4) [temp + 3] (V (src + 1)), PkExt (V src)]) =
      .pair (V src) (V (src + 1)) :=
    pkMlt (by simp [List.getD]) h1 h0
  have hi : okVal (.bits 32 0) (mergeE (temp + 7) [temp + 2, temp + 1]
      [PkExt (V (src + 2)), PkUp (temp + 1) [temp] (V (src + 3))]) =
      .pair (V (src + 2)) (V (src + 3)) :=
    pkMge (by simp [List.getD]) h3 h2
  change okVal _ (coreF (peerPackOp temp dst) [temp + 6, temp + 7]
    [okVal (.bits 32 0) (mergeE (temp + 6) [temp + 4, temp + 5]
      [PkUp (temp + 4) [temp + 3] (V (src + 1)), PkExt (V src)]),
      okVal (.bits 32 0) (mergeE (temp + 7) [temp + 2, temp + 1]
        [PkExt (V (src + 2)), PkUp (temp + 1) [temp] (V (src + 3))])]) = _
  rw [lo, hi, coreF_pack (op := peerPackOp temp dst) (r1 := temp + 6) (r2 := temp + 7)
    rfl rfl (by omega)
    (halfB_bytes h0) (halfB_bytes h1) (halfB_bytes h2) (halfB_bytes h3)]
  rfl

/-- A certified peer pack produces the two pairs of low words for its staging store. -/
theorem pstPacked (x : BitVec 64) (b : Blk) (k : Fin 8) (hlen : b.lo.length = 32)
    (h : ∀ c < 32, halfB (b.lo.getD c (.pred false)) = true) :
    (4031 + k.val) ∈ (wF x (.pst k) b).map Prod.fst ∧
      lookupD (wF x (.pst k) b) (4031 + k.val) =
        .pair (.pair (b.lo.getD (4 * k.val) (.pred false))
            (b.lo.getD (4 * k.val + 1) (.pred false)))
          (.pair (b.lo.getD (4 * k.val + 2) (.pred false))
            (b.lo.getD (4 * k.val + 3) (.pred false))) := by
  let F := m_vm x b.m b.l b.mx b.sk b.lo b.hi b.mw
  let V := lookupD (peerPacked F k.val)
  let src := 2886 + 4 * k.val
  let temp := 3177 + 8 * k.val
  let dst := 4031 + k.val
  have hstage : wF x (.pst k) b =
      peerPackOutputs src temp dst V ++ factsFrom (peerPackLive (k.val + 1)) V := rfl
  rw [hstage]
  refine ⟨by simp [peerPackOutputs, dst], ?_⟩
  have hr (j : Nat) (hj : j < 4) : V (src + j) =
      b.lo.getD (4 * k.val + j) (.pred false) := by
    rw [show src + j = 2886 + (4 * k.val + j) by dsimp [src]; omega]
    exact w0c_lo_at hlen k.val _ (by omega) (by omega)
  have hb (j : Nat) (hj : j < 4) : halfB (V (src + j)) = true := by
    rw [hr j hj]; apply h; omega
  have hout : (peerPackOutputs src temp dst V).lookup dst =
      some (peerPackValue src temp dst V) := by simp [peerPackOutputs]
  change lookupD (peerPackOutputs src temp dst V ++ _) dst = _
  rw [lk_head hout]
  rw [peerPackValue_of_halves src temp dst V
    (by simpa only [Nat.add_zero] using hb 0 (by decide))
    (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))]
  have h0 : V src = b.lo.getD (4 * k.val) (.pred false) := by
    simpa only [Nat.add_zero] using hr 0 (by decide)
  rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The stored maximum of a block that closes

A store at pc 566 of a lane of warpgroup 0 that is followed by a closing event of its block (the
arrival at pc 1122) writes the lane's scaled maximum `w0Loc` of the words of the block that
closes, whatever the lane's later events are: the events between the store and the first closing
event are at pcs between 566 and 1121 (`w0_pc_mono`), and the closed block's words are valid
(`W0Valid`). The word is scalar. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The row maximum of a block that closes**: the store at pc 566 at index `j`, with a closing
event at index `K` after it, writes a scalar word that reads as `w0Loc` of the words of the block
in progress before the first closing event (index `K0`, `j < K0`). -/
theorem w0_mst_value_fin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j K : Nat}
    (hv : W0Valid P.scale ((X.tr g).take (K + 1))) {e c : Event} (he : X.get (g, j) = some e)
    (hpc : e.pc = 566) (hK : X.get (g, K) = some c)
    (hcu : ∀ u, c.kind ≠ .ub u) (hc : c.pc = 1122) (hjK : j < K) :
    ∃ K0, j < K0 ∧ K0 ≤ K ∧ (∃ c0, X.get (g, K0) = some c0 ∧ c0.pc = 1122) ∧
      (w0Fin ((X.tr g).take K0)).1 = (w0Fin ((X.tr g).take j)).1 ∧
      ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧
        Rd v (w0Loc P.scale (w0Words (w0Fin ((X.tr g).take K0)).2)) := by
  have hex : ∃ n, ∃ ev, X.get (g, j + 1 + n) = some ev ∧ ev.pc = 1122 :=
    ⟨K - (j + 1), c, by rw [show j + 1 + (K - (j + 1)) = K by omega]; exact hK, hc⟩
  classical
  let n0 := Nat.find hex
  obtain ⟨c0, hc0, hc0pc⟩ := Nat.find_spec hex
  have hmin : ∀ q < n0, ∀ ev, X.get (g, j + 1 + q) = some ev → ev.pc ≠ 1122 :=
    fun q hq ev hev h => Nat.find_min hex hq ⟨ev, hev, h⟩
  have hn0 : n0 ≤ K - (j + 1) := Nat.find_min' hex ⟨c, by
    rw [show j + 1 + (K - (j + 1)) = K by omega]; exact hK, hc⟩
  set K0 := j + 1 + n0 with hK0
  have hno : ∀ q < K0 - j, ∀ ev, X.get (g, j + q) = some ev → ev.pc ≠ 1122 := by
    intro q hq ev hev
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [Nat.add_zero, he] at hev
      cases hev
      rw [hpc]; decide
    · have := hmin (q - 1) (by omega) ev (by rw [show j + 1 + (q - 1) = j + q by omega]; exact hev)
      exact this
  have hge : 103 ≤ e.pc := by omega
  have hKl : K < (X.tr g).length := (List.getElem?_eq_some_iff.mp hK).1
  have hub0 : ∀ u, c0.kind ≠ .ub u := by
    by_cases hKK : K0 = K
    · obtain rfl : c0 = c := by rw [hKK, hK] at hc0; exact (Option.some.inj hc0).symm
      exact hcu
    · exact noUb_kind_of_lt hX hc0 (by omega) hKl
  have hmid : ∀ f ∈ ((X.tr g).take K0).drop j, 566 ≤ f.pc ∧ f.pc < 1122 := by
    intro f hf
    obtain ⟨q, hq, hqf⟩ := List.mem_iff_getElem.mp hf
    have hq0 := hq
    simp only [List.length_drop, List.length_take] at hq
    have hqK : j + q < K0 := by omega
    have hget : X.get (g, j + q) = some f := by
      have h1 : (((X.tr g).take K0).drop j)[q]? = some f := by
        rw [List.getElem?_eq_getElem hq0, hqf]
      rw [List.getElem?_drop, List.getElem?_take] at h1
      have h2 : (X.tr g)[j + q]? = some f := by simpa [hqK, Nat.add_comm] using h1
      exact h2
    have h1 := w0_pc_mono hp hX hFw hw hv q (by omega) he hget
      (noUb_kind_of_lt hX hget (by omega) hKl) hge
      (fun q' hq' ev hev => hno q' (by omega) ev hev)
    have h2 := w0_pc_mono hp hX hFw hw hv (K0 - (j + q)) (by omega) hget
      (by rw [show j + q + (K0 - (j + q)) = K0 by omega]; exact hc0) hub0 (by omega)
      (fun q' hq' ev hev => hno (q + q') (by omega) ev (by
        rw [show j + (q + q') = j + q + q' by omega]; exact hev))
    have h3 : f.pc ≠ 1122 := hno q (by omega) f hget
    omega
  have hpre : (X.tr g).take (K0 + 1) = (X.tr g).take K0 ++ [c0] := by
    have : (X.tr g)[K0]? = some c0 := hc0
    rw [List.take_add_one, this]; rfl
  have hfin : w0Fin ((X.tr g).take K0 ++ [c0]) =
      ((w0Fin ((X.tr g).take K0)).1 ++ [(w0Fin ((X.tr g).take K0)).2], []) := by
    rw [w0Fin_snoc]; simp [hc0pc, w0ArrSPc]
  have hwok : W0Ok P.scale (w0Words (w0Fin ((X.tr g).take K0)).2) := by
    have hvK := W0Valid.take_le hv (m := K0 + 1) (by omega)
    rw [hpre] at hvK
    exact hvK.now.1 _ (by rw [hfin]; simp)
  have hsame : (w0Fin ((X.tr g).take K0)).1 = (w0Fin ((X.tr g).take j)).1 := by
    have h0 : ((X.tr g).take K0).take j = (X.tr g).take j := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h1 : (X.tr g).take K0 = (X.tr g).take j ++ ((X.tr g).take K0).drop j := by
      conv_lhs => rw [← List.take_append_drop j ((X.tr g).take K0), h0]
    rw [h1, w0Fin_ext _ _ (fun f hf => by
      have := hmid f hf
      unfold w0ArrSPc w0ArrLPc
      omega)]
  refine ⟨K0, by omega, by omega, ⟨c0, hc0, hc0pc⟩, hsame, ?_⟩
  exact w0_mst_value hp hX hFw hw he hpc (by omega) hmid
    (W0Valid.take_le hv (m := j) (by omega)) hwok
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The arrival that ends the set-up keeps warpgroup 0's trace valid

The arrival at pc 200 restarts the statistics (`w0Fin`). The block in progress before it has only
events at pcs up to 200 (`w0_boundSeen`), so it has read none of the block's words, the vote has
not happened, and the epilogue's words are unread. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- A block with events only at pcs up to 200 has read no word. -/
theorem w0Words_small {seg : List Event} (h : ∀ a ∈ seg, a.pc ≤ 200) :
    (w0Words seg).lo = [] ∧ (w0Words seg).hi = [] ∧ (w0Words seg).mw = .pred false ∧
      (∀ k < 8, (w0Words seg).pw k = (.pred false, .pred false)) ∧
      (w0Words seg).pm = .pred false := by
  have hn : ∀ {α : Type} (f : Event → Option α) (pcs : List Nat), (∀ p ∈ pcs, 200 < p) →
      w0Last f pcs seg = none := by
    intro α f pcs hp
    unfold w0Last
    have : seg.filterMap (fun e => if e.pc ∈ pcs then f e else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      have h1 := h e he
      have : e.pc ∉ pcs := fun hm => by have := hp _ hm; omega
      simp [this]
    rw [this]; rfl
  refine ⟨?_, ?_, ?_, fun k hk => ?_, ?_⟩
  · simp [w0Words, hn _ [280, 283] (by simp)]
  · simp [w0Words, hn _ [278, 285] (by simp)]
  · simp [w0Words, hn _ [289] (by simp)]
  · have : seg.filter (fun e => e.pc = 477 + 5 * k && (w0RdVal e).isSome) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have := h e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h'; omega
    simp [w0Words, hk, w0Peer, this, lastN]
  · simp [w0Words, hn _ [572] (by simp)]

/-- A block with events only at pcs up to 200 has no reading of the epilogue. -/
theorem w0Epi_small {seg : List Event} (h : ∀ a ∈ seg, a.pc ≤ 200) :
    w0EpiPe seg = .pred false ∧ w0EpiO seg = [] := by
  have hn : ∀ {α : Type} (f : Event → Option α) (pcs : List Nat), (∀ p ∈ pcs, 200 < p) →
      w0Last f pcs seg = none := by
    intro α f pcs hp
    unfold w0Last
    have : seg.filterMap (fun e => if e.pc ∈ pcs then f e else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      have h1 := h e he
      have : e.pc ∉ pcs := fun hm => by have := hp _ hm; omega
      simp [this]
    rw [this]; rfl
  exact ⟨by simp [w0EpiPe, hn _ [1157] (by simp)],
    by simp [w0EpiO, hn _ w0OPcs (by simp [w0OPcs])]⟩

/-- **The core of the restart clause**: the arrival at pc 200 after a block whose events are all at
pcs up to 200 keeps a trace valid. -/
theorem w0Core_restart {sc : ℝ} (hsc : 0 < sc) {l : List Event} {e : Event} (hpc : e.pc = 200)
    (hsm : ∀ a ∈ (w0Fin l).2, a.pc ≤ 200) (h : W0Valid sc l) : W0Valid sc (l ++ [e]) := by
  have hsm' : ∀ a ∈ (w0Fin l).2 ++ [e], a.pc ≤ 200 := fun a ha => by
    rcases List.mem_append.mp ha with h1 | h1
    · exact hsm a h1
    · simp only [List.mem_singleton] at h1; rw [h1]; omega
  have hfin : w0Fin (l ++ [e]) = ([], (w0Fin l).2 ++ [e]) := by
    rw [w0Fin_snoc]
    simp [hpc, w0ArrSPc, w0ArrLPc]
  have hscan : (w0Scan (l ++ [e])).2 = (w0Scan l).2 ++ [e] := by
    rw [w0Scan_snoc]
    simp [hpc, w0ArrSPc]
  have hsc' : ∀ a ∈ (w0Scan (l ++ [e])).2, a.pc ≤ 200 := fun a ha => by
    rw [hscan, ← w0Fin_snd] at ha
    exact hsm' a ha
  have hn : W0Now sc (l ++ [e]) := by
    refine ⟨?_, ?_⟩
    · rw [hfin]; intro seg hs; cases hs
    · rw [hfin]
      rintro ⟨a, ha, hp'⟩
      have := hsm' a ha
      omega
  obtain ⟨hlo, hhi, hmw, hpw, hpm⟩ := w0Words_small hsm'
  have hea : W0Early sc (l ++ [e]) := by
    unfold W0Early
    rw [hfin]
    obtain ⟨w', hw'⟩ := w0Ok_canon hsc
    simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, false_or]
    exact ⟨w', hw', Or.inl hlo, Or.inl hhi, Or.inl hmw, fun k hk => Or.inl (hpw k hk),
      Or.inl hpm⟩
  obtain ⟨hpe, heo⟩ := w0Epi_small hsc'
  have hsk : w0SkWord (l ++ [e]) = w0SkWord l := w0SkWord_snoc_quiet (by omega)
  have hraw : w0SkRaw (l ++ [e]) = w0SkRaw l := w0SkRaw_snoc_quiet (by omega)
  have hep : W0EpiOk sc (l ++ [e]) := by
    obtain ⟨h1, -, -, h4⟩ := h.epi
    refine ⟨by rw [hsk]; exact h1, Or.inl hpe, Or.inl heo, by rw [hraw]; exact h4⟩
  exact h.snoc hn hea hep

/-- **The arrival at pc 200 keeps the trace valid** (the event is no undefined behaviour). -/
theorem w0Valid_snoc_restart_hub (hp : Pre P L m)
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) (hw : warp L g < 4)
    (hpc : e.pc = 200) (h : W0Valid P.scale ((X.tr g).take k)) :
    W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he hub (by omega) h
  exact w0Core_restart hp.scalePos hpc (fun a ha => by
    by_cases h1 : 103 ≤ a.pc
    · have := hb a ha h1; omega
    · omega) h

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The input of the rescale vote, off the trace

The vote event of a lane of warpgroup 0 (pc 578) records the lane's predicate: `w0VoteIn` of the
trace before it (`w0_vote_input`): the block in progress's own and peer maxima against the carried
maximum. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem vote_any_input {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {b : Bool} (hc : kernel.code[578]? = some ins)
    (hr : t.regs Regs.reg_vote_0_src0 = some (.pred b))
    (hf : Fires 578 (eventTmpl Assumptions.all L g t ins.op) e o)
    (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ mask result, e = ⟨578, .voteMode .any mask b result⟩ := by
  have hpred : readPred L g t (.reg Regs.reg_vote_0_src0) = .ok b := by
    simp [readPred, readReg, hr, pure, Except.pure]
    rfl
  have htmpl := hf
  have hi := Option.some.inj (hc.symm.trans Shard1.code_vote_0)
  rw [hi] at htmpl
  change Fires 578 (voteModeTmpl L g t .any Regs.reg_vote_0_dst0 Regs.reg_vote_0_src0 false
    (.reg Regs.reg_vote_0_src1)) e o at htmpl
  cases hm : readBits L g t 32 (.reg Regs.reg_vote_0_src1) with
  | error f =>
    simp only [voteModeTmpl, hm] at htmpl
    exact (hu f (congrArg Event.kind htmpl.1)).elim
  | ok bits =>
    by_cases hmem : electMember bits.toNat (PTX.laneOf L g)
    · by_cases hw : maskInWarp L g bits.toNat
      · obtain ⟨r, h, _⟩ := PTX.V5.site_vote_any hc Shard1.code_vote_0 hm hpred hmem hw hf
        exact ⟨_, r, by simpa using h⟩
      · simp only [voteModeTmpl, hm, hpred, hmem, hw, ↓reduceIte] at htmpl
        exact (hu _ (congrArg Event.kind htmpl.1)).elim
    · simp only [voteModeTmpl, hm, hpred, hmem, ↓reduceIte] at htmpl
      exact (hu _ (congrArg Event.kind htmpl.1)).elim

open Wg0 Wg0.Data in
/-- **The input of a vote** (valid rows): a vote event of lane `g` at pc 578 records
`w0VoteIn` of the trace before it. -/
theorem w0_vote_input (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 578)
    (hv : W0Valid P.scale ((X.tr g).take (k + 1))) :
    ∀ q a r, e.kind = .voteMode q (2 ^ 32 - 1) a r → a = w0VoteIn P.scale ((X.tr g).take k) := by
  intro q a r hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hx := w0_scale_rd hp
  have hvk : W0Valid P.scale ((X.tr g).take k) := by
    have := hv.take (j := k)
    rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ := followW hp hX hFw hw he hub hx hvk k le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  obtain ⟨hIW, hOk, hCar, hVote, -⟩ := hI d rfl
  have hsite : d.c.site = .vote := Wg0.site_vote_of_pc (hpc'.symm.trans hpc)
  have hok : d.ok = true := hOk (by rw [hsite]; rfl)
  obtain ⟨hm, hl, hmx, -⟩ := hCar hok (by rw [hsite]; rfl)
  -- the block in progress after the vote has the words of the block before it
  have hetake : (X.tr g).take (k + 1) = (X.tr g).take k ++ [e] := by
    rw [List.take_add_one, show (X.tr g)[k]? = some e from he, Option.toList_some]
  have hfin : w0Fin ((X.tr g).take (k + 1)) = ((w0Fin ((X.tr g).take k)).1,
      (w0Fin ((X.tr g).take k)).2 ++ [e]) := by
    rw [hetake]
    exact w0Fin_ext _ _ (fun e' he' => by
      rw [List.mem_singleton] at he'; rw [he', hpc]; unfold w0ArrSPc w0ArrLPc; omega)
  have hext := w0Words_ext (w0Fin ((X.tr g).take k)).2 [e] (fun e' he' => by
    rw [List.mem_singleton] at he'; rw [he', hpc]; omega)
  have hpmx : (w0Words ((w0Fin ((X.tr g).take k)).2 ++ [e])).pm =
      (w0Words (w0Fin ((X.tr g).take k)).2).pm := by
    simp only [w0Words]
    exact congrArg (·.getD (Value.pred false)) (w0Last_ext _ [572] _ _ (fun e' he' => by
      rw [List.mem_singleton] at he'; rw [he', hpc]; simp))
  have hmem : e ∈ (w0Fin ((X.tr g).take (k + 1))).2 := by
    rw [hfin]; exact List.mem_append_right _ (List.mem_singleton_self e)
  have hnow := (hv.now).2 ⟨e, hmem, hpc⟩
  rw [hfin] at hnow
  obtain ⟨hlo, hhi, hmw, hpw⟩ := hext
  have hw0 : W0Ok P.scale (w0Words (w0Fin ((X.tr g).take k)).2) := by
    refine ⟨hnow.scale, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hhi]; exact hnow.hiLen
    · intro c hc; rw [← hhi]; exact hnow.hi c hc
    · rw [← hlo]; exact hnow.loLen
    · intro c hc; rw [← hlo]; exact hnow.lo c hc
    · rw [← hmw]; exact hnow.mask
    · intro j hj; rw [← hpw j]; exact hnow.peer j hj
    · rw [← hpmx]; exact hnow.pm
  obtain ⟨hbhi, hbmw, hbpw, hbpm⟩ : d.b.hi = (w0Words (w0Fin ((X.tr g).take k)).2).hi ∧
      d.b.mw = (w0Words (w0Fin ((X.tr g).take k)).2).mw ∧
      (∀ j, d.b.pw j = (w0Words (w0Fin ((X.tr g).take k)).2).pw j) ∧
      d.b.pm = (w0Words (w0Fin ((X.tr g).take k)).2).pm := by
    rw [w0Fin_snd]
    exact ⟨hIW.hi, hIW.mw, hIW.pw, hIW.pm⟩
  obtain ⟨-, hsub, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L d) at hF
  have hF' := ((holds_append _ _ _).mp hF).2
  have hdF : dF L d = f_vote (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) d.b.pm := by
    unfold dF
    simp only [hok, ↓reduceIte]
    unfold wF wcls
    rw [hsite]
    rfl
  rw [hdF] at hF'
  have hmem : 109 ∈ (f_vote (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7)
      d.b.pm).map Prod.fst := by
    unfold f_vote
    rw [List.map_append]
    exact List.mem_append_left _ (by simp only [mld_facts1, List.map_cons, List.map_nil]; simp)
  have hreg := Data.holds_of_mem hF' hmem
  rw [w0_vote_pred hw0 hx hbhi hbmw hbpw hbpm hm hl hmx] at hreg
  change kernel.code[d.c.site.pc]? = _ at hcode
  rw [hsite] at hcode
  have hf' : Fires 578 (eventTmpl Assumptions.all L g t ins.op) e o := by
    rwa [← hpc', hpc] at hf
  obtain ⟨m', r', hev⟩ := vote_any_input hcode hreg hf' hub
  obtain ⟨pc', kd⟩ := e
  simp only [Event.mk.injEq] at hev hk
  rw [hev.2] at hk
  simp only [Kind.voteMode.injEq] at hk
  rw [← hk.2.2.1]
  simp [w0VoteIn, w0VoteArg]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The arm of the score loads is the lane's half

The two score loads of a lane of warpgroup 0 are at pcs 278 and 280 (the arm of warps 0 and 1) or
at 283 and 285 (the arm of warps 2 and 3): the control machine takes the arm `scmpi .gt .s w 1` at
the fence before them (`w0_sld_arm`), and the second load follows the first. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

private theorem succOk_sld0 {c c' : Control.D} (h : succOk c c' = true) {a : Bool}
    (hs : c'.site = .sld a 0) : c.site = .tcfa := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))

private theorem succOk_sld1 {c c' : Control.D} (h : succOk c c' = true) {a : Bool}
    (hs : c'.site = .sld a 1) : c.site = .sld a 0 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  all_goals (try (rename_i k'; fin_cases k' <;> simp at h ⊢))
  all_goals (try (exact h.symm))

private theorem arm_eq (hw : warp L g < 4) :
    scmpi .gt .s (warpW L g) 1 = decide (2 ≤ warp L g) := by
  have h : warpOf L g = warp L g := rfl
  obtain ⟨a0, a1, a2, a3⟩ := pair_test
  simp only [warpW, h]
  rcases (by omega : warp L g = 0 ∨ warp L g = 1 ∨ warp L g = 2 ∨ warp L g = 3) with h | h | h | h
  <;> rw [h] <;> simp [a0, a1, a2, a3]

private theorem arrS_not' {c c' : Control.D} {f : Event} {a : Bool} {k : Fin 2}
    (h : Control.succ P L g (warpW L g) c f = some (some c')) (hc : c.site = .arrS)
    (hs : c'.site = .sld a k) : False := by
  simp only [Control.succ, hc] at h
  split at h <;> cases h <;> simp_all

end Wg0

open Wg0 Wg0.Data in
/-- **The first score load's pc is the lane's arm**: pc 283 for the warps 2 and 3, 278 for the
others. -/
theorem w0_sld_fst (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 278 ∨ e.pc = 283)
    (hv0 : W0Valid P.scale ((X.tr g).take j)) :
    (e.pc = 283 ↔ 2 ≤ warp L g) := by
  cases j with
  | zero => exact (w0_not_first hp hX hFw he hub (by omega)).elim
  | succ j =>
    have hsite : ∃ a : Bool, (∀ s' : Site, s'.pc = e.pc → s' = .sld a 0) ∧
        (e.pc = 283 ↔ a = true) := by
      rcases hpc with h | h
      · exact ⟨false, fun s' hs => by
          rcases site_sld_of_pc s' (by omega) with h' | h' | h' | h' <;> subst h' <;>
            simp_all [Site.pc], by simp [h]⟩
      · exact ⟨true, fun s' hs => by
          rcases site_sld_of_pc s' (by omega) with h' | h' | h' | h' <;> subst h' <;>
            simp_all [Site.pc], by simp [h]⟩
    obtain ⟨a, hs', hiff⟩ := hsite
    obtain ⟨f, c, d, hf, hcpc, hs, hsucc, hc⟩ := w0_step_into_hub hp hX hFw hw he hub (by omega)
      hv0 hs' (by cases a <;> rfl)
    rcases hc with hc | hc
    · exact (arrS_not' hsucc hc (by rw [hs])).elim
    · have hcs := succOk_sld0 hc (a := a) hs
      simp only [Control.succ, hcs] at hsucc
      have h2 := congrArg Control.D.site (Option.some.inj (Option.some.inj hsucc))
      simp only [hs] at h2
      have h3 : a = scmpi .gt .s (warpW L g) 1 := by
        have := Wg0.Site.sld.inj h2
        exact this.1.symm
      rw [hiff, h3, arm_eq hw]
      simp

open Wg0 Wg0.Data in
/-- **The score loads' pcs are the lane's arm**: the loads at pcs 283 and 285 are the warps 2 and
3's, those at 278 and 280 the others'. -/
theorem w0_sld_arm (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hub : ∀ u, e.kind ≠ .ub u)
    (hpc : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285)
    (hv0 : W0Valid P.scale ((X.tr g).take j)) :
    ((e.pc = 283 ∨ e.pc = 285) ↔ 2 ≤ warp L g) := by
  rcases hpc with h | h | h | h
  · have := w0_sld_fst hp hX hFw hw he hub (Or.inl h) hv0
    omega
  · cases j with
    | zero => exact (w0_not_first hp hX hFw he hub (by omega)).elim
    | succ j =>
      obtain ⟨f, c, d, hf, hcpc, hs, hsucc, hc⟩ := w0_step_into_hub hp hX hFw hw he hub (by omega)
        hv0 (s := .sld false 1) (fun s' hs' => by
          rcases site_sld_of_pc s' (by omega) with h' | h' | h' | h' <;> subst h' <;>
            simp_all [Site.pc]) rfl
      rcases hc with hc | hc
      · exact (arrS_not' hsucc hc (by rw [hs])).elim
      · have hcs := succOk_sld1 hc (a := false) hs
        have hfpc : f.pc = 278 := by rw [← hcpc, hcs]; rfl
        have := w0_sld_fst hp hX hFw hw hf
          (NoUbBefore.ne (noUbBefore_of_get hX he) (Nat.lt_succ_self _) hf) (Or.inl hfpc)
          (W0Valid.take_le hv0 (by omega))
        omega
  · have := w0_sld_fst hp hX hFw hw he hub (Or.inr h) hv0
    omega
  · cases j with
    | zero => exact (w0_not_first hp hX hFw he hub (by omega)).elim
    | succ j =>
      obtain ⟨f, c, d, hf, hcpc, hs, hsucc, hc⟩ := w0_step_into_hub hp hX hFw hw he hub (by omega)
        hv0 (s := .sld true 1) (fun s' hs' => by
          rcases site_sld_of_pc s' (by omega) with h' | h' | h' | h' <;> subst h' <;>
            simp_all [Site.pc]) rfl
      rcases hc with hc | hc
      · exact (arrS_not' hsucc hc (by rw [hs])).elim
      · have hcs := succOk_sld1 hc (a := true) hs
        have hfpc : f.pc = 283 := by rw [← hcpc, hcs]; rfl
        have := w0_sld_fst hp hX hFw hw hf
          (NoUbBefore.ne (noUbBefore_of_get hX he) (Nat.lt_succ_self _) hf) (Or.inr hfpc)
          (W0Valid.take_le hv0 (by omega))
        omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The two peer reads of a block

The reads at the peer pc `477 + 5 k0` of a block of a lane of warpgroup 0 are the entries of the
block's `w0Pf`; the last two of the even-truncated list (`w0Peer`) are the trace's events with an
even and an odd number of such reads before them, that is the elements 0 and 1 of the lane's slot
(`w0_pld_el`), and they carry the ring counts and the pair-barrier counts of the block
(`pex_cnt`). A block whose pair is valid has at least two reads. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {l : List Event}

/-- A read that reads as a pair has that pair as its first element. -/
theorem w0A0_of_rdVal {e : Event} {x y : Value} (h : w0RdVal e = some (.pair x y)) :
    w0A0 e = .pair x y := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [w0RdVal, w0A0] at h ⊢
  rename_i a bs
  cases hr : rebuild 3 bs with
  | error f => simp [hr, Except.toOption] at h
  | ok v => simp [hr] at h ⊢; exact h

/-- The default pair is not a valid peer pair. -/
theorem not_peerOk_default : ¬ W0PeerOk (.pred false, .pred false) := by
  intro h
  obtain ⟨h1, -⟩ := h
  obtain ⟨x, hx⟩ := h1
  simp only [splitValue, valFloat] at hx
  rw [bitsAsFloat_eq (by intro f h; cases h)] at hx
  simp [Value.bitPattern] at hx

/-- **The last two entries of an even-truncated list** of at least two entries. -/
private theorem w0PeerOf_entries {F : List Event} (h : 2 ≤ F.length) :
    ∃ x y, F[2 * (F.length / 2) - 2]? = some x ∧ F[2 * (F.length / 2) - 1]? = some y ∧
      Wg0.Data.w0PeerOf F = (w0A0 x, (w0RdVal y).getD (.pred false)) := by
  have hm : 2 ≤ 2 * (F.length / 2) := by omega
  have hl : (F.take (2 * (F.length / 2))).length = 2 * (F.length / 2) := by
    simp only [List.length_take]; omega
  have hd : ((F.take (2 * (F.length / 2))).drop (2 * (F.length / 2) - 2)).length = 2 := by
    simp only [List.length_drop, hl]; omega
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hd
  have h0 : F[2 * (F.length / 2) - 2]? = some x := by
    have := congrArg (fun l => l[0]?) hxy
    simp only [List.getElem?_drop, List.getElem?_cons_zero] at this
    rw [List.getElem?_take_of_lt (by omega)] at this
    rw [show 2 * (F.length / 2) - 2 + 0 = 2 * (F.length / 2) - 2 by omega] at this
    exact this
  have h1 : F[2 * (F.length / 2) - 1]? = some y := by
    have := congrArg (fun l => l[1]?) hxy
    simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at this
    rw [List.getElem?_take_of_lt (by omega)] at this
    rw [show 2 * (F.length / 2) - 2 + 1 = 2 * (F.length / 2) - 1 by omega] at this
    exact this
  refine ⟨x, y, h0, h1, ?_⟩
  unfold Wg0.Data.w0PeerOf
  have : lastN 2 (F.take (2 * (F.length / 2))) = [x, y] := by
    unfold lastN
    rw [hl]
    exact hxy
  rw [this]


/-- A block whose peer pair `k0` is valid has at least two peer reads. -/
theorem w0_peer_len {K0 k0 : Nat} (hk0 : k0 < 8)
    (hOk : W0PeerOk ((w0Words (w0Fin (l.take K0)).2).pw k0)) :
    2 ≤ ((w0Scan (l.take K0)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length := by
  by_contra hlt
  have hlt : ¬ 2 ≤ (Wg0.Data.w0Pf (w0Scan (l.take K0)).2 k0).length := hlt
  set F := Wg0.Data.w0Pf (w0Scan (l.take K0)).2 k0 with hF
  have hd : Wg0.Data.w0PeerOf F = (.pred false, .pred false) := by
    unfold Wg0.Data.w0PeerOf
    have : 2 * (F.length / 2) = 0 := by omega
    rw [this]
    simp [lastN]
  apply not_peerOk_default
  have : (w0Words (w0Fin (l.take K0)).2).pw k0 = w0Peer (w0Fin (l.take K0)).2 k0 := by
    simp [w0Words, hk0]
  have hpe : w0Peer (w0Fin (l.take K0)).2 k0 =
      Wg0.Data.w0PeerOf (Wg0.Data.w0Pf (w0Scan (l.take K0)).2 k0) := by
    rw [w0Fin_snd]; rfl
  rw [this, hpe, ← hF, hd] at hOk
  exact hOk

/-- **The two peer reads of a block** (valid rows): a block of the prefix `K0` whose peer pair
`k0` is valid has two reads at the pc `477 + 5 k0`, of its block, the elements 0 and 1 of the
lane's slot, and its peer pair is the first's value and the second's. -/
theorem w0_peer_events (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : MbarRow.warp L g < 4) {N : Nat}
    (hv : W0Valid P.scale ((X.tr g).take N)) {K0 k0 : Nat} (hk0 : k0 < 8) (hN : K0 ≤ N + 1)
    (hn2 : 2 ≤ ((w0Scan ((X.tr g).take K0)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length)
    (hal : LaneUbFree X g K0) :
    ∃ j0 j1 x y a0 b0 a1 b1, j0 < K0 ∧ j1 < K0 ∧ X.get (g, j0) = some x ∧
      X.get (g, j1) = some y ∧ w0Closed ((X.tr g).take j0) = w0Closed ((X.tr g).take K0) ∧
      w0Closed ((X.tr g).take j1) = w0Closed ((X.tr g).take K0) ∧
      x.kind = .rd a0 b0 ∧ y.kind = .rd a1 b1 ∧ x.pc = 477 + 5 * k0 ∧ y.pc = 477 + 5 * k0 ∧
      MemRow.WsAcc L (g / L.block) (204800 + 4096 * (tidOf L g / 32) + 16 * (tidOf L g % 32) +
        512 * k0 + 8 * 0) 8 a0 ∧
      MemRow.WsAcc L (g / L.block) (204800 + 4096 * (tidOf L g / 32) + 16 * (tidOf L g % 32) +
        512 * k0 + 8 * 1) 8 a1 ∧
      w0Peer (w0Fin ((X.tr g).take K0)).2 k0 = (w0A0 x, (w0RdVal y).getD (.pred false)) := by
  have hpe : w0Peer (w0Fin ((X.tr g).take K0)).2 k0 =
      Wg0.Data.w0PeerOf (Wg0.Data.w0Pf (w0Scan ((X.tr g).take K0)).2 k0) := by
    rw [w0Fin_snd]; rfl
  set F := Wg0.Data.w0Pf (w0Scan ((X.tr g).take K0)).2 k0 with hF
  have hn2' : 2 ≤ F.length := hn2
  obtain ⟨x, y, hx, hy, hpo⟩ := w0PeerOf_entries hn2'
  have hi1 : 2 * (F.length / 2) - 1 = (2 * (F.length / 2) - 2) + 1 := by omega
  rw [hi1] at hy
  have hev : ∀ i z, F[i]? = some z → i % 2 = 0 ∨ i % 2 = 1 → ∃ j a bs, j < K0 ∧
      X.get (g, j) = some z ∧ w0Closed ((X.tr g).take j) = w0Closed ((X.tr g).take K0) ∧
      z.kind = .rd a bs ∧ z.pc = 477 + 5 * k0 ∧
      MemRow.WsAcc L (g / L.block) (204800 + 4096 * (tidOf L g / 32) + 16 * (tidOf L g % 32) +
        512 * k0 + 8 * (i % 2)) 8 a := by
    intro i z hz _
    obtain ⟨j, hj, hget, hcl, hlen⟩ := w0Pf_nth X g k0 K0 i z hz
    have hmz : z ∈ F := List.mem_of_getElem? hz
    simp only [hF, Wg0.Data.w0Pf, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmz
    obtain ⟨-, hpcz, hsome⟩ := hmz
    obtain ⟨a, bs, el, hk, hel, hws, hpar⟩ := w0_pld_el hp hX hFw hw
      (Wg0.W0Valid.take_le hv (by omega)) hk0 hget (hal.ne hj hget) hpcz
    rw [w0Fin_snd, hlen] at hpar
    rw [← hpar] at hws
    exact ⟨j, a, bs, hj, hget, hcl, hk, hpcz, hws⟩
  obtain ⟨j0, a0, b0, hj0, hg0, hc0, hk0', hp0, hw0⟩ := hev _ x hx (by omega)
  obtain ⟨j1, a1, b1, hj1, hg1, hc1, hk1', hp1, hw1⟩ := hev _ y hy (by omega)
  refine ⟨j0, j1, x, y, a0, b0, a1, b1, hj0, hj1, hg0, hg1, hc0, hc1, hk0', hk1', hp0, hp1,
    ?_, ?_, ?_⟩
  · have : (2 * (F.length / 2) - 2) % 2 = 0 := by omega
    rw [this] at hw0
    exact hw0
  · have : (2 * (F.length / 2) - 2 + 1) % 2 = 1 := by omega
    rw [this] at hw1
    exact hw1
  · rw [hpe, hpo]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's mbarrier row

`mbarRow_wg0`: an event of a lane of warps 0–3 at a pc of warpgroup 0's code that names an
mbarrier is fired from a warpgroup-0 state (`wg0_at`, `Common/Where.lean`) at one of the six
mbarrier sites (any other site names none, `evK_noMbarOf`), on the site's object
(`Wg0/Objs.lean`). The reference invariant's counts are the lane's prefix counts of successful
polls and arrivals (`wg0_okPolls`, `wg0_arrivals`, `Common/Wg0Lane.lean`): in block `r` each ring
family's count is `r` (`polls4`, `polls2`, `arrs4`, `arrs2`), so the slots and parities of the
state's words (`LoopOk`) are those of `Wg0Use`; in the epilogue the QK count is the number of
blocks `R` and the SV slot and parity are the last block's (`EpiOk`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MbarRow.Wg0`**: every event of a lane of warps 0–3 at a pc of warpgroup 0's code that
names an mbarrier is one of `Wg0Use`. -/
theorem mbarRow_wg0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Wg0 P L X := by
  intro g k e l _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  obtain ⟨hw, hr⟩ := hat
  obtain ⟨d, hR, hev, -⟩ := wg0_at hp hX hFw he hub hr
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  clear hR
  have hP := wg0_okPolls hp hX hFw hw k
  have hA := wg0_arrivals hp hX hFw hw k
  obtain ⟨hpc, hk⟩ := hev
  cases hs : d.site.mb
  · exact absurd hm (Wg0.evK_noMbarOf hs hub hk)
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub hs ⊢
  subst hpc
  clear he hr
  cases site <;> simp only [Wg0.Site.mb, Bool.false_eq_true] at hs <;>
    simp only [Wg0.EvK, Wg0.ArrEv, Wg0.PollEv] at hk <;>
    simp only [Wg0.RefCore, Wg0.RefAt, Wg0.Site.reg, Wg0.Site.idx, Wg0.Control.D.words] at hc
  case arrL =>
    rcases hk with hk | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      exact .lastStore rfl (hm.trans (Wg0.arr_loc hp)) (by rw [hm]; rfl)
    · exact absurd hk (hub f)
  case wv =>
    obtain ⟨r, ⟨-, -, -, -, -, hvs, hpv, -⟩, hn, -⟩ := hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      simp only at hvs hpv hn
      subst hvs hpv
      have h4 : polls4 L g .coordReady ((X.tr g).take k) = r := by
        unfold polls4
        rw [hP, hP, hP, hP, hn, hn, hn, hn, Wg0.acq_ready hp _ _ 0, Wg0.acq_ready hp _ _ 1,
          Wg0.acq_ready hp _ _ 2, Wg0.acq_ready hp _ _ 3]
        simp [Wg0.use, Wg0.ind, ringUses]
        omega
      have hl' : l = loc L g (.coordReady (slot4 r)) := hm.trans (Wg0.vReady_loc hp (slot4 r))
      have h1 : okPolls l ((X.tr g).take k) = r / 4 := by
        rw [hP, hn, hl', Wg0.acq_ready hp]
        simp [Wg0.use, Wg0.ind, ringUses, slot4]
        omega
      refine .coordReady rfl (by rw [h4]; exact hl') ⟨ok, ?_⟩
      rw [h1, ← hm, Wg0.parW_W (Nat.mod_lt _ (by decide))]
    · exact absurd hk (hub f)
  case wq =>
    obtain ⟨r, ⟨-, -, -, -, -, -, -, hsl, hps⟩, hn, -⟩ := hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      simp only at hsl hps hn
      subst hsl hps
      have h2 : polls2 L g .qkDone ((X.tr g).take k) = r := by
        unfold polls2
        rw [hP, hP, hn, hn, Wg0.acq_qk hp _ _ 0, Wg0.acq_qk hp _ _ 1]
        simp [Wg0.use, Wg0.ind, ringUses]
        omega
      have hl' : l = loc L g (.qkDone (slot2 r)) := hm.trans (Wg0.qk_loc hp (slot2 r))
      have h1 : okPolls l ((X.tr g).take k) = r / 2 := by
        rw [hP, hn, hl', Wg0.acq_qk hp]
        simp [Wg0.use, Wg0.ind, ringUses, slot2]
        omega
      refine .qkDone rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [h1, ← hm, Wg0.parW_W (Nat.mod_lt _ (by decide))]
    · exact absurd hk (hub f)
  case arrV =>
    obtain ⟨r, ⟨-, -, -, -, -, hvs, -⟩, -, hn⟩ := hc
    rcases hk with hk | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      simp only at hvs hn
      subst hvs
      have h4 : arrs4 L g .coordFree ((X.tr g).take k) = r := by
        unfold arrs4
        rw [hA, hA, hA, hA, hn, hn, hn, hn, Wg0.arr_free hp _ _ _ 0, Wg0.arr_free hp _ _ _ 1,
          Wg0.arr_free hp _ _ _ 2, Wg0.arr_free hp _ _ _ 3]
        simp [Wg0.use, Wg0.ind, ringUses]
        omega
      refine .coordFree rfl ?_ (by rw [hm]; rfl)
      rw [h4]
      exact hm.trans (Wg0.vFree_loc hp (slot4 r))
    · exact absurd hk (hub f)
  case arrS =>
    obtain ⟨r, ⟨-, -, -, -, -, -, -, hsl, -⟩, -, hn⟩ := hc
    rcases hk with hk | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      simp only at hsl hn
      subst hsl
      have h2 : arrs2 L g .soReady ((X.tr g).take k) = r := by
        unfold arrs2
        rw [hA, hA, hn, hn, Wg0.arr_so hp _ _ _ 0, Wg0.arr_so hp _ _ _ 1]
        simp [ringUses]
        omega
      refine .soReady rfl ?_ (by rw [hm]; rfl)
      rw [h2]
      exact hm.trans (Wg0.so_loc hp (slot2 r))
    · exact absurd hk (hub f)
  case wsv =>
    obtain ⟨⟨hsl, hps⟩, hn, -⟩ := hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      simp only [Nat.reduceEqDiff, ↓reduceIte] at hsl hps hn
      subst hsl hps
      have h2 : polls2 L g .qkDone ((X.tr g).take k) = Wg0.rounds l0 l1 := by
        unfold polls2
        rw [hP, hP, hn, hn, Wg0.acq_qk hp _ _ 0, Wg0.acq_qk hp _ _ 1]
        simp [Wg0.use, Wg0.ind, ringUses]
        omega
      refine .svDone rfl ?_ ⟨ok, ?_⟩
      · rw [h2]
        exact hm.trans (Wg0.sv_loc hp (slot2 _))
      · rw [h2, ← hm, Wg0.parW_W (Nat.mod_lt _ (by decide))]
    · exact absurd hk (hub f)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Where warpgroup 0's barrier 12 is

Barrier 12 (`barrier.sync 12`, pc 1835) is the role's barrier event of ordinal `3 R + 6`, `R` the
CTA's block count (`Wg0.idAt`), so a lane of warps 0–3 counts, by the barrier events of its trace:

* `wg0_ldstBar12`: a load or a store (a rescale site `sld`, `rld`, `old`, `rst`, of ordinal at most
  `3 R + 5`) has no barrier-12 event before it;
* `wg0_deallocBar12`: the deallocation (pc 1840, ordinal `3 R + 7`) has one before it;
* `wg0_exitBar12`: a lane that exits made one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The barrier events of ordinals up to `3 R + 6` hold no barrier 12 below `3 R + 6`. -/
private theorem idCnt_zero {R p B : Nat} (hp : p < 2) (h : B ≤ 3 * R + 6) :
    w0IdCnt R p 12 B = 0 := by
  unfold w0IdCnt
  refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun o ho => ?_)
  have := List.mem_range.mp ho
  unfold Wg0.idAt
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- Barrier 12 is the event of ordinal `3 R + 6`: from ordinal `3 R + 7` one is counted. -/
private theorem idCnt_pos {R p B : Nat} (h : 3 * R + 7 ≤ B) : 1 ≤ w0IdCnt R p 12 B := by
  have h1 := w0IdCnt_mono (R := R) (p := p) (id := 12) (show 3 * R + 6 + 1 ≤ B by omega)
  have h2 := w0IdCnt_succ R p 12 (3 * R + 6)
  have h3 : Wg0.idAt R p (3 * R + 6) = 12 := by simp [Wg0.idAt]
  rw [h3] at h2
  simp only [ite_true] at h2
  omega

/-- A site whose event is a Tensor Memory load or store is a load or store site. -/
private theorem ldst_site {g : Nat} {w : BitVec 64} {d : Wg0.Control.D} {e : Event} {a : Nat}
    {vals : List Value} {sh : TcShape} (h : Wg0.EvK P L g w d e)
    (hk : e.kind = .tc (.ld a vals sh) ∨ e.kind = .tc (.st a vals sh)) :
    (∃ a0 k, d.site = .sld a0 k) ∨ (∃ c, d.site = .rld c) ∨ (∃ c, d.site = .old c) ∨
      ∃ c, d.site = .rst c := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hk with hk | hk <;>
  cases site <;> simp [Wg0.EvK, Wg0.PollEv, Wg0.ArrEv, GWrAt, RdAt, WrAt, GenWrAt, Wg0.NcEv,
    Wg0.TcLdEv, Wg0.TcStEv, hk] at h ⊢

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- The ordinal of a load or store site is at most `3 R + 5`. -/
private theorem ldst_ord {h k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some e) (hat : MbarRow.Wg0At L h e.pc)
    (hk : e.kind = .tc (.ld a vals sh) ∨ e.kind = .tc (.st a vals sh)) :
    w0BarCnt X h k ≤ 3 * blocksOf P L (h / L.block) + 5 := by
  have hub : ∀ f, e.kind ≠ .ub f := fun _ hf => by
    rcases hk with hk | hk <;> rw [hk] at hf <;> cases hf
  obtain ⟨d, hR, ⟨-, hE⟩, -⟩ := wg0_at hp hX hFw he hub ⟨hat.2.1, hat.2.2⟩
  obtain ⟨hC, hL, hB⟩ := hR (wg0_take_noUb hX he)
  have hbar : w0BarCnt X h k = Wg0.barOrd d := hB.2
  rw [hbar]
  have hlt := fun (hs : d.site.reg = .loop) (h2 : 2 ≤ d.site.lens) => barOrd_loop hC hL hs h2
  rcases ldst_site hE hk with ⟨a0, k0, hs⟩ | ⟨c, hs⟩ | ⟨c, hs⟩ | ⟨c, hs⟩
  · obtain ⟨r, hr, ho, -⟩ := hlt (by rw [hs]; rfl) (by rw [hs]; simp [Wg0.Site.lens])
    rw [ho, hs]
    simp only [Wg0.Site.bidx]
    omega
  · obtain ⟨r, hr, ho, -⟩ := hlt (by rw [hs]; rfl) (by rw [hs]; simp [Wg0.Site.lens])
    rw [ho, hs]
    simp only [Wg0.Site.bidx]
    omega
  · have h2 : 2 ≤ d.site.lens := by rw [hs]; simp [Wg0.Site.lens]
    have hR := Wg0.rounds_blocks hL h2
    have := c.isLt
    simp only [Wg0.barOrd, hs, Wg0.Site.reg, Wg0.Site.bidx, hR]
    omega
  · obtain ⟨r, hr, ho, -⟩ := hlt (by rw [hs]; rfl) (by rw [hs]; simp [Wg0.Site.lens])
    rw [ho, hs]
    simp only [Wg0.Site.bidx]
    omega

/-- **A barrier-12 event of warpgroup 0 is the closing barrier** (pc 1835). -/
theorem wg0_bar12_pc {h j pc : Nat} {cnt : Option Nat} {md : BarMode} (hw : MbarRow.warp L h < 4)
    (he : X.get (h, j) = some ⟨pc, .bar 12 cnt md⟩) : pc = 1835 := by
  have hr := w0_barPc hp hX hFw hw he (by omega)
  have hub : ∀ f, (Kind.bar 12 cnt md) ≠ .ub f := fun _ hf => by cases hf
  obtain ⟨d, -, ⟨hpc, hE⟩, -⟩ := wg0_at hp hX hFw he hub hr
  simp only at hpc
  rcases Wg0.evK_bar (d := d) hub hE rfl with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨h1, -⟩
  · simp only [Kind.bar.injEq] at hk
    obtain ⟨h9, -⟩ := hk
    omega
  · simp only [Kind.bar.injEq] at hk
    obtain ⟨h9, -⟩ := hk
    have := Wg0.barW_warp hp (g := h)
    omega
  · omega

/-- **A load or a store of warpgroup 0 has no barrier-12 event before it.** -/
theorem wg0_ldstBar12 {h k : Nat} {e : Event} {a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some e) (hat : MbarRow.Wg0At L h e.pc)
    (hk : e.kind = .tc (.ld a vals sh) ∨ e.kind = .tc (.st a vals sh)) :
    ((X.tr h).take k).countP (Execution.isBarId 12) = 0 := by
  rw [w0_idCnt hp hX hFw hat.1 (by omega) le_rfl k (noUbBefore_of_get hX he)]
  exact idCnt_zero (Nat.mod_lt _ (by omega))
    ((ldst_ord hp hX hFw he hat hk).trans (by omega))

/-- **The deallocation of warpgroup 0 has a barrier-12 event before it.** -/
theorem wg0_deallocBar12 {h k : Nat} {e : Event} {grp : CtaGroup} {dst : Option Loc}
    {act : Tmem.Request} (he : X.get (h, k) = some e) (hat : MbarRow.Wg0At L h e.pc)
    (hk : e.kind = .tc (.resource grp dst act)) :
    1 ≤ ((X.tr h).take k).countP (Execution.isBarId 12) := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  have hub : ∀ f, e.kind ≠ .ub f := fun _ hf => by rw [hk] at hf; cases hf
  obtain ⟨d, hR, hE, -⟩ := wg0_at hp hX hFw he hub ⟨hlo, hhi⟩
  obtain ⟨hC, hL, hB⟩ := hR (wg0_take_noUb hX he)
  have hs := Wg0.tmemOp_site hE (by simp [Tmem.Pair.isTmemOp, hk])
  have hbar : w0BarCnt X h k = Wg0.barOrd d := hB.2
  have h2 : 2 ≤ d.site.lens := by rw [hs]; simp [Wg0.Site.lens]
  have hR := Wg0.rounds_blocks hL h2
  have ho : Wg0.barOrd d = 3 * blocksOf P L (h / L.block) + 7 := by
    simp only [Wg0.barOrd, hs, Wg0.Site.reg, Wg0.Site.bidx, hR]
  rw [w0_idCnt hp hX hFw hw (by omega) le_rfl k (noUbBefore_of_get hX he)]
  exact idCnt_pos (by omega)

/-- **A lane of warps 0–3 that exits made a barrier-12 event.** -/
theorem wg0_exitBar12 {y j pc : Nat} (hw : warp L y < 4)
    (he : X.get (y, j) = some ⟨pc, .exit⟩) :
    1 ≤ (X.tr y).countP (Execution.isBarId 12) := by
  have hy := V5.Frame.lt_of_get hX he
  have hge : 3 * blocksOf P L (y / L.block) + 7 ≤ w0BarCnt X y (X.tr y).length := by
    by_contra hlt
    exact (w0_lagB hp hX hFw hw hy (B := 3 * blocksOf P L (y / L.block) + 6) le_rfl
      (by omega) (LaneUbFree.of_exit hX hy he)).1 j pc he
  have h := w0_idCnt hp hX hFw hw (id := 12) (by omega) le_rfl (X.tr y).length
    (LaneUbFree.of_exit hX hy he)
  rw [List.take_length] at h
  rw [h]
  exact idCnt_pos hge

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # A peer read keeps warpgroup 0's early words valid

A read at the peer pc `477 + 5 k0` changes only the block's peer pair `k0`
(`w0Words_snoc_peer`). The first element of the pair (an even number of such reads before it)
changes no word (`W0Early.snoc_peer_eq`); the second finishes the pair
(`W0Early.snoc_peer_new`), which has to be a valid pair. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {l : List Event} {f : Event}

/-- **The element of a peer load** (`w0_pld_el`), the parity as a count of the block's
reads. -/
theorem w0_peer_el {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}
    (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hw : MbarRow.warp L g < 4) {j k0 : Nat} {e : Event}
    (hv : W0Valid P.scale ((X.tr g).take j)) (hk0 : k0 < 8) (he : X.get (g, j) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 477 + 5 * k0) :
    ∃ a bs el, e.kind = .rd a bs ∧ el < 2 ∧
      MemRow.WsAcc L (g / L.block) (204800 + 4096 * (tidOf L g / 32) + 16 * (tidOf L g % 32) +
        512 * k0 + 8 * el) 8 a ∧
      ((w0Scan ((X.tr g).take j)).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length % 2 = el := by
  obtain ⟨a, bs, el, hk, hel, hws, hpar⟩ := w0_pld_el hp hX hFw hw hv hk0 he hub hpc
  refine ⟨a, bs, el, hk, hel, hws, ?_⟩
  rw [w0Fin_snd] at hpar
  exact hpar

/-- **The words after a peer read**: only the pairs change, and only the pair `k0`. -/
theorem w0Words_snoc_peer {seg : List Event} {k0 : Nat} (hk0 : k0 < 8) (hpc : f.pc = 477 + 5 * k0) :
    w0Words (seg ++ [f]) = { w0Words seg with
      pw := fun k => if k < 8 then w0Peer (seg ++ [f]) k else (.pred false, .pred false) } := by
  have hlo : f.pc ∉ [280, 283] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hpc]; omega
  have hhi : f.pc ∉ [278, 285] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hpc]; omega
  have hmw : f.pc ∉ [289] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hpc]; omega
  have hpm : f.pc ∉ [572] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hpc]; omega
  have hvt : f.pc ∉ [578] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hpc]; omega
  unfold w0Words
  simp only [w0Last_snoc_quiet _ hlo, w0Last_snoc_quiet _ hhi, w0Last_snoc_quiet _ hmw,
    w0Last_snoc_quiet _ hpm, w0Last_snoc_quiet _ hvt]

theorem w0Peer_snoc_ne {seg : List Event} {k k0 : Nat} (hpc : f.pc = 477 + 5 * k0)
    (hk : k ≠ k0) : w0Peer (seg ++ [f]) k = w0Peer seg k := by
  have : f.pc ≠ 477 + 5 * k := by omega
  simp [w0Peer, List.filter_append, this]

/-- The first element of a pair leaves the block's pair unchanged. -/
theorem w0Peer_snoc_first {seg : List Event} {k0 : Nat} (hpc : f.pc = 477 + 5 * k0)
    (hr : (w0RdVal f).isSome) (hev : (seg.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length % 2 = 0) :
    w0Peer (seg ++ [f]) k0 = w0Peer seg k0 := by
  have e1 : ∀ s : List Event, w0Peer s k0 = Wg0.Data.w0PeerOf (Wg0.Data.w0Pf s k0) :=
    fun _ => rfl
  have hev' : (Wg0.Data.w0Pf seg k0).length % 2 = 0 := hev
  rw [e1, e1]
  have : Wg0.Data.w0Pf (seg ++ [f]) k0 = Wg0.Data.w0Pf seg k0 ++ [f] := by
    simp [Wg0.Data.w0Pf, List.filter_append, hpc, hr]
  rw [this]
  exact Wg0.Data.w0PeerOf_even_snoc _ _ hev'

/-- **The second element of a pair finishes a valid pair** from the typing of the two elements'
words: the block's reads at the pc before the new one are odd in number, the last of them `x`. -/
theorem w0Peer_second_ok {seg : List Event} {k0 : Nat} {x : Event} {a0 a1 : Acc}
    {b0 b1 : List (Option Byte)} (hpc : f.pc = 477 + 5 * k0) (hfk : f.kind = .rd a1 b1)
    (hxk : x.kind = .rd a0 b0)
    (hodd : (seg.filter fun e => e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length % 2 = 1)
    (hx : (seg.filter fun e => e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).getLast? = some x)
    (px : ∃ v, rebuild 3 b0 = .ok v ∧ W0Fin (splitValue 64 v).1 ∧ W0Fin (splitValue 64 v).2)
    (pf : ∃ v, rebuild 3 b1 = .ok v ∧ W0Fin (splitValue 64 v).1 ∧ W0Fin (splitValue 64 v).2) :
    W0PeerOk (w0Peer (seg ++ [f]) k0) := by
  obtain ⟨v0, hr0, h01, h02⟩ := px
  obtain ⟨v1, hr1, h11, h12⟩ := pf
  have hr : (w0RdVal f).isSome := by simp [w0RdVal, hfk]
  have e1 : w0Peer (seg ++ [f]) k0 = Wg0.Data.w0PeerOf (Wg0.Data.w0Pf (seg ++ [f]) k0) := rfl
  have hpf : Wg0.Data.w0Pf (seg ++ [f]) k0 = Wg0.Data.w0Pf seg k0 ++ [f] := by
    simp [Wg0.Data.w0Pf, List.filter_append, hpc, hr]
  have e2 := Wg0.Data.w0PeerOf_odd_snoc (Wg0.Data.w0Pf seg k0) f x hodd hx
  rw [e1, hpf, e2]
  have ha0 : w0A0 x = v0 := by
    obtain ⟨pc, kd⟩ := x
    simp only at hxk
    subst hxk
    simp [w0A0, hr0]; rfl
  have hv1 : (w0RdVal f).getD (.pred false) = v1 := by simp [w0RdVal, hfk, hr1]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ha0, hv1] <;> assumption


/-- A block's words with the pair `k0` replaced. -/
@[expose]
def W0Words.setPw (w : W0Words) (k0 : Nat) (p : Value × Value) : W0Words :=
  { w with pw := fun k => if k = k0 then p else w.pw k }

theorem W0Ok.setPw {sc : ℝ} {w : W0Words} (h : W0Ok sc w) {k0 : Nat} {p : Value × Value}
    (hp : W0PeerOk p) : W0Ok sc (w.setPw k0 p) :=
  ⟨h.scale, h.hiLen, h.hi, h.loLen, h.lo, h.mask, fun k hk => by
    by_cases hkk : k = k0
    · simp [W0Words.setPw, hkk, hp]
    · simp [W0Words.setPw, hkk, h.peer k hk], h.pm⟩

/-- **The early words after a peer read**: the block's pair `k0` is unchanged (the first element)
or a valid pair (the second). -/
theorem W0Early.snoc_peer {sc : ℝ} (hsc : 0 < sc) (hc : f.pc ≠ w0ArrSPc ∧ f.pc ≠ w0ArrLPc)
    {k0 : Nat} (hk0 : k0 < 8) (hpc : f.pc = 477 + 5 * k0)
    (hnew : w0Peer ((w0Fin l).2 ++ [f]) k0 = w0Peer (w0Fin l).2 k0 ∨
      W0PeerOk (w0Peer ((w0Fin l).2 ++ [f]) k0)) (h : W0Early sc l) :
    W0Early sc (l ++ [f]) := by
  obtain ⟨w', hw', hlo, hhi, hmw, hpw, hpm⟩ : ∃ w' : W0Words, W0Ok sc w' ∧
      ((w0Words (w0Fin l).2).lo = [] ∨ (w0Words (w0Fin l).2).lo = w'.lo) ∧
      ((w0Words (w0Fin l).2).hi = [] ∨ (w0Words (w0Fin l).2).hi = w'.hi) ∧
      ((w0Words (w0Fin l).2).mw = .pred false ∨ (w0Words (w0Fin l).2).mw = w'.mw) ∧
      (∀ k < 8, (w0Words (w0Fin l).2).pw k = (.pred false, .pred false) ∨
        (w0Words (w0Fin l).2).pw k = w'.pw k) ∧
      ((w0Words (w0Fin l).2).pm = .pred false ∨ (w0Words (w0Fin l).2).pm = w'.pm) := by
    rcases h with h0 | h1
    · obtain ⟨w', hw'⟩ := w0Ok_canon hsc
      obtain ⟨hlo, hhi, hmw, hpw, hpm⟩ := w0Words_nil
      rw [h0]
      exact ⟨w', hw', Or.inl hlo, Or.inl hhi, Or.inl hmw, fun k hk => Or.inl (hpw k hk),
        Or.inl hpm⟩
    · exact h1
  unfold W0Early
  rw [w0Fin_snoc_quiet hc, w0Words_snoc_peer hk0 hpc]
  simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, false_or]
  have hold : ∀ k, k < 8 → k ≠ k0 → w0Peer ((w0Fin l).2 ++ [f]) k = (w0Words (w0Fin l).2).pw k := by
    intro k hk hkk
    simp [w0Words, hk, w0Peer_snoc_ne hpc hkk]
  rcases hnew with hn | hn
  · refine ⟨w', hw', hlo, hhi, hmw, fun k hk => ?_, hpm⟩
    simp only [hk, ite_true]
    by_cases hkk : k = k0
    · subst hkk
      rw [hn]
      simpa [w0Words, hk] using hpw k hk
    · rw [hold k hk hkk]
      exact hpw k hk
  · refine ⟨w'.setPw k0 _, hw'.setPw hn, hlo, hhi, hmw, fun k hk => ?_, hpm⟩
    simp only [hk, ite_true]
    by_cases hkk : k = k0
    · subst hkk
      exact Or.inr (by simp [W0Words.setPw])
    · rw [hold k hk hkk]
      simpa [W0Words.setPw, hkk] using hpw k hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's arrival counts

-- domain: consistent

The count facts the channels take from warpgroup 0, for lane `b < 128` of CTA `c` (thread
`c * L.block + b`), each over the lane's events before its arrival:

* `wg0_coordArr` (`CoordInputs.wg0Arr`, `Protocol/Coord/Observe.lean`): an arrival on
  `coordFree s` (pc 571) follows more successful polls of `coordReady s` than earlier arrivals on
  `coordFree s`;
* `wg0_soArr` (`Protocol/Score/Obj.lean`, the score ring's W1 input): an arrival on `soReady s`
  (pc 1122) follows more successful polls of `qkDone s` than earlier arrivals on `soReady s`;
* `wg0_lastArr` (`Protocol/Close/Obj.lean`, no reuse): an arrival on `lastStoreDone` (pc 200) is
  the lane's first.

Each arrival is fired from a warpgroup-0 state (`wg0_at`) at one of the three arrival sites; the
reference invariant's counts there (`Wg0/Objs.lean`) are the lane's prefix counts
(`wg0_okPolls`, `wg0_arrivals`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The prefix counts as the ledger's. -/
private abbrev pre (X : Execution) (g i : Nat) : Wg0.Cnt → Nat :=
  fun c => ((X.tr g).take i).countP (Wg0.cls c)

/-- **An arrival of a warpgroup-0 lane** is at one of the three arrival sites, with the counts of
its place. -/
private theorem arr_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g i pc : Nat} {l : Loc} {tx c : Nat} {r : Bool} {sc : MbarScope}
    (hw : warp L g < 4) (he : X.get (g, i) = some ⟨pc, .arrive l tx c r sc⟩) :
    (l = loc L g .lastStoreDone ∧ Wg0.Counts (Wg0.objs L g) (pre X g i) false 0 0 none) ∨
      (∃ n, l = loc L g (.coordFree (slot4 n)) ∧
        Wg0.Counts (Wg0.objs L g) (pre X g i) true n 2 none) ∨
      (∃ n, l = loc L g (.soReady (slot2 n)) ∧
        Wg0.Counts (Wg0.objs L g) (pre X g i) true n 3 none) := by
  have hub : ∀ f, Kind.arrive l tx c r sc ≠ .ub f := fun _ h => by cases h
  have hin := wg0_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  simp only [Wg0.inRole, decide_eq_true_eq] at hin
  obtain ⟨d, hR, ⟨hpc, hk⟩, -⟩ := wg0_at hp hX hFw he hub (by simp only; omega)
  obtain ⟨hc, -⟩ := hR (wg0_take_noUb hX he)
  clear hR
  cases hs : d.site.mb
  · exact absurd (by simp only [MbarRow.Names]) (Wg0.evK_noMbarOf hs hub hk (l := l))
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases site <;> simp only [Wg0.Site.mb, Bool.false_eq_true] at hs <;>
    simp only [Wg0.EvK, Wg0.ArrEv, Wg0.PollEv] at hk <;>
    simp only [Wg0.RefCore, Wg0.RefAt, Wg0.Site.reg, Wg0.Site.idx, Wg0.Control.D.words] at hc
  case arrL =>
    rcases hk with hk | ⟨f, hk⟩
    · simp only [Kind.arrive.injEq] at hk
      exact .inl ⟨hk.1.trans (Wg0.arr_loc hp), hc⟩
    · cases hk
  case arrV =>
    obtain ⟨n, ⟨-, -, -, -, -, hvs, -⟩, hn⟩ := hc
    rcases hk with hk | ⟨f, hk⟩
    · simp only [Kind.arrive.injEq] at hk
      simp only at hvs
      subst hvs
      exact .inr (.inl ⟨n, hk.1.trans (Wg0.vFree_loc hp (slot4 n)), hn⟩)
    · cases hk
  case arrS =>
    obtain ⟨n, ⟨-, -, -, -, -, -, -, hsl, -⟩, hn⟩ := hc
    rcases hk with hk | ⟨f, hk⟩
    · simp only [Kind.arrive.injEq] at hk
      simp only at hsl
      subst hsl
      exact .inr (.inr ⟨n, hk.1.trans (Wg0.so_loc hp (slot2 n)), hn⟩)
    · cases hk
  all_goals
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩ <;> cases hk

/-- Lane `b < 128` of CTA `c` is a warpgroup-0 lane of CTA `c`. -/
private theorem lane_facts (hp : Pre P L m) {c b : Nat} (hb : b < 128) :
    warp L (c * L.block + b) < 4 ∧ (c * L.block + b) / L.block = c := by
  simp only [warp, tidOf_x_eq hp, hp.block]
  omega

/-- **`CoordInputs.wg0Arr`**: a warpgroup-0 lane's arrival on `coordFree s` follows more
successful polls of `coordReady s` than its earlier arrivals on `coordFree s`. -/
theorem wg0_coordArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c i pc b : Nat} {s : Fin 4} {sc : MbarScope} (hb : b < 128)
    (he : X.get (c * L.block + b, i) =
      some ⟨pc, .arrive (mbarLoc L c (.coordFree s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.coordFree s)) ((X.tr (c * L.block + b)).take i) <
      okPolls (mbarLoc L c (.coordReady s)) ((X.tr (c * L.block + b)).take i) := by
  obtain ⟨hw, hc⟩ := lane_facts hp (c := c) hb
  have hloc : ∀ f, mbarLoc L c f = loc L (c * L.block + b) f := fun f => by rw [loc, hc]
  rw [hloc, hloc, wg0_arrivals hp hX hFw hw, wg0_okPolls hp hX hFw hw]
  rw [hloc] at he
  rcases arr_place hp hX hFw hw he with ⟨hl, -⟩ | ⟨n, hl, hq, ha⟩ | ⟨n, hl, -⟩
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)
  · obtain rfl : s = slot4 n := MbarFam.coordFree.inj (Wg0.loc_inj.mp hl)
    have h1 := ha (loc L (c * L.block + b) (.coordFree (slot4 n)))
    have h2 := hq (loc L (c * L.block + b) (.coordReady (slot4 n)))
    dsimp only [pre] at h1 h2
    rw [h1, h2, Wg0.arr_free hp, Wg0.acq_ready hp]
    simp [Wg0.use, Wg0.ind, slot4]
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)

/-- **The score ring's W1 input**: a warpgroup-0 lane's arrival on `soReady s` follows more
successful polls of `qkDone s` than its earlier arrivals on `soReady s`. -/
theorem wg0_soArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c i pc b : Nat} {s : Fin 2} {sc : MbarScope} (hb : b < 128)
    (he : X.get (c * L.block + b, i) =
      some ⟨pc, .arrive (mbarLoc L c (.soReady s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.soReady s)) ((X.tr (c * L.block + b)).take i) <
      okPolls (mbarLoc L c (.qkDone s)) ((X.tr (c * L.block + b)).take i) := by
  obtain ⟨hw, hc⟩ := lane_facts hp (c := c) hb
  have hloc : ∀ f, mbarLoc L c f = loc L (c * L.block + b) f := fun f => by rw [loc, hc]
  rw [hloc, hloc, wg0_arrivals hp hX hFw hw, wg0_okPolls hp hX hFw hw]
  rw [hloc] at he
  rcases arr_place hp hX hFw hw he with ⟨hl, -⟩ | ⟨n, hl, -⟩ | ⟨n, hl, hq, ha⟩
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)
  · obtain rfl : s = slot2 n := MbarFam.soReady.inj (Wg0.loc_inj.mp hl)
    have h1 := ha (loc L (c * L.block + b) (.soReady (slot2 n)))
    have h2 := hq (loc L (c * L.block + b) (.qkDone (slot2 n)))
    dsimp only [pre] at h1 h2
    rw [h1, h2, Wg0.arr_so hp, Wg0.acq_qk hp]
    simp [Wg0.use, Wg0.ind, slot2]

/-- **The block of a softmax-ready arrival**: a warpgroup-0 lane's arrival on `soReady s` is
block `n`'s, `s = n % 2`, and its earlier arrivals on both slots are the uses before block `n`. -/
theorem wg0_soArrBlk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c i pc b : Nat} {s : Fin 2} {sc : MbarScope} (hb : b < 128)
    (he : X.get (c * L.block + b, i) =
      some ⟨pc, .arrive (mbarLoc L c (.soReady s)) 0 1 true sc⟩) :
    ∃ n, s = slot2 n ∧ ∀ s' : Fin 2, arrivals (mbarLoc L c (.soReady s'))
      ((X.tr (c * L.block + b)).take i) = ringUses 2 s' n := by
  obtain ⟨hw, hc⟩ := lane_facts hp (c := c) hb
  have hloc : ∀ f, mbarLoc L c f = loc L (c * L.block + b) f := fun f => by rw [loc, hc]
  rw [hloc] at he
  rcases arr_place hp hX hFw hw he with ⟨hl, -⟩ | ⟨n, hl, -⟩ | ⟨n, hl, -, ha⟩
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)
  · obtain rfl : s = slot2 n := MbarFam.soReady.inj (Wg0.loc_inj.mp hl)
    refine ⟨n, rfl, fun s' => ?_⟩
    have h1 := ha (loc L (c * L.block + b) (.soReady s'))
    dsimp only [pre] at h1
    rw [hloc, wg0_arrivals hp hX hFw hw, h1, Wg0.arr_so hp]

/-- **No reuse of the last store's barrier**: a warpgroup-0 lane's arrival on `lastStoreDone` is
its first. -/
theorem wg0_lastArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c i pc b : Nat} {sc : MbarScope} (hb : b < 128)
    (he : X.get (c * L.block + b, i) =
      some ⟨pc, .arrive (mbarLoc L c .lastStoreDone) 0 1 true sc⟩) :
    arrivals (mbarLoc L c .lastStoreDone) ((X.tr (c * L.block + b)).take i) = 0 := by
  obtain ⟨hw, hc⟩ := lane_facts hp (c := c) hb
  have hloc : ∀ f, mbarLoc L c f = loc L (c * L.block + b) f := fun f => by rw [loc, hc]
  rw [hloc, wg0_arrivals hp hX hFw hw]
  rw [hloc] at he
  rcases arr_place hp hX hFw hw he with ⟨-, -, ha⟩ | ⟨n, hl, -⟩ | ⟨n, hl, -⟩
  · have h1 := ha (loc L (c * L.block + b) .lastStoreDone)
    dsimp only [pre] at h1
    rw [h1]
    simp [Wg0.arrCnt, Wg0.use, Wg0.ind, ringUses]
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)
  · exact absurd (Wg0.loc_inj.mp hl) (by simp)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Warpgroup 0's barrier ordinals

-- domain: consistent

`barOrd_wg0` (the field `barOrdWg0` of `Top.Inputs`, `BarInputs.wg0`): two lanes of one warp of
warpgroup 0 whose barrier events have the same number of barrier events before them are at one
pc. A lane of warps 0–3 passes exactly one barrier event of the startup (below pc 103: at least
one, `bar0_before`; at most one, `bar_first`), and every later barrier event is warpgroup 0's
(`wg0_barRole`) on barriers 9 to 12, counted by the role's ledger; so the count before a barrier
event of warpgroup 0 is one plus the state's ordinal (`Wg0.BarOk`). Both lanes are in one CTA and
so have one block count (`blocksOf`), and a barrier site is fixed by its ordinal
(`Wg0.bar_ord_pc`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- A list's barrier events split into those below pc 103 and those of the role. -/
private theorem count_split (l : List Event)
    (h : ∀ f ∈ l, Execution.isBar f = true → f.pc < 103 ∨ Wg0.inRole f = true) :
    l.countP Execution.isBar = l.countP (fun f => Execution.isBar f && decide (f.pc < 103)) +
      l.countP (fun f => Execution.isBar f && Wg0.inRole f) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [List.countP_cons]
    rw [ih fun f hf => h f (List.mem_cons_of_mem _ hf)]
    cases hb : Execution.isBar f
    · simp
    · have hf := h f List.mem_cons_self hb
      simp only [Wg0.inRole, decide_eq_true_eq] at hf
      simp only [Wg0.inRole]
      rcases hf with hlt | ⟨h1, h2⟩
      · simp [hlt, show ¬ 103 ≤ f.pc by omega]
        omega
      · simp [h1, h2, show ¬ f.pc < 103 by omega]
        omega

/-- A role event's barrier indicator is the sum of its indicators on barriers 9 to 12. -/
private theorem ind_bar (f : Event)
    (h : Execution.isBar f = true → Wg0.inRole f = true →
      ∃ i, Wg0.kindOf f = some (.bar i) ∧ (i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12)) :
    (if (Execution.isBar f && Wg0.inRole f) = true then 1 else 0) =
      Wg0.barTot fun c => if Wg0.cls c f = true then 1 else 0 := by
  obtain ⟨pc, kd⟩ := f
  simp only [Wg0.barTot, Wg0.cls]
  by_cases hr : Wg0.inRole ⟨pc, kd⟩ = true
  swap
  · simp [hr]
  cases kd with
  | bar i c md =>
    obtain ⟨i', hk, hi⟩ := h rfl hr
    simp only [Wg0.kindOf, Option.some.injEq, Wg0.Cnt.bar.injEq] at hk
    subst hk
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Execution.isBar, Wg0.kindOf]
  | wait m q ok a sc => cases ok <;> simp [Execution.isBar, Wg0.kindOf]
  | tc t => cases t <;> simp [Execution.isBar, Wg0.kindOf]
  | _ => simp [Execution.isBar, Wg0.kindOf]

/-- The role's barrier events of a list are its ledger's barrier count. -/
private theorem count_role4 (l : List Event)
    (h : ∀ f ∈ l, Execution.isBar f = true → Wg0.inRole f = true →
      ∃ i, Wg0.kindOf f = some (.bar i) ∧ (i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12)) :
    l.countP (fun f => Execution.isBar f && Wg0.inRole f) =
      Wg0.barTot fun c => l.countP (Wg0.cls c) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have h1 := ind_bar f (h f List.mem_cons_self)
    have h2 := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp only [Wg0.barTot, List.countP_cons] at h1 h2 ⊢
    omega

/-- **At most one startup barrier**: a lane's barrier events below pc 103 are at most one. -/
private theorem start_le (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) (k : Nat) :
    ((X.tr g).take k).countP (fun f => Execution.isBar f && decide (f.pc < 103)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.take_add_one, List.countP_append]
    rcases hk : (X.tr g)[k]? with _ | f
    · simpa using ih
    · have hget : X.get (g, k) = some f := hk
      simp only [Option.toList_some, List.countP_singleton]
      by_cases hb : (Execution.isBar f && decide (f.pc < 103)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have h0 := bar_first hp hX hFw hg hget hb.2 hb.1
        have hle : ((X.tr g).take k).countP (fun f => Execution.isBar f && decide (f.pc < 103)) ≤
            ((X.tr g).take k).countP Execution.isBar :=
          List.countP_mono_left fun f _ hf => by simp only [Bool.and_eq_true] at hf; exact hf.1
        simp only [Bool.and_eq_true, decide_eq_true_eq, hb, and_self, ↓reduceIte]
        omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        omega

/-- **The barrier count before a barrier event of warpgroup 0** is one plus the state's
ordinal, at a barrier site of a state with the role's invariants. -/
private theorem bar_count (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (ha : Wg0At L g e.pc) (hb : Execution.isBar e = true) :
    ∃ d : Wg0.Control.D, ∃ n, Wg0.RefCore L g d n ∧ Wg0.LaunchOk P L g d ∧ d.site.isBar = true ∧
      e.pc = d.site.pc ∧ ((X.tr g).take k).countP Execution.isBar = 1 + Wg0.barOrd d := by
  obtain ⟨hw, hr⟩ := ha
  have hub : ∀ f, e.kind ≠ .ub f := by
    obtain ⟨pc, kd⟩ := e
    rintro f hk
    simp only at hk
    subst hk
    simp [Execution.isBar] at hb
  obtain ⟨d, hR, ⟨hpc, hk⟩, -⟩ := wg0_at hp hX hFw he hub hr
  obtain ⟨hc, hL, hz, ht⟩ := hR (wg0_take_noUb hX he)
  have hsb : d.site.isBar = true := Wg0.isBar_of_pc ((Wg0.evK_bar hub hk hb).imp
    (fun h => h.1) fun h => h.imp (fun h => h.1) fun h => h.1)
  refine ⟨d, _, hc, hL, hsb, hpc, ?_⟩
  have hrole : ∀ f ∈ (X.tr g).take k, Execution.isBar f = true →
      f.pc < 103 ∨ Wg0.inRole f = true := fun f hf hbf => by
    obtain ⟨j, hj⟩ := get_of_mem_take hf
    exact wg0_barRole hp hX hFw hw hj hbf
  -- the role's barrier events are on barriers 9 to 12
  have hids : ∀ f ∈ (X.tr g).take k, Execution.isBar f = true → Wg0.inRole f = true →
      ∃ i, Wg0.kindOf f = some (.bar i) ∧ (i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) := by
    intro f hf hbf hrf
    obtain ⟨pc, kd⟩ := f
    cases kd <;> simp only [Execution.isBar, Bool.false_eq_true] at hbf
    rename_i i c md
    refine ⟨i, rfl, ?_⟩
    by_contra hi
    have h0 := hz i (by omega) (by omega) (by omega) (by omega)
    simp only at h0
    have hpos : 0 < ((X.tr g).take k).countP (Wg0.cls (.bar i)) :=
      List.countP_pos_iff.mpr ⟨_, hf, by simp [Wg0.cls, hrf, Wg0.kindOf]⟩
    omega
  -- exactly one startup barrier
  have hst : ((X.tr g).take k).countP (fun f => Execution.isBar f && decide (f.pc < 103)) = 1 := by
    have hle := start_le hp hX hFw (V5.Frame.lt_of_get hX he) k
    have h0 := bar0_before hp hX hFw he hub (by omega)
    have hmono : ((X.tr g).take k).countP isBar0 ≤
        ((X.tr g).take k).countP (fun f => Execution.isBar f && decide (f.pc < 103)) := by
      refine List.countP_mono_left fun f hf hb0 => ?_
      obtain ⟨pc, kd⟩ := f
      cases kd <;> simp only [isBar0, Bool.false_eq_true] at hb0
      rename_i i c md
      have hi : i = 0 := by
        revert hb0
        cases i <;> simp
      subst hi
      rcases hrole _ hf rfl with hlo | hrf
      · simpa [Execution.isBar] using hlo
      · obtain ⟨i, hki, hi⟩ := hids _ hf rfl hrf
        simp only [Wg0.kindOf, Option.some.injEq, Wg0.Cnt.bar.injEq] at hki
        omega
    omega
  rw [count_split _ hrole, hst, count_role4 _ hids, ← ht]

/-- **Lanes of one warp of warpgroup 0 at one barrier ordinal are at one pc**
(`BarInputs.wg0`). -/
theorem barOrd_wg0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g h i j : Nat} {e e' : Event} (hs : SameWarp L g h)
    (he : X.get (g, i) = some e) (he' : X.get (h, j) = some e') (ha : Wg0At L g e.pc)
    (ha' : Wg0At L h e'.pc) (hb : Execution.isBar e = true) (hb' : Execution.isBar e' = true)
    (hc : ((X.tr g).take i).countP Execution.isBar = ((X.tr h).take j).countP Execution.isBar) :
    e.pc = e'.pc := by
  obtain ⟨d, n, hJ, hL, hsb, hpc, hcd⟩ := bar_count hp hX hFw he ha hb
  obtain ⟨d', n', hJ', hL', hsb', hpc', hcd'⟩ := bar_count hp hX hFw he' ha' hb'
  obtain ⟨⟨-, -, hcta⟩, -⟩ := hs
  rw [hpc, hpc']
  exact Wg0.bar_ord_pc hcta hsb hJ hL hsb' hJ' hL' (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # A complete lane of warpgroup 0 below thread 64 makes its LSE store

The lane's barrier 12 (pc 1835) is made (`wg0_exitBar12`); before each event of pcs 1158 to 1839
there is an event at the row-sum read or later (`w0_pc_step`), and the event after the row-sum
read is the store at pc 1178. The descent from the barrier ends at the store. -/

/-! # The events of the epilogue's tail follow the code's chain

The previous event of an event at pcs 1158 to 1839 is at the row-sum read (pc 1157) or later, and
the event after the row-sum read is the LSE store (`w0_pc_step`). Moved out of `Chain.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

/-- The row-sum read goes to the LSE store for a thread index word below 64. -/
private theorem succ_eld_lse {c c' : Control.D} {f : Event}
    (h : Control.succ P L g (warpW L g) c f = some (some c')) (hs : c.site = .eld)
    (hb : scmp .ge .s (Control.r5W L g) (pw 64) = false) : c'.site = .lse := by
  simp only [Control.succ, hs, Control.dataRd] at h
  split at h
  all_goals first | (cases h; simp [Control.afterEld, hb]) | (cases h)

/-- **The event before an event of the epilogue's tail** (pcs 1158 to 1839; the lane's thread
index below 64): the previous event is at the row-sum read or later and not after the event, and
the event after the row-sum read is the LSE store. -/
theorem w0_pc_step_hub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hlow : tidOf L g < 64) {k : Nat} {e' : Event}
    (he' : X.get (g, k) = some e') (hub : ∀ f, e'.kind ≠ .ub f)
    (hv : W0Valid P.scale ((X.tr g).take k)) (hge : 1158 ≤ e'.pc) (hlt : e'.pc < 1840) :
    ∃ j f, k = j + 1 ∧ X.get (g, j) = some f ∧ 1157 ≤ f.pc ∧ f.pc ≤ e'.pc ∧
      (f.pc = 1157 → e'.pc = 1178) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he' hub
  obtain ⟨d0, n0, hσe, -⟩ := wg0_state hJ hi hev hpc ⟨by omega, by omega⟩
  rcases k with _ | j
  · exfalso
    rw [threadState_zero] at hσ
    have h0 := Option.some.inj (Option.some.inj hσ)
    rw [hσe] at h0
    simp [thread, V5.SiteMachine.enter, selectRole, startupEnter, Startup.exitOf] at h0
  obtain ⟨st, hst, hslot, hpre, hI, hPrev, -⟩ :=
    followW hp hX hFw hw he' hub (w0_scale_rd hp) hv (j + 1) le_rfl
  have hpc' := valueThread_event_pc hp hX he' hst hub
  have hcd := control_of_data hst
  rw [hσ] at hcd
  have hσst : σ = eraseThread P L g st := Option.some.inj (Option.some.inj hcd)
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    rw [hσe] at hσst
    simp [eraseThread, V5.SiteMachine.eraseSum] at hσst
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  rcases hPrev d rfl j rfl with ⟨hs, -⟩ | ⟨f, c, hf, hpcf, hsucc, -⟩
  · exfalso
    have : e'.pc = 103 := by
      rw [hpc', show (threadD P L g).pc (.inr ⟨.inl .wg0, d⟩, n) = d.c.site.pc from rfl, hs]
      rfl
    omega
  have hep : e'.pc = d.c.site.pc := hpc'
  refine ⟨j, f, rfl, hf, ?_⟩
  have hs : c.site ≠ .arrS := fun h => by
    rcases Control.succ_arrS hsucc h with hb | hb <;> rw [hb] at hep <;>
      simp [Site.pc] at hep <;> omega
  obtain ⟨h1, h2, h3⟩ := Control.succ_pc_step hsucc hs
  rw [hpcf] at h1 h2 h3
  rw [← hep] at h1 h2 h3
  have h4 : 1157 ≤ f.pc := by
    by_contra hlt'
    rcases h3 (by omega) with h | h <;> omega
  refine ⟨h4, h1, fun h5 => ?_⟩
  have hcs : c.site = .eld := Data.site_pc_1157 (hpcf.trans h5)
  have hb : scmp .ge .s (Control.r5W L g) (pw 64) = false := by
    have e4 : Control.r5W L g = W (tidOf L g % 128) :=
      andi_W_low (k := 7) (tidOf_lt hp g) (by decide)
    have e2 : pw 64 = W 64 := by
      simp only [pw, leNat_eq, pow_zero, Nat.div_one]; rfl
    rw [e4, e2, Nat.mod_eq_of_lt (show tidOf L g < 128 by omega)]
    simp only [scmp, PTX.compare, r32_W (show tidOf L g < 2 ^ 32 by omega),
      r32_W (show 64 < 2 ^ 32 by omega), toSigned, toNat_W (show tidOf L g < 2 ^ 64 by omega),
      toNat_W (show 64 < 2 ^ 64 by omega), decide_eq_false_iff_not]
    split_ifs <;> omega
  have := succ_eld_lse hsucc hcs hb
  rw [hep, this]
  rfl

/-- **The event before an event of the epilogue's tail** (from `¬ HasUb`). -/
theorem w0_pc_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv : W0Trace P X g)
    (hlow : tidOf L g < 64) {k : Nat} {e' : Event} (he' : X.get (g, k) = some e')
    (hge : 1158 ≤ e'.pc) (hlt : e'.pc < 1840) :
    ∃ j f, k = j + 1 ∧ X.get (g, j) = some f ∧ 1157 ≤ f.pc ∧ f.pc ≤ e'.pc ∧
      (f.pc = 1157 → e'.pc = 1178) :=
  w0_pc_step_hub hp hX hFw hw hlow he' (noUb_kind hnu he') (hv.take k) hge hlt

end Wg0

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The descent**: an event at pcs 1158 to 1839 has an event at pc 1178 at or before it. -/
theorem w0_descend (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv : W0Trace P X g)
    (hlow : tidOf L g < 64) :
    ∀ k e, X.get (g, k) = some e → 1158 ≤ e.pc → e.pc < 1840 →
      ∃ i f, i ≤ k ∧ X.get (g, i) = some f ∧ f.pc = 1178 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e he h1 h2
    obtain ⟨j, f, rfl, hf, h3, h4, h5⟩ := Wg0.w0_pc_step hp hX hFw hnu hw hv hlow he h1 h2
    by_cases hc : f.pc = 1157
    · exact ⟨j + 1, e, le_rfl, he, h5 hc⟩
    · obtain ⟨i, f', hi, hf', hpc⟩ := ih j (by omega) f hf (by omega) (by omega)
      exact ⟨i, f', by omega, hf', hpc⟩

/-- **The LSE store exists**: a complete lane of warpgroup 0 with thread index below 64 has an
event `1178` that is a write. -/
theorem w0_lse_exists (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L g < 4) (hv : W0Trace P X g)
    (hlow : tidOf L g < 64) (hC : Complete L X) (hg : g < L.threads) :
    ∃ k a bs, X.get (g, k) = some ⟨1178, .wr a bs⟩ := by
  obtain ⟨pcx, hlast⟩ := (hC.1 g hg).resolve_left (noCanceled hX g)
  rw [List.getLast?_eq_getElem?] at hlast
  have hbar := wg0_exitBar12 hp hX hFw hw (j := (X.tr g).length - 1) hlast
  obtain ⟨b, hb, hbid⟩ := List.countP_pos_iff.mp hbar
  obtain ⟨kb, hkb⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨pcb, kd⟩ := b
  have hkd : ∃ cnt md, kd = .bar 12 cnt md := by
    cases kd <;> simp [Execution.isBarId] at hbid
    rename_i i cnt md
    exact ⟨cnt, md, by rw [hbid]⟩
  obtain ⟨cnt, md, rfl⟩ := hkd
  have hget : X.get (g, kb) = some ⟨pcb, .bar 12 cnt md⟩ := hkb
  have hpcb := wg0_bar12_pc hp hX hFw hw hget
  obtain ⟨i, f, -, hf, hpc⟩ := w0_descend hp hX hFw hnu hw hv hlow kb _ hget
    (by simp only [hpcb]; omega) (by simp only [hpcb]; omega)
  have hub : ∀ fl, f.kind ≠ .ub fl := noUb_kind hnu hf
  obtain ⟨d, -, ⟨hpc', hk⟩, -⟩ := wg0_at hp hX hFw hf hub (by omega)
  have hsite : d.site = .lse := Wg0.Data.site_pc_1178 (hpc.symm.trans hpc').symm
  have hk' := hk
  simp only [Wg0.EvK, hsite, GWrAt] at hk'
  rcases hk' with ⟨a, bs, hkd, -⟩ | ⟨fl, hfl⟩
  · obtain ⟨pcf, kdf⟩ := f
    simp only at hpc hkd
    subst hpc hkd
    exact ⟨i, a, bs, hf⟩
  · exact absurd hfl (hub fl)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # Warpgroup 0's softmax statistics against the reference

The reference side of the value export: what the loop of warpgroup 0 computes, block by block,
from the words its loads read (`Iface/W0Value.lean`: `w0Next`). Against `Result.Run`
(`Lib/Result/RunState.lean`), whose exponent sequence `c` is arbitrary, the code differs in one
point: it is lazy. The maximum `m` (the code's `%r2492`) moves only when the warp's vote sees a
rise above 6 (`vt`), so a block's probabilities `2 ^ (sc s - m')` may exceed one (up to `2 ^ 6`
for the lane's own columns), and `c = m` is the sequence the code uses. With that `c`, the lane's
partial row sum is exactly the `l_step` of `Run`:

`l' = l * 2 ^ (m - m') + Σ_i w_i * 2 ^ (-m')`, with `w_i = 2 ^ (sc s_i)` for a kept column.

**The probabilities a lane stores** (`w0_pstore_value`, valid rows): the data thread machine
(`threadD`) follows the lane on every trace (`followW`: the data machine never stops the control
machine), and with it the invariants of `Wg0/Data`: the words of the block in progress are the
trace's last loads (`InvW`), the carried statistics are those of the finished blocks (`CarryW`), the
chain's flag is set on the loop's sites (`OkInv`) and the block has its vote at the stores
(`VoteInv`). At a probability store the source register holds the bf16 word of two probabilities
(`w0_block`), and the store writes its bytes (`Wg0.weakStore_payload`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

/-- The weight of a column: `2 ^ (sc s)` for a kept column, zero for a dropped one. -/
@[expose]
def w0Weight (sc : ℝ) (s : EReal) : ℝ := if s = ⊥ then 0 else (2 : ℝ) ^ (sc * s.toReal)

theorem w0Prob_eq (sc m : ℝ) (s : EReal) : w0Prob sc m s = w0Weight sc s * (2 : ℝ) ^ (-m) := by
  unfold w0Prob w0Weight
  split_ifs
  · simp
  · rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]


variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

namespace Wg0
open Wg0.Data

private theorem mem_take_get {f : Event} {j : Nat} (h : f ∈ (X.tr g).take j) :
    ∃ j' < j, X.get (g, j') = some f := by
  obtain ⟨i, hi, hf⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at hf
  rw [List.length_take] at hi
  exact ⟨i, by omega, by rw [← hf]; exact List.getElem?_eq_getElem _⟩

/-- The store's instruction: element `q` is a weak shared store of the pack of two probabilities. -/
private def PStoreOk (a : MemAccess) (j : Nat) : Prop :=
  a.rule = some .threadAccess ∧ (∃ sp, a.locSpace? = some sp) ∧ (∃ b w, a.addr.base = .reg b w) ∧
    a.kind = .store ∧ a.sem = .weak ∧
    (∀ q < 4, a.srcs[q]? = some (.reg (1115 + 3 * (4 * j + q)))) ∧ a.elem.width = 32

private theorem pstc {pc j : Nat} {a : MemAccess} (h : kernel.code[pc]? = some ⟨none, .mem a⟩)
    (hk : PStoreOk a j := by
      refine ⟨rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, fun q hq => ?_, rfl⟩
      match q, hq with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl) :
    ∃ a, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧ PStoreOk a j := ⟨a, h, hk⟩

private theorem pstore_code (j : Fin 4) :
    ∃ a, kernel.code[704 + j.val]? = some ⟨none, .mem a⟩ ∧ PStoreOk a j.val := by
  fin_cases j
  exacts [pstc (mla_code% 704), pstc (mla_code% 705), pstc (mla_code% 706), pstc (mla_code% 707)]

end Wg0

open Wg0 Wg0.Data Wg0.Gen in
/-- **The probabilities a lane of warpgroup 0 stores** (valid rows): the store at pc `704 + j`
writes the bf16 word of two probabilities, the word `4 j + q` of the block in progress for some
element `q < 4` of the vector store: `w0PWord` of its columns `2 (4 j + q)` and `2 (4 j + q) + 1`
(`Iface/W0Value.lean`, the lane's words and statistics from its trace before the store). -/
theorem w0_pstore_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) {j : Nat} (hj : j < 4) (hpc : e.pc = 704 + j)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    ∀ a bs, e.kind = .wr a bs → ∃ q < 4, a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 / 2) + 512 * (tidOf L g / 32 % 2) +
        16 * (tidOf L g % 32) + 1024 * j + 4 * q) ∧ bs = (Assumptions.bf16Pair
      (w0PWord P.scale ((X.tr g).take k) (2 * (4 * j + q)))
      (w0PWord P.scale ((X.tr g).take k) (2 * (4 * j + q) + 1))).toBytes := by
  intro a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have hg := V5.Frame.lt_of_get hX he
  have hx := w0_scale_rd hp
  obtain ⟨st, hst, hslot, hpre, hI, -⟩ := followW hp hX hFw hw he hub hx hv k le_rfl
  have hpc' := valueThread_event_pc hp hX he hst hub
  obtain ⟨t, ins, o, hat, hinv, hcode, hf⟩ := valueThread_fired_site hp hX he hst hub
  obtain ⟨q0, n⟩ := st
  rcases hslot with ⟨b, hb⟩ | ⟨d, hd⟩
  · obtain rfl : q0 = .inl b := hb
    have h1 := startup_pc (d := b) (n := n) hinv
    have h2 : e.pc = (thread P L g).pc (.inl b, n) := hpc'
    omega
  obtain rfl : q0 = .inr ⟨.inl .wg0, d⟩ := hd
  obtain ⟨n0, hctl⟩ : ∃ n' : Cls → Nat, threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg0, d.c⟩, n')) := ⟨n, control_of_data hst⟩
  obtain ⟨hIW, hOk, hCar, hVote, -⟩ := hI d rfl
  have hsite : d.c.site = .ost ⟨j, hj⟩ := site_pc_ost hj (hpc'.symm.trans hpc)
  have hok : d.ok = true := hOk (by rw [hsite]; rfl)
  obtain ⟨hm, hl, hmx, -⟩ := hCar hok (by rw [hsite]; rfl)
  obtain ⟨f578, hf578, hp578⟩ := hVote hok (by rw [hsite]; rfl)
  have hw0 := hv.now.2 ⟨f578, hf578, hp578⟩
  have hb : BlkIs d.b (w0Words (w0Fin ((X.tr g).take k)).2) := by
    rw [w0Fin_snd]
    exact ⟨hIW.hi, hIW.mw, hIW.pw, hIW.pm, hIW.vt⟩
  obtain ⟨-, -, hwords, -⟩ := w0_block hw0 hx hb hm hl hmx
  obtain ⟨-, hsub, -, -, hF⟩ := hat
  change Holds t.regs (_ ++ dF L d) at hF
  have hF' := ((holds_append _ _ _).mp hF).2
  have hel : d.c.el < 4 := by
    have h1 : d.c.el < Control.elems d.c.site := hinv
    rw [hsite] at h1
    simpa [Control.elems] using h1
  have hdF : dF L d = f_ost (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) d.b.pm
      d.b.vt := by
    unfold dF
    simp only [hok, ↓reduceIte]
    unfold wF wcls
    rw [hsite]
    rfl
  rw [hdF] at hF'
  unfold f_ost at hF'
  have hF'' := ((holds_append _ _ _).mp hF').1
  obtain ⟨a', hc', hr', ⟨sp, hs'⟩, ⟨b', w', hb'⟩, hk', hsem', hsrc', hw'⟩ :=
    pstore_code ⟨j, hj⟩
  change kernel.code[d.c.site.pc]? = _ at hcode
  rw [hsite, show (Site.ost ⟨j, hj⟩).pc = 704 + j from rfl, hc'] at hcode
  cases hcode
  have hmem : 1115 + 3 * (4 * j + d.c.el) ∈ (pw_facts4 (lookupD (f_join (scX L) d.b.m d.b.l
      d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4)
      (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) d.b.pm d.b.vt))).map Prod.fst := by
    simp only [pw_facts4, List.map_cons, List.map_nil]
    have hall : ∀ j < 4, ∀ q < 4, 1115 + 3 * (4 * j + q) ∈ [1115, 1118, 1121, 1124, 1127, 1130,
        1133, 1136, 1139, 1142, 1145, 1148, 1151, 1154, 1157, 1160, 2955] := by decide
    exact hall j hj _ hel
  have hreg := Data.holds_of_mem hF'' hmem
  have hblk : lookupD (pw_facts4 (lookupD (f_join (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo
      d.b.hi d.b.mw (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6)
      (d.b.pw 7) d.b.pm d.b.vt))) (1115 + 3 * (4 * j + d.c.el)) =
      blkOst (scX L) d.b (1115 + 3 * (4 * j + d.c.el)) := by
    unfold blkOst f_ost
    exact (lk_head_mem hmem).symm
  rw [hblk, hwords (4 * j + d.c.el) (by omega)] at hreg
  have hbytes : (Assumptions.bf16Pair
      (w0Prob P.scale (w0Max P.scale (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1
        (w0Words (w0Fin ((X.tr g).take k)).2)) (w0Score (w0Words (w0Fin ((X.tr g).take k)).2)
        (2 * (4 * j + d.c.el))))
      (w0Prob P.scale (w0Max P.scale (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1
        (w0Words (w0Fin ((X.tr g).take k)).2)) (w0Score (w0Words (w0Fin ((X.tr g).take k)).2)
        (2 * (4 * j + d.c.el) + 1)))).bytes = a'.elem.width / 8 := by
    rw [hw']
    simp [Assumptions.bf16Pair, Value.bytes, FloatFmt.bytes]
  have hbytes_eq := Wg0.weakStore_payload hr' hs' hb' hk' hsem'
    (by rw [hsub]; exact hsrc' _ hel) hbytes hreg hf hk
  subst bs
  obtain ⟨σ, hσ, hJ, hi, hev, hpc0⟩ := ev_at hp hX hFw he hub
  obtain ⟨d1, n1, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc0
    ⟨by omega, by omega⟩
  rw [hσ] at hctl
  simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
    true_and] at hctl
  obtain ⟨rfl, -⟩ := hctl
  obtain ⟨-, a2, bs2, hk2, hsz2, hl2⟩ := Proof.Wg0.ost_acc hp (MemRow.wg0_tid hw) hsite hE.2 hub
  rw [hk] at hk2
  cases hk2
  exact ⟨d.c.el, hel, hsz2, hl2, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from Bar.lean
/-! # Warpgroup 0's named-barrier row

`barRow_wg0`: a barrier event of a lane of warps 0–3 at a pc of warpgroup 0's code is fired from a
warpgroup-0 state (`wg0_at`) whose site is a barrier site (`Wg0.evK_bar`): barrier 9 of 128
threads at the eight `wg0_sync` pcs, the warp pair's barrier `10 + warp % 2` of 64 threads at 475
(`Wg0.barW_warp`), barrier 12 without a count at 1835. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `BarRow.Wg0`**: a barrier event of a lane of warpgroup 0 is one of `Wg0Use`. -/
theorem barRow_wg0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Wg0 P L X := by
  intro g k e _ he hat hb
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [Execution.isBar] at hb
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, ⟨hpc, hk⟩, -⟩ := wg0_at hp hX hFw he hub hr
  unfold BarRow.Wg0Use BarRow.wg0NineSites BarRow.Sync BarRow.Everyone
  rw [hpc, ← Wg0.barW_warp hp]
  exact Wg0.evK_bar hub hk hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Bar1.lean
/-! # The event at pc 475 is the warp pair's barrier

The code's site at pc 475 is the pair barrier (`bar1`), a barrier site, so its event is a barrier
event (`evK_barSite`), and the barrier row gives its id `10 + warp % 2`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem site_bar1 (s : Wg0.Site) (h : s.pc = 475) : s = .bar1 := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The event at pc 475 is a barrier event of the warp pair's barrier.** -/
theorem wg0_bar1_of_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h : Nat} (hwh : MbarRow.warp L h < 4) {j : Nat}
    {e : Event} (he : X.get (h, j) = some e) (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 475) :
    Execution.isBarId (10 + MbarRow.warp L h % 2) e = true := by
  obtain ⟨d, -, ⟨hpc', hk⟩, -⟩ := wg0_at hp hX hFw he hub (by omega)
  have hb : Execution.isBar e = true :=
    Wg0.evK_barSite (by rw [site_bar1 d.site (hpc'.symm.trans hpc)]; rfl) hub hk
  have hat : MbarRow.Wg0At L h e.pc := ⟨hwh, by omega, by omega⟩
  rcases barRow_wg0 hp hX hFw (V5.Frame.lt_of_get hX he) he hat hb with ⟨hm, -⟩ | ⟨-, hs⟩ | ⟨h5, -⟩
  · simp only [BarRow.wg0NineSites, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · obtain ⟨pc, kd⟩ := e
    simp only [BarRow.Sync] at hs
    simp [Execution.isBarId, hs]
  · omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OfPc.lean
/-! # An event at a pc of warpgroup 0's code is a lane of warpgroup 0's

A trace event at a pc in `[103, 1842)` is fired by a thread of warps 0 to 3 (`wg0_at`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The lane of an event at a pc of warpgroup 0's code is in warps 0 to 3.** -/
theorem wg0_warp_of_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hr : 103 ≤ e.pc ∧ e.pc < 1842) : MbarRow.warp L g < 4 := by
  obtain ⟨-, -, -, hw⟩ := wg0_at hp hX hFw he (noUb_kind hnu he) hr
  exact hw

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from VmKind.lean
/-! # The event at the validity read

An event of a lane of warpgroup 0 at pc 289 is a read (`wg0_vmKind`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The validity read's event** is a generic read. -/
theorem wg0_vmKind (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 289) :
    ∃ (a : Acc) (bs : List (Option Byte)), e.kind = .rd a bs := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' (by omega)
  have hs : d.site = .vm := Wg0.site_pc_inj (by rw [show d.site.pc = e.pc from hpc'.symm, hpc]; rfl)
  have hE2 := hE.2
  unfold Wg0.EvK at hE2
  rw [hs] at hE2
  rcases hE2 with ⟨a, bs, hk, -⟩ | ⟨f, hf⟩
  · exact ⟨a, bs, hk⟩
  · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OpcKind.lean
/-! # The events at the accumulator loads' pcs

An event of a lane of warpgroup 0 at a pc of `w0OPcs` is a `32x32b` Tensor Memory load at the
column `64 c` of the chunk `c`: of the rescale arm (pcs 716, 817, 918, 1019) or of the epilogue
(pcs 1201, 1361, 1519, 1676). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem site_opc (s : Wg0.Site) (h : s.pc ∈ w0OPcs) :
    (∃ c, s = .rld c) ∨ ∃ c, s = .old c := by
  revert h
  cases s <;> (try (rename_i x; fin_cases x)) <;> (try (rename_i y; fin_cases y)) <;>
    first | (intro; exact Or.inl ⟨_, rfl⟩) | (intro; exact Or.inr ⟨_, rfl⟩) |
      (intro h; exfalso; revert h; decide)

/-- **An accumulator load's event**: a `32x32b` load at the column `64 c`. -/
theorem wg0_opcKind_hub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc ∈ w0OPcs) :
    ∃ (a : Nat) (vals : List Value) (c : Fin 4), e.kind = .tc (.ld a vals .s32x32b) ∧
      a = 64 * c.val ∧ (e.pc = [716, 817, 918, 1019].getD c.val 0 ∨
        e.pc = [1201, 1361, 1519, 1676].getD c.val 0) := by
  have hr : 103 ≤ e.pc ∧ e.pc < 1842 := by
    simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
    omega
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' hr
  have hE2 := hE.2
  have hsp : d.site.pc = e.pc := hpc'.symm
  have hs := site_opc d.site (by rw [hsp]; exact hpc)
  unfold Wg0.EvK at hE2
  rcases hs with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] at hE2 hsp <;> unfold Wg0.TcLdEv at hE2 <;>
    rcases hE2 with ⟨vs, hv⟩ | ⟨f, hf⟩
  · exact ⟨_, vs, c, hv, rfl, Or.inl (by simpa [Wg0.Site.pc] using hsp.symm)⟩
  · exact absurd hf (hub f)
  · exact ⟨_, vs, c, hv, rfl, Or.inr (by simpa [Wg0.Site.pc] using hsp.symm)⟩
  · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NcPay.lean
/-! # The length loads of warpgroup 0 read words

The `.nc` reads at pcs 168 and 181 return the four bytes of the lane's row of the top-k length
array and of the extra length array (`Pre.paramTopkLen`, `paramExtraTopkLen`: the bytes are the
launch content), so they rebuild to a word. Only the lane's events before the read are assumed
to be no undefined behaviour. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A length load's bytes rebuild to a word** (pcs 168 and 181). -/
theorem wg0_len_word_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} (hal : LaneUbFree X g k) {e : Event}
    (he : X.get (g, k) = some e) (hat : Wg0At L g e.pc) (hpc : e.pc = 168 ∨ e.pc = 181)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs) :
    ∃ v, rebuild 3 bs = .ok v := by
  have hrow := (ctaid_lt hp g).2
  rcases wg0_nc_reads_pre hp hX hFw hal he hat hk with
    ⟨x, hx, h156, hr⟩ | ⟨x, hx, -, hr⟩ | ⟨x, hx, -, hr⟩
  · omega
  · have hm := hp.paramTopkLen
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    exact ⟨_, rebuild_word hX he hr fun j hj => (hmem _ hrow j hj).1⟩
  · have hm := hp.paramExtraTopkLen
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    exact ⟨_, rebuild_word hX he hr fun j hj => (hmem _ hrow j hj).1⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

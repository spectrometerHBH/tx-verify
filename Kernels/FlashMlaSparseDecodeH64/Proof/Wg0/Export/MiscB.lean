-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.W0Value
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.TraceE
public import Lemmas.Flow.ScalarOut
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.W0Epi
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Regions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows.Base
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.BlockTail
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.TraceBase
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.WordsExt
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.PcBound
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.EpiValue
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.UbBefore
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MstFin
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RegTime
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Wg0Pred
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.PSeq
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Pre103
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Mem
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockLib
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.PstSite

public section
-- Merged from EpiPe.lean
/-! # The epilogue's row-sum word

The load at pc 1157 is followed by pcs of at least 1178 (`w0_next_1157`), so the word the block in
progress holds as the peer's row sum (`w0EpiPe`) is the value of that load at any later event of
the epilogue, and the finished blocks are those before the load (`w0_epiPe_fin`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The peer's row-sum word at a later event**: the load at index `kp` (pc 1157), no closing event
before the event at `k`: the block's word `w0EpiPe` is the load's value and the finished blocks are
those at the load. -/
theorem w0_epiPe_fin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) (hv : W0Trace P X g)
    {kp k : Nat} {f : Event} {a : Acc} {bs : List (Option Byte)}
    (hf : X.get (g, kp) = some f) (hpc : f.pc = 1157) (hk : f.kind = .rd a bs) (hkp : kp < k)
    (hKl : k < (X.tr g).length)
    (hfirst : ∀ q, kp < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    w0EpiPe (w0Scan ((X.tr g).take k)).2 = (rebuild 3 bs).toOption.getD (.pred false) ∧
      (w0Fin ((X.tr g).take k)).1 = (w0Fin ((X.tr g).take kp)).1 := by
  obtain ⟨ex, hexpc, hfin, hl⟩ := w0_tail hp hX hFw hw (hv.take _) hf (by omega) (by omega)
    (lo := 1178) (by omega)
    (fun e' he' hu => by
      rcases w0_next_1157 hp hX hFw hw hf hpc he' hu hv with h | h <;> omega)
    hkp hKl hfirst
  refine ⟨?_, hl⟩
  rw [← w0Fin_snd, hfin]
  unfold w0EpiPe
  rw [w0Last_ext _ _ _ _ (fun f hf => by have := hexpc f hf; simp; omega), w0Last_snoc]
  simp [hpc, w0RdVal, hk]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from MstWord.lean
/-! # The words of the exchange stores, for the upper modules

`w0_mst_valueW` and `w0_est_value` of `EpiValue` with its role internals kept behind a private
import. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The word of the exchange store** (valid rows): see `w0_mst_valueW`. -/
theorem w0_mst_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 566)
    (hv : W0Valid P.scale ((X.tr g).take k)) {w : W0Words} (hwok : W0Ok P.scale w)
    (hhi : (w0Words (w0Fin ((X.tr g).take k)).2).hi = w.hi)
    (hmw : (w0Words (w0Fin ((X.tr g).take k)).2).mw = w.mw)
    (hpw : ∀ j, (w0Words (w0Fin ((X.tr g).take k)).2).pw j = w.pw j) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧ SK.ni.Has v := by
  intro a bs hk
  obtain ⟨v, h1, h2, -, h4⟩ := w0_mst_valueW hp hX hFw hw he hpc hv hwok hhi hmw hpw a bs hk
  exact ⟨v, h1, h2, h4⟩

/-- **The word of the row-sum store** (valid rows): see `w0_est_value`. -/
theorem w0_est_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hpc : e.pc = 1155)
    (hv : W0Valid P.scale ((X.tr g).take k)) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧
      Rd v ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1)
        (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 : ℝ) : EReal) :=
  w0_est_value hp hX hFw hw he hpc hv

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PeerWord.lean
/-! # The words a lane of warpgroup 0 exchanges

The store at pc 566 (the lane's scaled row maximum) or at pc 1155 (its carried row sum) writes a
clean scalar word that reads as `w0Loc` of the words of the lane's block that closes after the
store (`hcl`: every store at pc 566 has a closing event after it), resp. as `w0ESum`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

open Wg0 Wg0.Data in
/-- A store of the exchange (pc 566 or 1155) of a lane of warpgroup 0 writes a scalar word. -/
theorem peer_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {h : Nat} (hh : warp L h < 4) (hv : W0Trace P X h)
    (hcl : ∀ j f, X.get (h, j) = some f → f.pc = 566 →
      ∃ K c, j < K ∧ X.get (h, K) = some c ∧ c.pc = 1122)
    {j : Nat} {f : Event} {a' : Acc} {ws : List Byte} (hf : X.get (h, j) = some f)
    (hpc : f.pc = 566 ∨ f.pc = 1155) (hk : f.kind = .wr a' ws) :
    ∃ v : Value, ws = v.toBytes ∧ Scal v ∧ Clean v ∧
      ((f.pc = 566 ∧ ∃ K0 c0, j < K0 ∧ X.get (h, K0) = some c0 ∧ c0.pc = 1122 ∧
        (w0Fin ((X.tr h).take K0)).1 = (w0Fin ((X.tr h).take j)).1 ∧
        Rd v (w0Loc P.scale (w0Words (w0Fin ((X.tr h).take K0)).2))) ∨
      (f.pc = 1155 ∧ Rd v ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr h).take j)).1)
        (w0Carry P.scale (w0Fin ((X.tr h).take j)).1).2 : ℝ) : EReal))) := by
  rcases hpc with hpc | hpc
  · obtain ⟨K, c, hjK, hK, hc⟩ := hcl j f hf hpc
    obtain ⟨K0, hj0, -, ⟨c0, hc0, hc0pc⟩, hsame, hval⟩ :=
      w0_mst_value_fin hp hX hFw hh (hv.take (K + 1)) hf hpc hK (noUb_kind hnu hK) hc hjK
    obtain ⟨v, hv1, hv2, hv3⟩ := hval a' ws hk
    exact ⟨v, hv1, hv2, hv3.1, .inl ⟨hpc, K0, c0, hj0, hc0, hc0pc, hsame, hv3⟩⟩
  · obtain ⟨v, hv1, hv2, hv3⟩ := w0_est_value hp hX hFw hh hf hpc (hv.take j) a' ws hk
    exact ⟨v, hv1, hv2, hv3.1, .inr ⟨hpc, hv3⟩⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PStoreAt.lean
/-! # A P store writes four bytes at its place

A write event of a lane of warpgroup 0 at pc `704 + j` is the lane's P store `(j, el)` for some
`el < 4`: it writes 4 bytes at `4096 (w / 2) + 512 (w % 2) + 16 l + 1024 j + 4 el` of `pExchange`
(`Wg0.ost_acc`, the place of `wg0_pStores`, here for any event of the pc). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A write at pc `704 + j` is a P store at its place.** -/
theorem wg0_ostAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k j : Nat} {a : Acc} {bs : List Byte}
    (hw : warp L g < 4) (hj : j < 4) (he : X.get (g, k) = some ⟨704 + j, .wr a bs⟩) :
    ∃ el < 4, a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 / 2) + 512 * (tidOf L g / 32 % 2) +
        16 * (tidOf L g % 32) + 1024 * j + 4 * el) := by
  have hub : ∀ f, (⟨704 + j, .wr a bs⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc (by simp only; omega)
  have hs : d.site = .ost ⟨j, hj⟩ := Wg0.Data.site_pc_ost hj hpc.symm
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw
  obtain ⟨hel, a', bs', hkind, hsz, hloc⟩ := Wg0.ost_acc hp ht hs hE.2 hub
  simp only [Kind.wr.injEq] at hkind
  obtain ⟨rfl, -⟩ := hkind
  exact ⟨d.el, hel, hsz, hloc⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PmFin.lean
/-! # The partner's maximum a closed block holds

The exchange load at pc 572 of a block is the last event at pc 572 of the block in progress up to
its closing event (the arrival at pc 1122): after it the next event is at pc 578 and the pcs do not
fall (`w0_pc_mono`), so no later event of the block is at pc 572. The block's word `pm`
(`w0Words`) is therefore the value that load read. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

open Wg0 Wg0.Data in
/-- **The word `pm` of a closed block is the value of its exchange load**: the load at index `j`
(pc 572), the event `c0` at `K0 > j` closing the block (no event at pc 1122 between). -/
theorem w0_pm_fin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {j K0 : Nat}
    (hv : W0Valid P.scale ((X.tr g).take K0)) {e c0 : Event} {a : Acc}
    {bs : List (Option Byte)} (he : X.get (g, j) = some e)
    (hpc : e.pc = 572) (hk : e.kind = .rd a bs) (hK : X.get (g, K0) = some c0)
    (hjK : j < K0)
    (hfirst : ∀ q, j < q → q < K0 → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) :
    (w0Words (w0Fin ((X.tr g).take K0)).2).pm = (rebuild 3 bs).toOption.getD (.pred false) := by
  have hKl : K0 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨ex, hexpc, hfin, -⟩ := w0_tail hp hX hFw hw hv he (by omega) (by omega)
    (lo := 578) (by omega) (fun e' he' hu =>
      (w0_next_572 hp hX hFw hw he hpc he' hu (W0Valid.take_le hv (by omega))).ge) hjK hKl
    hfirst
  simp only [w0Words]
  rw [hfin, w0Last_ext _ _ _ _ (fun f hf => by have := hexpc f hf; simp; omega), w0Last_snoc]
  simp [hpc, w0RdVal, hk]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PmRd.lean
/-! # The exchange word of a closed block reads as its extended real

At the closing event of a block the block's words are valid (`W0Valid`), so its exchange word `pm`
reads as the extended real `w0FE pm` (`w0_pm_rd`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

variable {P : Params} {X : Execution} {g : Nat}

/-- **The exchange word of a closed block** reads as `w0FE` of itself. -/
theorem w0_pm_rd {K0 : Nat}
    (hv : W0Valid P.scale ((X.tr g).take (K0 + 1))) {c0 : Event}
    (hK : X.get (g, K0) = some c0) (hc : c0.pc = 1122) :
    Rd (w0Words (w0Fin ((X.tr g).take K0)).2).pm
      (w0FE (w0Words (w0Fin ((X.tr g).take K0)).2).pm) := by
  have hpre : (X.tr g).take (K0 + 1) = (X.tr g).take K0 ++ [c0] := by
    have : (X.tr g)[K0]? = some c0 := hK
    rw [List.take_add_one, this]; rfl
  have hfin : w0Fin ((X.tr g).take K0 ++ [c0]) =
      ((w0Fin ((X.tr g).take K0)).1 ++ [(w0Fin ((X.tr g).take K0)).2], []) := by
    rw [w0Fin_snoc]; simp [hc, w0ArrSPc]
  have hwok : W0Ok P.scale (w0Words (w0Fin ((X.tr g).take K0)).2) := by
    have hvK := hv
    rw [hpre] at hvK
    exact hvK.now.1 _ (by rw [hfin]; simp)
  exact Wg0.Data.w0_rd_pm hwok

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from PstAt.lean
/-! # A peer store writes sixteen bytes at its place

A write event of a lane of warpgroup 0 at pc `403 + 10 k` is the lane's peer store `k`: it writes
16 bytes at `4096 (w ^^^ 2) + 16 l + 512 k` of `pExchange` (`Wg0.pst_loc`, here for any event of
the pc). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An event at pc `403 + 10 k` is a peer store at its place**: a write of the 16 bytes of the
quadrant of the lane's partner warp. -/
theorem wg0_pstAt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k k0 : Nat} {e : Event}
    (hw : MbarRow.warp L g < 4) (hk0 : k0 < 8) (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 403 + 10 * k0) :
    ∃ a bs, e.kind = .wr a bs ∧ MemRow.WsAcc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 ^^^ 2) + 16 * (tidOf L g % 32) + 512 * k0) 16 a := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' (by omega)
  have hs : d.site = .pst ⟨k0, hk0⟩ := site_pc_pst hk0 (by rw [← hpc]; exact hpc'.symm)
  have ht : tidOf L g < 128 := MemRow.wg0_tid hw
  have hE2 := hE.2
  unfold Wg0.EvK at hE2
  rw [hs] at hE2
  rcases hE2 with ⟨a, bs, hk, hl, hz⟩ | ⟨f, hf⟩
  · refine ⟨a, bs, hk, ?_, hz⟩
    rw [hl, Wg0.pst_loc hp ht ⟨k0, hk0⟩]
    simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]
    omega
  · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

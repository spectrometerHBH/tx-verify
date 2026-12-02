-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Contract
public import Core.Tc.TcMmaSafety
public import Core.Tc.TmemStore
public import Lemmas.Protocol.UnitHandoff
public import Lemmas.Hw.Tmem.AccessClass
public import Lemmas.Exec.Order.WarpBarOrdinal
import Lemmas.V5.Frame
import Lemmas.Exec.Order.OrderNotAccess
import Lemmas.Exec.Order.OrderWaits
import Lemmas.Exec.Order.WaitOrderEnables
import Lemmas.Hw.Tcgen05.TcDataCell
import Lemmas.Hw.Tcgen05.TcFence
import Lemmas.Hw.Tcgen05.TcProgramOrder
import Lemmas.Hw.Tcgen05.TmemWriters

public section

/-! # The orders of the Tensor Memory accesses (ERR-TMEM-RACE, ERR-TMEM-READ-SOURCE, ERR-TC-MMA)

The Tensor Memory accesses of the kernel are the MMA lane's QK MMAs (stage `st`'s scores,
`Tm.InS`) and PV MMAs (stage `st`'s output accumulator, `Tm.InO`, reading A from the stage's
probabilities, `Tm.InP`), the softmax lanes' score loads and probability stores, and the correction
lanes' accumulator loads and stores. Their orders come from three hand-offs:

* the S-full objects: an MMA before the `u`-th commit to stage `st`'s S-full object is done before
  every event of a softmax lane of the stage after its `u`-th successful poll (`s_doneBefore`);
* the P-full objects: an event of a producer (softmax or correction lane) with at most `u`
  arrivals before it happens before every MMA after the MMA lane's `u + 1`-th poll
  (`overwrite_gate`, `store_done`, `o_store_done`); the second P-full object publishes the
  probability columns from `112` (`P2Gate`);
* the O-full objects and the rescale route (`ORoute`): every PV MMA before a correction access's
  credit is done before it (`oready`).

The per-thread facts are the bundle `TcThread` (event-level facts of single lanes); the hand-offs
are the bundle `TcHandoffs` (the ring protocol's statements, `Protocol/RingsTmem.lean`). From them:
no two writes of a cell are unordered (`noWrites`), no MMA read is unordered with a write of its
cell (`noReads`), every required read has a source (`noSource`, given the values of the completed
MMAs and the allocation's liveness), and no MMA instruction is unsafe (`noInstruction_of`, given the
values of the completed MMAs). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.V5.Domain PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Tm
open TcMma

noncomputable section

/-- An MMA issue. -/
abbrev MmaEv (X : Execution) (i : EvId) : Prop := Tmem.Access.IsMma X i

/-! ## The per-thread facts -/

/-- A correction load has a PV MMA that writes the cell for its credit. -/
structure TcCorrCoverage (L : Launch) (X : Execution) : Prop where
  /-- A PV MMA of the tile before a correction load's credit writes each cell it loads. -/
  corr_cover : ∀ {h i a j st : Nat} {vals : List Value}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → X.TLd (h, i) a vals .s32x32b →
    j < vals.length → InO st (tcDataCell32 L h a j) →
    ∃ x, MmaEv X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      pPolls L X x.1 st x.2 = pArr L X h st i

/-- **The per-thread Tensor Memory facts that `Iface.ThreadFacts` does not state** (change request
`WP8-tmemorder` in `/tmp/tml_v5_iface_cr.md`): event-level facts of single lanes. -/
structure TcExtra (L : Launch) (X : Execution) : Prop extends TcCorrCoverage L X where
  /-- Every MMA is issued by the MMA warp (warp 12). -/
  mma_role : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → warp L i.1 = 12
  /-- One lane of a CTA issues its MMAs and makes its commits. -/
  tc_one : ∀ {i i' : EvId}, MmaEv X i →
    (MmaEv X i' ∨ ∃ s, X.Commit i' s) →
    i.1 / L.block = i'.1 / L.block → i.1 = i'.1
  /-- Tensor Memory loads and stores are made by softmax and correction lanes. -/
  tc_role : ∀ {g i a : Nat} {vals : List Value} {sh : TcShape},
    (X.TLd (g, i) a vals sh ∨ X.TSt (g, i) a vals sh) → g < L.threads ∧ warp L g < 12
  /-- Tensor Memory loads and stores have the shape `.32x32b`. -/
  tc_shape : ∀ {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape},
    (X.TLd e a vals sh ∨ X.TSt e a vals sh) → sh = .s32x32b
  /-- A softmax load of tile `u` reads its row of its stage's scores, after `u + 1` polls of the
  S-full object and `u` arrivals on the P-full object; a `wait::ld` comes between it and the
  lane's later arrivals on the object. -/
  soft_ld : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warp L h < 8 →
    X.TLd (h, i) a vals .s32x32b →
      (∀ j < vals.length, InS (warp L h / 4) (tcDataCell32 L h a j)) ∧
      (∀ e ev, i < e → X.get (h, e) = some ev →
        arrivesOn (Tm.pFull L (h / L.block) (warp L h / 4)) ev = true →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitLd⟩) ∧
      pArr L X h (warp L h / 4) i + 1 = sPolls L X h (warp L h / 4) i
  /-- A softmax store of tile `u` writes its row of its stage's probabilities, either all below
  or all from column `112`, for the columns below `112` before the tile's arrival on the P-full
  object; every later event of the lane that is not a `tcgen05` event comes after a `wait::st` of
  the tile that follows the store. -/
  soft_st : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → warp L h < 8 →
    X.TSt (h, i) a vals .s32x32b →
      (∀ j < vals.length, InP (warp L h / 4) (tcDataCell32 L h a j)) ∧
      ((∀ j < vals.length, ¬ InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∨
        ∀ j < vals.length, InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∧
      1 ≤ sPolls L X h (warp L h / 4) i ∧
      ((∀ j < vals.length, InPHigh (warp L h / 4) (tcDataCell32 L h a j)) ∨
        pArr L X h (warp L h / 4) i + 1 = sPolls L X h (warp L h / 4) i) ∧
      ∀ e, NonTcAfter X h i e →
      ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
        sPolls L X h (warp L h / 4) w = sPolls L X h (warp L h / 4) i
  /-- A softmax lane's loads of a tile come before its stores of the tile. -/
  soft_ld_st : ∀ {h i i' a a' : Nat} {vals vals' : List Value}, h < L.threads →
    warp L h < 8 → X.TLd (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
    sPolls L X h (warp L h / 4) i = sPolls L X h (warp L h / 4) i' → i < i'
  /-- A softmax lane stores each cell once per tile. -/
  soft_st_one : ∀ {h i i' a a' j j' : Nat} {vals vals' : List Value}, h < L.threads →
    warp L h < 8 → X.TSt (h, i) a vals .s32x32b → X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    sPolls L X h (warp L h / 4) i = sPolls L X h (warp L h / 4) i' → i = i'
  /-- A correction load of credit `q ≥ 1` reads its row of one stage's accumulator; its `wait::ld`
  is the lane's next event, if it has one. -/
  corr_ld : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → X.TLd (h, i) a vals .s32x32b → ∃ st < 2,
      (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧
      (∀ e, NonTcAfter X h i e → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
      1 ≤ pArr L X h st i
  /-- A correction store of credit `q ≥ 1` writes its row of one stage's accumulator; every later
  event of the lane that is not a `tcgen05` event comes after a `wait::st` of the same credit that
  follows the store. -/
  corr_st : ∀ {h i a : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → X.TSt (h, i) a vals .s32x32b → ∃ st < 2,
      (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧ 1 ≤ pArr L X h st i ∧
      ∀ e, NonTcAfter X h i e →
        ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          pArr L X h st w = pArr L X h st i
  /-- A correction load of a cell comes before the store of the cell of the same credit. -/
  corr_ld_st : ∀ {h i i' a a' j j' st : Nat} {vals vals' : List Value}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → X.TLd (h, i) a vals .s32x32b →
    X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    InO st (tcDataCell32 L h a j) → pArr L X h st i = pArr L X h st i' → i < i'
  /-- A correction lane stores each cell once per credit. -/
  corr_st_one : ∀ {h i i' a a' j j' st : Nat} {vals vals' : List Value}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → X.TSt (h, i) a vals .s32x32b →
    X.TSt (h, i') a' vals' .s32x32b →
    j < vals.length → j' < vals'.length → tcDataCell32 L h a j = tcDataCell32 L h a' j' →
    InO st (tcDataCell32 L h a j) → pArr L X h st i = pArr L X h st i' → i = i'
  /-- A QK MMA of the score tile a softmax load reads writes each cell it loads. -/
  soft_cover : ∀ {h i a j : Nat} {vals : List Value}, h < L.threads →
    warp L h < 8 → X.TLd (h, i) a vals .s32x32b → j < vals.length →
    ∃ x, MmaEv X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      sCommits L X x.1 (warp L h / 4) x.2 + 1 = sPolls L X h (warp L h / 4) i
  /-- An accumulating QK MMA follows a QK MMA of its tile writing the cell. -/
  qk_acc : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat},
    st < 2 → X.MmaIssue i d s true mask → X.MmaCell i cell → InS st cell →
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ sCommits L X i.1 st k = sCommits L X i.1 st i.2
  /-- An accumulating PV MMA follows a PV MMA of its tile or the tile before writing the cell. -/
  pv_acc : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat},
    X.MmaIssue i d s true mask → X.MmaCell i cell → InO st cell →
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ pPolls L X i.1 st i.2 ≤ pPolls L X i.1 st k + 1
  /-- A softmax lane stores the probabilities below column `112` of its row before its P-full
  arrival of the tile. -/
  soft_low : ∀ {h e pc tx cnt col : Nat} {rel : Bool} {sc : MbarScope},
    warp L h < 8 → X.get (h, e) = some ⟨pc,
      .arrive (Tm.pFull L (h / L.block) (warp L h / 4)) tx cnt rel sc⟩ →
    InP (warp L h / 4) (tcDataCell32 L h 0 col) →
    ¬ InPHigh (warp L h / 4) (tcDataCell32 L h 0 col) →
    ∃ k a j, ∃ vals : List Value, k < e ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      sPolls L X h (warp L h / 4) k = pArr L X h (warp L h / 4) e + 1
  /-- A softmax lane stores the probabilities from column `112` of its row before its warp barrier
  of the tile. -/
  soft_high : ∀ {h b mask inst col : Nat}, warp L h < 8 →
    X.WarpBar (h, b) mask inst → InP (warp L h / 4) (tcDataCell32 L h 0 col) →
    InPHigh (warp L h / 4) (tcDataCell32 L h 0 col) →
    ∃ k a j, ∃ vals : List Value, k < b ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      sPolls L X h (warp L h / 4) k = warpBars X h b + 1
  /-- A softmax lane has made its warp barrier of a tile when an MMA of its CTA follows the tile's
  poll of the second P-full barrier of its stage. -/
  elected : ∀ {h u : Nat} {f : EvId}, h < L.threads → warp L h < 8 → MmaEv X f →
    f.1 / L.block = h / L.block → u + 1 ≤ p2Polls L X f.1 (warp L h / 4) f.2 →
    ∃ b mask inst, X.WarpBar (h, b) mask inst ∧ warpBars X h b = u

/-- **The per-thread Tensor Memory facts** the orders read (the old `ScoreFacts`, `OAccFacts` and
`SourceFacts`): `TcExtra` and the facts derived from `Iface.ThreadFacts` (`TcThread.of`). -/
structure TcThread (L : Launch) (X : Execution) : Prop extends TcExtra L X where
  /-- The kernel has no `tcgen05.cp`. -/
  no_cp : ∀ e c, ¬ X.CpIssue e c
  /-- The kernel has no `tcgen05.shift`. -/
  no_shift : ∀ e s, ¬ X.ShiftIssue e s
  /-- An MMA is issued by warp 12; its result cells are all in one stage's scores or all in one
  stage's output accumulator, in the issuer's CTA. -/
  mma_cells : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → i.1 < L.threads ∧ warp L i.1 = 12 ∧ ∃ st < 2,
        (∀ cell, X.MmaCell i cell → InS st cell ∧ cell.cta = i.1 / L.block) ∨
          (∀ cell, X.MmaCell i cell → InO st cell ∧ cell.cta = i.1 / L.block)
  /-- MMAs writing one stage's scores, or one stage's accumulator, of one CTA use the same
  accumulator. -/
  mma_acc : ∀ {i i' : EvId} {d d' st : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} {cell cell' : Cell}, X.MmaIssue i d s acc mask →
    X.MmaIssue i' d' s' acc' mask' → X.MmaCell i cell → X.MmaCell i' cell' →
    cell.cta = cell'.cta → st < 2 →
    (InS st cell ∧ InS st cell') ∨ (InO st cell ∧ InO st cell') → SameAccumulator d s d' s'
  /-- A QK MMA of score tile `u` follows the MMA lane's polls of phases `0 … u - 1` of both P-full
  objects. -/
  qk_polls : ∀ {i : EvId} {cell : Cell} {st : Nat}, st < 2 → MmaEv X i → X.MmaCell i cell →
    InS st cell →
    sCommits L X i.1 st i.2 ≤ pPolls L X i.1 st i.2 ∧
      sCommits L X i.1 st i.2 ≤ p2Polls L X i.1 st i.2
  /-- A PV MMA of tile `u` (`pPolls = u + 1`) reads its A operand from Tensor Memory, in its
  stage's probabilities, and when it reads columns `112 …` it follows the poll of phase `u` of the
  second object; it comes after the commit of score tile `u`. -/
  pv_polls : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : Cell} {st : Nat}, X.MmaIssue i d s acc mask → X.MmaCell i cell → InO st cell →
    1 ≤ pPolls L X i.1 st i.2 ∧ sCommits L X i.1 st i.2 ≤ pPolls L X i.1 st i.2 ∧
      s.aTmem.isSome ∧ ∀ index c pos, aCell s index = some (c, pos) →
        InP st c ∧ c.cta = i.1 / L.block ∧
          (InPHigh st c → p2Polls L X i.1 st i.2 = pPolls L X i.1 st i.2)
  /-- The PV MMAs of tile `u` come before the QK MMAs of later score tiles. -/
  pv_qk : ∀ {i i' : EvId} {cell cell' : Cell} {st : Nat}, st < 2 → MmaEv X i →
    MmaEv X i' → i.1 = i'.1 → X.MmaCell i cell → InO st cell → X.MmaCell i' cell' →
    InS st cell' → pPolls L X i.1 st i.2 ≤ sCommits L X i'.1 st i'.2 → i.2 < i'.2
  /-- An MMA's lane masks are zero: each of its result cells is written. -/
  mma_reads : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {row col : Nat} {cell : Cell}, X.MmaIssue i d s acc mask →
    resultCell s d row col = some cell → X.MmaCell i cell
  /-- Every MMA writes a cell. -/
  mma_cell : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
    X.MmaIssue i d s acc mask → ∃ cell, X.MmaCell i cell
  /-- A QK MMA reads its A operand from shared memory. -/
  qk_smem : ∀ {i : EvId} {d st : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : Cell}, st < 2 → X.MmaIssue i d s acc mask → X.MmaCell i cell → InS st cell →
      s.aTmem = none
  /-- A softmax lane's arrival on the P-full object follows one S-full poll more than its earlier
  arrivals. -/
  soft_p : ∀ {h i pc tx cnt : Nat} {rel : Bool} {sc : MbarScope}, warp L h < 8 →
    X.get (h, i) = some ⟨pc, .arrive (Tm.pFull L (h / L.block) (warp L h / 4)) tx cnt rel sc⟩ →
    pArr L X h (warp L h / 4) i + 1 = sPolls L X h (warp L h / 4) i
  /-- Two MMAs of a lane writing one cell write the same cells. -/
  same_write : ∀ {i i' : EvId} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} {cell : Cell}, X.MmaIssue i d s acc mask →
    X.MmaIssue i' d' s' acc' mask' → i.1 = i'.1 → X.MmaCell i cell → X.MmaCell i' cell →
    SameAccumulator d s d' s' ∧ ∀ row col,
      writeCell s d mask row col = writeCell s' d' mask' row col
  /-- A PV MMA's A cells are in the first 128 lanes. -/
  a_lane : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {index pos : Nat} {c : Cell}, X.MmaIssue i d s acc mask → aCell s index = some (c, pos) →
    c.lane < 128

/-! ## The hand-offs -/

/-- The MMA warp of CTA `c`. -/
@[expose] def mmaIn (L : Launch) (c g : Nat) : Prop :=
  g < L.threads ∧ g / L.block = c ∧ warp L g = 12

/-- A producer of stage `st`'s P-full object of CTA `c`: a softmax lane of the stage or a
correction lane. -/
@[expose] def pProd (L : Launch) (c st g : Nat) : Prop :=
  g < L.threads ∧ g / L.block = c ∧
    ((warp L g < 8 ∧ warp L g / 4 = st) ∨ (8 ≤ warp L g ∧ warp L g < 12))

/-- Commits of lane `g` to stage `st`'s O-full object before its event `i`. -/
@[expose] def oCommits (L : Launch) (X : Execution) (g st i : Nat) : Nat :=
  ((X.tr g).take i).countP (commitsTo (Tm.oFull L (g / L.block) st))

/-- **SFull**: a softmax poll of its stage's S-full object with `u` earlier successful polls
observes the notification of the MMA lane's commit to the object with `u` earlier commits. -/
@[expose] def SFullHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ {h j pc p : Nat} {acq : Bool} {sc : MbarScope}, h < L.threads → warp L h < 8 →
    X.get (h, j) = some ⟨pc, .wait (Tm.sFull L (h / L.block) (warp L h / 4)) p true acq sc⟩ →
    ∃ x s rank ws, X.Commit x s ∧ x.1 / L.block = h / L.block ∧
      s.mbar = Tm.sFull L (x.1 / L.block) (warp L h / 4) ∧
      sCommits L X x.1 (warp L h / 4) x.2 = sPolls L X h (warp L h / 4) j ∧
      TcCommit.target s rank = some (Tm.sFull L (h / L.block) (warp L h / 4)) ∧
      rank ∈ X.tcNotified x ∧
      AsyncCopy.WaitObserves X (.async x (.tcNotify rank)) (h, j)
        (Tm.sFull L (h / L.block) (warp L h / 4)) true ws ∧
      ScopesMeet L .cluster x.1 ws h

/-- **PPhase**, the P-full hand-off of every stage of every CTA. -/
@[expose] def PReadyHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ c st, st < 2 → MbarRing.UnitHandoff L X (Tm.pFull L c st) (pProd L c st) (mmaIn L c) 0

/-- **The second P-full gate**: a softmax lane's store of tile `u` to columns `112 …` is followed by
a `wait::st` of the tile that happens before every MMA of its CTA after the poll of phase `u` of the
second object. -/
@[expose] def P2Gate (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a : Nat} {vals : List Value} {f : EvId}, h < L.threads → warp L h < 8 →
    X.TSt (h, i) a vals .s32x32b →
    (∀ j < vals.length, InPHigh (warp L h / 4) (tcDataCell32 L h a j)) →
    MmaEv X f → f.1 / L.block = h / L.block →
    sPolls L X h (warp L h / 4) i ≤ p2Polls L X f.1 (warp L h / 4) f.2 →
      ∃ w pc, i < w ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧ baseCausality L X (h, w) f

/-- **The O-full hand-off**: a correction poll of a stage's O-full object with `u` earlier
successful polls observes the notification of the MMA lane's commit to the object with `u` earlier
commits. -/
@[expose] def OFullHandoff (L : Launch) (X : Execution) : Prop :=
  ∀ {h j pc p st : Nat} {acq : Bool} {sc : MbarScope}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → st < 2 →
    X.get (h, j) = some ⟨pc, .wait (Tm.oFull L (h / L.block) st) p true acq sc⟩ →
    ∃ x s rank ws, X.Commit x s ∧ x.1 / L.block = h / L.block ∧
      s.mbar = Tm.oFull L (x.1 / L.block) st ∧
      oCommits L X x.1 st x.2 = okPolls (Tm.oFull L (h / L.block) st) ((X.tr h).take j) ∧
      TcCommit.target s rank = some (Tm.oFull L (h / L.block) st) ∧
      rank ∈ X.tcNotified x ∧
      AsyncCopy.WaitObserves X (.async x (.tcNotify rank)) (h, j) (Tm.oFull L (h / L.block) st)
        true ws ∧ ScopesMeet L .cluster x.1 ws h

/-- **The routes of a correction access**: a load or store of credit `q ≥ 1` of stage `st` follows
a softmax lane's S-full poll of ordinal `q` in the stage and CTA (rescale, through the statistics
barrier), or an earlier successful poll of the stage's O-full object whose commit follows every PV
MMA of the stage of a tile before `q` (final). -/
@[expose] def ORoute (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a st : Nat} {vals : List Value}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
    (∀ j < vals.length, InO st (tcDataCell32 L h a j)) →
    (∃ g e pc p acq sc, g < L.threads ∧ g / L.block = h / L.block ∧ warp L g < 8 ∧
      warp L g / 4 = st ∧
      X.get (g, e) = some ⟨pc, .wait (Tm.sFull L (g / L.block) st) p true acq sc⟩ ∧
      sPolls L X g st e = pArr L X h st i ∧ baseCausality L X (g, e) (h, i)) ∨
    (∃ j pc p acq sc, j < i ∧
      X.get (h, j) = some ⟨pc, .wait (Tm.oFull L (h / L.block) st) p true acq sc⟩ ∧
      ∀ x, MmaEv X x → (∃ cell, X.MmaCell x cell ∧ InO st cell) →
        x.1 / L.block = h / L.block → pPolls L X x.1 st x.2 ≤ pArr L X h st i →
          oCommits L X x.1 st x.2 ≤ okPolls (Tm.oFull L (h / L.block) st) ((X.tr h).take j))

/-- **The hand-offs the Tensor Memory orders need** (`Protocol/RingsTmem.lean`). -/
structure TcHandoffs (L : Launch) (X : Execution) : Prop where
  s : SFullHandoff L X
  p : PReadyHandoff L X
  p2 : P2Gate L X
  o : OFullHandoff L X
  route : ORoute L X

/-- **TmemLive**: an access completes before every release of an allocation that covers its cell
(the allocation protocol, `Protocol/Tmem.lean`). -/
@[expose] def AccessLive (L : Launch) (X : Execution) : Prop :=
  ∀ {e : EvId} {cell : Cell}, Tmem.Pair.Access L X e cell →
    ∀ cta r, r ∈ X.tmemHistory cta → Tmem.Pair.Covers L X r cell.cta e cell.column →
      ∀ d, Tmem.Pair.ReleaseOf L X r d → TcMma.CompletedBefore L X e d

/-! ## Count and order helpers -/

section
variable {L : Launch} {X : Execution}

theorem takeCnt_mono (p : Event → Bool) (l : List Event) {i j : Nat} (h : i ≤ j) :
    (l.take i).countP p ≤ (l.take j).countP p :=
  (List.take_sublist_take_left h).countP_le

theorem takeCnt_succ {p : Event → Bool} {g i : Nat} {ev : Event} (he : X.get (g, i) = some ev)
    (hp : p ev = true) : ((X.tr g).take (i + 1)).countP p = ((X.tr g).take i).countP p + 1 := by
  have he' : (X.tr g)[i]? = some ev := he
  rw [List.take_add_one, he', Option.toList_some, List.countP_append]
  simp [hp]

/-- Program order from a non-memory event is causality. -/
theorem baseCausality_src {e f : EvId} {ev : Event} (he : X.get e = some ev) (hacc : ev.acc = none)
    (hs : e.1 = f.1) (hlt : e.2 < f.2) (hf : f.2 < (X.tr f.1).length) : baseCausality L X e f :=
  .single (.inl (po_of_source_not_access hs hlt hf (by rw [he]; exact hacc)))

/-- Program order from a tcgen05 event is causality. -/
theorem baseCausality_tc {e f : EvId} {pc : Nat} {k : TcKind} (he : X.get e = some ⟨pc, .tc k⟩)
    (hs : e.1 = f.1) (hlt : e.2 < f.2) (hf : f.2 < (X.tr f.1).length) : baseCausality L X e f :=
  baseCausality_src he rfl hs hlt hf

/-- An MMA's event. -/
theorem mmaEv_get {i : EvId} (h : MmaEv X i) :
    ∃ pc d s acc mask, X.get i = some ⟨pc, .tc (.mma d s acc mask)⟩ := by
  obtain ⟨d, s, acc, mask, pc, hp⟩ := h
  exact ⟨pc, d, s, acc, mask, hp⟩

theorem mmaEv_lt {i : EvId} (h : MmaEv X i) : i.2 < (X.tr i.1).length := by
  obtain ⟨_, _, _, _, _, hp⟩ := mmaEv_get h
  exact len_of_get hp

/-- Program order from an MMA is causality. -/
theorem mmaEv_baseCausality {i f : EvId} (h : MmaEv X i) (hs : i.1 = f.1) (hlt : i.2 < f.2)
    (hf : f.2 < (X.tr f.1).length) : baseCausality L X i f := by
  obtain ⟨_, _, _, _, _, hp⟩ := mmaEv_get h
  exact baseCausality_tc hp hs hlt hf

theorem tLd_lt {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape} (h : X.TLd e a vals sh) :
    e.2 < (X.tr e.1).length := by
  obtain ⟨pc, hp⟩ := h
  exact len_of_get hp

theorem tSt_lt {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape} (h : X.TSt e a vals sh) :
    e.2 < (X.tr e.1).length := by
  obtain ⟨pc, hp⟩ := h
  exact len_of_get hp

/-- A smaller prefix count comes first. -/
theorem lt_of_count_lt {p : Event → Bool} {g i j : Nat}
    (h : ((X.tr g).take i).countP p < ((X.tr g).take j).countP p) : i < j := by
  by_contra hle
  have := takeCnt_mono p (X.tr g) (Nat.le_of_not_lt hle)
  omega

/-- The count of events of a kind does not change over an event of another kind. -/
theorem count_succ_not {p : Event → Bool} {g i : Nat} {ev : Event} (he : X.get (g, i) = some ev)
    (hp : p ev = false) : ((X.tr g).take (i + 1)).countP p = ((X.tr g).take i).countP p := by
  have he' : (X.tr g)[i]? = some ev := he
  rw [List.take_add_one, he', Option.toList_some, List.countP_append]
  simp [hp]

/-- A tcgen05 event is no arrival. -/
theorem pArr_succ_tc {g st i pc : Nat} {k : TcKind} (he : X.get (g, i) = some ⟨pc, .tc k⟩) :
    pArr L X g st (i + 1) = pArr L X g st i :=
  count_succ_not he (by simp [arrivesOn, sourceArrive])

/-- A thread with an event after `i` has an event at `i + 1`. -/
theorem NonTcAfter.succ_lt {h i e : Nat} (hn : NonTcAfter X h i e) :
    i + 1 < (X.tr h).length := by
  obtain ⟨hie, ev, he, -⟩ := hn
  have := (List.getElem?_eq_some_iff.mp (show (X.tr h)[e]? = some ev from he)).1
  omega

/-- The CTA of a load's or store's cell. -/
theorem cell_cta (L : Launch) (h a j : Nat) : (tcDataCell32 L h a j).cta = h / L.block := rfl

end

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Two MMAs of one thread with the same accumulator, in program order, are pipelined. -/
theorem mma_writeBefore (ht : TcThread L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec}
    {acc acc' : Bool} {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask)
    (hy : X.MmaIssue y d' s' acc' mask') (hthr : x.1 = y.1) (hlt : x.2 < y.2)
    (hacc : SameAccumulator d s d' s') : Before L X x y := by
  obtain ⟨hg, -⟩ := ht.mma_cells hx
  have hyl : y.2 < (X.tr y.1).length := mmaEv_lt ⟨_, _, _, _, hy⟩
  refine .inr ⟨⟨⟨hg, hthr ▸ hg, by rw [hthr]⟩, by rw [hthr]⟩,
    .inl (mmaEv_baseCausality ⟨_, _, _, _, hx⟩ hthr hlt hyl), d, s, acc, mask, d', s', acc',
    mask', hx, hy, hacc⟩

/-- An MMA writing a cell of stage `st`'s scores writes only cells of them, in its pair. -/
theorem mma_s (ht : TcThread L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hs : InS st cell) (_hst : st < 2) :
    ∀ c, X.MmaCell i c → InS st c ∧ c.cta = i.1 / L.block := by
  obtain ⟨-, -, st', -, h | h⟩ := ht.mma_cells hi
  · have h1 := (h cell hc).1
    unfold InS at hs h1
    have : st' = st := by omega
    subst this
    exact h
  · have h1 := (h cell hc).1
    unfold InS at hs
    unfold InO at h1
    omega

/-- An MMA writing a cell of stage `st`'s accumulator writes only cells of it, in its pair. -/
theorem mma_o (ht : TcThread L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hs : InO st cell) :
    ∀ c, X.MmaCell i c → InO st c ∧ c.cta = i.1 / L.block := by
  obtain ⟨-, -, st', hst', h | h⟩ := ht.mma_cells hi
  · have h1 := (h cell hc).1
    unfold InO at hs
    unfold InS at h1
    omega
  · have h1 := (h cell hc).1
    unfold InO at hs h1
    have : st' = st := by omega
    subst this
    exact h

/-- The MMA warp of the issuer's CTA. -/
theorem mma_in (ht : TcThread L X) {i : EvId} (hi : MmaEv X i) : mmaIn L (i.1 / L.block) i.1 := by
  obtain ⟨d, s, acc, mask, hm⟩ := hi
  obtain ⟨hg, hw, -⟩ := ht.mma_cells hm
  exact ⟨hg, rfl, hw⟩

/-- Two softmax threads of one stage loading or storing one cell are one thread. -/
theorem soft_cell_thread (hp : Pre p L m) {h h' a a' j j' : Nat}
    (hst : warp L h / 4 = warp L h' / 4)
    (hc : tcDataCell32 L h a j = tcDataCell32 L h' a' j') : h = h' := by
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq] at hc
  obtain ⟨h1, h2, -⟩ := hc
  unfold warp at *
  rw [hp.block] at *
  omega

/-- Two correction threads loading or storing one cell are one thread. -/
theorem corr_cell_thread (hp : Pre p L m) {h h' a a' j j' : Nat} (hw : 8 ≤ warp L h)
    (hw1 : warp L h < 12) (hw' : 8 ≤ warp L h') (hw1' : warp L h' < 12)
    (hc : tcDataCell32 L h a j = tcDataCell32 L h' a' j') : h = h' := by
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq] at hc
  obtain ⟨h1, h2, -⟩ := hc
  unfold warp at *
  rw [hp.block] at *
  omega

/-- A load's cell, with the load's shape `.32x32b`. -/
theorem TcThread.loadCell (ht : TcThread L X) {load : EvId} {j : Nat} {cell : Cell}
    (h : LoadCell L X load j cell) :
    ∃ a vals, X.TLd load a vals .s32x32b ∧ j < vals.length ∧ cell = tcDataCell32 L load.1 a j := by
  obtain ⟨a, vals, sh, hl, hj, rfl⟩ := h
  obtain rfl := ht.tc_shape (.inl hl)
  exact ⟨a, vals, hl, hj, tcDataCell_s32x32b _ _ _ _⟩

/-- A store's cell, with the store's shape `.32x32b`. -/
theorem TcThread.storeCell (ht : TcThread L X) {st : EvId} {cell : Cell}
    (h : StoreCell L X st cell) :
    ∃ a vals j, X.TSt st a vals .s32x32b ∧ j < vals.length ∧ cell = tcDataCell32 L st.1 a j := by
  obtain ⟨a, vals, sh, j, hs, hj, rfl⟩ := h
  obtain rfl := ht.tc_shape (.inr hs)
  exact ⟨a, vals, j, hs, hj, tcDataCell_s32x32b _ _ _ _⟩

/-- A `.32x32b` store's cell. -/
theorem storeCell32 {e : EvId} {a j : Nat} {vals : List Value}
    (h : X.TSt e a vals .s32x32b) (hj : j < vals.length) :
    StoreCell L X e (tcDataCell32 L e.1 a j) :=
  ⟨a, vals, .s32x32b, j, h, hj, (tcDataCell_s32x32b _ _ _ _).symm⟩

/-! ## The P-full objects (`overwrite_gate`, `store_done`) -/

/-- **OverwriteGate.** An event of a producer of stage `st`'s P-full object with at most `u`
arrivals before it happens before every MMA of its CTA after the MMA lane's poll of phase `u`. -/
theorem overwrite_gate (ht : TcThread L X) (hP : PReadyHandoff L X) {g e u st : Nat}
    {f : EvId} (hst : st < 2) (hg : pProd L (g / L.block) st g)
    (he : pArr L X g st e ≤ u) (hf : MmaEv X f) (hc : f.1 / L.block = g / L.block)
    (hu : u + 1 ≤ pPolls L X f.1 st f.2) : baseCausality L X (g, e) f := by
  have hin := mma_in ht hf
  rw [hc] at hin
  simp only [pPolls, hc] at hu
  exact (hP _ st hst).baseCausality_of_counts (h := f.1) (f := f.2) hin hg he
      (by simpa using hu) (mmaEv_lt hf)

/-- **The observed arrival is after the producer's `tcgen05` events.** -/
theorem gate_after (ht : TcThread L X) (hP : PReadyHandoff L X) {g k u st pck : Nat}
    {tk : TcKind} {f : EvId} (hst : st < 2) (hg : pProd L (g / L.block) st g)
    (hk : X.get (g, k) = some ⟨pck, .tc tk⟩) (hku : pArr L X g st k ≤ u) (hf : MmaEv X f)
    (hc : f.1 / L.block = g / L.block) (hu : u + 1 ≤ pPolls L X f.1 st f.2) :
    ∃ e, NonTcAfter X g k e ∧ pArr L X g st e = u ∧
      ∃ ev, X.get (g, e) = some ev ∧ arrivesOn (Tm.pFull L (g / L.block) st) ev = true := by
  have hin := mma_in ht hf
  rw [hc] at hin
  simp only [pPolls, hc] at hu
  obtain ⟨j, pc, p, acq, sc, -, hw, hq⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (h := f.1) (f := f.2) (c := u) hu
  obtain ⟨e, he, hs⟩ := hP _ st hst f.1 j pc p acq sc u hin hw (by simpa using hq) g hg
  obtain ⟨ev, hev, ha⟩ := hs.arrives
  have hke := MbarRing.arrival_index_ge hev ha he hku
  refine ⟨e, ⟨?_, ev, hev, fun tk' htk => ?_, fun f hf => ?_⟩, he, ev, hev, ha⟩
  · rcases Nat.lt_or_eq_of_le hke with h | rfl
    · exact h
    · rw [hk] at hev
      cases hev
      simp [arrivesOn, sourceArrive] at ha
  · obtain ⟨pce, kind⟩ := ev
    simp only at htk
    subst htk
    simp [arrivesOn, sourceArrive] at ha
  · obtain ⟨pce, kind⟩ := ev
    simp only at hf
    subst hf
    simp [arrivesOn, sourceArrive] at ha

/-- A softmax thread of stage `warp / 4` is a producer of the stage's P-full object. -/
theorem soft_prod {h : Nat} (hh : h < L.threads) (hw : warp L h < 8) :
    pProd L (h / L.block) (warp L h / 4) h :=
  ⟨hh, rfl, .inl ⟨hw, rfl⟩⟩

/-- A correction thread is a producer of every stage's P-full object. -/
theorem corr_prod {h st : Nat} (hh : h < L.threads) (h8 : 8 ≤ warp L h) (h12 : warp L h < 12) :
    pProd L (h / L.block) st h :=
  ⟨hh, rfl, .inr ⟨h8, h12⟩⟩

/-- **PPublished.** A softmax store of tile `u` is done before every MMA of its pair after the
MMA thread's poll of phase `u` of the P-full object (columns below `112`) or of the second object
(columns `112 …`). -/
theorem store_done (ht : TcThread L X) (hP : PReadyHandoff L X) (h2 : P2Gate L X)
    {h i a : Nat} {vals : List Value} {f : EvId} (hh : h < L.threads) (hw : warp L h < 8)
    (hs : X.TSt (h, i) a vals .s32x32b) (hf : MmaEv X f) (hc : f.1 / L.block = h / L.block)
    (hlow : sPolls L X h (warp L h / 4) i ≤ pPolls L X f.1 (warp L h / 4) f.2)
    (hhigh : (∀ j < vals.length, InPHigh (warp L h / 4) (tcDataCell32 L h a j)) →
      sPolls L X h (warp L h / 4) i ≤ p2Polls L X f.1 (warp L h / 4) f.2) :
    StoreDoneBefore L X (h, i) f := by
  obtain ⟨-, -, h1, hpub, hwait⟩ := ht.soft_st hh hw hs
  rcases hpub with hhi | harr
  · obtain ⟨w, pc, hiw, hwget, hhb⟩ := h2 hh hw hs hhi hf hc (hhigh hhi)
    exact ⟨⟨a, vals, _, hs⟩, .inl ⟨(h, w), ⟨pc, hwget⟩, rfl, hiw, .inl hhb⟩⟩
  · have hst : warp L h / 4 < 2 := by omega
    obtain ⟨pcs, hsget⟩ := id hs
    obtain ⟨e, hne, he, -⟩ := gate_after ht hP hst (soft_prod hh hw) hsget
      (u := sPolls L X h (warp L h / 4) i - 1) (by omega) hf hc (by omega)
    obtain ⟨w, pc, hiw, hwe, hwget, -⟩ := hwait e hne
    have hwu : pArr L X h (warp L h / 4) w ≤ sPolls L X h (warp L h / 4) i - 1 := by
      rw [← he]
      exact takeCnt_mono _ _ hwe.le
    exact ⟨⟨a, vals, _, hs⟩, .inl ⟨(h, w), ⟨pc, hwget⟩, rfl, hiw, .inl
      (overwrite_gate ht hP hst (soft_prod hh hw) hwu hf hc (by omega))⟩⟩

/-! ## The S-full objects -/

/-- **SFull.observes.** A softmax poll of the S-full object with `u` earlier successful polls
observes the completion of every MMA of its pair issued before `u + 1` commits to the object. -/
theorem sfull_observes (ht : TcThread L X) (hS : SFullHandoff L X) {h j pc p : Nat}
    {acq : Bool} {sc : MbarScope} (hh : h < L.threads) (hw : warp L h < 8)
    (hget : X.get (h, j) =
      some ⟨pc, .wait (Tm.sFull L (h / L.block) (warp L h / 4)) p true acq sc⟩)
    {i : EvId} (hi : MmaEv X i) (hc : i.1 / L.block = h / L.block)
    (hu : sCommits L X i.1 (warp L h / 4) i.2 ≤ sPolls L X h (warp L h / 4) j) :
    ∃ ws, AsyncCopy.AsyncObserved X i .mmaDone (h, j) true ws ∧
      ScopesMeet L .cluster i.1 ws h := by
  obtain ⟨x, s, rank, ws, hcom, hcx, hmbar, hcnt, htgt, hrank, hobs, hsc⟩ := hS hh hw hget
  have hthr : i.1 = x.1 := ht.tc_one hi (.inr ⟨s, hcom⟩) (hc.trans hcx.symm)
  obtain ⟨pcx, hx⟩ := hcom
  have hlt : i.2 < x.2 := by
    obtain ⟨_, _, _, _, _, hip⟩ := mmaEv_get hi
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := takeCnt_succ (g := x.1) (i := x.2)
        (p := commitsTo (Tm.sFull L (x.1 / L.block) (warp L h / 4))) hx
        (by simp [commitsTo, hmbar])
      have h2 := takeCnt_mono (commitsTo (Tm.sFull L (x.1 / L.block) (warp L h / 4)))
        (X.tr x.1) (show x.2 + 1 ≤ i.2 by omega)
      unfold sCommits at hcnt hu
      rw [hthr] at hu
      omega
    · have hxi : x = i := Prod.ext hthr.symm heq
      rw [hxi, hip] at hx
      cases hx
  refine ⟨ws, ⟨.async x (.tcNotify rank), Tm.sFull L (h / L.block) (warp L h / 4),
    ⟨x, s, rank, rfl, ⟨hthr, hlt, .inl hi, s, pcx, hx⟩, ⟨pcx, hx⟩, htgt, hrank⟩, hobs⟩, ?_⟩
  rw [hthr]
  exact hsc

/-- **An MMA before the commit of tile `u` is done before every softmax event after its poll of
tile `u`.** -/
theorem s_doneBefore (ht : TcThread L X) (hS : SFullHandoff L X) {h f : Nat}
    (hh : h < L.threads) (hw : warp L h < 8) {i : EvId} (hi : MmaEv X i)
    (hc : i.1 / L.block = h / L.block)
    (hu : sCommits L X i.1 (warp L h / 4) i.2 + 1 ≤ sPolls L X h (warp L h / 4) f)
    (hf : f < (X.tr h).length) : DoneBefore L X i (h, f) := by
  obtain ⟨j, pc, p, acq, sc, hjf, hget, hq⟩ :=
    MbarRing.UnitHandoff.exists_poll (m := Tm.sFull L (h / L.block) (warp L h / 4)) hu
  obtain ⟨ws, ho, hsc⟩ := sfull_observes ht hS hh hw hget hi hc (by unfold sPolls; omega)
  exact .inl ⟨(h, j), ws, ho, hsc, baseCausality_src hget rfl rfl hjf hf⟩

/-! ## The output accumulator -/

/-- **OReady**: every PV MMA of stage `st` of a tile before `q` is done before a correction load or
store of credit `q` of the stage. -/
@[expose] def OReady (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a st : Nat} {vals : List Value} {x : EvId}, h < L.threads → 8 ≤ warp L h →
    warp L h < 12 → (X.TLd (h, i) a vals .s32x32b ∨ X.TSt (h, i) a vals .s32x32b) →
    (∀ j < vals.length, InO st (tcDataCell32 L h a j)) →
    MmaEv X x → (∃ cell, X.MmaCell x cell ∧ InO st cell) → x.1 / L.block = h / L.block →
    pPolls L X x.1 st x.2 ≤ pArr L X h st i → DoneBefore L X x (h, i)

/-- An MMA writing a cell of a correction thread's row of an accumulator is in its pair. -/
theorem mma_cta (ht : TcThread L X) {x : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hx : X.MmaIssue x d s acc mask)
    (hc : X.MmaCell x cell) (hO : InO st cell) : x.1 / L.block = cell.cta :=
  ((mma_o ht hx hc hO _ hc).2).symm

/-- A store of a cell of an accumulator is a correction thread's, of the cell's stage. -/
theorem store_corr (hp : Pre p L m) (ht : TcThread L X)
    {h a j st : Nat} (_hh : h < L.threads) (h8 : 8 ≤ warp L h)
    (h12 : warp L h < 12) (hO : InO st (tcDataCell32 L h a j)) (_hst : st < 2) {other : EvId}
    (hwo : StoreCell L X other (tcDataCell32 L h a j)) :
    other.1 = h ∧ ∃ a' vals' j', X.TSt other a' vals' .s32x32b ∧ j' < vals'.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h a' j' := by
  obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hwo
  obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
  by_cases hc8 : 8 ≤ warp L other.1
  · have hthr := corr_cell_thread hp h8 h12 hc8 hgw hceq
    subst hthr
    exact ⟨rfl, a', vals', j', hst', hj', hceq⟩
  · have := (ht.soft_st hgl (by omega) hst').1 j' hj'
    rw [← hceq] at this
    unfold InP at this
    unfold InO at hO
    omega

/-- The stage of a correction store's cell. -/
theorem st_stage (ht : TcThread L X) {h k a j st : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warp L h) (h12 : warp L h < 12)
    (hs : X.TSt (h, k) a vals .s32x32b) (hj : j < vals.length)
    (hO : InO st (tcDataCell32 L h a j)) :
    1 ≤ pArr L X h st k ∧ (∀ j < vals.length, InO st (tcDataCell32 L h a j)) ∧
      ∀ e, NonTcAfter X h k e →
        ∃ w pc, k < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
          pArr L X h st w = pArr L X h st k := by
  obtain ⟨st', -, hc, h1, hw⟩ := ht.corr_st hh h8 h12 hs
  have := hc j hj
  have hs : st' = st := by
    unfold InO at this hO
    omega
  subst hs
  exact ⟨h1, hc, hw⟩

/-- A correction store of credit `q` is done before every MMA of its pair after the poll of
phase `q`. -/
theorem o_store_done (ht : TcThread L X) (hP : PReadyHandoff L X)
    {h k a j st : Nat} {vals : List Value} (hh : h < L.threads) (h8 : 8 ≤ warp L h)
    (h12 : warp L h < 12) (hst : st < 2) (hs : X.TSt (h, k) a vals .s32x32b)
    (hj : j < vals.length)
    (hO : InO st (tcDataCell32 L h a j)) {f : EvId} (hf : MmaEv X f)
    (hc : f.1 / L.block = h / L.block) (hu : pArr L X h st k + 1 ≤ pPolls L X f.1 st f.2) :
    StoreDoneBefore L X (h, k) f := by
  obtain ⟨-, -, hwait⟩ := st_stage ht hh h8 h12 hs hj hO
  obtain ⟨pcs, hsget⟩ := id hs
  obtain ⟨e, hne, -, -⟩ := gate_after ht hP hst (corr_prod hh h8 h12) hsget
    (u := pArr L X h st k) le_rfl hf hc hu
  obtain ⟨w, pc, hkw, -, hw, hwk⟩ := hwait e hne
  exact ⟨⟨a, vals, _, hs⟩, .inl ⟨(h, w), ⟨pc, hw⟩, rfl, hkw, .inl
    (overwrite_gate ht hP hst (corr_prod hh h8 h12) (u := pArr L X h st k) hwk.le hf hc hu)⟩⟩

/-- A correction store of credit `q` comes after every PV MMA of a tile before `q`. -/
theorem o_done_store (ht : TcThread L X) (hR : OReady L X) {h k a j st : Nat}
    {vals : List Value} (hh : h < L.threads) (h8 : 8 ≤ warp L h) (h12 : warp L h < 12)
    (hs : X.TSt (h, k) a vals .s32x32b) (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    {x : EvId} (hx : MmaEv X x) (hxc : ∃ cell, X.MmaCell x cell ∧ InO st cell)
    (hc : x.1 / L.block = h / L.block) (hu : pPolls L X x.1 st x.2 ≤ pArr L X h st k) :
    DoneBefore L X x (h, k) := by
  obtain ⟨-, hcells, -⟩ := st_stage ht hh h8 h12 hs hj hO
  exact hR hh h8 h12 (.inr hs) hcells hx hxc hc hu

/-- The stage of an MMA writing a cell of a stage's accumulator. -/
theorem mma_pv (ht : TcThread L X) {x : EvId} (hx : MmaEv X x) {st : Nat}
    (hxc : ∃ cell, X.MmaCell x cell ∧ InO st cell) :
    sCommits L X x.1 st x.2 ≤ pPolls L X x.1 st x.2 := by
  obtain ⟨d, s, acc, mask, hm⟩ := hx
  obtain ⟨cell, hc, hO⟩ := hxc
  exact (ht.pv_polls hm hc hO).2.1

/-- **The rescale route.** A PV MMA of a tile before `q` is done before an event that a softmax
lane's S-full poll of ordinal `q` happens before. -/
theorem rescale_done (ht : TcThread L X) (hS : SFullHandoff L X) {g e st q pc p : Nat}
    {acq : Bool} {sc : MbarScope} {f : EvId} (hg : g < L.threads)
    (hw : warp L g < 8) (hst : warp L g / 4 = st)
    (he : X.get (g, e) = some ⟨pc, .wait (Tm.sFull L (g / L.block) st) p true acq sc⟩)
    (hq : sPolls L X g st e = q) (hf : baseCausality L X (g, e) f)
    {x : EvId} (hx : MmaEv X x) (hxc : ∃ cell, X.MmaCell x cell ∧ InO st cell)
    (hc : x.1 / L.block = g / L.block) (hu : pPolls L X x.1 st x.2 ≤ q) :
    DoneBefore L X x f := by
  subst hst
  have hsc := mma_pv ht hx hxc
  obtain ⟨ws, ho, hs⟩ := sfull_observes ht hS hg hw he hx hc (by omega)
  exact .inl ⟨(g, e), ws, ho, hs, hf⟩

/-- **The final route.** A PV MMA before the commit observed by a correction poll of the O-full
object is done before every later event of the correction thread. -/
theorem final_done (ht : TcThread L X) (hO : OFullHandoff L X) {h j f pc p st : Nat}
    {acq : Bool} {sc : MbarScope} (hh : h < L.threads) (h8 : 8 ≤ warp L h)
    (h12 : warp L h < 12) (hst : st < 2)
    (hget : X.get (h, j) = some ⟨pc, .wait (Tm.oFull L (h / L.block) st) p true acq sc⟩)
    (hjf : j < f) (hf : f < (X.tr h).length) {x : EvId} (hx : MmaEv X x)
    (hc : x.1 / L.block = h / L.block)
    (hu : oCommits L X x.1 st x.2 ≤ okPolls (Tm.oFull L (h / L.block) st) ((X.tr h).take j)) :
    DoneBefore L X x (h, f) := by
  obtain ⟨y, s, rank, ws, hcom, hcy, hmbar, hcnt, htgt, hrank, hobs, hsc⟩ :=
    hO hh h8 h12 hst hget
  have hthr : x.1 = y.1 := ht.tc_one hx (.inr ⟨s, hcom⟩) (hc.trans hcy.symm)
  obtain ⟨pcy, hy⟩ := hcom
  have hlt : x.2 < y.2 := by
    obtain ⟨_, _, _, _, _, hxp⟩ := mmaEv_get hx
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := takeCnt_succ (g := y.1) (i := y.2)
        (p := commitsTo (Tm.oFull L (y.1 / L.block) st)) hy (by simp [commitsTo, hmbar])
      have h2 := takeCnt_mono (commitsTo (Tm.oFull L (y.1 / L.block) st)) (X.tr y.1)
        (show y.2 + 1 ≤ x.2 by omega)
      unfold oCommits at hcnt hu
      rw [hthr] at hu
      omega
    · have hxy : y = x := Prod.ext hthr.symm heq
      rw [hxy, hxp] at hy
      cases hy
  refine .inl ⟨(h, j), ws, ⟨.async y (.tcNotify rank), Tm.oFull L (h / L.block) st,
    ⟨y, s, rank, rfl, ⟨hthr, hlt, .inl hx, s, pcy, hy⟩, ⟨pcy, hy⟩, htgt, hrank⟩, hobs⟩, ?_,
    baseCausality_src hget rfl rfl hjf hf⟩
  rw [hthr]
  exact hsc

/-- **OReady** from the S-full and O-full hand-offs and the routes of the correction accesses. -/
theorem oready (ht : TcThread L X) (hH : TcHandoffs L X) : OReady L X := by
  intro h i a st vals x hh h8 h12 hld hcells hx hxc hc hu
  have hst : st < 2 := by
    obtain ⟨d, s, acc, mask, hm⟩ := hx
    obtain ⟨cell, hcl, hO'⟩ := hxc
    obtain ⟨-, -, st', hst', h1 | h1⟩ := ht.mma_cells hm
    · have := (h1 cell hcl).1
      unfold InS at this
      unfold InO at hO'
      omega
    · have := (h1 cell hcl).1
      unfold InO at this hO'
      omega
  rcases hH.route hh h8 h12 hld hcells with
      ⟨g, e, pc, p, acq, sc, hg, hcg, hw, hgs, he, hq, hhb⟩ |
      ⟨j, pc, p, acq, sc, hji, hget, hall⟩
  · exact rescale_done ht hH.s hg hw hgs he hq hhb hx hxc (by rw [hc, hcg]) hu
  · exact final_done ht hH.o hh h8 h12 hst hget hji (hld.elim tLd_lt tSt_lt) hx hc
      (hall x hx hxc hc hu)

/-! ## No two Tensor Memory writes of one cell are unordered -/

/-- The protocols' orders between MMAs and stores, from the hand-offs. -/
structure TcOrders (L : Launch) (X : Execution) : Prop where
  s_done : ∀ {h f : Nat} {i : EvId}, h < L.threads → warp L h < 8 → MmaEv X i →
    i.1 / L.block = h / L.block →
    sCommits L X i.1 (warp L h / 4) i.2 + 1 ≤ sPolls L X h (warp L h / 4) f →
    f < (X.tr h).length → DoneBefore L X i (h, f)
  p_done : ∀ {h i a : Nat} {vals : List Value} {f : EvId}, h < L.threads → warp L h < 8 →
    X.TSt (h, i) a vals .s32x32b → MmaEv X f → f.1 / L.block = h / L.block →
    sPolls L X h (warp L h / 4) i ≤ pPolls L X f.1 (warp L h / 4) f.2 →
    ((∀ j < vals.length, InPHigh (warp L h / 4) (tcDataCell32 L h a j)) →
      sPolls L X h (warp L h / 4) i ≤ p2Polls L X f.1 (warp L h / 4) f.2) →
    StoreDoneBefore L X (h, i) f
  o_store_done : ∀ {h k a j st : Nat} {vals : List Value} {f : EvId}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → st < 2 → X.TSt (h, k) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) → MmaEv X f → f.1 / L.block = h / L.block →
    pArr L X h st k + 1 ≤ pPolls L X f.1 st f.2 → StoreDoneBefore L X (h, k) f
  o_done_store : ∀ {h k a j st : Nat} {vals : List Value} {x : EvId}, h < L.threads →
    8 ≤ warp L h → warp L h < 12 → X.TSt (h, k) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) → MmaEv X x → (∃ cell, X.MmaCell x cell ∧ InO st cell) →
    x.1 / L.block = h / L.block → pPolls L X x.1 st x.2 ≤ pArr L X h st k →
    DoneBefore L X x (h, k)

/-- The protocols' orders between MMAs and stores, from the hand-offs. -/
theorem tcOrders (ht : TcThread L X) (hH : TcHandoffs L X) : TcOrders L X where
  s_done := fun hh hw hi hc hu hf => s_doneBefore ht hH.s hh hw hi hc hu hf
  p_done := fun hh hw hs hf hc hl hhi => store_done ht hH.p hH.p2 hh hw hs hf hc hl hhi
  o_store_done := fun hh h8 h12 hst hs hj hO hf hc hu =>
    o_store_done ht hH.p hh h8 h12 hst hs hj hO hf hc hu
  o_done_store := fun hh h8 h12 hs hj hO hx hxc hc hu =>
    o_done_store ht (oready ht hH) hh h8 h12 hs hj hO hx hxc hc hu

/-- The region of an MMA's result cell: one stage's scores or accumulator, of its pair. -/
theorem mma_region (ht : TcThread L X) {x : EvId} {cell : Cell} (hc : X.MmaCell x cell) :
    MmaEv X x ∧ x.1 < L.threads ∧ cell.cta = x.1 / L.block ∧
      ∃ st < 2, InS st cell ∨ InO st cell := by
  obtain ⟨d, s, acc, mask, row, col, hi, -⟩ := id hc
  obtain ⟨hg, -, st, hst, h | h⟩ := ht.mma_cells hi
  · obtain ⟨h1, h2⟩ := h cell hc
    exact ⟨⟨_, _, _, _, hi⟩, hg, h2, st, hst, .inl h1⟩
  · obtain ⟨h1, h2⟩ := h cell hc
    exact ⟨⟨_, _, _, _, hi⟩, hg, h2, st, hst, .inr h1⟩

/-- **Two MMAs writing one cell are one, or pipelined in program order.** -/
theorem mm_order (ht : TcThread L X) {x y : EvId} {cell : Cell} (hx : X.MmaCell x cell)
    (hy : X.MmaCell y cell) : x = y ∨ Before L X x y ∨ Before L X y x := by
  obtain ⟨dx, sx, ax, mx, -, -, hxi, -⟩ := id hx
  obtain ⟨dy, sy, ay, my, -, -, hyi, -⟩ := id hy
  obtain ⟨-, hgx, hlx, st, hst, hr⟩ := mma_region ht hx
  obtain ⟨-, hgy, hly, -⟩ := mma_region ht hy
  have hthr : x.1 = y.1 := ht.tc_one ⟨_, _, _, _, hxi⟩ (.inl ⟨_, _, _, _, hyi⟩)
    (by rw [← hlx, ← hly])
  have hreg : (InS st cell ∧ InS st cell) ∨ (InO st cell ∧ InO st cell) :=
    hr.imp (fun h => ⟨h, h⟩) (fun h => ⟨h, h⟩)
  rcases Nat.lt_trichotomy x.2 y.2 with hlt | heq | hgt
  · exact .inr (.inl (Before.of_mma_po hxi hyi hgx hthr hlt (ht.mma_acc hxi hyi hx hy rfl hst
      hreg)))
  · exact .inl (Prod.ext hthr heq)
  · exact .inr (.inr (Before.of_mma_po hyi hxi hgy hthr.symm hgt
      (ht.mma_acc hyi hxi hy hx rfl hst hreg)))

/-- **An MMA and a store writing one cell are ordered.** -/
theorem ms_order (ht : TcThread L X) (hT : TcOrders L X) {x y : EvId}
    {cell : Cell} (hx : X.MmaCell x cell) (hy : StoreCell L X y cell) :
    Before L X x y ∨ StoreDoneBefore L X y x := by
  obtain ⟨hxm, -, hlx, -⟩ := mma_region ht hx
  obtain ⟨a, vals, j, hs, hj, rfl⟩ := ht.storeCell hy
  obtain ⟨g, k⟩ := y
  dsimp only at hs hj hlx hx ⊢
  obtain ⟨hh, h12⟩ := ht.tc_role (.inr hs)
  have hc : x.1 / L.block = g / L.block := hlx.symm
  by_cases h8 : warp L g < 8
  · have hP' := (ht.soft_st hh h8 hs).1 j hj
    have hS' : InS (warp L g / 4) (tcDataCell32 L g a j) := by
      unfold InP at hP'
      unfold InS
      omega
    by_cases hu : sCommits L X x.1 (warp L g / 4) x.2 + 1 ≤ sPolls L X g (warp L g / 4) k
    · obtain ⟨pc, hsg⟩ := id hs
      exact .inl (.inl (hT.s_done hh h8 hxm hc hu (len_of_get hsg)))
    · have hq := ht.qk_polls (by omega) hxm hx hS'
      exact .inr (hT.p_done hh h8 hs hxm hc (by omega) (fun _ => by omega))
  · obtain ⟨st, hst, hO', -⟩ := ht.corr_st hh (by omega) h12 hs
    have hO := hO' j hj
    by_cases hu : pPolls L X x.1 st x.2 ≤ pArr L X g st k
    · exact .inl (.inl (hT.o_done_store hh (by omega) h12 hs hj hO hxm ⟨_, hx, hO⟩ hc hu))
    · exact .inr (hT.o_store_done hh (by omega) h12 hst hs hj hO hxm hc (by omega))

/-- **Two stores writing one cell are one, or ordered by the store pipeline.** -/
theorem ss_order (hp : Pre p L m) (ht : TcThread L X) {x y : EvId}
    {cell : Cell} (hx : StoreCell L X x cell) (hy : StoreCell L X y cell) :
    x = y ∨ StoreDoneBefore L X x y ∨ StoreDoneBefore L X y x := by
  obtain ⟨a, vals, j, hs, hj, rfl⟩ := ht.storeCell hx
  obtain ⟨a', vals', j', hs', hj', hceq⟩ := ht.storeCell hy
  obtain ⟨g, k⟩ := x
  obtain ⟨g', k'⟩ := y
  dsimp only at hs hj hs' hj' hceq ⊢
  obtain ⟨hh, h12⟩ := ht.tc_role (.inr hs)
  obtain ⟨hh', h12'⟩ := ht.tc_role (.inr hs')
  have hthr : g = g' := by
    by_cases h8 : warp L g < 8 <;> by_cases h8' : warp L g' < 8
    · refine soft_cell_thread hp ?_ hceq
      have h1 := (ht.soft_st hh h8 hs).1 j hj
      have h2 := (ht.soft_st hh' h8' hs').1 j' hj'
      rw [← hceq] at h2
      unfold InP at h1 h2
      omega
    · have h1 := (ht.soft_st hh h8 hs).1 j hj
      obtain ⟨st, -, hO, -⟩ := ht.corr_st hh' (by omega) h12' hs'
      have h2 := hO j' hj'
      rw [← hceq] at h2
      unfold InP at h1
      unfold InO at h2
      omega
    · obtain ⟨st, -, hO, -⟩ := ht.corr_st hh (by omega) h12 hs
      have h1 := hO j hj
      have h2 := (ht.soft_st hh' h8' hs').1 j' hj'
      rw [← hceq] at h2
      unfold InP at h2
      unfold InO at h1
      omega
    · exact corr_cell_thread hp (by omega) h12 (by omega) h12' hceq
  subst hthr
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hgt
  · exact .inr (.inl (StoreDoneBefore.of_po hs hs' hh rfl hlt))
  · exact .inl rfl
  · exact .inr (.inr (StoreDoneBefore.of_po hs' hs hh rfl hgt))

/-- **No two Tensor Memory writes of one cell are unordered**, from the per-thread facts and the
hand-offs. -/
theorem writes_safe (hp : Pre p L m) (ht : TcThread L X) (hH : TcHandoffs L X) :
    ¬ WritesUnsafe L X := by
  have hT := tcOrders ht hH
  refine fun hn => hn fun x y cell hx hy => ?_
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hx with hxm | hxs <;>
    rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hy with hym | hys
  · rcases mm_order ht hxm hym with h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
  · rcases ms_order ht hT hxm hys with h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · rcases ms_order ht hT hym hxs with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
  · rcases ss_order hp ht hxs hys with h | h | h
    · exact .inl h
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inl h)))

/-! ## No MMA read is unordered with a write of its cell -/

/-- The thread of row 0 of stage `st`'s softmax in CTA `c`. -/
@[expose] def softRow0 (L : Launch) (c st : Nat) : Nat := c * L.block + 128 * st

/-- The thread of row 0 of a stage's softmax in an issuing thread's CTA is a softmax thread of the
stage, of that CTA. -/
theorem softRow0_spec (hp : Pre p L m) {g st : Nat} (hg : g < L.threads) (hst : st < 2) :
    softRow0 L (g / L.block) st < L.threads ∧ warp L (softRow0 L (g / L.block) st) < 8 ∧
      warp L (softRow0 L (g / L.block) st) / 4 = st ∧
      softRow0 L (g / L.block) st / L.block = g / L.block := by
  have hb := hp.block
  unfold softRow0 warp
  unfold Launch.threads at hg ⊢
  rw [hb] at hg ⊢
  have hc : g / 512 < L.grid := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (g / 512 + 1) * 512 ≤ L.grid * 512 := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul] at this
    omega
  · omega
  · omega
  · omega

/-- **ScoreDonePv**: a QK MMA writing a cell that a later PV MMA of its thread reads as A is done
before that PV MMA. -/
theorem scoreDonePv (hp : Pre p L m) (ht : TcThread L X) (hS : SFullHandoff L X)
    (hP : PReadyHandoff L X) {w x : EvId} {cell : Cell} (hw : X.MmaCell w cell)
    (hx : X.MmaACell x cell) (hthr : w.1 = x.1) (_hlt : w.2 < x.2) : DoneBefore L X w x := by
  obtain ⟨d, s, acc, mask, index, b, hxi, hac⟩ := hx
  obtain ⟨c0, hc0⟩ := ht.mma_cell hxi
  obtain ⟨hgx, -, st, hst, h | h⟩ := ht.mma_cells hxi
  · have hnone := ht.qk_smem hst hxi hc0 (h c0 hc0).1
    simp [aCell, hnone] at hac
  obtain ⟨hO, -⟩ := h c0 hc0
  obtain ⟨-, -, -, hA⟩ := ht.pv_polls hxi hc0 hO
  obtain ⟨hPc, -, -⟩ := hA index cell b hac
  have hS' : InS st cell := by
    unfold InP at hPc
    exact ⟨by omega, hPc.2⟩
  obtain ⟨dw, sw, aw, mw, -, -, hwi, -⟩ := id hw
  have hwm : MmaEv X w := ⟨_, _, _, _, hwi⟩
  have hxm : MmaEv X x := ⟨_, _, _, _, hxi⟩
  set u := sCommits L X w.1 st w.2 with hu
  have hux : u + 1 ≤ pPolls L X x.1 st x.2 := by
    by_contra hn
    have := ht.pv_qk hst hxm hwm hthr.symm hc0 hO hw hS' (by omega)
    omega
  have hin := mma_in ht hxm
  obtain ⟨hhl, hhw, hhst, hhc⟩ := softRow0_spec hp hgx hst
  set h := softRow0 L (x.1 / L.block) st
  have hprod : pProd L (x.1 / L.block) st h := ⟨hhl, hhc, .inl ⟨hhw, hhst⟩⟩
  obtain ⟨j, pc, p, acq, sc, hjx, hwj, hcnt⟩ := MbarRing.UnitHandoff.exists_poll
    (X := X) (m := Tm.pFull L (x.1 / L.block) st) (h := x.1) (f := x.2) (c := u) hux
  obtain ⟨e, he, hsy⟩ := hP (x.1 / L.block) st hst x.1 j pc p acq sc u hin hwj hcnt h hprod
  obtain ⟨rs, ⟨tx, cnt, pce, hev⟩, -⟩ := id hsy
  have hev' : X.get (h, e) = some ⟨pce,
      .arrive (Tm.pFull L (h / L.block) (warp L h / 4)) tx cnt true rs⟩ := by
    rw [hhc, hhst]
    exact hev
  have hsp := ht.soft_p hhw hev'
  have hpa : pArr L X h st e = u := by
    unfold pArr
    rw [hhc]
    exact he
  rw [hhst, hpa] at hsp
  obtain ⟨j', pc', p', acq', sc', hje, hwj', hcnt'⟩ := MbarRing.UnitHandoff.exists_poll
    (X := X) (m := Tm.sFull L (h / L.block) (warp L h / 4)) (h := h) (f := e) (c := u)
    (by rw [hhst]; exact hsp.le)
  have hcw : w.1 / L.block = h / L.block := by rw [hthr, hhc]
  obtain ⟨ws, ho, hsc⟩ := sfull_observes ht hS hhl hhw hwj' hwm hcw (by
    unfold sPolls
    rw [hcnt', hhst])
  have hel : e < (X.tr h).length := len_of_get hev
  have hhx : baseCausality L X (h, e) x :=
    overwrite_gate ht hP hst (by rw [hhc]; exact hprod) (u := u) hpa.le hxm hhc.symm hux
  exact .inl ⟨(h, j'), ws, ho, hsc,
    (baseCausality_src (f := (h, e)) hwj' rfl rfl hje hel).trans hhx⟩

/-- **No MMA read of a Tensor Memory cell is unordered with a writer of the cell.** -/
theorem reads_safe (hp : Pre p L m) (ht : TcThread L X) (hH : TcHandoffs L X) :
    ¬ ReadsUnsafe L X := by
  have hT := tcOrders ht hH
  refine fun hn => hn (readsSafe_iff.mpr ⟨fun x w cell hrd hw => ?_,
    fun x w cell ha hw => ?_, fun x w cell hsh _ => ?_⟩)
  · obtain ⟨d, s, mask, row, col, hi, hcell⟩ := hrd
    have hx : X.MmaCell x cell := ht.mma_reads hi hcell
    rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hw with hwm | hws
    · rcases mm_order ht hx hwm with h | h | h
      · exact .inl h
      · exact .inr (.inr (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)))
      · exact .inr (.inl (.inl h))
    · rcases ms_order ht hT hx hws with h | h
      · exact .inr (.inr (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)))
      · exact .inr (.inl (.inr (.inl h)))
  swap
  · obtain ⟨sp, hsp, -⟩ := hsh
    exact (ht.no_shift _ _ hsp).elim
  obtain ⟨d, s, acc, mask, index, b, hi, hac⟩ := id ha
  obtain ⟨c0, hc0⟩ := ht.mma_cell hi
  obtain ⟨hgx, -, st, hst, h | h⟩ := ht.mma_cells hi
  · have hnone := ht.qk_smem hst hi hc0 (h c0 hc0).1
    simp [aCell, hnone] at hac
  obtain ⟨hO, -⟩ := h c0 hc0
  obtain ⟨-, hsc, hsome, hcells⟩ := ht.pv_polls hi hc0 hO
  obtain ⟨hPc, hcc, hhigh⟩ := hcells index cell b hac
  have hxm : MmaEv X x := ⟨_, _, _, _, hi⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hw with hwm | hws
  · obtain ⟨-, -, hlw, -⟩ := mma_region ht hwm
    obtain ⟨dw, sw, aw, mw, -, -, hwi, -⟩ := id hwm
    have hthr : w.1 = x.1 := ht.tc_one ⟨_, _, _, _, hwi⟩ (.inl hxm) (by rw [← hlw, ← hcc])
    rcases Nat.lt_trichotomy w.2 x.2 with hlt | heq | hgt
    · exact .inr (.inl (.inl (.inl (scoreDonePv hp ht hH.s hH.p hwm ha hthr hlt))))
    · exact .inl (Prod.ext hthr.symm heq.symm)
    · exact .inr (.inr (.inr (.inr (.inl
        (Pipelined.of_aRead_po hi hsome hwi hgx hthr.symm hgt)))))
  obtain ⟨a', vals', j', hs', hj', hceq⟩ := ht.storeCell hws
  obtain ⟨g, k⟩ := w
  dsimp only at hs' hj' hceq ⊢
  obtain ⟨hh, h12⟩ := ht.tc_role (.inr hs')
  by_cases h8 : warp L g < 8
  · have hP' := (ht.soft_st hh h8 hs').1 j' hj'
    rw [← hceq] at hP'
    have hst' : warp L g / 4 = st := by
      unfold InP at hP' hPc
      omega
    have hcx : x.1 / L.block = g / L.block := by rw [← hcc, hceq]; rfl
    by_cases hu : sPolls L X g st k ≤ pPolls L X x.1 st x.2
    · refine .inr (.inl (.inr (.inl (hT.p_done hh h8 hs' hxm hcx
        (by rw [hst']; exact hu) fun hhi => ?_))))
      have hc' := hhi j' hj'
      rw [← hceq, hst'] at hc'
      rw [hst', hhigh hc']
      exact hu
    · obtain ⟨pcs, hsg⟩ := id hs'
      refine .inr (.inr (.inr (.inl (hT.s_done hh h8 hxm hcx ?_ (len_of_get hsg)))))
      rw [hst']
      omega
  · obtain ⟨st', -, hO', -⟩ := ht.corr_st hh (by omega) h12 hs'
    have := hO' j' hj'
    rw [← hceq] at this
    unfold InO at this
    unfold InP at hPc
    omega

/-! ## The read sources of the loads -/

/-- **The last QK MMA of tile `u` writing a cell is written before a softmax load of tile `u`.** -/
theorem s_writeBefore (ht : TcThread L X) (hS : SFullHandoff L X) {h i a : Nat}
    {vals : List Value} (hh : h < L.threads) (hw : warp L h < 8)
    (hld : X.TLd (h, i) a vals .s32x32b)
    {src : EvId} (hsrc : MmaEv X src) (hc : src.1 / L.block = h / L.block)
    (hcnt : sCommits L X src.1 (warp L h / 4) src.2 + 1 = sPolls L X h (warp L h / 4) i) :
    WriteBefore L X src (h, i) :=
  WriteBefore.of_done (s_doneBefore ht hS hh hw hsrc hc (by omega) (tLd_lt hld))

/-- **SLoadSource: stability.** A softmax load of tile `u` reads, at each of its cells, the last
QK MMA of tile `u` writing the cell (`hlast`), stably. -/
theorem s_loadStable (hp : Pre p L m) (ht : TcThread L X)
    (hP : PReadyHandoff L X) (h2 : P2Gate L X) {h i a j : Nat} {vals : List Value}
    (hh : h < L.threads) (hw : warp L h < 8) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) {src : EvId} (hsrc : MmaEv X src)
    (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : sCommits L X src.1 (warp L h / 4) src.2 + 1 = sPolls L X h (warp L h / 4) i)
    (hlast : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      sCommits L X x.1 (warp L h / 4) x.2 ≤ sCommits L X src.1 (warp L h / 4) src.2 →
      x = src ∨ x.2 < src.2) :
    ∀ other, TmemWrite L X other (tcDataCell32 L h a j) →
      other = src ∨ WriteBefore L X other src ∨ ReadBefore L X .ld (h, i) other := by
  obtain ⟨hcells, hwait, harr⟩ := ht.soft_ld hh hw hld
  have hS := hcells j hj
  have hst : warp L h / 4 < 2 := by omega
  obtain ⟨d', s', acc', mask', hsi⟩ := hsrc
  have hcs : src.1 / L.block = h / L.block := by
    rw [← (mma_s ht hsi hsc hS hst _ hsc).2]
    rfl
  obtain ⟨pcl, hldget⟩ := hld
  intro other hwo
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco : other.1 / L.block = h / L.block := by
      rw [← (mma_s ht hoi hm hS hst _ hm).2]
      rfl
    have hthr : other.1 = src.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl ⟨_, _, _, _, hsi⟩)
      (by rw [hco, hcs])
    by_cases hle : sCommits L X other.1 (warp L h / 4) other.2 ≤
        sCommits L X src.1 (warp L h / 4) src.2
    · rcases hlast other ⟨_, _, _, _, hoi⟩ hm hle with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inl (.inl (mma_writeBefore ht hoi hsi hthr hlt
          (ht.mma_acc hoi hsi hm hsc rfl hst (.inl ⟨hS, hS⟩)))))
    · have hq := (ht.qk_polls hst ⟨_, _, _, _, hoi⟩ hm hS).1
      obtain ⟨e, hne, heq, ev, hget, ha⟩ := gate_after ht hP hst (soft_prod hh hw) hldget
        (u := sPolls L X h (warp L h / 4) i - 1) (by omega) ⟨_, _, _, _, hoi⟩ hco
        (by omega)
      obtain ⟨w, pcw, hiw, hwe, hwget⟩ := hwait e ev hne.1 hget ha
      refine .inr (.inr (ReadBefore.of_waitLd (w := (h, w)) hwget rfl hiw (.inl ?_)))
      refine overwrite_gate ht hP hst (soft_prod hh hw)
        (u := sPolls L X h (warp L h / 4) i - 1) ?_ ⟨_, _, _, _, hoi⟩ hco (by omega)
      rw [← heq]
      exact takeCnt_mono _ _ hwe.le
  · obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases hc8 : 8 ≤ warp L other.1
    · obtain ⟨st', hst'2, hO, -⟩ := ht.corr_st hgl hc8 hgw hst'
      have := hO j' hj'
      rw [← hceq] at this
      unfold InO at this
      unfold InS at hS
      omega
    have hw' : warp L other.1 < 8 := by omega
    have hP' := (ht.soft_st hgl hw' hst').1 j' hj'
    rw [← hceq] at hP'
    have hsteq : warp L h / 4 = warp L other.1 / 4 := by
      unfold InP at hP'
      unfold InS at hS
      omega
    have hthr : h = other.1 := soft_cell_thread hp hsteq hceq
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    obtain ⟨pcs, hsget⟩ := hst'
    rcases Nat.lt_trichotomy k i with hlt | rfl | hlt
    · have hle := takeCnt_mono (okPoll (Tm.sFull L (h / L.block) (warp L h / 4))) (X.tr h)
        hlt.le
      have hne : sPolls L X h (warp L h / 4) k ≠ sPolls L X h (warp L h / 4) i := fun he =>
        absurd (ht.soft_ld_st hh hw ⟨pcl, hldget⟩ ⟨pcs, hsget⟩ he.symm) (by omega)
      have hq := ht.qk_polls hst ⟨_, _, _, _, hsi⟩ hsc hS
      have hcnt' := hcnt
      unfold sPolls okPolls at hne hcnt'
      refine .inr (.inl (.inr (.inl (store_done ht hP h2 hh hw ⟨pcs, hsget⟩
        ⟨_, _, _, _, hsi⟩ hcs ?_ fun _ => ?_))))
      · unfold sPolls okPolls
        omega
      · unfold sPolls okPolls
        omega
    · rw [hldget] at hsget
      cases hsget
    · exact .inr (.inr (.inr ⟨⟨⟨hh, hh, rfl⟩, rfl⟩,
        .inl (baseCausality_tc hldget rfl hlt (len_of_get hsget)), ⟨a, vals, _, pcl, hldget⟩,
        a', vals', _, pcs, hsget⟩))

/-- **SLoadSource.** A softmax load of tile `u` reads, at each of its cells, the last QK MMA of
tile `u` writing the cell, given that the allocation keeps it live. -/
theorem s_readSource (hp : Pre p L m) (ht : TcThread L X)
    (hP : PReadyHandoff L X) (h2 : P2Gate L X) (hS : SFullHandoff L X) {h i a j : Nat}
    {vals : List Value} (hh : h < L.threads) (hw : warp L h < 8)
    (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) {src : EvId} (hsrc : MmaEv X src)
    (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : sCommits L X src.1 (warp L h / 4) src.2 + 1 = sPolls L X h (warp L h / 4) i)
    (hlast : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      sCommits L X x.1 (warp L h / 4) x.2 ≤ sCommits L X src.1 (warp L h / 4) src.2 →
      x = src ∨ x.2 < src.2)
    (hlive : SourceLive L X src (h, i) (tcDataCell32 L h a j)) :
    ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) := by
  have hS' := (ht.soft_ld hh hw hld).1 j hj
  have hst : warp L h / 4 < 2 := by omega
  obtain ⟨d, s, acc, mask, hsi⟩ := hsrc
  have hc : src.1 / L.block = h / L.block := by
    rw [← (mma_s ht hsi hsc hS' hst _ hsc).2]
    rfl
  have hne : src ≠ (h, i) := by
    rintro rfl
    obtain ⟨pc, hp⟩ := hsi
    obtain ⟨pc', hp'⟩ := hld
    rw [hp] at hp'
    cases hp'
  exact ⟨hne, .inl hsc, s_writeBefore ht hS hh hw hld ⟨_, _, _, _, hsi⟩ hc hcnt,
    s_loadStable hp ht hP h2 hh hw hld hj ⟨_, _, _, _, hsi⟩ hsc hcnt hlast, hlive⟩

/-- **OSource: stability.** A correction load of credit `q` reads, at each of its cells, the last
PV MMA of tile `q - 1` writing the cell (`hlast`), stably. -/
theorem o_loadStable (hp : Pre p L m) (ht : TcThread L X)
    (hP : PReadyHandoff L X) {h i a j st : Nat} {vals : List Value} (hh : h < L.threads)
    (h8 : 8 ≤ warp L h) (h12 : warp L h < 12) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j)) {src : EvId} (hsrc : MmaEv X src)
    (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : pPolls L X src.1 st src.2 = pArr L X h st i)
    (hlast : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      pPolls L X x.1 st x.2 ≤ pPolls L X src.1 st src.2 → x = src ∨ x.2 < src.2) :
    ∀ other, TmemWrite L X other (tcDataCell32 L h a j) →
      other = src ∨ WriteBefore L X other src ∨ ReadBefore L X .ld (h, i) other := by
  obtain ⟨st', hst', hcells, hwait, -⟩ := ht.corr_ld hh h8 h12 hld
  have hst : st < 2 := by
    have := hcells j hj
    unfold InO at this hO
    omega
  obtain ⟨d', s', acc', mask', hsi⟩ := hsrc
  have hcs := mma_cta ht hsi hsc hO
  obtain ⟨pcl, hldget⟩ := hld
  intro other hwo
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco := mma_cta ht hoi hm hO
    have hthr : other.1 = src.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl ⟨_, _, _, _, hsi⟩)
      (by rw [hco, hcs])
    by_cases hle : pPolls L X other.1 st other.2 ≤ pPolls L X src.1 st src.2
    · rcases hlast other ⟨_, _, _, _, hoi⟩ hm hle with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inl (.inl (mma_writeBefore ht hoi hsi hthr hlt
          (ht.mma_acc hoi hsi hm hsc rfl hst (.inr ⟨hO, hO⟩)))))
    · obtain ⟨e, hne, -, -⟩ := gate_after ht hP hst (corr_prod hh h8 h12) hldget
        (u := pArr L X h st i) le_rfl ⟨_, _, _, _, hoi⟩ hco (by omega)
      obtain ⟨pcw, hwait⟩ := hwait e hne
      refine .inr (.inr (ReadBefore.of_waitLd hwait rfl (Nat.lt_succ_self i) (.inl ?_)))
      exact overwrite_gate ht hP hst (corr_prod hh h8 h12) (u := pArr L X h st i)
        (by rw [pArr_succ_tc hldget]) ⟨_, _, _, _, hoi⟩ hco (by omega)
  · obtain ⟨hthr, a', vals', j', hst', hj', hceq⟩ := store_corr hp ht hh h8 h12 hO hst hstc
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    obtain ⟨pcs, hsget⟩ := id hst'
    rcases Nat.lt_trichotomy k i with hlt | rfl | hlt
    · have hle := takeCnt_mono (arrivesOn (Tm.pFull L (g / L.block) st)) (X.tr g) hlt.le
      have hne : pArr L X g st k ≠ pArr L X g st i := fun he =>
        absurd (ht.corr_ld_st hh h8 h12 ⟨pcl, hldget⟩ hst' hj hj' hceq hO he.symm) (by omega)
      have hO' : InO st (tcDataCell32 L g a' j') := hceq ▸ hO
      refine .inr (.inl (.inr (.inl (o_store_done ht hP hh h8 h12 hst hst' hj' hO'
        ⟨_, _, _, _, hsi⟩ hcs ?_))))
      unfold pArr arrivals at hne hcnt ⊢
      omega
    · rw [hldget] at hsget
      cases hsget
    · exact .inr (.inr (.inr ⟨⟨⟨hh, hh, rfl⟩, rfl⟩,
        .inl (baseCausality_tc hldget rfl hlt (len_of_get hsget)), ⟨a, vals, _, pcl, hldget⟩,
        a', vals', _, pcs, hsget⟩))

/-- **OSource.** A correction load of credit `q` reads, at each of its cells, the last PV MMA of
tile `q - 1` writing the cell, given that the allocation keeps it live. -/
theorem o_readSource (hp : Pre p L m) (ht : TcThread L X)
    (hP : PReadyHandoff L X) (hR : OReady L X) {h i a j st : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warp L h) (h12 : warp L h < 12)
    (hld : X.TLd (h, i) a vals .s32x32b) (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    {src : EvId} (hsrc : MmaEv X src) (hsc : X.MmaCell src (tcDataCell32 L h a j))
    (hcnt : pPolls L X src.1 st src.2 = pArr L X h st i)
    (hlast : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      pPolls L X x.1 st x.2 ≤ pPolls L X src.1 st src.2 → x = src ∨ x.2 < src.2)
    (hlive : SourceLive L X src (h, i) (tcDataCell32 L h a j)) :
    ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) := by
  obtain ⟨st', -, hcells, -, -⟩ := ht.corr_ld hh h8 h12 hld
  have hst : st' = st := by
    have := hcells j hj
    unfold InO at this hO
    omega
  subst hst
  obtain ⟨d, s, acc, mask, hsi⟩ := hsrc
  have hcs : src.1 / L.block = h / L.block := mma_cta ht hsi hsc hO
  have hne : src ≠ (h, i) := by
    rintro rfl
    obtain ⟨pc, hp⟩ := hsi
    obtain ⟨pc', hp'⟩ := hld
    rw [hp] at hp'
    cases hp'
  exact ⟨hne, .inl hsc,
    WriteBefore.of_done (hR hh h8 h12 (.inl hld) hcells ⟨_, _, _, _, hsi⟩ ⟨_, hsc, hO⟩ hcs hcnt.le),
    o_loadStable hp ht hP hh h8 h12 hld hj hO ⟨_, _, _, _, hsi⟩ hsc hcnt hlast, hlive⟩

theorem loadCell32 {h i a j : Nat} {vals : List Value} (hl : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) : LoadCell L X (h, i) j (tcDataCell32 L h a j) :=
  ⟨a, vals, _, hl, hj, (tcDataCell_s32x32b _ _ _ _).symm⟩

/-- The MMAs writing one cell are one thread's. -/
theorem mma_lead (ht : TcThread L X) {x : EvId} {cell : Cell} (hx : MmaEv X x)
    (hc : X.MmaCell x cell) : x.1 / L.block = cell.cta := by
  obtain ⟨d, s, acc, mask, hi⟩ := hx
  obtain ⟨-, -, st, -, h | h⟩ := ht.mma_cells hi
  · exact (h cell hc).2.symm
  · exact (h cell hc).2.symm

theorem mma_thread (ht : TcThread L X) {x y : EvId} {cell : Cell} (hx : MmaEv X x)
    (hy : MmaEv X y) (hxc : X.MmaCell x cell) (hyc : X.MmaCell y cell) : x.1 = y.1 :=
  ht.tc_one hx (.inl hy) (by rw [mma_lead ht hx hxc, mma_lead ht hy hyc])

/-- **The last MMA.** Among the MMAs writing a cell with `F ≤ F x0`, one of the greatest index
has `F = F x0`, given a monotone `F`. -/
theorem last_mma (ht : TcThread L X) {cell : Cell} (F : EvId → Nat)
    (hmono : ∀ g k k', k ≤ k' → F (g, k) ≤ F (g, k')) {x0 : EvId} (h0 : MmaEv X x0)
    (hc0 : X.MmaCell x0 cell) :
    ∃ src, MmaEv X src ∧ X.MmaCell src cell ∧ F src = F x0 ∧
      ∀ x, MmaEv X x → X.MmaCell x cell → F x ≤ F src → x = src ∨ x.2 < src.2 := by
  classical
  let Q : Nat → Prop := fun k => MmaEv X (x0.1, k) ∧ X.MmaCell (x0.1, k) cell ∧
    F (x0.1, k) ≤ F x0
  have hQ0 : Q x0.2 := ⟨h0, hc0, le_rfl⟩
  have hle : x0.2 ≤ (X.tr x0.1).length := (mmaEv_lt h0).le
  obtain ⟨k, hk, hge, hmax⟩ : ∃ k, Q k ∧ x0.2 ≤ k ∧
      ∀ m, m ≤ (X.tr x0.1).length → Q m → m ≤ k :=
    ⟨Nat.findGreatest Q _, Nat.findGreatest_spec hle hQ0, Nat.le_findGreatest hle hQ0,
      fun m hm hQm => Nat.le_findGreatest hm hQm⟩
  obtain ⟨hk1, hk2, hk3⟩ := hk
  refine ⟨(x0.1, k), hk1, hk2, le_antisymm hk3 (hmono x0.1 x0.2 k hge), ?_⟩
  rintro ⟨xa, xb⟩ hx hxc hFx
  have hxg : xa = x0.1 := mma_thread ht hx h0 hxc hc0
  subst hxg
  have hQx : Q xb := ⟨hx, hxc, hFx.trans hk3⟩
  have hlt : xb ≤ k := hmax xb (mmaEv_lt hx).le hQx
  rcases Nat.lt_or_eq_of_le hlt with h | h
  · exact .inr h
  · exact .inl (by rw [h])

/-- **A softmax load register's source is an MMA**, given the values of the MMAs writing the
loaded cell that completed before the load. -/
theorem soft_source (hp : Pre p L m) {K : Kernel} {A : List Assumption}
    (hX : Consistent L K A m X) (ht : TcThread L X) (hH : TcHandoffs L X)
    (hlive : AccessLive L X) {h i a j : Nat}
    (hv : ∀ {x d s acc mask}, X.MmaIssue x d s acc mask → X.MmaCell x (tcDataCell32 L h a j) →
      DoneBefore L X x (h, i) → CompletedValues L A X x)
    {vals : List Value} (hh : h < L.threads)
    (hw : warp L h < 8) (hld : X.TLd (h, i) a vals .s32x32b) (hj : j < vals.length) :
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L A X src (tcDataCell32 L h a j) value ∧ MmaEv X src := by
  obtain ⟨x0, hx0, hxc0, hn⟩ := ht.soft_cover hh hw hld hj
  obtain ⟨src, hsrc, hsc, hF, hlast⟩ := last_mma ht
    (fun x => sCommits L X x.1 (warp L h / 4) x.2)
    (fun g k k' hk => takeCnt_mono _ (X.tr g) hk) hx0 hxc0
  have hcnt : sCommits L X src.1 (warp L h / 4) src.2 + 1 = sPolls L X h (warp L h / 4) i := by
    omega
  have hS' := (ht.soft_ld hh hw hld).1 j hj
  have hst : warp L h / 4 < 2 := by omega
  obtain ⟨d, s, acc, mask, hsi⟩ := id hsrc
  have hlead : src.1 / L.block = h / L.block := by
    rw [← (mma_s ht hsi hsc hS' hst _ hsc).2]
    rfl
  have hdone := s_doneBefore ht hH.s hh hw hsrc hlead hcnt.le (tLd_lt hld)
  obtain ⟨value, hres⟩ := hv hsi hsc hdone (hdone.done hX.tcCommit) _ hsc
  have hla : Tmem.Pair.Access L X (h, i) (tcDataCell32 L h a j) :=
    .inr (.inl ⟨j, loadCell32 hld hj⟩)
  exact ⟨src, value, s_readSource hp ht hH.p hH.p2 hH.s hh hw hld hj hsrc hsc hcnt hlast
    (fun cta r hr hcov rel hrel => .inl (hlive hla cta r hr hcov rel hrel)), .inl hres, hsrc⟩

/-- **A correction load register's source is an MMA**, given the values of the MMAs writing the
loaded cell that completed before the load. -/
theorem corr_source (hp : Pre p L m) {K : Kernel} {A : List Assumption}
    (hX : Consistent L K A m X) (ht : TcThread L X) (hH : TcHandoffs L X)
    (hlive : AccessLive L X) {h i a j : Nat}
    (hv : ∀ {x d s acc mask}, X.MmaIssue x d s acc mask → X.MmaCell x (tcDataCell32 L h a j) →
      DoneBefore L X x (h, i) → CompletedValues L A X x)
    {vals : List Value} (hh : h < L.threads)
    (h8 : 8 ≤ warp L h) (h12 : warp L h < 12) (hld : X.TLd (h, i) a vals .s32x32b)
    (hj : j < vals.length) :
    ∃ src value, ReadSource L X .ld src (h, i) (tcDataCell32 L h a j) ∧
      Wrote L A X src (tcDataCell32 L h a j) value ∧ MmaEv X src := by
  have hR : OReady L X := oready ht hH
  obtain ⟨st, -, hcells, -, -⟩ := ht.corr_ld hh h8 h12 hld
  have hO := hcells j hj
  obtain ⟨x0, hx0, hxc0, hn⟩ := ht.corr_cover hh h8 h12 hld hj hO
  obtain ⟨src, hsrc, hsc, hF, hlast⟩ := last_mma ht (fun x => pPolls L X x.1 st x.2)
    (fun g k k' hk => takeCnt_mono _ (X.tr g) hk) hx0 hxc0
  have hcnt : pPolls L X src.1 st src.2 = pArr L X h st i := hF.trans hn
  obtain ⟨d, s, acc, mask, hsi⟩ := id hsrc
  have hcs : src.1 / L.block = (tcDataCell32 L h a j).cta := mma_cta ht hsi hsc hO
  have hdone : DoneBefore L X src (h, i) :=
    hR hh h8 h12 (.inl hld) hcells hsrc ⟨_, hsc, hO⟩ hcs hcnt.le
  obtain ⟨value, hres⟩ := hv hsi hsc hdone (hdone.done hX.tcCommit) _ hsc
  have hla : Tmem.Pair.Access L X (h, i) (tcDataCell32 L h a j) :=
    .inr (.inl ⟨j, loadCell32 hld hj⟩)
  exact ⟨src, value, o_readSource hp ht hH.p hR hh h8 h12 hld hj hO hsrc hsc hcnt hlast
    (fun cta r hr hcov rel hrel => .inl (hlive hla cta r hr hcov rel hrel)), .inl hres, hsrc⟩

/-! ## The accumulator sources of the MMAs -/

/-- A write is live until an MMA accessing its cell. -/
theorem sourceLive (hlive : AccessLive L X) {i src : EvId} {cell : Cell}
    (ha : X.MmaAccess i cell) : SourceLive L X src i cell :=
  fun cta r hr hcov release hrel => .inl (hlive (.inl ha) cta r hr hcov release hrel)

theorem sCommits_mono {g st k k' : Nat} (h : k ≤ k') :
    sCommits L X g st k ≤ sCommits L X g st k' :=
  takeCnt_mono _ _ h

theorem pPolls_mono {g st k k' : Nat} (h : k ≤ k') : pPolls L X g st k ≤ pPolls L X g st k' := by
  unfold pPolls okPolls
  exact takeCnt_mono _ _ h

/-- Two MMAs of one thread with the same accumulator, in program order, are a D→D pipelined
pair. -/
theorem mma_pipe (ht : TcThread L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec}
    {acc acc' : Bool} {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask)
    (hy : X.MmaIssue y d' s' acc' mask') (hthr : x.1 = y.1) (hlt : x.2 < y.2)
    (hacc : SameAccumulator d s d' s') : Pipelined L X .dWrite x .dWrite y := by
  obtain ⟨hg, -⟩ := ht.mma_cells hx
  have hyl : y.2 < (X.tr y.1).length := mmaEv_lt ⟨_, _, _, _, hy⟩
  exact ⟨⟨⟨hg, hthr ▸ hg, by rw [hthr]⟩, by rw [hthr]⟩,
    .inl (mmaEv_baseCausality ⟨_, _, _, _, hx⟩ hthr hlt hyl), d, s, acc, mask, d', s', acc',
    mask', hx, hy, hacc⟩

/-- **The accumulator source of a QK MMA at its last writer**: the last MMA `K` of its thread
before it writing the cell, after as many commits to the stage's S-full object. -/
theorem qk_accSource_last (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat} (hst : st < 2) (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell)
    (hS' : InS st cell) {K : Nat} (hK : K < i.2) (hcK : X.MmaCell (i.1, K) cell)
    (hcnt : sCommits L X i.1 st K = sCommits L X i.1 st i.2)
    (hmax : ∀ k, k < i.2 ∧ X.MmaCell (i.1, k) cell → k ≤ K) :
    ReadSource L X .acc (i.1, K) i cell := by
  obtain ⟨dK, sK, aK, mK, -, -, hiK, -⟩ := id hcK
  have hxm : MmaEv X i := ⟨_, _, _, _, hi⟩
  have hKm : MmaEv X (i.1, K) := ⟨_, _, _, _, hiK⟩
  have hcell : cell.cta = i.1 / L.block := (mma_s ht hi hc hS' hst cell hc).2
  refine readSource_acc.mpr ⟨fun h => by simp only [Prod.ext_iff] at h; omega, .inl hcK,
    .inl (.inr (mma_pipe ht hiK hi rfl hK (ht.mma_acc hiK hi hcK hc rfl hst (.inl ⟨hS', hS'⟩)))),
    fun other hwo => ?_, sourceLive hlive (.inl hc)⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d', s', acc', mask', -, -, hoi, -⟩ := id hm
    have hco := (mma_s ht hoi hm hS' hst cell hm).2
    have hthr : other.1 = i.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl hxm) (by rw [← hco, ← hcell])
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    rcases Nat.lt_trichotomy k K with hlt | rfl | hgt
    · exact .inr (.inr (.inl (.inl (.inr (mma_pipe ht hoi hiK rfl hlt
        (ht.mma_acc hoi hiK hm hcK rfl hst (.inl ⟨hS', hS'⟩)))))))
    · exact .inl rfl
    · rcases Nat.lt_trichotomy k i.2 with h | h | h
      · exact absurd (hmax k ⟨h, hm⟩) (by omega)
      · exact .inr (.inl (Prod.ext rfl h))
      · exact .inr (.inr (.inr (.inr (mma_pipe ht hi hoi rfl h
          (ht.mma_acc hi hoi hc hm rfl hst (.inl ⟨hS', hS'⟩))))))
  · obtain ⟨g, k⟩ := other
    obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases h8 : 8 ≤ warp L g
    · obtain ⟨st', -, hOc, -⟩ := ht.corr_st hgl h8 hgw hst'
      have := hOc j' hj'
      rw [← hceq] at this
      unfold InO at this
      unfold InS at hS'
      omega
    have hw' : warp L g < 8 := by omega
    have hP' := (ht.soft_st hgl hw' hst').1 j' hj'
    rw [← hceq] at hP'
    have hws : warp L g / 4 = st := by
      unfold InP at hP'
      unfold InS at hS'
      omega
    have hcta : cell.cta = g / L.block := by rw [hceq]; rfl
    by_cases hle : sPolls L X g st k ≤ sCommits L X i.1 st i.2
    · obtain ⟨hq1, hq2⟩ := ht.qk_polls hst hKm hcK hS'
      simp only at hq1 hq2
      refine .inr (.inr (.inl (.inr (.inl (store_done ht hH.p hH.p2 hgl hw' hst' hKm ?_ ?_ ?_)))))
      · show i.1 / L.block = _
        rw [← hcell, hcta]
      · rw [hws]
        show _ ≤ pPolls L X i.1 st K
        omega
      · intro _
        rw [hws]
        show _ ≤ p2Polls L X i.1 st K
        omega
    · exact .inr (.inr (.inr (.inl (s_doneBefore ht hH.s hgl hw' hxm
        (by rw [← hcell, hcta]) (by rw [hws]; omega) (tSt_lt hst')))))

/-- **The accumulator source of a QK MMA**: the last MMA of its thread before it writing the
cell. -/
theorem qk_accSource (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat}
    (hst : st < 2) (hi : X.MmaIssue i d s true mask) (hc : X.MmaCell i cell)
    (hS' : InS st cell) :
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ ReadSource L X .acc (i.1, k) i cell := by
  classical
  obtain ⟨k0, hk0, hc0, hcnt0⟩ := ht.qk_acc hst hi hc hS'
  let Q : Nat → Prop := fun k => k < i.2 ∧ X.MmaCell (i.1, k) cell
  have hQ : Q (Nat.findGreatest Q i.2) := Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, hc0⟩
  have hmax : ∀ k, Q k → k ≤ Nat.findGreatest Q i.2 := fun k hk => Nat.le_findGreatest hk.1.le hk
  obtain ⟨hK, hcK⟩ := hQ
  have hm1 := sCommits_mono (L := L) (X := X) (g := i.1) (st := st) (hmax k0 ⟨hk0, hc0⟩)
  have hm2 := sCommits_mono (L := L) (X := X) (g := i.1) (st := st) hK.le
  exact ⟨_, hK, hcK, qk_accSource_last ht hH hlive hst hi hc hS' hK hcK (by omega) hmax⟩

/-- **The accumulator source of a PV MMA in its tile**: the last MMA `K` of its thread before it
writing the cell, when it is of the same tile. -/
theorem pv_accSource_tile (ht : TcThread L X) (hP : PReadyHandoff L X)
    (hR : OReady L X) (hlive : AccessLive L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {st : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell) (hO : InO st cell) {K : Nat}
    (hK : K < i.2) (hcK : X.MmaCell (i.1, K) cell)
    (htile : pPolls L X i.1 st K = pPolls L X i.1 st i.2)
    (hmax : ∀ k, k < i.2 ∧ X.MmaCell (i.1, k) cell → k ≤ K) :
    ReadSource L X .acc (i.1, K) i cell := by
  obtain ⟨dK, sK, aK, mK, -, -, hiK, -⟩ := id hcK
  have hxm : MmaEv X i := ⟨_, _, _, _, hi⟩
  have hKm : MmaEv X (i.1, K) := ⟨_, _, _, _, hiK⟩
  have hcell : cell.cta = i.1 / L.block := (mma_o ht hi hc hO cell hc).2
  refine readSource_acc.mpr ⟨fun h => by simp only [Prod.ext_iff] at h; omega, .inl hcK,
    .inl (.inr (mma_pipe ht hiK hi rfl hK (ht.mma_acc hiK hi hcK hc rfl hst (.inr ⟨hO, hO⟩)))),
    fun other hwo => ?_, sourceLive hlive (.inl hc)⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d', s', acc', mask', -, -, hoi, -⟩ := id hm
    have hco := (mma_o ht hoi hm hO cell hm).2
    have hthr : other.1 = i.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl hxm) (by rw [← hco, ← hcell])
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    rcases Nat.lt_trichotomy k K with hlt | rfl | hgt
    · exact .inr (.inr (.inl (.inl (.inr (mma_pipe ht hoi hiK rfl hlt
        (ht.mma_acc hoi hiK hm hcK rfl hst (.inr ⟨hO, hO⟩)))))))
    · exact .inl rfl
    · rcases Nat.lt_trichotomy k i.2 with h | h | h
      · exact absurd (hmax k ⟨h, hm⟩) (by omega)
      · exact .inr (.inl (Prod.ext rfl h))
      · exact .inr (.inr (.inr (.inr (mma_pipe ht hi hoi rfl h
          (ht.mma_acc hi hoi hc hm rfl hst (.inr ⟨hO, hO⟩))))))
  · obtain ⟨g, k⟩ := other
    obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    have h8 : 8 ≤ warp L g := by
      by_contra h8
      have hP' := (ht.soft_st hgl (by omega) hst').1 j' hj'
      rw [← hceq] at hP'
      unfold InP at hP'
      unfold InO at hO
      omega
    have hO' : InO st (tcDataCell32 L g a' j') := hceq ▸ hO
    have hcta : cell.cta = g / L.block := by rw [hceq]; rfl
    by_cases hle : pArr L X g st k + 1 ≤ pPolls L X i.1 st i.2
    · exact .inr (.inr (.inl (.inr (.inl (o_store_done ht hP hgl h8 hgw hst hst' hj' hO'
        hKm (by show i.1 / L.block = _; rw [← hcell, hcta])
        (by show _ ≤ pPolls L X i.1 st K; omega))))))
    · exact .inr (.inr (.inr (.inl (o_done_store ht hR hgl h8 hgw hst' hj' hO' hxm
        ⟨_, hc, hO⟩ (by rw [← hcell, hcta]) (by omega)))))

/-- **The rescale.** A correction store of credit `q` is the accumulator source of the first PV
MMA of tile `q` writing its cell (`hfirst`). -/
theorem o_accSource_store (hp : Pre p L m) (ht : TcThread L X)
    (hP : PReadyHandoff L X) (hR : OReady L X) {h i a j st : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warp L h) (h12 : warp L h < 12)
    (hs : X.TSt (h, i) a vals .s32x32b) (hj : j < vals.length) (hO : InO st (tcDataCell32 L h a j))
    {c : EvId} (hc : MmaEv X c) (hcc : X.MmaCell c (tcDataCell32 L h a j))
    (hcnt : pPolls L X c.1 st c.2 = pArr L X h st i + 1)
    (hfirst : ∀ x, MmaEv X x → X.MmaCell x (tcDataCell32 L h a j) →
      pArr L X h st i + 1 ≤ pPolls L X x.1 st x.2 → x = c ∨ c.2 < x.2)
    (hlive : SourceLive L X (h, i) c (tcDataCell32 L h a j)) :
    ReadSource L X .acc (h, i) c (tcDataCell32 L h a j) := by
  have hst : st < 2 := by
    obtain ⟨st', hst', hcells, -⟩ := ht.corr_st hh h8 h12 hs
    have := hcells j hj
    unfold InO at this hO
    omega
  obtain ⟨dc, sc, accc, maskc, hci⟩ := hc
  have hcs := mma_cta ht hci hcc hO
  obtain ⟨pcs, hsget⟩ := id hs
  have hne : (h, i) ≠ c := by
    rintro rfl
    obtain ⟨pc', hp⟩ := hci
    rw [hsget] at hp
    cases hp
  refine readSource_acc.mpr ⟨hne, .inr (.inl (storeCell32 hs hj)),
    .inr (.inl (o_store_done ht hP hh h8 h12 hst hs hj hO ⟨_, _, _, _, hci⟩ hcs (by omega))),
    fun other hwo => ?_, hlive⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco := mma_cta ht hoi hm hO
    have hthr : c.1 = other.1 := ht.tc_one ⟨_, _, _, _, hci⟩ (.inl ⟨_, _, _, _, hoi⟩)
      (by rw [hco, hcs])
    by_cases hle : pPolls L X other.1 st other.2 ≤ pArr L X h st i
    · exact .inr (.inr (.inl (.inl (.inl (o_done_store ht hR hh h8 h12 hs hj hO
        ⟨_, _, _, _, hoi⟩ ⟨_, hm, hO⟩ hco hle)))))
    · rcases hfirst other ⟨_, _, _, _, hoi⟩ hm (by omega) with rfl | hlt
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (mma_writeBefore ht hci hoi hthr hlt
          (ht.mma_acc hci hoi hcc hm rfl hst (.inr ⟨hO, hO⟩)))))
  · obtain ⟨hthr, a', vals', j', hst', hj', hceq⟩ := store_corr hp ht hh h8 h12 hO hst hstc
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    have hO' : InO st (tcDataCell32 L g a' j') := hceq ▸ hO
    rcases Nat.lt_trichotomy (pArr L X g st k) (pArr L X g st i) with hlt | heq | hgt
    · have hki : k < i := lt_of_count_lt hlt
      obtain ⟨pck, hkget⟩ := id hst'
      exact .inr (.inr (.inl (WriteBefore.of_pipe hst' ⟨⟨hh, hh, rfl⟩, rfl⟩
        (.inl (baseCausality_tc hkget rfl hki (tSt_lt hs))) (.inr ⟨a, vals, _, hs⟩))))
    · exact .inl (by rw [ht.corr_st_one hh h8 h12 hst' hs hj' hj hceq.symm hO' heq])
    · exact .inr (.inr (.inr (.inl (o_done_store ht hR hh h8 h12 hst' hj' hO' ⟨_, _, _, _, hci⟩
        ⟨_, hcc, hO⟩ hcs (by omega)))))

/-- **ORescaleSkip.** When no store of credit `q` writes a cell of stage `st`'s accumulator, the
last PV MMA of tile `q - 1` writing it (`src`) is the accumulator source of the first PV MMA of
tile `q` writing it (`c`). -/
theorem o_accSource_skip (ht : TcThread L X) (hP : PReadyHandoff L X) (hR : OReady L X)
    {st : Nat} {cell : Cell} (hO : InO st cell)
    (hst : st < 2) {src c : EvId} (hsrc : MmaEv X src) (hsc : X.MmaCell src cell)
    (hc : MmaEv X c) (hcc : X.MmaCell c cell)
    (hcnt : pPolls L X c.1 st c.2 = pPolls L X src.1 st src.2 + 1)
    (hlast : ∀ x, MmaEv X x → X.MmaCell x cell →
      pPolls L X x.1 st x.2 ≤ pPolls L X src.1 st src.2 → x = src ∨ x.2 < src.2)
    (hfirst : ∀ x, MmaEv X x → X.MmaCell x cell →
      pPolls L X src.1 st src.2 + 1 ≤ pPolls L X x.1 st x.2 → x = c ∨ c.2 < x.2)
    (hskip : ∀ g k a j : Nat, ∀ vals : List Value, X.TSt (g, k) a vals .s32x32b → j < vals.length →
      tcDataCell32 L g a j = cell → pArr L X g st k ≠ pPolls L X src.1 st src.2)
    (hlive : SourceLive L X src c cell) : ReadSource L X .acc src c cell := by
  obtain ⟨ds, ss, accs, masks, hsi⟩ := hsrc
  obtain ⟨dc, sc, accc, maskc, hci⟩ := hc
  have hcs := mma_cta ht hsi hsc hO
  have hcc' := mma_cta ht hci hcc hO
  have hthr : src.1 = c.1 := ht.tc_one ⟨_, _, _, _, hsi⟩ (.inl ⟨_, _, _, _, hci⟩)
    (by rw [hcs, hcc'])
  have hsrc_c : src.2 < c.2 := by
    have : pPolls L X src.1 st src.2 < pPolls L X c.1 st c.2 := by omega
    rw [hthr] at this
    unfold pPolls okPolls at this
    exact lt_of_count_lt this
  have hacc := ht.mma_acc hsi hci hsc hcc rfl hst (.inr ⟨hO, hO⟩)
  refine readSource_acc.mpr ⟨fun he => by rw [he] at hsrc_c; omega, .inl hsc,
    .inl (mma_writeBefore ht hsi hci hthr hsrc_c hacc), fun other hwo => ?_, hlive⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d, s, acc, mask, -, -, hoi, -⟩ := id hm
    have hco := mma_cta ht hoi hm hO
    by_cases hle : pPolls L X other.1 st other.2 ≤ pPolls L X src.1 st src.2
    · have hthr' : other.1 = src.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl ⟨_, _, _, _, hsi⟩)
        (by rw [hco, hcs])
      rcases hlast other ⟨_, _, _, _, hoi⟩ hm hle with rfl | hlt
      · exact .inl rfl
      · exact .inr (.inr (.inl (.inl (mma_writeBefore ht hoi hsi hthr' hlt
          (ht.mma_acc hoi hsi hm hsc rfl hst (.inr ⟨hO, hO⟩))))))
    · have hthr' : c.1 = other.1 := ht.tc_one ⟨_, _, _, _, hci⟩ (.inl ⟨_, _, _, _, hoi⟩)
        (by rw [hco, hcc'])
      rcases hfirst other ⟨_, _, _, _, hoi⟩ hm (by omega) with rfl | hlt
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (mma_writeBefore ht hci hoi hthr' hlt
          (ht.mma_acc hci hoi hcc hm rfl hst (.inr ⟨hO, hO⟩)))))
  · obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases h8 : 8 ≤ warp L other.1
    · have hO' : InO st (tcDataCell32 L other.1 a' j') := hceq ▸ hO
      have hcta : cell.cta = other.1 / L.block := by rw [hceq]; rfl
      have hq := hskip other.1 other.2 a' j' vals' hst' hj' hceq.symm
      rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
      · exact .inr (.inr (.inl (.inr (.inl (o_store_done ht hP hgl h8 hgw hst hst' hj' hO'
          ⟨_, _, _, _, hsi⟩ (by rw [hcs, hcta]) (by omega))))))
      · exact .inr (.inr (.inr (.inl (o_done_store ht hR hgl h8 hgw hst' hj' hO'
          ⟨_, _, _, _, hci⟩ ⟨_, hcc, hO⟩ (by rw [hcc', hcta]) (by omega)))))
    · have := (ht.soft_st hgl (by omega) hst').1 j' hj'
      rw [← hceq] at this
      unfold InP at this
      unfold InO at hO
      omega

/-- **The accumulator source of a PV MMA**: the last MMA of its thread before it writing the cell,
or, for the first MMA of a tile writing the cell, the rescale store of the cell. -/
theorem pv_accSource (hp : Pre p L m) (ht : TcThread L X) (hP : PReadyHandoff L X)
    (hR : OReady L X) (hlive : AccessLive L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {mask : List Nat} {cell : Cell}
    {st : Nat} (hst : st < 2) (hi : X.MmaIssue i d s true mask) (hc : X.MmaCell i cell)
    (hO : InO st cell) :
    ∃ src, ReadSource L X .acc src i cell ∧
      ((src.1 = i.1 ∧ src.2 < i.2 ∧ X.MmaCell src cell) ∨ StoreCell L X src cell) := by
  classical
  obtain ⟨k0, hk0, hc0, hcnt0⟩ := ht.pv_acc hi hc hO
  let Q : Nat → Prop := fun k => k < i.2 ∧ X.MmaCell (i.1, k) cell
  have hQ : Q (Nat.findGreatest Q i.2) := Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, hc0⟩
  have hmax : ∀ k, Q k → k ≤ Nat.findGreatest Q i.2 := fun k hk => Nat.le_findGreatest hk.1.le hk
  set K := Nat.findGreatest Q i.2
  obtain ⟨hK, hcK⟩ := hQ
  obtain ⟨dK, sK, aK, mK, -, -, hiK, -⟩ := id hcK
  have hm1 := pPolls_mono (L := L) (X := X) (g := i.1) (st := st) (hmax k0 ⟨hk0, hc0⟩)
  have hm2 := pPolls_mono (L := L) (X := X) (g := i.1) (st := st) hK.le
  have hxm : MmaEv X i := ⟨_, _, _, _, hi⟩
  have hKm : MmaEv X (i.1, K) := ⟨_, _, _, _, hiK⟩
  have hcell : cell.cta = i.1 / L.block := (mma_o ht hi hc hO cell hc).2
  have hthr_of : ∀ x : EvId, MmaEv X x → X.MmaCell x cell → x.1 = i.1 := by
    intro x hx hcx
    obtain ⟨d', s', acc', mask', hx'⟩ := hx
    have hco := (mma_o ht hx' hcx hO cell hcx).2
    exact ht.tc_one ⟨_, _, _, _, hx'⟩ (.inl hxm) (by rw [← hco, ← hcell])
  have hcorr : ∀ {g k a j : Nat} {vals : List Value}, X.TSt (g, k) a vals .s32x32b →
      j < vals.length → tcDataCell32 L g a j = cell →
      g < L.threads ∧ 8 ≤ warp L g ∧ warp L g < 12 := by
    intro g k a j vals hs hj hceq
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hs)
    refine ⟨hgl, ?_, hgw⟩
    by_contra h8
    have hP' := (ht.soft_st hgl (by omega) hs).1 j hj
    rw [hceq] at hP'
    unfold InP at hP'
    unfold InO at hO
    omega
  by_cases htile : pPolls L X i.1 st K = pPolls L X i.1 st i.2
  · exact ⟨(i.1, K), pv_accSource_tile ht hP hR hlive hst hi hc hO hK hcK htile hmax,
      .inl ⟨rfl, hK, hcK⟩⟩
  · have hfirst : ∀ x, MmaEv X x → X.MmaCell x cell →
        pPolls L X i.1 st K + 1 ≤ pPolls L X x.1 st x.2 → x = i ∨ i.2 < x.2 := by
      intro x hx hcx hle
      have hx1 := hthr_of x hx hcx
      rcases Nat.lt_trichotomy x.2 i.2 with h | h | h
      · exfalso
        have hq := hmax x.2 ⟨h, by rw [← hx1]; exact hcx⟩
        have := pPolls_mono (L := L) (X := X) (g := i.1) (st := st) hq
        rw [hx1] at hle
        omega
      · exact .inl (Prod.ext hx1 h)
      · exact .inr h
    by_cases hex : ∃ g k a j, ∃ vals : List Value, X.TSt (g, k) a vals .s32x32b ∧
        j < vals.length ∧ tcDataCell32 L g a j = cell ∧ pArr L X g st k = pPolls L X i.1 st K
    · obtain ⟨g, k, a, j, vals, hs, hj, hceq, hpa⟩ := hex
      obtain ⟨hgl, h8, hgw⟩ := hcorr hs hj hceq
      subst hceq
      exact ⟨(g, k), o_accSource_store hp ht hP hR hgl h8 hgw hs hj hO hxm hc
        (by omega) (fun x hx hcx hle => hfirst x hx hcx (by rw [← hpa]; exact hle))
        (sourceLive hlive (.inl hc)), .inr (storeCell32 hs hj)⟩
    · have hlast : ∀ x, MmaEv X x → X.MmaCell x cell →
          pPolls L X x.1 st x.2 ≤ pPolls L X (i.1, K).1 st (i.1, K).2 →
          x = (i.1, K) ∨ x.2 < (i.1, K).2 := by
        intro x hx hcx hle
        have hx1 := hthr_of x hx hcx
        simp only at hle ⊢
        rcases Nat.lt_trichotomy x.2 K with h | h | h
        · exact .inr h
        · exact .inl (Prod.ext hx1 h)
        · exfalso
          by_cases hxi : x.2 < i.2
          · exact absurd (hmax x.2 ⟨hxi, by rw [← hx1]; exact hcx⟩) (by omega)
          · have := pPolls_mono (L := L) (X := X) (g := i.1) (st := st)
              (show i.2 ≤ x.2 by omega)
            rw [hx1] at hle
            omega
      exact ⟨(i.1, K), o_accSource_skip ht hP hR hO hst hKm hcK hxm hc (by simp only; omega)
        hlast (fun x hx hcx hle => hfirst x hx hcx hle)
        (fun g k a j vals hs hj hceq hpa => hex ⟨g, k, a, j, vals, hs, hj, hceq, hpa⟩)
        (sourceLive hlive (.inl hc)), .inl ⟨rfl, hK, hcK⟩⟩

/-- **The accumulator source of an accumulating MMA**: an earlier MMA of its thread writing the
cell, or a correction store of the cell. -/
theorem accSource (hp : Pre p L m) (ht : TcThread L X) (hH : TcHandoffs L X)
    (hlive : AccessLive L X) {i : EvId} {d : Nat}
    {s : OperandSpec} {mask : List Nat} {cell : Cell} (hi : X.MmaIssue i d s true mask)
    (hc : X.MmaCell i cell) :
    ∃ src, ReadSource L X .acc src i cell ∧
      ((src.1 = i.1 ∧ src.2 < i.2 ∧ X.MmaCell src cell) ∨ StoreCell L X src cell) := by
  obtain ⟨-, -, st, hst, h | h⟩ := ht.mma_cells hi
  · obtain ⟨k, hk, hck, hsrc⟩ := qk_accSource ht hH hlive hst hi hc (h cell hc).1
    exact ⟨_, hsrc, .inl ⟨rfl, hk, hck⟩⟩
  · exact pv_accSource hp ht hH.p (oready ht hH) hlive hst hi hc (h cell hc).1

/-! ## The sources of the PV MMAs' A operands -/

section
variable (hp : Pre p L m) (ht : TcThread L X) (hH : TcHandoffs L X) {mma : EvId} {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} {cellO : Cell} {st : Nat}
    (hmi : X.MmaIssue mma d s acc mask) (hmo : X.MmaCell mma cellO) (hO : InO st cellO)
    {index pos h i a j : Nat} {vals : List Value}
    (ha : aCell s index = some (tcDataCell32 L h a j, pos)) (hh : h < L.threads)
    (hw : warp L h < 8) (hs : X.TSt (h, i) a vals .s32x32b) (hj : j < vals.length)
    (htile : sPolls L X h (warp L h / 4) i = pPolls L X mma.1 (warp L h / 4) mma.2)
include hp ht hH hmi hmo hO ha hh hw hs hj htile

/-- **PPublished: order.** The softmax store of tile `u` of a cell the PV MMA of tile `u` reads is
written before the MMA, and every other write of the cell is ordered with the read. -/
theorem p_aRead :
    WriteBefore L X (h, i) mma ∧ ∀ other, TmemWrite L X other (tcDataCell32 L h a j) →
      other = (h, i) ∨ other = mma ∨ WriteBefore L X other (h, i) ∨ DoneBefore L X mma other ∨
        Pipelined L X .aRead mma .dWrite other ∨ Pipelined L X .aRead mma .cpWrite other := by
  obtain ⟨hP1, hcom, haT, hA⟩ := ht.pv_polls hmi hmo hO
  obtain ⟨hPc, hcta, hhi⟩ := hA index _ pos ha
  obtain ⟨hcells, hlh, hs1, -⟩ := ht.soft_st hh hw hs
  have hPj := hcells j hj
  have hsteq : st = warp L h / 4 := by
    unfold InP at hPc hPj
    omega
  subst hsteq
  have hst : warp L h / 4 < 2 := by omega
  have hS' : InS (warp L h / 4) (tcDataCell32 L h a j) := by
    unfold InP at hPc
    exact ⟨by omega, hPc.2⟩
  have hcm : mma.1 / L.block = h / L.block := hcta.symm
  refine ⟨.inr (.inl (store_done ht hH.p hH.p2 hh hw hs ⟨_, _, _, _, hmi⟩ hcm (by omega)
    fun hall => by rw [htile, hhi (hall j hj)])), fun other hwo => ?_⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d', s', acc', mask', -, -, hoi, -⟩ := id hm
    have hco : other.1 / L.block = h / L.block := by
      rw [← (mma_s ht hoi hm hS' hst _ hm).2]
      rfl
    have hthr : mma.1 = other.1 := ht.tc_one ⟨_, _, _, _, hmi⟩ (.inl ⟨_, _, _, _, hoi⟩)
      (by rw [hco, hcm])
    by_cases hle : sCommits L X other.1 (warp L h / 4) other.2 + 1 ≤
        sPolls L X h (warp L h / 4) i
    · exact .inr (.inr (.inl (.inl (.inl (s_doneBefore ht hH.s hh hw ⟨_, _, _, _, hoi⟩
        (by rw [hco]) hle (tSt_lt hs))))))
    · have hlt := ht.pv_qk hst ⟨_, _, _, _, hmi⟩ ⟨_, _, _, _, hoi⟩ hthr hmo hO hm hS' (by omega)
      have hgl := (ht.mma_cells hmi).1
      exact .inr (.inr (.inr (.inr (.inl ⟨⟨⟨hgl, hthr ▸ hgl, by rw [hthr]⟩, by rw [hthr]⟩,
        .inl (mmaEv_baseCausality ⟨_, _, _, _, hmi⟩ hthr hlt (mmaEv_lt ⟨_, _, _, _, hoi⟩)),
        ⟨d, s, acc, mask, hmi, haT⟩, d', s', acc', mask', hoi⟩))))
  · obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases hc8 : 8 ≤ warp L other.1
    · obtain ⟨st', hst'2, hOc, -⟩ := ht.corr_st hgl hc8 hgw hst'
      have := hOc j' hj'
      rw [← hceq] at this
      unfold InO at this
      unfold InP at hPj
      omega
    have hw' : warp L other.1 < 8 := by omega
    have hP' := (ht.soft_st hgl hw' hst').1 j' hj'
    rw [← hceq] at hP'
    have hsteq : warp L h / 4 = warp L other.1 / 4 := by
      unfold InP at hP' hPj
      omega
    have hthr : h = other.1 := soft_cell_thread hp hsteq hceq
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    rcases Nat.lt_trichotomy (sPolls L X h (warp L h / 4) k)
      (sPolls L X h (warp L h / 4) i) with hlt | heq | hgt
    · have hki : k < i := lt_of_count_lt hlt
      obtain ⟨pck, hkget⟩ := hst'
      exact .inr (.inr (.inl (.inr (.inl ⟨⟨a', vals', _, pck, hkget⟩, .inr (.inr
        ⟨⟨⟨hh, hh, rfl⟩, rfl⟩, .inl (baseCausality_tc hkget rfl hki (tSt_lt hs)),
          ⟨a', vals', _, pck, hkget⟩, a, vals, _, hs⟩)⟩))))
    · exact .inl (by rw [ht.soft_st_one hh hw hst' hs hj' hj hceq.symm heq])
    · have hlk := tSt_lt hst'
      exact .inr (.inr (.inr (.inl (s_doneBefore ht hH.s hh hw ⟨_, _, _, _, hmi⟩
        hcm (by omega) hlk))))

/-- **PPublished.** The softmax store of tile `u` is the read source of the A-operand byte of the
PV MMA of tile `u` at its cell (`ReadSource .a`), given that the store is live at the MMA. -/
theorem p_aReadSource (hlive : SourceLive L X (h, i) mma (tcDataCell32 L h a j)) :
    ReadSource L X .a (h, i) mma (tcDataCell32 L h a j) := by
  obtain ⟨hwb, hother⟩ := p_aRead hp ht hH hmi hmo hO ha hh hw hs hj htile
  have hne : (h, i) ≠ mma := by
    intro heq
    have h12 := (ht.mma_cells hmi).2.1
    rw [← heq] at h12
    simp only at h12
    omega
  refine readSource_a.mpr ⟨hne, .inr (.inl ⟨a, vals, .s32x32b, j, hs, hj, ?_⟩), hwb,
    fun other hwo => ?_, hlive⟩
  · exact (tcDataCell_s32x32b _ _ _ _).symm
  rcases hother other hwo with h1 | h1 | h1 | h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inr (.inl h1)))
  · exact .inr (.inr (.inr (.inr (.inl h1))))
  · exact .inr (.inr (.inr (.inr (.inr h1))))

end

/-- The softmax thread of stage `st` whose row holds cell `c`. -/
@[expose]
def cellThread (L : Launch) (st : Nat) (c : Cell) : Nat := c.cta * L.block + 128 * st + c.lane

/-- The softmax thread of a cell of the first 128 lanes of a lane's CTA. -/
theorem cellThread_spec (hp : Pre p L m) {g st : Nat} {c : Cell} (hst : st < 2)
    (hl : c.lane < 128) (hg : g < L.threads) (hc : c.cta = g / L.block) :
    cellThread L st c < L.threads ∧ warp L (cellThread L st c) = 4 * st + c.lane / 32 ∧
      cellThread L st c / L.block = c.cta ∧ tcDataCell32 L (cellThread L st c) 0 c.column = c := by
  have hb := hp.block
  obtain ⟨cta, lane, col⟩ := c
  dsimp only at hl hc ⊢
  unfold cellThread warp
  unfold Launch.threads at hg ⊢
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq]
  rw [hb] at hc hg ⊢
  have hlt : g / 512 < L.grid := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hg
  have : (cta + 1) * 512 ≤ L.grid * 512 := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at this
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **The store a PV MMA reads an A byte from**: the softmax lane of the cell's row stored the
cell in the MMA's tile. -/
theorem pvAStore (hp : Pre p L m) (ht : TcThread L X) (hP : PReadyHandoff L X) {i : EvId}
    {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {index pos : Nat} {cell : Cell}
    (hi : X.MmaIssue i d s acc mask) (ha : aCell s index = some (cell, pos)) :
    ∃ cellO st, st < 2 ∧ X.MmaCell i cellO ∧ InO st cellO ∧
    ∃ h k a j, ∃ vals : List Value, h < L.threads ∧ warp L h < 8 ∧
      X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧ cell = tcDataCell32 L h a j ∧
      sPolls L X h (warp L h / 4) k = pPolls L X i.1 (warp L h / 4) i.2 := by
  obtain ⟨c0, hc0⟩ := ht.mma_cell hi
  obtain ⟨hgx, -, st, hst, hcs | hcs⟩ := ht.mma_cells hi
  · have hnone := ht.qk_smem hst hi hc0 (hcs c0 hc0).1
    simp [aCell, hnone] at ha
  obtain ⟨hO, -⟩ := hcs c0 hc0
  refine ⟨c0, st, hst, hc0, hO, ?_⟩
  obtain ⟨hP1, -, haT, hA⟩ := ht.pv_polls hi hc0 hO
  obtain ⟨hPc, hcta, hhigh⟩ := hA index cell pos ha
  have hlane := ht.a_lane hi ha
  obtain ⟨hhl, hhw, hhc, hcell⟩ := cellThread_spec hp hst hlane hgx hcta
  set h := cellThread L st cell
  have hhw8 : warp L h < 8 := by omega
  have hhst : warp L h / 4 = st := by omega
  have hlh : h / L.block = i.1 / L.block := by rw [hhc, hcta]
  have hxm : MmaEv X i := ⟨_, _, _, _, hi⟩
  have hin := mma_in ht hxm
  have hP' : InP (warp L h / 4) (tcDataCell32 L h 0 cell.column) := by
    rw [hcell, hhst]; exact hPc
  refine ⟨h, ?_⟩
  rw [hhst]
  obtain ⟨u, hu⟩ : ∃ u, pPolls L X i.1 st i.2 = u + 1 := ⟨pPolls L X i.1 st i.2 - 1, by omega⟩
  rw [hu]
  by_cases hH : InPHigh st cell
  · have hp2 := hhigh hH
    obtain ⟨b, mk, inst, hbw, hbu⟩ := ht.elected hhl hhw8 hxm hlh.symm (u := u)
      (by rw [hhst]; omega)
    have hH' : InPHigh (warp L h / 4) (tcDataCell32 L h 0 cell.column) := by
      rw [hcell, hhst]; exact hH
    obtain ⟨k', a', j', vals', -, hst', hj', hceq, hsp⟩ := ht.soft_high hhw8 hbw hP' hH'
    rw [hhst, hbu] at hsp
    exact ⟨k', a', j', vals', hhl, hhw8, hst', hj', by rw [hceq, hcell], hsp⟩
  · obtain ⟨j, pc, p, acq, sc, -, hwj, hcnt⟩ := MbarRing.UnitHandoff.exists_poll
      (X := X) (m := Tm.pFull L (i.1 / L.block) st) (h := i.1) (f := i.2)
      (c := u) (by rw [← hu]; exact le_refl _)
    obtain ⟨e, he, hsy⟩ := hP (i.1 / L.block) st hst i.1 j pc p acq sc _ hin hwj hcnt h
      ⟨hhl, hlh, .inl ⟨hhw8, hhst⟩⟩
    obtain ⟨rs, ⟨tx, cnt, pce, hev⟩, -⟩ := id hsy
    have hev' : X.get (h, e) = some ⟨pce,
        .arrive (Tm.pFull L (h / L.block) (warp L h / 4)) tx cnt true rs⟩ := by
      rw [hlh, hhst]
      exact hev
    have hH' : ¬ InPHigh (warp L h / 4) (tcDataCell32 L h 0 cell.column) := by
      rw [hcell, hhst]; exact hH
    obtain ⟨k', a', j', vals', -, hst', hj', hceq, hsp⟩ := ht.soft_low hhw8 hev' hP' hH'
    refine ⟨k', a', j', vals', hhl, hhw8, hst', hj', by rw [hceq, hcell], ?_⟩
    rw [hhst] at hsp
    rw [hsp]
    unfold pArr
    rw [hlh, he]

/-! ## Every required Tensor Memory read has a source -/

/-- **Every required Tensor Memory read has a read source with a value**, given the values of the
completed MMAs and the allocation's liveness. -/
theorem source_safe (hp : Pre p L m) {A : List Assumption} (hX : Consistent L kernel A m X)
    (ht : TcThread L X) (hH : TcHandoffs L X) (hlive : AccessLive L X)
    (hv : ∀ i d s acc mask, X.MmaIssue i d s acc mask → CompletedValues L A X i) :
    SourceSafe L A X := by
  refine sourceSafe_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨h, i⟩ j cell hcell
    obtain ⟨a, vals, hld, hj, rfl⟩ := ht.loadCell hcell
    obtain ⟨hh, h12⟩ := ht.tc_role (.inl hld)
    by_cases h8 : warp L h < 8
    · obtain ⟨src, v, h1, h2, -⟩ := soft_source hp hX ht hH hlive
        (fun hx _ _ => hv _ _ _ _ _ hx) hh h8 hld hj
      exact ⟨src, v, h1, h2⟩
    · obtain ⟨src, v, h1, h2, -⟩ := corr_source hp hX ht hH hlive
        (fun hx _ _ => hv _ _ _ _ _ hx) hh (by omega) h12 hld hj
      exact ⟨src, v, h1, h2⟩
  · rintro i cell hd ⟨d, s, mask, row, col, hi, hrc⟩
    have hc := ht.mma_reads hi hrc
    obtain ⟨src, hsrc, ⟨hs1, hs2, hcs⟩ | ⟨a, vals, sh, j, hst, hj, hceq⟩⟩ :=
      accSource hp ht hH hlive hi hc
    · obtain ⟨g', k'⟩ := src
      simp only at hs1 hs2
      subst hs1
      obtain ⟨dK, sK, aK, mK, rowK, colK, hiK, hposK⟩ := id hcs
      obtain ⟨hacc, hw⟩ := ht.same_write hiK hi rfl hcs hc
      have hds : X.async.mmaDone (i.1, k') = true :=
        hX.mmaCompletion (i.1, k') i ⟨rfl, hs2, mma_pipe ht hiK hi rfl hs2 hacc,
          _, _, _, _, _, _, _, _, hiK, hi, hw, rowK, colK, cell, hposK⟩ hd
      obtain ⟨v, hres⟩ := hv _ _ _ _ _ hiK hds cell hcs
      exact ⟨_, v, hsrc, .inl hres⟩
    · exact ⟨_, vals[j], hsrc,
        .inr (.inl ⟨a, vals, sh, j, hst, List.getElem?_eq_getElem hj, hceq⟩)⟩
  · rintro i cell hd ha
    obtain ⟨d, s, acc, mask, index, pos, hi, hac⟩ := id ha
    obtain ⟨cellO, st, hst, hco, hO, h, k, a, j, vals, hh, hw, hs, hj, rfl, hu⟩ :=
      pvAStore hp ht hH.p hi hac
    refine ⟨(h, k), vals[j], p_aReadSource hp ht hH hi hco hO hac hh hw hs hj hu
      (sourceLive hlive (.inr (.inr ha))), .inr (.inl
      ⟨a, vals, _, j, hs, List.getElem?_eq_getElem hj, (tcDataCell_s32x32b _ _ _ _).symm⟩)⟩

/-! ## The MMA instructions -/

/-- **The operands of a QK MMA.** -/
theorem qk_spec_eq {g k st u : Nat} {j : Fin 8} (h : Qk L X g k st u j) {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, k) d s acc mask) :
    d = 128 * st ∧ mask = [0, 0, 0, 0] ∧ acc = (j.val != 0) ∧
      s = ⟨qkDsc, qkA L st j, qkB L (2 * u % 3) j, g / L.block, g / L.block, none, {}⟩ := by
  obtain ⟨ha, hb⟩ := h.descs hi
  obtain ⟨pc, da, db, he⟩ := h.issue
  obtain ⟨pc', he'⟩ := hi
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
  simp only at ha hb
  exact ⟨rfl, rfl, rfl, by rw [ha, hb]⟩

/-- **The operands of a PV MMA.** -/
theorem pv_spec_eq {g k st u : Nat} {j : Fin 8} (h : Pv L X g k st u j) {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, k) d s acc mask) :
    d = 256 + 128 * st ∧ mask = [0, 0, 0, 0] ∧ acc = (j.val != 0 || u != 0) ∧
      s = ⟨pvDsc, pvB L ((2 * u + 1) % 3) j, pvB L ((2 * u + 1) % 3) j, g / L.block, g / L.block,
        some (128 * st + 64 + 8 * j.val), {}⟩ := by
  have hb := h.descs hi
  obtain ⟨pc, db, he⟩ := h.issue
  obtain ⟨pc', he'⟩ := hi
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
  simp only at hb
  exact ⟨rfl, rfl, rfl, by rw [hb]⟩

/-- **The shared bytes of a QK MMA's operands.** -/
theorem qk_bytes (hp : Pre p L m) {g k st u : Nat} {j : Fin 8} (h : Qk L X g k st u j) {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, k) d s acc mask)
    {index : Nat} (hx : index < 4096) :
    (∃ off, off < 32768 ∧ s.byteLoc .a index =
      some ⟨.shared, g / L.block, L.sharedBase + 3072 + 32768 * st + off⟩) ∧
    ∃ off, off < 32768 ∧ s.byteLoc .b index =
      some ⟨.shared, g / L.block, L.sharedBase + 68608 + 32768 * (2 * u % 3) + off⟩ := by
  obtain ⟨-, -, -, rfl⟩ := qk_spec_eq h hi
  have hs := hp.shared.1
  have hj := j.isLt
  constructor
  · obtain ⟨off, ho, e⟩ := qk_a_byteLoc (s := ⟨qkDsc, qkA L st j, qkB L (2 * u % 3) j, g / L.block,
      g / L.block, none, {}⟩) rfl rfl rfl (base := L.sharedBase + 3072 + 32768 * st +
      16384 * (j.val / 4)) (j := j.val % 4) rfl (by omega) (by omega) hx
    refine ⟨16384 * (j.val / 4) + off, by omega, ?_⟩
    rw [e, Nat.add_assoc]
  · obtain ⟨off, ho, e⟩ := qk_b_byteLoc (s := ⟨qkDsc, qkA L st j, qkB L (2 * u % 3) j, g / L.block,
      g / L.block, none, {}⟩) rfl rfl (base := L.sharedBase + 68608 + 32768 * (2 * u % 3) +
      16384 * (j.val / 4)) (j := j.val % 4) rfl (by omega) (by omega) hx
    refine ⟨16384 * (j.val / 4) + off, by omega, ?_⟩
    rw [e, Nat.add_assoc]

/-- **The shared bytes of a PV MMA's B operand.** -/
theorem pv_bytes (hp : Pre p L m) {g k st u : Nat} {j : Fin 8} (h : Pv L X g k st u j) {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, k) d s acc mask)
    {index : Nat} (hx : index < 4096) :
    s.byteLoc .a index = none ∧
    ∃ off, off < 32768 ∧ s.byteLoc .b index =
      some ⟨.shared, g / L.block, L.sharedBase + 68608 + 32768 * ((2 * u + 1) % 3) + off⟩ := by
  obtain ⟨-, -, -, rfl⟩ := pv_spec_eq h hi
  have hs := hp.shared.1
  refine ⟨?_, pv_b_byteLoc (s := ⟨pvDsc, pvB L ((2 * u + 1) % 3) j, pvB L ((2 * u + 1) % 3) j,
    g / L.block, g / L.block, some (128 * st + 64 + 8 * j.val), {}⟩) rfl rfl
    (base := L.sharedBase + 68608 + 32768 * ((2 * u + 1) % 3)) (j := j.val) rfl j.isLt (by omega)
    hx⟩
  unfold OperandSpec.byteLoc
  simp only [Option.isSome_some, and_self, ↓reduceIte, ite_self]

theorem kDesc_encoded {a : Nat} (h : a < 2 ^ 18) (h16 : a % 16 = 0) : SharedEncoded (kDesc a) :=
  ⟨h, (by decide : (16 : Nat) < 2 ^ 18), (by decide : (1024 : Nat) < 2 ^ 18), h16, by simp [kDesc],
      by simp [kDesc]⟩

theorem mnDesc_encoded {a : Nat} (h : a < 2 ^ 18) (h16 : a % 16 = 0) :
    SharedEncoded (mnDesc a) :=
  ⟨h, (by decide : (16384 : Nat) < 2 ^ 18), (by decide : (1024 : Nat) < 2 ^ 18), h16, by simp
      [mnDesc], by simp [mnDesc]⟩

/-- Every MMA is a QK or PV MMA of the MMA lane (`MmaFacts.mma`, with the issuer's warp from
`TcThread.mma_cells`). -/
theorem mma_qkpv (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hT : TcThread L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) :
    ∃ st < 2, ∃ u, ∃ j : Fin 8, Qk L X i.1 i.2 st u j ∨ Pv L X i.1 i.2 st u j := by
  obtain ⟨hg, hw, -⟩ := hT.mma_cells hi
  obtain ⟨pc, he⟩ := id hi
  exact ht.mma.mma (Frame.lt_of_get hX he) hw he rfl

/-- **Every MMA has the issue shape.** -/
theorem issueShape (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hT : TcThread L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) : IssueShape L i d s mask := by
  have hm := (Mma.actualMmaOwnership hX hi).2
  obtain ⟨st, hst, u, j, h⟩ := mma_qkpv hX ht hT hi
  have hg : i.1 < L.threads := (hT.mma_cells hi).1
  have hsh := hp.shared
  have hj := j.isLt
  have hn : ∀ x, x % 3 < 3 := fun x => Nat.mod_lt _ (by decide)
  rcases h with h | h
  · have hb := fun index hx => qk_bytes hp h (index := index) hi hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := qk_spec_eq h hi
    have hn2 := hn (2 * u)
    have hspec : Spec128 ⟨qkDsc, qkA L st j, qkB L (2 * u % 3) j, i.1 / L.block, i.1 / L.block,
        none, {}⟩ (i.1 / L.block) := ⟨.inl rfl, rfl, rfl⟩
    refine ⟨hg, qkDsc_valid, (by decide : OutputMaskValid .one [0, 0, 0, 0]), hm, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
    · exact kDesc_encoded (by omega) (by omega)
    · exact kDesc_encoded (by omega) (by omega)
    · exact .inl (by omega)
    · intro a ha; cases ha
    · show 128 * st % 2 ^ 16 + 128 ≤ 512
      omega
    · intro op index hx
      have hx' : index < 4096 := by rw [opBytes hspec] at hx; exact hx
      obtain ⟨⟨o1, -, e1⟩, o2, -, e2⟩ := hb index hx'
      cases op
      · exact .inl ⟨_, e1⟩
      · exact .inl ⟨_, e2⟩
  · have hb := fun index hx => pv_bytes hp h (index := index) hi hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := pv_spec_eq h hi
    have hn2 := hn (2 * u + 1)
    have hspec : Spec128 ⟨pvDsc, pvB L ((2 * u + 1) % 3) j, pvB L ((2 * u + 1) % 3) j,
        i.1 / L.block, i.1 / L.block, some (128 * st + 64 + 8 * j.val), {}⟩ (i.1 / L.block) :=
      ⟨.inr rfl, rfl, rfl⟩
    refine ⟨hg, pvDsc_valid, (by decide : OutputMaskValid .one [0, 0, 0, 0]), hm, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
    · exact mnDesc_encoded (by omega) (by omega)
    · exact mnDesc_encoded (by omega) (by omega)
    · exact .inl (by omega)
    · intro a _ hh
      have : halfDatapath pvDsc = true := hh
      exact absurd this (by decide)
    · show (256 + 128 * st) % 2 ^ 16 + 128 ≤ 512
      omega
    · intro op index hx
      have hx' : index < 4096 := by rw [opBytes hspec] at hx; exact hx
      obtain ⟨-, o2, -, e2⟩ := hb index hx'
      cases op
      · refine .inr ⟨rfl, ?_⟩
        unfold aCell
        simp only [Option.bind_some]
        rw [ite_eq_left]
        · exact ⟨_, rfl⟩
        · refine ⟨pvDsc_valid, ?_, ?_, .inl ⟨rfl, by omega⟩⟩
          · show index / 32 < 128
            omega
          · show (128 * st + 64 + 8 * j.val) % 2 ^ 16 + 8 ≤ 512
            omega
      · exact .inl ⟨_, e2⟩

/-- **No MMA reuses a collector.** -/
theorem collectorSafe (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hT : TcThread L X) : CollectorSafe X :=
  collectorSafe_of_noReuse fun i d s acc mask hi => by
    obtain ⟨st, -, u, j, h⟩ := mma_qkpv hX ht hT hi
    rcases h with h | h
    · obtain ⟨-, -, -, rfl⟩ := qk_spec_eq h hi
      exact ⟨rfl, rfl⟩
    · obtain ⟨-, -, -, rfl⟩ := pv_spec_eq h hi
      exact ⟨rfl, rfl⟩

/-! ## `TcThread` from the thread facts -/

section derive
variable (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hx : TcExtra L X)
include hX ht hx

/-- Every MMA is a QK or a PV MMA of the MMA lane, with its operands. -/
theorem mma_kind {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) :
    i.1 < L.threads ∧ warp L i.1 = 12 ∧ mask = [0, 0, 0, 0] ∧ ∃ st < 2, ∃ u, ∃ j : Fin 8,
      (Qk L X i.1 i.2 st u j ∧ d = 128 * st ∧
        s = ⟨qkDsc, qkA L st j, qkB L (2 * u % 3) j, i.1 / L.block, i.1 / L.block, none, {}⟩) ∨
      (Pv L X i.1 i.2 st u j ∧ d = 256 + 128 * st ∧
        s = ⟨pvDsc, pvB L ((2 * u + 1) % 3) j, pvB L ((2 * u + 1) % 3) j, i.1 / L.block,
          i.1 / L.block, some (128 * st + 64 + 8 * j.val), {}⟩) := by
  have hw := hx.mma_role hi
  obtain ⟨pc, he⟩ := id hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨st, hst, u, j, h | h⟩ := ht.mma.mma hg hw he rfl
  · obtain ⟨hd, hm, -, hs⟩ := qk_spec_eq h hi
    exact ⟨hg, hw, hm, st, hst, u, j, .inl ⟨h, hd, hs⟩⟩
  · obtain ⟨hd, hm, -, hs⟩ := pv_spec_eq h hi
    exact ⟨hg, hw, hm, st, hst, u, j, .inr ⟨h, hd, hs⟩⟩

end derive

/-- Two issues at one event are one issue. -/
theorem issue_uniq {i : EvId} {d d' : Nat} {s s' : OperandSpec} {a a' : Bool}
    {mk mk' : List Nat} (h1 : X.MmaIssue i d s a mk) (h2 : X.MmaIssue i d' s' a' mk') :
    d = d' ∧ s = s' ∧ a = a' ∧ mk = mk' := by
  obtain ⟨pc, e1⟩ := h1
  obtain ⟨pc', e2⟩ := h2
  rw [e1] at e2
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at e2
  exact ⟨e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2⟩

/-- The cells of a 128 × 128 MMA without lane masks. -/
theorem cell_of {i : EvId} {d : Nat} {s : OperandSpec} {a : Bool} {c : Nat} (hs : Spec128 s c)
    (hb : d + 128 ≤ 512) (hi : X.MmaIssue i d s a [0, 0, 0, 0]) {cell : Cell}
    (hc : X.MmaCell i cell) : ∃ row col, row < 128 ∧ col < 128 ∧ cell = ⟨c, row, d + col⟩ := by
  obtain ⟨d', s', a', m', row, col, hi', hw⟩ := hc
  obtain ⟨rfl, rfl, -, rfl⟩ := issue_uniq hi hi'
  rw [writeCell_zero hs hb] at hw
  obtain ⟨hr, hcl, rfl⟩ := resultCell_128_iff hs hb hw
  exact ⟨row, col, hr, hcl, rfl⟩

/-- The A cells of a PV MMA. -/
theorem pv_aCell {b : TcShared.Descriptor} {c st index pos : Nat} {j : Fin 8} {cell : Cell}
    (hst : st < 2)
    (h : aCell ⟨pvDsc, b, b, c, c, some (128 * st + 64 + 8 * j.val), {}⟩ index = some (cell, pos)) :
    cell.cta = c ∧ cell.lane < 128 ∧ 128 * st + 64 + 8 * j.val ≤ cell.column ∧
      cell.column < 128 * st + 64 + 8 * j.val + 8 := by
  have hj := j.isLt
  have hhd : halfDatapath pvDsc = false := by decide
  have hk : (pvDsc.kind.k * pvDsc.kind.width) = 32 := rfl
  have hm : (128 * st + 64 + 8 * j.val) % 2 ^ 16 = 128 * st + 64 + 8 * j.val := by omega
  unfold aCell at h
  simp only [Option.bind_some, hhd, Bool.false_eq_true, ↓reduceIte, ite_self, hk, hm] at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, Nat.mod_lt _ (by decide), by simp, by simp; omega⟩

theorem qk_spec128 (L : Launch) (c st u : Nat) (j : Fin 8) :
    Spec128 ⟨qkDsc, qkA L st j, qkB L (2 * u % 3) j, c, c, none, {}⟩ c := ⟨.inl rfl, rfl, rfl⟩

theorem pv_spec128 (L : Launch) (c st u : Nat) (j : Fin 8) :
    Spec128 ⟨pvDsc, pvB L ((2 * u + 1) % 3) j, pvB L ((2 * u + 1) % 3) j, c, c,
      some (128 * st + 64 + 8 * j.val), {}⟩ c := ⟨.inr rfl, rfl, rfl⟩

/-- A 128 × 128 MMA's result cells are equal for equal bases and CTAs. -/
theorem resultCell_eq {s s' : OperandSpec} {c base : Nat} (hs : Spec128 s c) (hs' : Spec128 s' c)
    (hb : base + 128 ≤ 512) (row col : Nat) :
    resultCell s base row col = resultCell s' base row col := by
  by_cases h : row < 128 ∧ col < 128
  · rw [resultCell_128 hs hb h.1 h.2, resultCell_128 hs' hb h.1 h.2]
  · cases h1 : resultCell s base row col with
    | some cell =>
      exact absurd ⟨(resultCell_128_iff hs hb h1).1, (resultCell_128_iff hs hb h1).2.1⟩ h
    | none =>
      cases h2 : resultCell s' base row col with
      | none => rfl
      | some cell =>
        exact absurd ⟨(resultCell_128_iff hs' hb h2).1, (resultCell_128_iff hs' hb h2).2.1⟩ h

section derive
variable (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (hx : TcExtra L X)
include hX ht hx

/-- **An MMA is a QK MMA writing a stage's scores or a PV MMA writing its accumulator.** -/
theorem mma_class {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) :
    i.1 < L.threads ∧ warp L i.1 = 12 ∧ mask = [0, 0, 0, 0] ∧ Spec128 s (i.1 / L.block) ∧
    ∃ st < 2, ∃ u, ∃ j : Fin 8,
      (Qk L X i.1 i.2 st u j ∧ d = 128 * st ∧ s.aTmem = none ∧
        ∀ cell, X.MmaCell i cell → InS st cell ∧ cell.cta = i.1 / L.block) ∨
      (Pv L X i.1 i.2 st u j ∧ d = 256 + 128 * st ∧
        s = ⟨pvDsc, pvB L ((2 * u + 1) % 3) j, pvB L ((2 * u + 1) % 3) j, i.1 / L.block,
          i.1 / L.block, some (128 * st + 64 + 8 * j.val), {}⟩ ∧
        ∀ cell, X.MmaCell i cell → InO st cell ∧ cell.cta = i.1 / L.block) := by
  obtain ⟨hg, hw, hm, st, hst, u, j, ⟨h, hd, hs⟩ | ⟨h, hd, hs⟩⟩ := mma_kind hX ht hx hi
  · subst hd hs hm
    refine ⟨hg, hw, rfl, qk_spec128 L _ st u j, st, hst, u, j, .inl ⟨h, rfl, rfl, ?_⟩⟩
    intro cell hc
    obtain ⟨row, col, hr, hcl, rfl⟩ := cell_of (qk_spec128 L _ st u j) (by omega) hi hc
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  · subst hd hs hm
    refine ⟨hg, hw, rfl, pv_spec128 L _ st u j, st, hst, u, j, .inr ⟨h, rfl, rfl, ?_⟩⟩
    intro cell hc
    obtain ⟨row, col, hr, hcl, rfl⟩ := cell_of (pv_spec128 L _ st u j) (by omega) hi hc
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩

end derive

theorem kvPolls_mono {g k k' : Nat} (h : k ≤ k') : kvPolls L X g k ≤ kvPolls L X g k' := by
  unfold kvPolls okPolls
  have h1 := takeCnt_mono (okPoll (Tm.bar L (g / L.block) 32)) (X.tr g) h
  have h2 := takeCnt_mono (okPoll (Tm.bar L (g / L.block) 40)) (X.tr g) h
  have h3 := takeCnt_mono (okPoll (Tm.bar L (g / L.block) 48)) (X.tr g) h
  omega

/-- **`TcThread` from the thread facts and the facts `TcExtra` adds.** -/
theorem tcThread (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hx : TcExtra L X) : TcThread L X where
  toTcExtra := hx
  no_cp := fun ⟨_, _⟩ c ⟨_, he⟩ => ht.mma.no_cp c (Frame.lt_of_get hX he) he rfl
  no_shift := fun ⟨_, _⟩ c ⟨_, he⟩ => ht.mma.no_shift c (Frame.lt_of_get hX he) he rfl
  mma_cells := by
    intro i d s acc mask hi
    obtain ⟨hg, hw, -, -, st, hst, -, -, ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩⟩ := mma_class hX ht hx hi
    · exact ⟨hg, hw, st, hst, .inl h⟩
    · exact ⟨hg, hw, st, hst, .inr h⟩
  mma_acc := by
    intro i i' d d' st s s' acc acc' mask mask' cell cell' hi hi' hc hc' hcta _ hreg
    obtain ⟨-, -, -, h1, s1, hb1, u1, j1, ⟨-, hd1, -, hC1⟩ | ⟨-, hd1, -, hC1⟩⟩ :=
      mma_class hX ht hx hi <;>
    obtain ⟨-, -, -, h2, s2, hb2, u2, j2, ⟨-, hd2, -, hC2⟩ | ⟨-, hd2, -, hC2⟩⟩ :=
      mma_class hX ht hx hi' <;>
    · obtain ⟨r1, e1⟩ := hC1 cell hc
      obtain ⟨r2, e2⟩ := hC2 cell' hc'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases hreg with ⟨r3, r4⟩ | ⟨r3, r4⟩ <;> simp only [InS, InO] at r1 r2 r3 r4 <;> omega
      · rcases h1.dsc with h | h <;> rcases h2.dsc with h' | h' <;> rw [h, h'] <;> rfl
      · rcases h1.dsc with h | h <;> rcases h2.dsc with h' | h' <;> rw [h, h'] <;> rfl
      · rw [h1.low, h2.low, ← e1, ← e2, hcta]
      · rw [h1.high, h2.high, ← e1, ← e2, hcta]
  qk_polls := by
    rintro i cell st hst ⟨d, s, acc, mask, hi⟩ hc hS
    obtain ⟨-, -, -, -, s1, hb1, u1, j1, ⟨h, -, -, hC⟩ | ⟨-, -, -, hC⟩⟩ := mma_class hX ht hx hi
    · have e := (hC cell hc).1
      have : s1 = st := by simp only [InS] at e hS; omega
      subst this
      have := h.com; have := h.p; have := h.p2
      omega
    · have e := (hC cell hc).1
      simp only [InS, InO] at e hS
      omega
  pv_polls := by
    intro i d s acc mask cell st hi hc hO
    obtain ⟨-, -, -, -, s1, hs1, u1, j1, ⟨-, -, -, hC⟩ | ⟨h, -, hs, hC⟩⟩ := mma_class hX ht hx hi
    · have e := (hC cell hc).1
      simp only [InS, InO] at e hO
      omega
    · have e := (hC cell hc).1
      have : s1 = st := by simp only [InO] at e hO; omega
      subst this hs
      have hp1 := h.p; have hc1 := h.com; have hp2 := h.p2
      refine ⟨by omega, by omega, rfl, fun index c pos ha => ?_⟩
      obtain ⟨hcc, -, hlo, hhi⟩ := pv_aCell hs1 ha
      have hj := j1.isLt
      refine ⟨⟨by omega, by omega⟩, hcc, fun hH => ?_⟩
      simp only [InPHigh] at hH
      have h5 : 5 < j1.val := by omega
      simp only [h5, ↓reduceIte] at hp2
      omega
  pv_qk := by
    rintro i i' cell cell' st hst ⟨d, s, acc, mask, hi⟩ ⟨d', s', acc', mask', hi'⟩ hthr hc hO hc'
      hS hle
    obtain ⟨-, -, -, -, s1, hb1, u1, j1, ⟨-, -, -, hC⟩ | ⟨h, -, -, hC⟩⟩ := mma_class hX ht hx hi
    · have e := (hC cell hc).1
      simp only [InS, InO] at e hO
      omega
    obtain ⟨-, -, -, -, s2, hb2, u2, j2, ⟨h', -, -, hC'⟩ | ⟨-, -, -, hC'⟩⟩ := mma_class hX ht hx hi'
    swap
    · have e := (hC' cell' hc').1
      simp only [InS, InO] at e hS
      omega
    have e1 := (hC cell hc).1
    have e2 := (hC' cell' hc').1
    have : s1 = st := by simp only [InO] at e1 hO; omega
    subst this
    have : s2 = s1 := by simp only [InS] at e2 hS; omega
    subst this
    have hp := h.p
    have hc2 := h'.com
    have hu : u1 + 1 ≤ u2 := by omega
    by_contra hge
    have hge' : i'.2 ≤ i.2 := by omega
    rcases Nat.lt_or_ge s2 1 with h0 | h1
    · have k1 := h.kv
      have k2 := h'.kv
      rw [← hthr] at k2
      have := kvPolls_mono (L := L) (X := X) (g := i.1) hge'
      omega
    · have l1 := h.el (by omega)
      have l2 := h'.el
      rw [← hthr] at l2
      have hs2 : s2 = 1 := by omega
      subst hs2
      simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at l2
      have := takeCnt_mono isElectEv (X.tr i.1) hge'
      unfold elections at l1 l2
      omega
  mma_reads := by
    intro i d s acc mask row col cell hi h
    obtain ⟨-, -, hm, hs, st, hb1, -, -, ⟨-, hd, -, -⟩ | ⟨-, hd, -, -⟩⟩ := mma_class hX ht hx hi <;>
    · subst hm
      exact ⟨d, s, acc, _, row, col, hi, by rw [writeCell_zero hs (by omega)]; exact h⟩
  mma_cell := by
    intro i d s acc mask hi
    obtain ⟨-, -, hm, hs, st, hb1, -, -, ⟨-, hd, -, -⟩ | ⟨-, hd, -, -⟩⟩ := mma_class hX ht hx hi <;>
    · subst hm
      exact ⟨_, d, s, acc, _, 0, 0, hi, by
        rw [writeCell_zero hs (by omega), resultCell_128 hs (by omega) (by decide) (by decide)]⟩
  qk_smem := by
    intro i d st s acc mask cell _ hi hc hS
    obtain ⟨-, -, -, -, s1, hb1, -, -, ⟨-, -, ha, -⟩ | ⟨-, -, -, hC⟩⟩ := mma_class hX ht hx hi
    · exact ha
    · have e := (hC cell hc).1
      simp only [InS, InO] at e hS
      omega
  soft_p := by
    intro h i pc tx cnt rel sc hw he
    exact ht.soft.p_gate (st := ⟨warp L h / 4, by omega⟩) (Frame.lt_of_get hX he) hw he rfl
  same_write := by
    intro i i' d d' s s' acc acc' mask mask' cell hi hi' hthr hc hc'
    obtain ⟨-, -, hm1, h1, s1, hb1, u1, j1, ⟨-, hd1, -, hC1⟩ | ⟨-, hd1, -, hC1⟩⟩ :=
      mma_class hX ht hx hi <;>
    obtain ⟨-, -, hm2, h2, s2, hb2, u2, j2, ⟨-, hd2, -, hC2⟩ | ⟨-, hd2, -, hC2⟩⟩ :=
      mma_class hX ht hx hi' <;>
    · have r1 := (hC1 cell hc).1
      have r2 := (hC2 cell hc').1
      simp only [InS, InO] at r1 r2
      first
        | omega
        | (have hdd : d = d' := by omega
           subst hdd hm1 hm2
           rw [hthr] at h1
           refine ⟨⟨rfl, ?_, ?_, by rw [h1.low, h2.low], by rw [h1.high, h2.high]⟩,
             fun row col => ?_⟩
           · rcases h1.dsc with h | h <;> rcases h2.dsc with h' | h' <;> rw [h, h'] <;> rfl
           · rcases h1.dsc with h | h <;> rcases h2.dsc with h' | h' <;> rw [h, h'] <;> rfl
           · rw [writeCell_zero h1 (by omega), writeCell_zero h2 (by omega),
               resultCell_eq h1 h2 (by omega)])
  a_lane := by
    intro i d s acc mask index pos c hi ha
    obtain ⟨-, -, -, -, s1, hs1, u1, j1, ⟨-, -, hn, -⟩ | ⟨-, -, hs, -⟩⟩ := mma_class hX ht hx hi
    · simp [aCell, hn] at ha
    · subst hs
      exact (pv_aCell hs1 ha).2.1

/-! ## The classes -/

/-- **ERR-TMEM-RACE (writes)**: no two Tensor Memory writes of one cell are unordered. -/
theorem noWrites (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hx : TcExtra L X)
    (hH : TcHandoffs L X) : ¬ WritesUnsafe L X :=
  writes_safe hp (tcThread hX ht hx) hH

/-- **ERR-TMEM-RACE (reads)**: no MMA read of a Tensor Memory cell is unordered with a write of
the cell. -/
theorem noReads (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hx : TcExtra L X)
    (hH : TcHandoffs L X) : ¬ ReadsUnsafe L X :=
  reads_safe hp (tcThread hX ht hx) hH

/-- **ERR-TMEM-READ-SOURCE**: every required Tensor Memory read has a read source with a value,
given the allocation's liveness (`AccessLive`, `Protocol/Tmem.lean`) and the values of the
completed MMAs (`Protocol/Values/{Score,Pv}.lean`). -/
theorem noSource (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hx : TcExtra L X)
    (hH : TcHandoffs L X) (hlive : AccessLive L X)
    (hv : ∀ i d s acc mask, X.MmaIssue i d s acc mask → CompletedValues L Assumptions.all X i) :
    ¬ SourceUnsafe L Assumptions.all X :=
  fun h => h (source_safe hp hX (tcThread hX ht hx) hH hlive hv)

/-- **ERR-TC-MMA**, given the values of the completed MMAs (`Protocol/Values/{Score,Pv}.lean`):
every MMA has its issue shape, no `tcgen05.cp` is issued and no collector is reused. -/
theorem noInstruction_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (_hl : LocalSafety L m X) (hx : TcExtra L X)
    (hv : ∀ i d s acc mask, X.MmaIssue i d s acc mask → CompletedValues L Assumptions.all X i) :
    ¬ InstructionUnsafe L Assumptions.all X := fun hn =>
  have hT := tcThread hX ht hx
  hn ⟨fun _ _ _ _ _ hi => ⟨issueShape hp hX ht hT hi, hv _ _ _ _ _ hi⟩,
    fun _ _ hcp => absurd hcp (hT.no_cp _ _), collectorSafe hX ht hT⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol

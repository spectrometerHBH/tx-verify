-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Exec.Execution.EventFrameSource
public import Lemmas.Hw.Register.RegisterFrame
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

/-! ## Generated tables -/

/-- A predicate register tagged `.pred` (a carried-tag entry). -/
abbrev prd (r : Nat) : Nat × VTag := (r, .pred)

/-- The carried tags at each correction site (generated). -/
@[expose] def qList : List (Nat × List (Nat × VTag)) := [
  (7747, [(7277, .bits 32)]),
  (7752, [(1613, .bits 32), (1612, .bits 32), (7277, .bits 32)]),
  (7754, [(1613, .bits 32), (1612, .bits 32), (7277, .bits 32)]),
  (7761, [(1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32)]),
  (7762, [(1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7267, .bits 32)]),
  (7781, [prd 685, (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7142, .bits 32), (7270, .bits 32)]),
  (7785, [prd 685, (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7142, .bits 32), (5878, .bits 32)]),
  (7789, [prd 685, (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7142, .bits 32), (5881, .bits 32)]),
  (7793, [prd 685, (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7142, .bits 32), (5884, .bits 32)]),
  (7797, [prd 685, (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7142, .bits 32), (5887, .bits 32)]),
  (7801, [prd 685, (1616, .bits 32), (1613, .bits 32), (1612, .bits 32), (7277, .bits 32),
    (7142, .bits 32), (7271, .bits 32)]),
  (7821, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    (1621, .bits 32)]),
  (7823, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    prd 697, (1621, .bits 32), (7269, .bits 32)]),
  (7844, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    prd 703, prd 704, prd 705, prd 706, (7270, .bits 32), prd 707]),
  (7847, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    prd 703, prd 704, prd 705, (5899, .bits 32), prd 706]),
  (7850, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    prd 703, prd 704, (5902, .bits 32), prd 705]),
  (7853, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    prd 703, (5905, .bits 32), prd 704]),
  (7856, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1619, .bits 32), (7273, .bits 32), (7268, .bits 32),
    (5908, .bits 32), prd 703]),
  (7859, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (7271, .bits 32), (1619, .bits 32), (7273, .bits 32),
    (7268, .bits 32)]),
  (7873, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7142, .bits 32), (1623, .bits 32), (7273, .bits 32)]),
  (7880, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7142, .bits 32), (1623, .bits 32)]),
  (7884, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1612, .bits 32),
    (7277, .bits 32), (7152, .bits 32), (7142, .bits 32), (7158, .bits 32), (1623, .bits 32),
    (7275, .bits 32)]),
  (7955, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (9605, .bits 64),
    (1629, .bits 32), (1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (7276, .bits 32), (8991, .bits 64)]),
  (7956, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (9605, .bits 64),
    (1634, .bits 32), (1629, .bits 32), (1631, .bits 32), (1630, .bits 32), (1612, .bits 32),
    (1632, .bits 32), (7276, .bits 32), (8991, .bits 64)]),
  (7959, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1635, .bits 32),
    (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (1631, .bits 32), (1630, .bits 32),
    (1612, .bits 32), (1632, .bits 32), (7276, .bits 32)]),
  (7985, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (1631, .bits 32),
    (1630, .bits 32), (1612, .bits 32), (1632, .bits 32), (1636, .bits 32)]),
  (7987, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (1631, .bits 32),
    (1630, .bits 32), (1612, .bits 32), (1632, .bits 32), (1636, .bits 32)]),
  (7988, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (1631, .bits 32),
    (1630, .bits 32), (1612, .bits 32), (1632, .bits 32), (1636, .bits 32)]),
  (8006, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8007, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8009, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8012, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8038, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8039, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8064, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32),
    (9605, .bits 64), (1634, .bits 32), prd 685, (1618, .bits 32), (7278, .bits 32)]),
  (8065, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8090, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8091, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8116, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8117, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8142, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8143, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8168, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8169, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8194, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32),
    (9605, .bits 64), (1634, .bits 32), prd 685, (1618, .bits 32), (7278, .bits 32)]),
  (8195, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8220, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8221, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8223, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8224, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8225, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8226, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8228, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8231, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8257, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8258, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8283, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8284, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8309, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8310, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8335, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8336, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32),
    (9605, .bits 64), (1634, .bits 32), prd 685, (1618, .bits 32), (7278, .bits 32)]),
  (8361, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8362, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8387, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8388, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8413, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8414, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1618, .bits 32), (7278, .bits 32)]),
  (8439, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8440, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8442, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (7278, .bits 32)]),
  (8443, [(1631, .bits 32), (1630, .bits 32), (1612, .bits 32), (1632, .bits 32),
    (1629, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32), (1635, .bits 32),
    (9605, .bits 64), (1634, .bits 32), prd 685, (1618, .bits 32), (7278, .bits 32)]),
  (8464, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32)]),
  (8465, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32)]),
  (8466, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32)]),
  (8467, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32), (6512, .float .f32)]),
  (8468, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32), (6512, .float .f32)]),
  (8473, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32), (6515, .float .f32)]),
  (8476, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6511, .bits 32), (6515, .float .f32)]),
  (8480, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32)]),
  (8485, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32), (9260, .floatPair .f32), (9261, .floatPair .f32), (9262, .floatPair .f32),
    (9263, .floatPair .f32)]),
  (8492, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32), (9266, .floatPair .f32), (9267, .floatPair .f32)]),
  (8496, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32)]),
  (8499, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32), (6534, .bits 32)]),
  (8504, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32), (6534, .bits 32), (9268, .floatPair .f32), (9269, .floatPair .f32),
    (9270, .floatPair .f32), (9271, .floatPair .f32)]),
  (8511, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32), (9274, .floatPair .f32), (9275, .floatPair .f32), (6534, .bits 32)]),
  (8515, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6511, .bits 32)]),
  (8518, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6553, .bits 32)]),
  (8523, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6553, .bits 32), (9276, .floatPair .f32), (9277, .floatPair .f32), (9278, .floatPair .f32),
    (9279, .floatPair .f32)]),
  (8530, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6553, .bits 32), (9282, .floatPair .f32), (9283, .floatPair .f32)]),
  (8534, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6553, .bits 32)]),
  (8537, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6572, .bits 32)]),
  (8542, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (6572, .bits 32), (9284, .floatPair .f32), (9285, .floatPair .f32), (9286, .floatPair .f32),
    (9287, .floatPair .f32)]),
  (8549, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9290, .floatPair .f32), (9291, .floatPair .f32), (6572, .bits 32)]),
  (8553, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8555, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8560, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9292, .floatPair .f32), (9293, .floatPair .f32), (9294, .floatPair .f32),
    (9295, .floatPair .f32)]),
  (8567, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9298, .floatPair .f32), (9299, .floatPair .f32)]),
  (8570, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8572, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8577, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9300, .floatPair .f32), (9301, .floatPair .f32), (9302, .floatPair .f32),
    (9303, .floatPair .f32)]),
  (8584, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9306, .floatPair .f32), (9307, .floatPair .f32)]),
  (8587, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8589, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8594, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9308, .floatPair .f32), (9309, .floatPair .f32), (9310, .floatPair .f32),
    (9311, .floatPair .f32)]),
  (8601, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9314, .floatPair .f32), (9315, .floatPair .f32)]),
  (8604, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8606, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8611, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9316, .floatPair .f32), (9317, .floatPair .f32), (9318, .floatPair .f32),
    (9319, .floatPair .f32)]),
  (8618, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9322, .floatPair .f32), (9323, .floatPair .f32)]),
  (8621, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8623, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8628, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9324, .floatPair .f32), (9325, .floatPair .f32), (9326, .floatPair .f32),
    (9327, .floatPair .f32)]),
  (8635, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9330, .floatPair .f32), (9331, .floatPair .f32)]),
  (8638, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8640, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8645, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9332, .floatPair .f32), (9333, .floatPair .f32), (9334, .floatPair .f32),
    (9335, .floatPair .f32)]),
  (8652, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9338, .floatPair .f32), (9339, .floatPair .f32)]),
  (8655, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8657, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8662, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9340, .floatPair .f32), (9341, .floatPair .f32), (9342, .floatPair .f32),
    (9343, .floatPair .f32)]),
  (8669, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9346, .floatPair .f32), (9347, .floatPair .f32)]),
  (8672, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8674, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8679, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9348, .floatPair .f32), (9349, .floatPair .f32), (9350, .floatPair .f32),
    (9351, .floatPair .f32)]),
  (8686, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9354, .floatPair .f32), (9355, .floatPair .f32)]),
  (8689, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8691, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8696, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9356, .floatPair .f32), (9357, .floatPair .f32), (9358, .floatPair .f32),
    (9359, .floatPair .f32)]),
  (8703, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9362, .floatPair .f32), (9363, .floatPair .f32)]),
  (8706, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8708, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8713, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9364, .floatPair .f32), (9365, .floatPair .f32), (9366, .floatPair .f32),
    (9367, .floatPair .f32)]),
  (8720, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9370, .floatPair .f32), (9371, .floatPair .f32)]),
  (8723, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8725, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8730, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9372, .floatPair .f32), (9373, .floatPair .f32), (9374, .floatPair .f32),
    (9375, .floatPair .f32)]),
  (8737, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32),
    (9378, .floatPair .f32), (9379, .floatPair .f32)]),
  (8740, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8742, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9259, .floatPair .f32)]),
  (8747, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9380, .floatPair .f32),
    (9259, .floatPair .f32), (9381, .floatPair .f32), (9382, .floatPair .f32),
    (9383, .floatPair .f32)]),
  (8754, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (9386, .floatPair .f32),
    (9387, .floatPair .f32)]),
  (8757, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8758, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8759, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8760, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8761, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8762, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (5967, .bits 32),
    (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32), (6500, .bits 32),
    (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8763, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
    (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8764, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
    (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32)]),
  (8769, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
    (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6795, .float .f32)]),
  (8772, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32), (1629, .bits 32),
    (6500, .bits 32), (6502, .bits 32), (6508, .bits 32), (6504, .bits 32), (6795, .float .f32)]),
  (8776, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32)]),
  (8781, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32), (9392, .floatPair .f32), (9393, .floatPair .f32),
    (9394, .floatPair .f32), (9395, .floatPair .f32)]),
  (8788, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32), (9398, .floatPair .f32), (9399, .floatPair .f32)]),
  (8792, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32)]),
  (8795, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32), (6814, .bits 32)]),
  (8800, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32), (6814, .bits 32), (9400, .floatPair .f32),
    (9401, .floatPair .f32), (9402, .floatPair .f32), (9403, .floatPair .f32)]),
  (8807, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32), (9406, .floatPair .f32), (9407, .floatPair .f32),
    (6814, .bits 32)]),
  (8811, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6502, .bits 32),
    (6508, .bits 32), (6504, .bits 32)]),
  (8814, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6833, .bits 32),
    (6502, .bits 32)]),
  (8819, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6833, .bits 32),
    (6502, .bits 32), (9408, .floatPair .f32), (9409, .floatPair .f32), (9410, .floatPair .f32),
    (9411, .floatPair .f32)]),
  (8826, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6833, .bits 32),
    (6502, .bits 32), (9414, .floatPair .f32), (9415, .floatPair .f32)]),
  (8830, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6500, .bits 32), (6833, .bits 32),
    (6502, .bits 32)]),
  (8833, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6852, .bits 32), (6500, .bits 32)]),
  (8838, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (6852, .bits 32), (6500, .bits 32),
    (9416, .floatPair .f32), (9417, .floatPair .f32), (9418, .floatPair .f32),
    (9419, .floatPair .f32)]),
  (8845, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9422, .floatPair .f32), (9423, .floatPair .f32),
    (6852, .bits 32), (6500, .bits 32)]),
  (8849, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8851, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8856, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9424, .floatPair .f32), (9425, .floatPair .f32),
    (9426, .floatPair .f32), (9427, .floatPair .f32)]),
  (8863, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9430, .floatPair .f32), (9431, .floatPair .f32)]),
  (8866, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8868, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8873, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9432, .floatPair .f32), (9433, .floatPair .f32),
    (9434, .floatPair .f32), (9435, .floatPair .f32)]),
  (8880, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9438, .floatPair .f32), (9439, .floatPair .f32)]),
  (8883, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8885, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8890, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9440, .floatPair .f32), (9441, .floatPair .f32),
    (9442, .floatPair .f32), (9443, .floatPair .f32)]),
  (8897, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9446, .floatPair .f32), (9447, .floatPair .f32)]),
  (8900, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8902, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8907, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9448, .floatPair .f32), (9449, .floatPair .f32),
    (9450, .floatPair .f32), (9451, .floatPair .f32)]),
  (8914, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9454, .floatPair .f32), (9455, .floatPair .f32)]),
  (8917, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8919, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8924, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9456, .floatPair .f32), (9457, .floatPair .f32),
    (9458, .floatPair .f32), (9459, .floatPair .f32)]),
  (8931, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9462, .floatPair .f32), (9463, .floatPair .f32)]),
  (8934, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8936, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8941, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9464, .floatPair .f32), (9465, .floatPair .f32),
    (9466, .floatPair .f32), (9467, .floatPair .f32)]),
  (8948, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9470, .floatPair .f32), (9471, .floatPair .f32)]),
  (8951, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8953, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8958, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9472, .floatPair .f32), (9473, .floatPair .f32),
    (9474, .floatPair .f32), (9475, .floatPair .f32)]),
  (8965, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9478, .floatPair .f32), (9479, .floatPair .f32)]),
  (8968, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8970, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8975, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9480, .floatPair .f32), (9481, .floatPair .f32),
    (9482, .floatPair .f32), (9483, .floatPair .f32)]),
  (8982, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9486, .floatPair .f32), (9487, .floatPair .f32)]),
  (8985, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8987, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (8992, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9488, .floatPair .f32), (9489, .floatPair .f32),
    (9490, .floatPair .f32), (9491, .floatPair .f32)]),
  (8999, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9494, .floatPair .f32), (9495, .floatPair .f32)]),
  (9002, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (9004, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (9009, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9496, .floatPair .f32), (9497, .floatPair .f32),
    (9498, .floatPair .f32), (9499, .floatPair .f32)]),
  (9016, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9502, .floatPair .f32), (9503, .floatPair .f32)]),
  (9019, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (9021, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (9026, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9504, .floatPair .f32), (9505, .floatPair .f32),
    (9506, .floatPair .f32), (9507, .floatPair .f32)]),
  (9033, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32), (9510, .floatPair .f32), (9511, .floatPair .f32)]),
  (9036, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32), (1629, .bits 32)]),
  (9038, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9391, .floatPair .f32)]),
  (9043, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9512, .floatPair .f32), (9391, .floatPair .f32), (9513, .floatPair .f32),
    (9514, .floatPair .f32), (9515, .floatPair .f32)]),
  (9050, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32),
    (9518, .floatPair .f32), (9519, .floatPair .f32)]),
  (9053, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32)]),
  (9054, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32)]),
  (9055, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32)]),
  (9056, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (1653, .float .f32),
    (5967, .bits 32), (1635, .bits 32), (9605, .bits 64), (1634, .bits 32)]),
  (9073, [prd 685, (1618, .bits 32), (1616, .bits 32), (1613, .bits 32), (7077, .bits 32),
    (1653, .float .f32)]),
  (9082, [prd 685, (1618, .bits 32), (1616, .bits 32)]),
  (9089, [prd 685, (1618, .bits 32), (7153, .bits 32), (1616, .bits 32)]),
  (9090, [prd 685, (1618, .bits 32), (7153, .bits 32), (1616, .bits 32), (7279, .bits 32)]),
  (9110, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), prd 748,
    prd 749, prd 750, prd 751, (7282, .bits 32), prd 752]),
  (9113, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), prd 748,
    prd 749, prd 750, (7091, .bits 32), prd 751]),
  (9116, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), prd 748,
    prd 749, (7094, .bits 32), prd 750]),
  (9119, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32), prd 748,
    (7097, .bits 32), prd 749]),
  (9122, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (7100, .bits 32), prd 748]),
  (9125, [(1618, .bits 32), (7283, .bits 32), (7143, .bits 32), (7153, .bits 32),
    (1616, .bits 32)]),
  (9144, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), (1660, .bits 32)]),
  (9146, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 756, (1660, .bits 32),
    (7281, .bits 32)]),
  (9167, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762, prd 763,
    prd 764, prd 765, (7282, .bits 32), prd 766]),
  (9170, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762, prd 763,
    prd 764, (7112, .bits 32), prd 765]),
  (9173, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762, prd 763,
    (7115, .bits 32), prd 764]),
  (9176, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), prd 762, (7118, .bits 32),
    prd 763]),
  (9179, [(1618, .bits 32), (7143, .bits 32), (7153, .bits 32), (1616, .bits 32),
    (1658, .bits 32), (7285, .bits 32), (7280, .bits 32), (7121, .bits 32), prd 762]),
  (9182, [(1618, .bits 32), (7283, .bits 32), (7143, .bits 32), (7153, .bits 32),
    (1616, .bits 32), (1658, .bits 32), (7285, .bits 32), (7280, .bits 32)])
]

/-- The tags the event of each site gives the registers it writes (generated). -/
@[expose] def evList : List (Nat × List (Nat × VTag)) := [
  (7761, [(7267, .bits 32)]),
  (7762, [(5869, .bits 32)]),
  (7781, [(5876, .bits 32)]),
  (7785, [(5879, .bits 32)]),
  (7789, [(5882, .bits 32)]),
  (7793, [(5885, .bits 32)]),
  (7797, [(5888, .bits 32)]),
  (7801, [(7272, .bits 32)]),
  (7821, [(7269, .bits 32)]),
  (7823, [(5890, .bits 32)]),
  (7844, [(5897, .bits 32)]),
  (7847, [(5900, .bits 32)]),
  (7850, [(5903, .bits 32)]),
  (7853, [(5906, .bits 32)]),
  (7856, [(5909, .bits 32)]),
  (7859, [(7272, .bits 32)]),
  (7873, [(5913, .bits 32)]),
  (7880, [(5915, .bits 32)]),
  (7884, [(5916, .bits 32)]),
  (7955, [(1634, .bits 32)]),
  (7956, [(5958, .bits 32)]),
  (7959, [(5959, .bits 32)]),
  (8007, [(1651, .floatData .f32)]),
  (8009, [(5979, .bits 32)]),
  (8012, [(5980, .float .f32), (5981, .float .f32), (5982, .float .f32), (5983, .float .f32),
    (5984, .float .f32), (5985, .float .f32), (5986, .float .f32), (5987, .float .f32),
    (5988, .float .f32), (5989, .float .f32), (5990, .float .f32), (5991, .float .f32),
    (5992, .float .f32), (5993, .float .f32), (5994, .float .f32), (5995, .float .f32)]),
  (8039, [(6012, .float .f32), (6013, .float .f32), (6014, .float .f32), (6015, .float .f32),
    (6016, .float .f32), (6017, .float .f32), (6018, .float .f32), (6019, .float .f32),
    (6020, .float .f32), (6021, .float .f32), (6022, .float .f32), (6023, .float .f32),
    (6024, .float .f32), (6025, .float .f32), (6026, .float .f32), (6027, .float .f32)]),
  (8065, [(6044, .float .f32), (6045, .float .f32), (6046, .float .f32), (6047, .float .f32),
    (6048, .float .f32), (6049, .float .f32), (6050, .float .f32), (6051, .float .f32),
    (6052, .float .f32), (6053, .float .f32), (6054, .float .f32), (6055, .float .f32),
    (6056, .float .f32), (6057, .float .f32), (6058, .float .f32), (6059, .float .f32)]),
  (8091, [(6076, .float .f32), (6077, .float .f32), (6078, .float .f32), (6079, .float .f32),
    (6080, .float .f32), (6081, .float .f32), (6082, .float .f32), (6083, .float .f32),
    (6084, .float .f32), (6085, .float .f32), (6086, .float .f32), (6087, .float .f32),
    (6088, .float .f32), (6089, .float .f32), (6090, .float .f32), (6091, .float .f32)]),
  (8117, [(6108, .float .f32), (6109, .float .f32), (6110, .float .f32), (6111, .float .f32),
    (6112, .float .f32), (6113, .float .f32), (6114, .float .f32), (6115, .float .f32),
    (6116, .float .f32), (6117, .float .f32), (6118, .float .f32), (6119, .float .f32),
    (6120, .float .f32), (6121, .float .f32), (6122, .float .f32), (6123, .float .f32)]),
  (8143, [(6140, .float .f32), (6141, .float .f32), (6142, .float .f32), (6143, .float .f32),
    (6144, .float .f32), (6145, .float .f32), (6146, .float .f32), (6147, .float .f32),
    (6148, .float .f32), (6149, .float .f32), (6150, .float .f32), (6151, .float .f32),
    (6152, .float .f32), (6153, .float .f32), (6154, .float .f32), (6155, .float .f32)]),
  (8169, [(6172, .float .f32), (6173, .float .f32), (6174, .float .f32), (6175, .float .f32),
    (6176, .float .f32), (6177, .float .f32), (6178, .float .f32), (6179, .float .f32),
    (6180, .float .f32), (6181, .float .f32), (6182, .float .f32), (6183, .float .f32),
    (6184, .float .f32), (6185, .float .f32), (6186, .float .f32), (6187, .float .f32)]),
  (8195, [(6204, .float .f32), (6205, .float .f32), (6206, .float .f32), (6207, .float .f32),
    (6208, .float .f32), (6209, .float .f32), (6210, .float .f32), (6211, .float .f32),
    (6212, .float .f32), (6213, .float .f32), (6214, .float .f32), (6215, .float .f32),
    (6216, .float .f32), (6217, .float .f32), (6218, .float .f32), (6219, .float .f32)]),
  (8226, [(1652, .floatData .f32)]),
  (8228, [(6237, .bits 32)]),
  (8231, [(6238, .float .f32), (6239, .float .f32), (6240, .float .f32), (6241, .float .f32),
    (6242, .float .f32), (6243, .float .f32), (6244, .float .f32), (6245, .float .f32),
    (6246, .float .f32), (6247, .float .f32), (6248, .float .f32), (6249, .float .f32),
    (6250, .float .f32), (6251, .float .f32), (6252, .float .f32), (6253, .float .f32)]),
  (8258, [(6270, .float .f32), (6271, .float .f32), (6272, .float .f32), (6273, .float .f32),
    (6274, .float .f32), (6275, .float .f32), (6276, .float .f32), (6277, .float .f32),
    (6278, .float .f32), (6279, .float .f32), (6280, .float .f32), (6281, .float .f32),
    (6282, .float .f32), (6283, .float .f32), (6284, .float .f32), (6285, .float .f32)]),
  (8284, [(6302, .float .f32), (6303, .float .f32), (6304, .float .f32), (6305, .float .f32),
    (6306, .float .f32), (6307, .float .f32), (6308, .float .f32), (6309, .float .f32),
    (6310, .float .f32), (6311, .float .f32), (6312, .float .f32), (6313, .float .f32),
    (6314, .float .f32), (6315, .float .f32), (6316, .float .f32), (6317, .float .f32)]),
  (8310, [(6334, .float .f32), (6335, .float .f32), (6336, .float .f32), (6337, .float .f32),
    (6338, .float .f32), (6339, .float .f32), (6340, .float .f32), (6341, .float .f32),
    (6342, .float .f32), (6343, .float .f32), (6344, .float .f32), (6345, .float .f32),
    (6346, .float .f32), (6347, .float .f32), (6348, .float .f32), (6349, .float .f32)]),
  (8336, [(6366, .float .f32), (6367, .float .f32), (6368, .float .f32), (6369, .float .f32),
    (6370, .float .f32), (6371, .float .f32), (6372, .float .f32), (6373, .float .f32),
    (6374, .float .f32), (6375, .float .f32), (6376, .float .f32), (6377, .float .f32),
    (6378, .float .f32), (6379, .float .f32), (6380, .float .f32), (6381, .float .f32)]),
  (8362, [(6398, .float .f32), (6399, .float .f32), (6400, .float .f32), (6401, .float .f32),
    (6402, .float .f32), (6403, .float .f32), (6404, .float .f32), (6405, .float .f32),
    (6406, .float .f32), (6407, .float .f32), (6408, .float .f32), (6409, .float .f32),
    (6410, .float .f32), (6411, .float .f32), (6412, .float .f32), (6413, .float .f32)]),
  (8388, [(6430, .float .f32), (6431, .float .f32), (6432, .float .f32), (6433, .float .f32),
    (6434, .float .f32), (6435, .float .f32), (6436, .float .f32), (6437, .float .f32),
    (6438, .float .f32), (6439, .float .f32), (6440, .float .f32), (6441, .float .f32),
    (6442, .float .f32), (6443, .float .f32), (6444, .float .f32), (6445, .float .f32)]),
  (8414, [(6462, .float .f32), (6463, .float .f32), (6464, .float .f32), (6465, .float .f32),
    (6466, .float .f32), (6467, .float .f32), (6468, .float .f32), (6469, .float .f32),
    (6470, .float .f32), (6471, .float .f32), (6472, .float .f32), (6473, .float .f32),
    (6474, .float .f32), (6475, .float .f32), (6476, .float .f32), (6477, .float .f32)]),
  (8466, [(6512, .float .f32)]),
  (8467, [(6513, .floatOrNegInf)]),
  (8473, [prd 9888]),
  (8476, [prd 9889]),
  (8480, [(6516, .float .f32), (6517, .float .f32), (6518, .float .f32), (6519, .float .f32),
    (6520, .float .f32), (6521, .float .f32), (6522, .float .f32), (6523, .float .f32)]),
  (8499, [(6535, .float .f32), (6536, .float .f32), (6537, .float .f32), (6538, .float .f32),
    (6539, .float .f32), (6540, .float .f32), (6541, .float .f32), (6542, .float .f32)]),
  (8518, [(6554, .float .f32), (6555, .float .f32), (6556, .float .f32), (6557, .float .f32),
    (6558, .float .f32), (6559, .float .f32), (6560, .float .f32), (6561, .float .f32)]),
  (8537, [(6573, .float .f32), (6574, .float .f32), (6575, .float .f32), (6576, .float .f32),
    (6577, .float .f32), (6578, .float .f32), (6579, .float .f32), (6580, .float .f32)]),
  (8555, [(6591, .float .f32), (6592, .float .f32), (6593, .float .f32), (6594, .float .f32),
    (6595, .float .f32), (6596, .float .f32), (6597, .float .f32), (6598, .float .f32)]),
  (8572, [(6608, .float .f32), (6609, .float .f32), (6610, .float .f32), (6611, .float .f32),
    (6612, .float .f32), (6613, .float .f32), (6614, .float .f32), (6615, .float .f32)]),
  (8589, [(6625, .float .f32), (6626, .float .f32), (6627, .float .f32), (6628, .float .f32),
    (6629, .float .f32), (6630, .float .f32), (6631, .float .f32), (6632, .float .f32)]),
  (8606, [(6642, .float .f32), (6643, .float .f32), (6644, .float .f32), (6645, .float .f32),
    (6646, .float .f32), (6647, .float .f32), (6648, .float .f32), (6649, .float .f32)]),
  (8623, [(6659, .float .f32), (6660, .float .f32), (6661, .float .f32), (6662, .float .f32),
    (6663, .float .f32), (6664, .float .f32), (6665, .float .f32), (6666, .float .f32)]),
  (8640, [(6676, .float .f32), (6677, .float .f32), (6678, .float .f32), (6679, .float .f32),
    (6680, .float .f32), (6681, .float .f32), (6682, .float .f32), (6683, .float .f32)]),
  (8657, [(6693, .float .f32), (6694, .float .f32), (6695, .float .f32), (6696, .float .f32),
    (6697, .float .f32), (6698, .float .f32), (6699, .float .f32), (6700, .float .f32)]),
  (8674, [(6710, .float .f32), (6711, .float .f32), (6712, .float .f32), (6713, .float .f32),
    (6714, .float .f32), (6715, .float .f32), (6716, .float .f32), (6717, .float .f32)]),
  (8691, [(6727, .float .f32), (6728, .float .f32), (6729, .float .f32), (6730, .float .f32),
    (6731, .float .f32), (6732, .float .f32), (6733, .float .f32), (6734, .float .f32)]),
  (8708, [(6744, .float .f32), (6745, .float .f32), (6746, .float .f32), (6747, .float .f32),
    (6748, .float .f32), (6749, .float .f32), (6750, .float .f32), (6751, .float .f32)]),
  (8725, [(6761, .float .f32), (6762, .float .f32), (6763, .float .f32), (6764, .float .f32),
    (6765, .float .f32), (6766, .float .f32), (6767, .float .f32), (6768, .float .f32)]),
  (8742, [(6778, .float .f32), (6779, .float .f32), (6780, .float .f32), (6781, .float .f32),
    (6782, .float .f32), (6783, .float .f32), (6784, .float .f32), (6785, .float .f32)]),
  (8762, [(1653, .float .f32)]),
  (8763, [(1654, .floatOrNegInf)]),
  (8769, [prd 9890]),
  (8772, [prd 9891]),
  (8776, [(6796, .float .f32), (6797, .float .f32), (6798, .float .f32), (6799, .float .f32),
    (6800, .float .f32), (6801, .float .f32), (6802, .float .f32), (6803, .float .f32)]),
  (8795, [(6815, .float .f32), (6816, .float .f32), (6817, .float .f32), (6818, .float .f32),
    (6819, .float .f32), (6820, .float .f32), (6821, .float .f32), (6822, .float .f32)]),
  (8814, [(6834, .float .f32), (6835, .float .f32), (6836, .float .f32), (6837, .float .f32),
    (6838, .float .f32), (6839, .float .f32), (6840, .float .f32), (6841, .float .f32)]),
  (8833, [(6853, .float .f32), (6854, .float .f32), (6855, .float .f32), (6856, .float .f32),
    (6857, .float .f32), (6858, .float .f32), (6859, .float .f32), (6860, .float .f32)]),
  (8851, [(6871, .float .f32), (6872, .float .f32), (6873, .float .f32), (6874, .float .f32),
    (6875, .float .f32), (6876, .float .f32), (6877, .float .f32), (6878, .float .f32)]),
  (8868, [(6888, .float .f32), (6889, .float .f32), (6890, .float .f32), (6891, .float .f32),
    (6892, .float .f32), (6893, .float .f32), (6894, .float .f32), (6895, .float .f32)]),
  (8885, [(6905, .float .f32), (6906, .float .f32), (6907, .float .f32), (6908, .float .f32),
    (6909, .float .f32), (6910, .float .f32), (6911, .float .f32), (6912, .float .f32)]),
  (8902, [(6922, .float .f32), (6923, .float .f32), (6924, .float .f32), (6925, .float .f32),
    (6926, .float .f32), (6927, .float .f32), (6928, .float .f32), (6929, .float .f32)]),
  (8919, [(6939, .float .f32), (6940, .float .f32), (6941, .float .f32), (6942, .float .f32),
    (6943, .float .f32), (6944, .float .f32), (6945, .float .f32), (6946, .float .f32)]),
  (8936, [(6956, .float .f32), (6957, .float .f32), (6958, .float .f32), (6959, .float .f32),
    (6960, .float .f32), (6961, .float .f32), (6962, .float .f32), (6963, .float .f32)]),
  (8953, [(6973, .float .f32), (6974, .float .f32), (6975, .float .f32), (6976, .float .f32),
    (6977, .float .f32), (6978, .float .f32), (6979, .float .f32), (6980, .float .f32)]),
  (8970, [(6990, .float .f32), (6991, .float .f32), (6992, .float .f32), (6993, .float .f32),
    (6994, .float .f32), (6995, .float .f32), (6996, .float .f32), (6997, .float .f32)]),
  (8987, [(7007, .float .f32), (7008, .float .f32), (7009, .float .f32), (7010, .float .f32),
    (7011, .float .f32), (7012, .float .f32), (7013, .float .f32), (7014, .float .f32)]),
  (9004, [(7024, .float .f32), (7025, .float .f32), (7026, .float .f32), (7027, .float .f32),
    (7028, .float .f32), (7029, .float .f32), (7030, .float .f32), (7031, .float .f32)]),
  (9021, [(7041, .float .f32), (7042, .float .f32), (7043, .float .f32), (7044, .float .f32),
    (7045, .float .f32), (7046, .float .f32), (7047, .float .f32), (7048, .float .f32)]),
  (9038, [(7058, .float .f32), (7059, .float .f32), (7060, .float .f32), (7061, .float .f32),
    (7062, .float .f32), (7063, .float .f32), (7064, .float .f32), (7065, .float .f32)]),
  (9089, [(7279, .bits 32)]),
  (9090, [(7082, .bits 32)]),
  (9110, [(7089, .bits 32)]),
  (9113, [(7092, .bits 32)]),
  (9116, [(7095, .bits 32)]),
  (9119, [(7098, .bits 32)]),
  (9122, [(7101, .bits 32)]),
  (9125, [(7284, .bits 32)]),
  (9144, [(7281, .bits 32)]),
  (9146, [(7103, .bits 32)]),
  (9167, [(7110, .bits 32)]),
  (9170, [(7113, .bits 32)]),
  (9173, [(7116, .bits 32)]),
  (9176, [(7119, .bits 32)]),
  (9179, [(7122, .bits 32)]),
  (9182, [(7284, .bits 32)]),
  (9194, [(7127, .bits 32)]),
  (9199, [(7129, .bits 32)]),
  (9200, [(7130, .bits 32)]),
  (9201, [prd 9892])
]

/-- The registers the event of each site writes (generated). -/
@[expose] def wrList : List (Nat × List Nat) := [
  (7761, [7267]),
  (7762, [5869]),
  (7781, [5876]),
  (7785, [5879]),
  (7789, [5882]),
  (7793, [5885]),
  (7797, [5888]),
  (7801, [7272]),
  (7821, [7269]),
  (7823, [5890]),
  (7844, [5897]),
  (7847, [5900]),
  (7850, [5903]),
  (7853, [5906]),
  (7856, [5909]),
  (7859, [7272]),
  (7873, [5913]),
  (7880, [5915]),
  (7884, [5916]),
  (7955, [1634]),
  (7956, [5958]),
  (7959, [5959]),
  (8007, [1651]),
  (8009, [5979]),
  (8012, [5980, 5981, 5982, 5983, 5984, 5985, 5986, 5987, 5988, 5989, 5990, 5991, 5992, 5993,
    5994, 5995]),
  (8039, [6012, 6013, 6014, 6015, 6016, 6017, 6018, 6019, 6020, 6021, 6022, 6023, 6024, 6025,
    6026, 6027]),
  (8065, [6044, 6045, 6046, 6047, 6048, 6049, 6050, 6051, 6052, 6053, 6054, 6055, 6056, 6057,
    6058, 6059]),
  (8091, [6076, 6077, 6078, 6079, 6080, 6081, 6082, 6083, 6084, 6085, 6086, 6087, 6088, 6089,
    6090, 6091]),
  (8117, [6108, 6109, 6110, 6111, 6112, 6113, 6114, 6115, 6116, 6117, 6118, 6119, 6120, 6121,
    6122, 6123]),
  (8143, [6140, 6141, 6142, 6143, 6144, 6145, 6146, 6147, 6148, 6149, 6150, 6151, 6152, 6153,
    6154, 6155]),
  (8169, [6172, 6173, 6174, 6175, 6176, 6177, 6178, 6179, 6180, 6181, 6182, 6183, 6184, 6185,
    6186, 6187]),
  (8195, [6204, 6205, 6206, 6207, 6208, 6209, 6210, 6211, 6212, 6213, 6214, 6215, 6216, 6217,
    6218, 6219]),
  (8226, [1652]),
  (8228, [6237]),
  (8231, [6238, 6239, 6240, 6241, 6242, 6243, 6244, 6245, 6246, 6247, 6248, 6249, 6250, 6251,
    6252, 6253]),
  (8258, [6270, 6271, 6272, 6273, 6274, 6275, 6276, 6277, 6278, 6279, 6280, 6281, 6282, 6283,
    6284, 6285]),
  (8284, [6302, 6303, 6304, 6305, 6306, 6307, 6308, 6309, 6310, 6311, 6312, 6313, 6314, 6315,
    6316, 6317]),
  (8310, [6334, 6335, 6336, 6337, 6338, 6339, 6340, 6341, 6342, 6343, 6344, 6345, 6346, 6347,
    6348, 6349]),
  (8336, [6366, 6367, 6368, 6369, 6370, 6371, 6372, 6373, 6374, 6375, 6376, 6377, 6378, 6379,
    6380, 6381]),
  (8362, [6398, 6399, 6400, 6401, 6402, 6403, 6404, 6405, 6406, 6407, 6408, 6409, 6410, 6411,
    6412, 6413]),
  (8388, [6430, 6431, 6432, 6433, 6434, 6435, 6436, 6437, 6438, 6439, 6440, 6441, 6442, 6443,
    6444, 6445]),
  (8414, [6462, 6463, 6464, 6465, 6466, 6467, 6468, 6469, 6470, 6471, 6472, 6473, 6474, 6475,
    6476, 6477]),
  (8466, [6512]),
  (8467, [6513]),
  (8473, [9888]),
  (8476, [9889]),
  (8480, [6516, 6517, 6518, 6519, 6520, 6521, 6522, 6523]),
  (8499, [6535, 6536, 6537, 6538, 6539, 6540, 6541, 6542]),
  (8518, [6554, 6555, 6556, 6557, 6558, 6559, 6560, 6561]),
  (8537, [6573, 6574, 6575, 6576, 6577, 6578, 6579, 6580]),
  (8555, [6591, 6592, 6593, 6594, 6595, 6596, 6597, 6598]),
  (8572, [6608, 6609, 6610, 6611, 6612, 6613, 6614, 6615]),
  (8589, [6625, 6626, 6627, 6628, 6629, 6630, 6631, 6632]),
  (8606, [6642, 6643, 6644, 6645, 6646, 6647, 6648, 6649]),
  (8623, [6659, 6660, 6661, 6662, 6663, 6664, 6665, 6666]),
  (8640, [6676, 6677, 6678, 6679, 6680, 6681, 6682, 6683]),
  (8657, [6693, 6694, 6695, 6696, 6697, 6698, 6699, 6700]),
  (8674, [6710, 6711, 6712, 6713, 6714, 6715, 6716, 6717]),
  (8691, [6727, 6728, 6729, 6730, 6731, 6732, 6733, 6734]),
  (8708, [6744, 6745, 6746, 6747, 6748, 6749, 6750, 6751]),
  (8725, [6761, 6762, 6763, 6764, 6765, 6766, 6767, 6768]),
  (8742, [6778, 6779, 6780, 6781, 6782, 6783, 6784, 6785]),
  (8762, [1653]),
  (8763, [1654]),
  (8769, [9890]),
  (8772, [9891]),
  (8776, [6796, 6797, 6798, 6799, 6800, 6801, 6802, 6803]),
  (8795, [6815, 6816, 6817, 6818, 6819, 6820, 6821, 6822]),
  (8814, [6834, 6835, 6836, 6837, 6838, 6839, 6840, 6841]),
  (8833, [6853, 6854, 6855, 6856, 6857, 6858, 6859, 6860]),
  (8851, [6871, 6872, 6873, 6874, 6875, 6876, 6877, 6878]),
  (8868, [6888, 6889, 6890, 6891, 6892, 6893, 6894, 6895]),
  (8885, [6905, 6906, 6907, 6908, 6909, 6910, 6911, 6912]),
  (8902, [6922, 6923, 6924, 6925, 6926, 6927, 6928, 6929]),
  (8919, [6939, 6940, 6941, 6942, 6943, 6944, 6945, 6946]),
  (8936, [6956, 6957, 6958, 6959, 6960, 6961, 6962, 6963]),
  (8953, [6973, 6974, 6975, 6976, 6977, 6978, 6979, 6980]),
  (8970, [6990, 6991, 6992, 6993, 6994, 6995, 6996, 6997]),
  (8987, [7007, 7008, 7009, 7010, 7011, 7012, 7013, 7014]),
  (9004, [7024, 7025, 7026, 7027, 7028, 7029, 7030, 7031]),
  (9021, [7041, 7042, 7043, 7044, 7045, 7046, 7047, 7048]),
  (9038, [7058, 7059, 7060, 7061, 7062, 7063, 7064, 7065]),
  (9089, [7279]),
  (9090, [7082]),
  (9110, [7089]),
  (9113, [7092]),
  (9116, [7095]),
  (9119, [7098]),
  (9122, [7101]),
  (9125, [7284]),
  (9144, [7281]),
  (9146, [7103]),
  (9167, [7110]),
  (9170, [7113]),
  (9173, [7116]),
  (9176, [7119]),
  (9179, [7122]),
  (9182, [7284]),
  (9194, [7127]),
  (9199, [7129]),
  (9200, [7130]),
  (9201, [9892])
]

/-! ## Tag tables and the carried invariant -/

/-- The tags carried at correction site `pc`. -/
@[expose] def qtab (pc : Nat) : List (Nat × VTag) := (qList.lookup pc).getD []

/-- The tags the event at site `pc` gives the registers it writes. -/
@[expose] def evT (pc : Nat) : List (Nat × VTag) := (evList.lookup pc).getD []

/-- The registers the event at site `pc` writes. -/
@[expose] def wrE (pc : Nat) : List Nat := (wrList.lookup pc).getD []

/-- The startup registers every correction site holds (`Correction.StartRegs`). -/
@[expose] def startEnv : List (Nat × VTag) :=
  [(1062, .bits 32), (1069, .bits 32), (2390, .bits 32), (2535, .bits 32), (6495, .bits 32),
   (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64), (7503, .bits 64),
   (7506, .bits 64)]

/-- The tags of a rescale stage's scale register and scale pair at chunk `c`, for a real
scale. -/
@[expose] def atdF (st c : Nat) : List (Nat × VTag) :=
  (if st = 0 then 1651 else 1652, .float .f32) ::
    if c = 0 then [] else [(if st = 0 then 9003 else 9134, .floatPair .f32)]

/-- The tags of a rescale stage's scale register and scale pair at chunk `c`, for the one
scale. -/
@[expose] def atdB (st c : Nat) : List (Nat × VTag) :=
  (if st = 0 then 1651 else 1652, .bits 32) ::
    if c = 0 then [] else [(if st = 0 then 9003 else 9134, .bits 64)]

/-- The input tags of the crossing after site `pc`'s event, given the tags `atd` the concrete
state of the site provides. -/
@[expose] def inQ (pc : Nat) (atd : List (Nat × VTag)) : List (Nat × VTag) :=
  evT pc ++ atd ++ (qtab pc).filter fun x =>
    !(wrE pc).contains x.1 && !(atd.map Prod.fst).contains x.1

/-! ## Code lookup -/

/-- The code lookup through the certified shard of the correction code. -/
@[expose] def sAtC (pc : Nat) : Option Instr := CodeLookup.shard6Instr pc

theorem sAtC_ge {pc : Nat} {ins : Instr} (h : sAtC pc = some ins) : 7744 ≤ pc := by
  by_contra hlt
  simp only [sAtC, CodeLookup.shard6Instr_eq, shardInstr, Shard6.basePc, hlt, ↓reduceIte,
    reduceCtorEq] at h

theorem sAtC_kernel {pc : Nat} {ins : Instr} (h : sAtC pc = some ins) :
    kernel.code[pc]? = some ins :=
  shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)

/-- The straight path of `n` instructions from `lo`. -/
@[expose] def pathC (lo n : Nat) : List (Nat × Instr) :=
  (List.range n).filterMap fun i => (sAtC (lo + i)).map ((lo + i), ·)

theorem mem_pathC {lo n p : Nat} {ins : Instr} (h : (p, ins) ∈ pathC lo n) :
    sAtC p = some ins ∧ lo ≤ p ∧ p < lo + n := by
  simp only [pathC, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨i, hi, x, hx, rfl, rfl⟩ := h
  exact ⟨hx, by omega, by omega⟩

theorem code_pathC (lo n : Nat) : checkCodeTable kernel (pathC lo n) := by
  unfold checkCodeTable
  apply List.map_congr_left
  intro e he
  exact sAtC_kernel (mem_pathC he).1

/-- The registers a straight path writes. -/
@[expose] def wrC (lo n : Nat) : List Nat :=
  ((List.range n).filterMap fun i => sAtC (lo + i)).flatMap fun ins =>
    PTX.Proof.writesRegs ins.op

/-! ## The parameter loads as typed local rules -/

/-- The rule of a 32-bit parameter load into `d`. -/
@[expose] def pRule (d : Nat) : TypedLocalRule :=
  { length := 1, needs := [], outputs := [(d, .bits 32)] }

/-- The parameter loads of the correction code. -/
@[expose] def rulesC : List (Nat × TypedLocalRule) :=
  [(7780, pRule 7142), (7882, pRule 7158), (7883, pRule 7152), (8447, pRule 7134),
   (9083, pRule 7153), (9104, pRule 7143)]

theorem span_rulesC : ∀ path : List (Nat × Instr), typedPathSpan rulesC path = path.length
  | [] => rfl
  | (pc, _) :: rest => by
    have h1 : ((rulesC.lookup pc).map (·.length)).getD 1 = 1 := by
      simp only [rulesC, List.lookup_cons, List.lookup_nil]
      repeat' split
      all_goals rfl
    simp only [typedPathSpan, List.length_cons, h1, span_rulesC rest]
    omega

/-- The shape of a 32-bit parameter load into `d`. -/
@[expose] def ldpOk (ins : Instr) (d : Nat) : Bool :=
  ins.guard.isNone && match ins.op with
  | .mem a => a.rule == some .threadMove && a.regs == [d] && a.elem.width == 32 &&
      a.ext == .same
  | _ => false

/-- The parameter a load names. -/
@[expose] def ldpBase (ins : Instr) : Option String :=
  match ins.op with
  | .mem a => match a.addr.base with
    | .param nm false => some nm
    | _ => none
  | _ => none

theorem pRule_sound {L : Launch} {g pc d : Nat} {ins : Instr} {nm : String} {x : BitVec 64}
    (hpc : 7746 ≤ pc) (hok : ldpOk ins d = true) (hb : ldpBase ins = some nm)
    (hx : L.params nm = some x) :
    (pRule d).Sound Assumptions.all L g pc ins := by
  intro t ht hf _ _
  obtain ⟨gd, op⟩ := ins
  simp only [ldpOk, Bool.and_eq_true] at hok
  obtain ⟨-, hop⟩ := hok
  cases op with
  | mem a =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hop
    obtain ⟨⟨⟨hr, hd⟩, hw⟩, he⟩ := hop
    have hb' : a.addr.base = .param nm false := by
      simp only [ldpBase] at hb
      split at hb <;> cases hb
      assumption
    have hcore : Assumptions.coreOp (.mem a) = true := rfl
    have hsw : t.pc ∉ Assumptions.swExp2Sites := by
      intro hm
      have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7746 := by decide
      have := hlt _ hm
      omega
    refine ⟨next (setReg t d (.bits 32 (truncBits 32 x))), ?_,
      by simp [next, setReg, ht, pRule], hf, ?_, ?_⟩
    · rw [execA_core hsw hcore]
      simp only [execLocal, Op.rule, hr, execMove, hb', hd, hw, hx, he, MemExt.extendBits]
      rfl
    · intro r tg hl
      simp only [pRule, List.lookup_cons, List.lookup_nil] at hl
      split at hl
      · rename_i h
        cases hl
        simp only [beq_iff_eq] at h
        subst h
        exact ⟨_, by simp [next, setReg], truncBits 32 x, rfl⟩
      · cases hl
    · intro r hr
      have hne : r ≠ d := fun h => hr (by simp [TypedLocalRule.writes, pRule, h])
      simp [next, setReg, Function.update_of_ne hne]
  | _ => simp at hop

private theorem param_of {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m)
    (i v : Nat) (hv : (i, v) ∈ Params.scalarWords p) :
    L.params (param i) = some (BitVec.ofNat 64 v) :=
  (hp.values (i, v) hv).2

theorem ldp_of {pc d : Nat} {ins : Instr}
    (h : (sAtC pc).any (ldpOk · d) = true) (hc : sAtC pc = some ins) :
    ldpOk ins d = true := by
  rw [hc] at h; exact h

theorem ldpB_of {pc : Nat} {nm : String} {ins : Instr}
    (h : (sAtC pc).bind ldpBase = some nm) (hc : sAtC pc = some ins) :
    ldpBase ins = some nm := by
  rw [hc] at h; exact h

private theorem toString_two (n a b : Nat) (sa sb : Char) (hge : 10 ≤ n)
    (hd : n / 10 = a) (hm : n % 10 = b) (ha : a < 10) (hb : b < 10)
    (hca : Nat.digitChar a = sa) (hcb : Nat.digitChar b = sb) :
    toString n = String.singleton sa ++ String.singleton sb := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr hge, hd, hm,
    Nat.repr_of_lt ha, Nat.repr_of_lt hb, hca, hcb]

set_option maxRecDepth 4096 in
private theorem base7780 : (sAtC 7780).bind ldpBase = some (param 17) := by
  have h := toString_two 17 1 7 '1' '7' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_seven.mpr rfl)
  unfold param; rw [h]; rfl

set_option maxRecDepth 4096 in
private theorem base7882 : (sAtC 7882).bind ldpBase = some (param 22) := by
  have h := toString_two 22 2 2 '2' '2' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_two.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)
  unfold param; rw [h]; rfl

set_option maxRecDepth 4096 in
private theorem base7883 : (sAtC 7883).bind ldpBase = some (param 19) := by
  have h := toString_two 19 1 9 '1' '9' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_nine.mpr rfl)
  unfold param; rw [h]; rfl

set_option maxRecDepth 4096 in
private theorem base8447 : (sAtC 8447).bind ldpBase = some (param 12) := by
  have h := toString_two 12 1 2 '1' '2' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)
  unfold param; rw [h]; rfl

set_option maxRecDepth 4096 in
private theorem base9083 : (sAtC 9083).bind ldpBase = some (param 19) := by
  have h := toString_two 19 1 9 '1' '9' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_nine.mpr rfl)
  unfold param; rw [h]; rfl

set_option maxRecDepth 4096 in
private theorem base9104 : (sAtC 9104).bind ldpBase = some (param 17) := by
  have h := toString_two 17 1 7 '1' '7' (by decide) rfl rfl (by decide) (by decide)
    (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_seven.mpr rfl)
  unfold param; rw [h]; rfl

/-- **The parameter-load rules are sound** under the launch's precondition. -/
theorem rulesC_sound {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∀ pc ins rule, sAtC pc = some ins → rulesC.lookup pc = some rule →
      rule.Sound Assumptions.all L g pc ins := by
  intro pc ins rule hc hl
  simp only [rulesC, List.lookup_cons, List.lookup_nil] at hl
  repeat' split at hl
  all_goals (try cases hl)
  all_goals rename_i h
  all_goals simp only [beq_iff_eq] at h
  all_goals subst h
  · exact pRule_sound (by decide) (ldp_of (by decide +kernel) hc) (ldpB_of base7780 hc)
      (param_of hp 17 p.heads
        (by unfold Params.scalarWords; exact .tail _ (.tail _ (.head _))))
  · exact pRule_sound (by decide) (ldp_of (by decide +kernel) hc) (ldpB_of base7882 hc)
      (param_of hp 22 800
        (by unfold Params.scalarWords; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · exact pRule_sound (by decide) (ldp_of (by decide +kernel) hc) (ldpB_of base7883 hc)
      (param_of hp 19 p.batch
        (by unfold Params.scalarWords; exact .tail _ (.tail _ (.tail _ (.head _)))))
  · exact pRule_sound (by decide) (ldp_of (by decide +kernel) hc) (ldpB_of base8447 hc)
      (param_of hp 12 p.scaleLog2Bits
        (by unfold Params.scalarWords; exact .head _))
  · exact pRule_sound (by decide) (ldp_of (by decide +kernel) hc) (ldpB_of base9083 hc)
      (param_of hp 19 p.batch
        (by unfold Params.scalarWords; exact .tail _ (.tail _ (.tail _ (.head _)))))
  · exact pRule_sound (by decide) (ldp_of (by decide +kernel) hc) (ldpB_of base9104 hc)
      (param_of hp 17 p.heads
        (by unfold Params.scalarWords; exact .tail _ (.tail _ (.head _))))

/-! ## Typed straight blocks -/

/-- **A typed straight crossing** of `n` instructions from `lo` with output tags `envOut`, the
parameter loads as rules. -/
def blockQC {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) (lo n : Nat)
    (env envOut : List (Nat × VTag))
    (hacc : checkTypedIdealPathWith idealT approxT env (pathC lo n) (wrC lo n) envOut rulesC
      idealT = true)
    (hs : sitesOk lo n = true) (hlen : (pathC lo n).length = n)
    (hst : (pathC lo n).head?.map Prod.fst = some lo ∨ pathC lo n = []) :
    TypedBlock kernel Assumptions.all L g lo (lo + n) env envOut where
  path := pathC lo n
  writes := wrC lo n
  ideal := idealT
  approx := approxT
  decline := idealT
  rules := rulesC
  code := code_pathC lo n
  start := hst
  finish := by rw [span_rulesC, hlen]
  accept := hacc
  ruleSound := fun pc ins rule hm hl => rulesC_sound hp pc ins rule (mem_pathC hm).1 hl
  opSound := fun pc ins hm _ s hpc => by
    obtain ⟨-, h1, h2⟩ := mem_pathC hm
    have hi := List.all_eq_true.mp hs (pc - lo) (List.mem_range.mpr (by omega))
    rw [show lo + (pc - lo) = pc by omega] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hi
    exact typedOpRules (hpc ▸ a) (hpc ▸ b) (hpc ▸ c) (hpc ▸ d) ins.op

/-- Typed registers depend only on the register file. -/
theorem envTyped_regs {env : List (Nat × VTag)} {t t' : TState} (hr : t'.regs = t.regs)
    (h : EnvTyped env t) : EnvTyped env t' := by
  intro r tg hl
  rw [hr]
  exact h r tg hl

/-! ## Landings with the carried tags -/

/-- **A landing with the carried tags**: the local run from `u` reaches, unfaulted, a non-local
site instruction whose guard holds, holding the site's carried tags. -/
@[expose] def LandQ (L : Launch) (g : Nat) (u : TState) : Prop :=
  ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.fault = none ∧
    kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
    guardHolds t' ins'.guard = .ok true ∧ EnvTyped (qtab t'.pc) t'

theorem LandQ.of_rtg {L : Launch} {g : Nat} {u t : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (k : LandQ L g t) :
    LandQ L g u := by
  obtain ⟨t', ins', hr, h1⟩ := k
  exact ⟨t', ins', h.trans hr, h1⟩

/-- An unguarded non-local instruction. -/
@[expose] def nlOk (pc : Nat) : Bool :=
  match sAtC pc with
  | some ins => !ins.op.isLocal && ins.guard.isNone
  | none => false

/-- **A landing at a site** holding its carried tags. -/
theorem LandQ.stop {L : Launch} {g pc : Nat} (hc : nlOk pc = true)
    {env : List (Nat × VTag)} (he : envEntails env (qtab pc) = true) {u : TState}
    (hpc : u.pc = pc) (hf : u.fault = none) (ht : EnvTyped env u) : LandQ L g u := by
  unfold nlOk at hc
  cases hs : sAtC pc with
  | none => rw [hs] at hc; cases hc
  | some ins =>
    rw [hs] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
    refine ⟨u, ins, .refl, hf, by rw [hpc]; exact sAtC_kernel hs, hc.1, ?_, ?_⟩
    · rw [hc.2]; rfl
    · rw [hpc]; exact envEntails_sound he ht

/-- **A typed straight block, then a landing.** -/
theorem LandQ.seg {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {lo n : Nat} {env envOut : List (Nat × VTag)}
    (hacc : checkTypedIdealPathWith idealT approxT env (pathC lo n) (wrC lo n) envOut rulesC
      idealT = true)
    (hs : sitesOk lo n = true) (hlen : (pathC lo n).length = n)
    (hst : (pathC lo n).head?.map Prod.fst = some lo ∨ pathC lo n = []) {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (ht : EnvTyped env u)
    (k : ∀ t1, t1.pc = lo + n → t1.fault = none → EnvTyped envOut t1 →
      (∀ r, r ∉ wrC lo n → t1.regs r = u.regs r) → LandQ L g t1) : LandQ L g u := by
  obtain ⟨t1, hr, h1, h2, h3, h4⟩ := lands_of_block (blockQC hp lo n env envOut hacc hs hlen hst)
    hpc hf ht (fun _ _ _ _ => trivial)
  exact LandQ.of_rtg hr (k t1 h1 h2 h3 h4)

/-- A branch instruction at `pc` with guard `gd`. -/
@[expose] def braOk (pc tgt : Nat) (uni : Bool) (gd : Option (Nat × Bool)) : Bool :=
  match sAtC pc with
  | some ins => ins.guard == gd && match ins.op with
    | .bra t u => t == tgt && u == uni
    | _ => false
  | none => false

theorem braOk_code {pc tgt : Nat} {uni : Bool} {gd : Option (Nat × Bool)}
    (h : braOk pc tgt uni gd = true) : sAtC pc = some ⟨gd, .bra tgt uni⟩ := by
  unfold braOk at h
  split at h
  · rename_i ins hs
    obtain ⟨gd', op⟩ := ins
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hs
    · cases h
  · cases h

/-- **An unconditional branch, then a landing.** -/
theorem LandQ.bra {L : Launch} {g pc tgt : Nat} {uni : Bool}
    (hb : braOk pc tgt uni none = true) {u : TState} (hpc : u.pc = pc)
    (hf : u.fault = none)
    (k : ∀ t1 : TState, t1.pc = tgt → t1.fault = none → t1.regs = u.regs → LandQ L g t1) :
    LandQ L g u := by
  have hc := braOk_code hb
  have hk := sAtC_kernel hc
  have hsw : pc ∉ Assumptions.swExp2Sites := by
    intro hm
    have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7744 := by decide
    have h7 := hlt _ hm
    have := sAtC_ge hc
    omega
  subst hpc
  have hT : Tau kernel Assumptions.all L g u { u with pc := tgt } := by
    simp only [Tau, out, hf, hk]
    simp [execA_core hsw (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
      Except.pure, guardHolds, hf]
  exact LandQ.of_rtg (.single hT) (k _ rfl hf rfl)

/-- **A guarded branch on a predicate-tagged guard, then a landing** at its target or its
fall-through. -/
theorem LandQ.gbra {L : Launch} {g pc pr tgt : Nat} {neg uni : Bool}
    (hb : braOk pc tgt uni (some (pr, neg)) = true) {env : List (Nat × VTag)}
    (hpr : env.lookup pr = some .pred) {u : TState} (hpc : u.pc = pc) (hf : u.fault = none)
    (ht : EnvTyped env u)
    (k1 : ∀ t1 : TState, t1.pc = tgt → t1.fault = none → t1.regs = u.regs → LandQ L g t1)
    (k2 : ∀ t1 : TState, t1.pc = pc + 1 → t1.fault = none → t1.regs = u.regs → LandQ L g t1) :
    LandQ L g u := by
  have hc := braOk_code hb
  have hk := sAtC_kernel hc
  have hsw : pc ∉ Assumptions.swExp2Sites := by
    intro hm
    have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7744 := by decide
    have h7 := hlt _ hm
    have := sAtC_ge hc
    omega
  obtain ⟨v, hv, b0, rfl⟩ := ht pr .pred hpr
  subst hpc
  have hg : guardHolds u (some (pr, neg)) = .ok (b0 != neg) := by
    cases b0 <;> cases neg <;> simp [guardHolds, readReg, hv, bind, Except.bind, pure,
      Except.pure]
  cases hb : (b0 != neg) with
  | false =>
    rw [hb] at hg
    have hT : Tau kernel Assumptions.all L g u (skip u) := by
      simp [Tau, out, hf, hk, hg]
    exact LandQ.of_rtg (.single hT) (k2 _ rfl hf rfl)
  | true =>
    rw [hb] at hg
    have hT : Tau kernel Assumptions.all L g u { u with pc := tgt } := by
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hsw (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]
    exact LandQ.of_rtg (.single hT) (k1 _ rfl hf rfl)

theorem envTyped_of_regs {env : List (Nat × VTag)} {t u : TState}
    (h : EnvTyped env u) (hr : t.regs = u.regs) : EnvTyped env t :=
  envTyped_regs hr h

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step

noncomputable section

/-- The landing of the crossing after site `s`'s event, from the input tags `inQ s atd`. -/
@[expose] def LandAt (L : Launch) (g s : Nat) (atd : List (Nat × VTag)) : Prop :=
  ∀ {u : TState}, u.pc = s + 1 → u.fault = none → EnvTyped (inQ s atd) u → LandQ L g u

/-- The correction sites whose crossings are generated (`landS<s>`). -/
@[expose] def regList : List Nat := [7747, 7752, 7754, 7761, 7762, 7781, 7785, 7789, 7793, 7797,
  7821, 7823, 7844, 7847, 7850, 7853, 7856, 7873, 7880, 7955, 7956, 7959, 7985, 7987, 7988, 8006,
  8007, 8009, 8038, 8064, 8090, 8116, 8142, 8168, 8194, 8220, 8221, 8223, 8224, 8225, 8226, 8228,
  8257, 8283, 8309, 8335, 8361, 8387, 8413, 8439, 8440, 8442, 8443, 8464, 8465, 8466, 8467, 8473,
  8476, 8480, 8485, 8492, 8496, 8499, 8504, 8511, 8515, 8518, 8523, 8530, 8534, 8537, 8542, 8549,
  8553, 8555, 8560, 8567, 8570, 8572, 8577, 8584, 8587, 8589, 8594, 8601, 8604, 8606, 8611, 8618,
  8621, 8623, 8628, 8635, 8638, 8640, 8645, 8652, 8655, 8657, 8662, 8669, 8672, 8674, 8679, 8686,
  8689, 8691, 8696, 8703, 8706, 8708, 8713, 8720, 8723, 8725, 8730, 8737, 8740, 8742, 8747, 8754,
  8757, 8758, 8759, 8760, 8761, 8762, 8763, 8769, 8772, 8776, 8781, 8788, 8792, 8795, 8800, 8807,
  8811, 8814, 8819, 8826, 8830, 8833, 8838, 8845, 8849, 8851, 8856, 8863, 8866, 8868, 8873, 8880,
  8883, 8885, 8890, 8897, 8900, 8902, 8907, 8914, 8917, 8919, 8924, 8931, 8934, 8936, 8941, 8948,
  8951, 8953, 8958, 8965, 8968, 8970, 8975, 8982, 8985, 8987, 8992, 8999, 9002, 9004, 9009, 9016,
  9019, 9021, 9026, 9033, 9036, 9038, 9043, 9050, 9053, 9054, 9055, 9082, 9089, 9090, 9110, 9113,
  9116, 9119, 9122, 9144, 9146, 9167, 9170, 9173, 9176, 9179, 9194, 9199, 9200, 9201, 9204]

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent

noncomputable section

/-! ## Tags after a site's event -/


/-- The written registers `W` of an event leave the provided and carried tags of a site alone. -/
@[expose] def wOk (s : Nat) (atd : List (Nat × VTag)) (W : List Nat) : Bool :=
  atd.all (fun x => !W.contains x.1) &&
    (qtab s).all fun x => (wrE s).contains x.1 || !W.contains x.1

/-- **The input tags of a crossing** after an event that writes only `W`. -/
theorem envTyped_inQ {s : Nat} {atd : List (Nat × VTag)} {t u : TState} {W : List Nat}
    (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t) (hev : EnvTyped (evT s) u)
    (hfr : ∀ r, r ∉ W → u.regs r = t.regs r) (hok : wOk s atd W = true) :
    EnvTyped (inQ s atd) u := by
  simp only [wOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hka, hkq⟩ := hok
  intro r tg hl
  simp only [inQ, lookup_append] at hl
  cases h1 : (evT s).lookup r with
  | some tg1 =>
    rw [h1] at hl
    cases hl
    exact hev r _ h1
  | none =>
    rw [h1] at hl
    simp only [Option.none_or] at hl
    cases h2 : atd.lookup r with
    | some tg2 =>
      rw [h2] at hl
      cases hl
      have hm := mem_of_lookup h2
      have hW : r ∉ W := by
        have := hka _ hm
        simpa using this
      rw [hfr r hW]
      exact ha r _ h2
    | none =>
      rw [h2] at hl
      simp only [Option.none_or] at hl
      rw [lookup_filter_key (q := fun r => !(wrE s).contains r &&
        !(atd.map Prod.fst).contains r)] at hl
      split at hl
      · rename_i hqr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hqr
        have hm := mem_of_lookup hl
        have hW : r ∉ W := by
          have := hkq _ hm
          simp only [hqr.1, Bool.false_or, Bool.not_eq_true'] at this
          simpa using this
        rw [hfr r hW]
        exact hq r _ hl
      · cases hl

/-- A one-register tag. -/
theorem envTyped_one {r : Nat} {tg : VTag} {u : TState} {v : Value} (h : u.regs r = some v)
    (hs : tg.sat v) : EnvTyped [(r, tg)] u := by
  intro r' tg' hl
  simp only [List.lookup_cons, List.lookup_nil] at hl
  split at hl
  · rename_i h'
    cases hl
    simp only [beq_iff_eq] at h'
    subst h'
    exact ⟨v, h, hs⟩
  · cases hl

theorem envTyped_nil {u : TState} : EnvTyped [] u := by
  intro r tg hl
  simp at hl

/-! ## Landings at the site itself -/

/-- **A landing at the site itself** (a midway sub-step). -/
theorem LandQ.here {L : Launch} {g pc : Nat} (hc : nlOk pc = true) {u : TState}
    (hpc : u.pc = pc) (hf : u.fault = none) (ht : EnvTyped (qtab pc) u) : LandQ L g u := by
  unfold nlOk at hc
  cases hs : sAtC pc with
  | none => rw [hs] at hc; cases hc
  | some ins =>
    rw [hs] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
    refine ⟨u, ins, .refl, hf, by rw [hpc]; exact sAtC_kernel hs, hc.1, ?_, ?_⟩
    · rw [hc.2]; rfl
    · rw [hpc]; exact ht

/-! ## The startup registers -/

theorem startEnv_of {p : Params} {L : Launch} {g : Nat} {t : TState}
    (h : Correction.StartRegs p L g t) : EnvTyped startEnv t := by
  have e1 : Correction.dstRegAt 35 = 1062 := by kernel_rfl
  have e2 : Correction.dstRegAt 133 = 1069 := by kernel_rfl
  have e3 : Correction.dstRegAt 131 = 2390 := by kernel_rfl
  have e4 : Correction.dstRegAt 25 = 2535 := by kernel_rfl
  have e5 : Correction.dstRegAt 102 = 6495 := by kernel_rfl
  have e6 : Correction.dstRegAt 149 = 6497 := by kernel_rfl
  have e7 : Correction.dstRegAt 11 = 7500 := by kernel_rfl
  have e8 : Correction.dstRegAt 10 = 7501 := by kernel_rfl
  have e9 : Correction.dstRegAt 12 = 7502 := by kernel_rfl
  have e10 : Correction.dstRegAt 13 = 7503 := by kernel_rfl
  have e11 : Correction.dstRegAt 19 = 7506 := by kernel_rfl
  simp only [Correction.StartRegs, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  intro r tg hl
  have hm := mem_of_lookup hl
  simp only [startEnv, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h1, _, rfl⟩
  · exact ⟨_, h2, _, rfl⟩
  · exact ⟨_, h3, _, rfl⟩
  · exact ⟨_, h4, _, rfl⟩
  · exact ⟨_, h5, _, rfl⟩
  · exact ⟨_, h6, _, rfl⟩
  · exact ⟨_, h7, _, rfl⟩
  · exact ⟨_, h8, _, rfl⟩
  · exact ⟨_, h9, _, rfl⟩
  · exact ⟨_, h10, _, rfl⟩
  · exact ⟨_, h11, _, rfl⟩

/-! ## Events that write no tracked register -/

/-- The non-local instructions whose events keep the register file, but for the state register
of an arrival (`nwW`). -/
@[expose] def nwOp : Op → Bool
  | .mem a => a.kind == .store
  | .barSyncN .. | .barArrive .. | .mbarArrive .. | .fence _ | .tcWaitLd | .tcWaitSt
  | .tcSt .. | .setMaxReg .. => true
  | _ => false


/-- The fault and the registers outside `W` are those of `t`. -/
@[expose] def RFr (t : TState) (W : List Nat) (u : TState) : Prop :=
  u.fault = t.fault ∧ (u.pc = t.pc ∨ u.pc = t.pc + 1) ∧ ∀ r, r ∉ W → u.regs r = t.regs r

theorem rfr_next {t : TState} {W : List Nat} : RFr t W (next t) :=
  ⟨rfl, .inr rfl, fun _ _ => rfl⟩

theorem rfr_sub {t : TState} {W : List Nat} {k : Nat} : RFr t W { t with sub := k } :=
  ⟨rfl, .inl rfl, fun _ _ => rfl⟩


theorem cbf {s : Nat} {t u : TState} {e : Event} {W : List Nat} {m : Tmpl}
    (h : PTX.EventFrame.CallbackFrame (RFr t W) m) (hf : Fires s m e (some u)) : RFr t W u :=
  PTX.EventFrame.callbackFrame_fires h hf

theorem nwf_bar {L : Launch} {g : Nat} {t : TState} {a : Opnd} {b : Option Opnd}
    {md : BarMode} {W : List Nat} :
    PTX.EventFrame.CallbackFrame (RFr t W) (barTmpl L g t a b md) := by
  unfold barTmpl
  repeat' split
  all_goals first | trivial | exact rfr_next

theorem nwf_mbar {L : Launch} {g : Nat} {t : TState} {base : Nat} {off : Int} {tx cnt : Opnd}
    {cl rel : Bool} {sc : MbarScope} {st : Option Nat} :
    PTX.EventFrame.CallbackFrame (RFr t (nwW (.mbarArrive base off tx cnt cl rel sc st)))
      (tmaTmpl L g t (.mbarArrive base off tx cnt cl rel sc st)) := by
  simp only [tmaTmpl]
  apply PTX.EventFrame.ofExec_frame
  repeat' first | (apply PTX.EventFrame.allOk_bind; intro _) | split
  all_goals first
    | (cases st with
        | none => exact rfr_next
        | some d =>
          refine ⟨rfl, .inr rfl, fun r hr => ?_⟩
          simp only [nwW, List.mem_cons, List.not_mem_nil, or_false] at hr
          simp [next, mbarStateDest, Function.update_of_ne hr])

theorem nwf_fence {L : Launch} {g : Nat} {t : TState} {op : Op} {W : List Nat} :
    PTX.EventFrame.CallbackFrame (RFr t W) (fenceTmpl L g t op) := by
  unfold fenceTmpl
  repeat' (first | split | dsimp only)
  all_goals first | trivial | exact rfr_next

theorem nwf_tc {L : Launch} {g : Nat} {t : TState} {W : List Nat} (op : Op)
    (h : op = .tcWaitLd ∨ op = .tcWaitSt) :
    PTX.EventFrame.CallbackFrame (RFr t W) (tcTmpl L g t op) := by
  rcases h with rfl | rfl <;> simp only [tcTmpl] <;> apply PTX.EventFrame.ofExec_frame <;>
    repeat' first | (apply PTX.EventFrame.allOk_bind; intro _) | split | exact rfr_next

/-- **An event that writes no tracked register** keeps the fault and the register file but for
the state register of an arrival. -/
theorem nw_fires {L : Launch} {g s : Nat} {t u : TState} {e : Event} {op : Op}
    (h : nwOp op = true)
    (hw : ∀ ta ss sh, op = .tcSt ta ss sh → Assumptions.all.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires s (eventTmpl Assumptions.all L g t op) e (some u)) :
    RFr t (nwW op) u := by
  cases op <;> simp only [nwOp, reduceCtorEq] at h
  case mem a =>
    obtain ⟨r, bs, -, rfl⟩ := fires_st (beq_iff_eq.mp h) hf
    unfold afterStore
    split
    · exact rfr_sub
    · exact ⟨rfl, .inr rfl, fun _ _ => rfl⟩
  case barSyncN a b al => simp only [eventTmpl] at hf; exact cbf nwf_bar hf
  case barArrive a b al => simp only [eventTmpl] at hf; exact cbf nwf_bar hf
  case mbarArrive base off tx cnt cl rel sc st =>
    simp only [eventTmpl] at hf; exact cbf (widen_cb nwf_mbar) hf
  case fence f => simp only [eventTmpl] at hf; exact cbf nwf_fence hf
  case tcWaitLd => simp only [eventTmpl] at hf; exact cbf (nwf_tc _ (.inl rfl)) hf
  case tcWaitSt => simp only [eventTmpl] at hf; exact cbf (nwf_tc _ (.inr rfl)) hf
  case tcSt ta ss sh =>
    obtain ⟨-, -, -, rfl⟩ := fires_tcSt hf (hw ta ss sh rfl)
    exact rfr_next
  case setMaxReg inc n =>
    refine cbf ?_ hf
    simp only [eventTmpl, SetMaxNReg.tmpl]
    split
    · exact rfr_next
    · trivial

/-! ## Events that write registers -/


theorem fires_wt {L : Launch} {g s d : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hok : wtOk ins d = true)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    ∃ ok : Bool, u = next (setReg t d (.pred ok)) := by
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [wtOk, reduceCtorEq] at hok
  rename_i p base off par acq sc
  simp only [beq_iff_eq] at hok
  subst hok
  refine PTX.EventFrame.callbackFrame_fires (P := fun u => ∃ ok : Bool,
    u = next (setReg t p (.pred ok))) ?_ hf
  simp only [eventTmpl]
  apply widen_cb
  simp only [tmaTmpl]
  apply PTX.EventFrame.ofExec_frame
  repeat' first | (apply PTX.EventFrame.allOk_bind; intro _)
  all_goals exact fun ok => ⟨ok, rfl⟩


/-! ## Register-file lemmas -/


/-! ## Per-class landings of a site's event -/

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The crossing after site `s`'s event, given the event's register frame. -/
@[expose] def LandW (L : Launch) (g s : Nat) (atd : List (Nat × VTag)) (t : TState)
    (W : List Nat) : Prop :=
  ∀ {u : TState}, u.pc = s + 1 → u.fault = none → EnvTyped (inQ s atd) u →
    (∀ r, r ∉ W → u.regs r = t.regs r) → LandQ L g u

theorem landW_of {s : Nat} {atd : List (Nat × VTag)} {t : TState} {W : List Nat}
    (h : LandAt L g s atd) : LandW L g s atd t W :=
  fun h1 h2 h3 _ => h h1 h2 h3

theorem ins_of {s : Nat} {i ins : Instr} (hs : sAtC s = some i)
    (hc : kernel.code[s]? = some ins) : ins = i :=
  Option.some.inj (hc.symm.trans (sAtC_kernel hs))

/-- A site whose event writes no tracked register. -/
@[expose] def nwS (s : Nat) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some i => nwOp i.op && (evT s).isEmpty && nlOk s && wOk s atd (nwW i.op) &&
      (qtab s).all (fun x => !(nwW i.op).contains x.1) &&
      !(Assumptions.all.any (·.tcStWaitLd s))
  | none => false

theorem land_nw {s : Nat} {atd : List (Nat × VTag)} (hs : nwS s atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hflt : t.fault = none)
    (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hl : LandW L g s atd t (nwW ins.op)) : LandQ L g u := by
  unfold nwS at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨hnw, hev⟩, hnl⟩, hok⟩, hqw⟩, hsw⟩ := hs
    obtain ⟨hfu, hpu, hfr⟩ := nw_fires hnw (fun _ _ _ _ => by
      rw [hpc]; simpa using hsw) hf
    rcases hpu with h | h
    · refine LandQ.here hnl (h.trans hpc) (hfu.trans hflt) ?_
      intro r tg hl'
      have h1 := hqw _ (mem_of_lookup hl')
      simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
        beq_iff_eq] at h1
      rw [hfr r (fun hm => h1 r hm rfl)]
      exact hq r tg hl'
    · exact hl (h.trans (by rw [hpc])) (hfu.trans hflt)
        (envTyped_inQ hq ha (by rw [hev]; exact envTyped_nil) hfr hok) hfr
  · cases hs

/-- A site whose event loads the scalar `d` with the tag `tg`. -/
@[expose] def ldS (s d : Nat) (tg : VTag) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some i => ldOk i d && evT s == [(d, tg)] && wrE s == [d] && nlOk s && wOk s atd [d]
  | none => false

theorem land_ld {s d : Nat} {tg : VTag} {atd : List (Nat × VTag)} (hs : ldS s d tg atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (htag : ∀ acc bs, e = ⟨s, .rd acc bs⟩ → ∃ v, rebuild 3 bs = .ok v ∧ tg.sat v)
    (hl : LandW L g s atd t [d]) : LandQ L g u := by
  unfold ldS at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨hok, hev⟩, -⟩, -⟩, hw⟩ := hs
    obtain ⟨acc, bs, he, rfl⟩ := fires_ld hok hf
    obtain ⟨v, hrb, hsat⟩ := htag acc bs he
    rw [afterLoad_ok hsub hacc hrb]
    have hfr : ∀ r, r ∉ [d] → ({ setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } :
        TState).regs r = t.regs r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [setReg, Function.update_of_ne hr]
    refine hl (by simp [hpc]) (by simp [setReg, hflt]) (envTyped_inQ hq ha ?_ hfr hw) hfr
    rw [hev]
    exact envTyped_one (by simp [setReg]) hsat
  · cases hs

/-- A site whose event is a shuffle into `d`. -/
@[expose] def shS (s d : Nat) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some i => shOk i d && evT s == [(d, .bits 32)] && wrE s == [d] && nlOk s && wOk s atd [d]
  | none => false

theorem land_sh {s d : Nat} {atd : List (Nat × VTag)} (hs : shS s d atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hflt : t.fault = none)
    (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (htag : ∀ md a b c recv ok, e = ⟨s, .shfl md a b c recv ok⟩ → ∃ x, recv = .bits 32 x)
    (hl : LandW L g s atd t [d]) : LandQ L g u := by
  unfold shS at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨hok, hev⟩, -⟩, -⟩, hw⟩ := hs
    obtain ⟨md, a, b, c, recv, ok, he, rfl⟩ := fires_sh hok hf
    obtain ⟨x, rfl⟩ := htag md a b c _ ok he
    have hfr : ∀ r, r ∉ [d] → (next (setReg t d (.bits 32 x))).regs r = t.regs r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [next, setReg, Function.update_of_ne hr]
    refine hl (by simp [next, setReg, hpc]) (by simp [next, setReg, hflt])
      (envTyped_inQ hq ha ?_ hfr hw) hfr
    rw [hev]
    exact envTyped_one (by simp [next, setReg]) ⟨x, rfl⟩
  · cases hs

/-- A site whose event is a ballot into `d`. -/
@[expose] def vtS (s d : Nat) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some i => vtOk i d && evT s == [(d, .bits 32)] && wrE s == [d] && nlOk s && wOk s atd [d]
  | none => false

theorem land_vt {s d : Nat} {atd : List (Nat × VTag)} (hb32 : L.block % 32 = 0)
    (hs : vtS s d atd = true) {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hflt : t.fault = none)
    (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hl : LandW L g s atd t [d]) : LandQ L g u := by
  unfold vtS at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨hok, hev⟩, -⟩, -⟩, hw⟩ := hs
    obtain ⟨b, rfl⟩ := fires_vt hb32 hok hf
    have hfr : ∀ r, r ∉ [d] → (next (setReg t d (.bits 32 (BitVec.ofNat 64 b.toNat)))).regs r =
        t.regs r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [next, setReg, Function.update_of_ne hr]
    refine hl (by simp [next, setReg, hpc]) (by simp [next, setReg, hflt])
      (envTyped_inQ hq ha ?_ hfr hw) hfr
    rw [hev]
    exact envTyped_one (v := .bits 32 (BitVec.ofNat 64 b.toNat))
      (by simp only [next, setReg, Function.update_self]) ⟨_, rfl⟩
  · cases hs

/-- A site whose event polls an mbarrier into the predicate `d`. -/
@[expose] def wtS (s d : Nat) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some i => wtOk i d && evT s == [(d, .pred)] && wrE s == [d] && nlOk s && wOk s atd [d]
  | none => false

theorem land_wt {s d : Nat} {atd : List (Nat × VTag)} (hs : wtS s d atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hflt : t.fault = none)
    (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hl : LandW L g s atd t [d]) : LandQ L g u := by
  unfold wtS at hs
  split at hs
  · rename_i i hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨hok, hev⟩, -⟩, -⟩, hw⟩ := hs
    obtain ⟨b, rfl⟩ := fires_wt hok hf
    have hfr : ∀ r, r ∉ [d] → (next (setReg t d (.pred b))).regs r = t.regs r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [next, setReg, Function.update_of_ne hr]
    refine hl (by simp [next, setReg, hpc]) (by simp [next, setReg, hflt])
      (envTyped_inQ hq ha ?_ hfr hw) hfr
    rw [hev]
    exact envTyped_one (v := .pred b) (by simp only [next, setReg, Function.update_self])
      ⟨_, rfl⟩
  · cases hs

/-- A final-stage load site: a `tcgen05.ld` without a wait. -/
@[expose] def tlS (s : Nat) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ =>
    !(Assumptions.all.any (·.tcLdWait s)) && evT s == ds.map (·, .float .f32) && wrE s == ds &&
      decide ds.Nodup && nlOk s && wOk s atd ds
  | _ => false

theorem land_tl {s : Nat} {atd : List (Nat × VTag)} (hs : tlS s atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hflt : t.fault = none)
    (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (htag : ∀ a vals sh, vals.length = (wrE s).length → e = ⟨s, .tc (.ld a vals sh)⟩ →
      ∀ v ∈ vals, ∃ x, v = .float .f32 x)
    (hl : LandW L g s atd t (wrE s)) : LandQ L g u := by
  unfold tlS at hs
  split at hs
  · rename_i ds ta hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨⟨hw, hev⟩, hwr⟩, hnd⟩, -⟩, hok⟩ := hs
    obtain ⟨a, vals, hlen, he, rfl⟩ := fires_tcLd (fun _ h => by cases h) hf (by rw [hpc]; exact hw)
    have hfr : ∀ r, r ∉ wrE s → (setRegs (next t) ds vals).regs r = t.regs r := fun r hr => by
      rw [hwr] at hr
      rw [setRegs_notMem hr]; rfl
    refine hl (by rw [setRegs_skel.1]; simp [next, hpc]) (by rw [setRegs_skel.2]; exact hflt)
      (envTyped_inQ hq ha ?_ hfr (by rw [hwr]; exact hok)) hfr
    rw [hev]
    exact setRegs_f32 hnd hlen (htag a vals .s32x32b (by rw [hwr]; exact hlen) he)
  · cases hs

/-- A rescale load site: a `tcgen05.ld` with its implicit wait. -/
@[expose] def rldS (s : Nat) (atd : List (Nat × VTag)) : Bool :=
  match sAtC s with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ =>
    Assumptions.all.any (·.tcLdWait s) && nlOk s && (qtab s).all (fun x => !ds.contains x.1) &&
      evT s == ds.map (·, .float .f32) && wOk s atd []
  | _ => false

/-- **The load of a rescale chunk** stays at its site with the carried tags. -/
theorem land_rld {s : Nat} {atd : List (Nat × VTag)} (hs : rldS s atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hsub : t.sub = 0)
    (hflt : t.fault = none) (hq : EnvTyped (qtab s) t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u)) : LandQ L g u := by
  unfold rldS at hs
  split at hs
  · rename_i ds ta hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨hw, hnl⟩, hqd⟩, -⟩, -⟩ := hs
    obtain ⟨vals, rfl⟩ := fires_rld (by rw [hpc]; exact hw) hsub hf
    refine LandQ.here hnl hpc (by rw [setRegs_skel.2]; exact hflt) ?_
    intro r tg hl'
    have h1 := hqd _ (mem_of_lookup hl')
    simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
      beq_iff_eq] at h1
    rw [setRegs_notMem (fun hm => h1 r hm rfl)]
    exact hq r tg hl'
  · cases hs

/-- **The implicit wait of a rescale chunk**, then its crossing. -/
theorem land_rldw {s : Nat} {atd : List (Nat × VTag)} (hs : rldS s atd = true)
    {t u : TState} {e : Event} {ins : Instr}
    (hc : kernel.code[s]? = some ins) (hpc : t.pc = s) (hsub : t.sub ≠ 0)
    (hflt : t.fault = none) (hq : EnvTyped (qtab s) t) (ha : EnvTyped atd t)
    (hev : EnvTyped (evT s) t)
    (hf : Fires s (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hl : LandAt L g s atd) : LandQ L g u := by
  unfold rldS at hs
  split at hs
  · rename_i ds ta hi
    obtain rfl := ins_of hi hc
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨hw, -⟩, -⟩, -⟩, hok⟩ := hs
    obtain ⟨-, rfl⟩ := fires_tcLd_wait (by rw [hpc]; exact hw) hsub hf
    have hfr : ∀ r, r ∉ ([] : List Nat) → ({ next t with sub := 0 } : TState).regs r =
        t.regs r := fun _ _ => rfl
    exact hl (by simp [next, hpc]) hflt
      (envTyped_inQ hq ha (envTyped_regs rfl hev) hfr hok)
  · cases hs

/-- The tags of a list of registers holding real `f32` payloads. -/
theorem envTyped_atd {sc pr c : Nat} {tg1 tg2 : VTag} {t : TState}
    (h1 : ∃ v, t.regs sc = some v ∧ tg1.sat v)
    (h2 : c ≠ 0 → ∃ v, t.regs pr = some v ∧ tg2.sat v) (hse : EnvTyped startEnv t) :
    EnvTyped (((sc, tg1) :: if c = 0 then [] else [(pr, tg2)]) ++ startEnv) t := by
  intro r tg hl
  simp only [List.cons_append, List.lookup_cons] at hl
  split at hl
  · rename_i hr
    cases hl
    simp only [beq_iff_eq] at hr
    subst hr
    exact h1
  · split at hl
    · exact hse r tg hl
    · rename_i hc
      simp only [List.cons_append, List.nil_append, List.lookup_cons] at hl
      split at hl
      · rename_i hr
        cases hl
        simp only [beq_iff_eq] at hr
        subst hr
        exact h2 hc
      · exact hse r tg hl


theorem sh_of {s d : Nat} {ins : Instr} (h : (sAtC s).any (shOk · d) = true)
    (hc : kernel.code[s]? = some ins) : shOk ins d = true := by
  cases hs : sAtC s with
  | none => rw [hs] at h; cases h
  | some i => obtain rfl := ins_of hs hc; rw [hs] at h; exact h

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## Value steps at the reciprocal and logarithm sites -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Vals
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction

noncomputable section

theorem not_swExp2_of_ge {pc : Nat} (h : 7746 ≤ pc) : pc ∉ Assumptions.swExp2Sites := by
  intro hm
  have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7746 := by decide
  exact Nat.not_lt.mpr h (hlt pc hm)

theorem not_lg2_of_ne {pc : Nat} (h1 : pc ≠ 9061) (h2 : pc ≠ 9075) :
    Assumptions.lg2Sites.contains pc = false := by
  have hall : Assumptions.lg2Sites = [9061, 9075] := rfl
  simp [hall, h1, h2]

theorem segFree_numeric {pc : Nat} (h : 7746 ≤ pc) :
    PTX.V5.Core.SegFreePc Assumptions.numeric pc :=
  Assumptions.numeric_segSites.pc (not_swExp2_of_ge h)

theorem floatForm_none_of_approx {op : Op} {f : Assumption.ApproxForm}
    (h : Assumption.ApproxForm.ofOp op = some f) : Assumption.FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [Assumption.ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [Assumption.FloatForm.ofOp, hop]
  | _ => simp [Assumption.ApproxForm.ofOp] at h

/-- At a correction pc the approximate reciprocal is read as its exact function. -/
theorem approxAt_rcp_corr {L : Launch} {g : Nat} {t : TState} (hpc : 7746 ≤ t.pc) :
    ApproxAt Assumptions.all (.rcp .f32) L g t := by
  intro op hf e he
  rw [Assumptions.execLocalA_all_eq_numeric, ((segFree_numeric hpc).at rfl).exec]
  have hi : Assumptions.idealArith.localRule L g t op = none :=
    Assumption.idealReal_localRule_none fun f hf' => by
      rw [floatForm_none_of_approx hf] at hf'; cases hf'
  have ha : Assumptions.approx.localRule L g t op = Assumption.execApproxExact t op :=
    Assumption.approxExact_localRule_of hf (by decide)
  have hl : Assumptions.lg2Operands op = none := by
    cases op <;> try rfl
    rename_i i
    cases he : i.op <;> simp [Assumptions.lg2Operands, he]
    simp [Assumption.ApproxForm.ofOp, he] at hf
  have hL : Assumptions.lg2.localRule L g t op = none := by simp [Assumptions.lg2, hl]
  have hB : Assumptions.bf16Convert.localRule L g t op = none := by
    cases op <;> try rfl
    cases hf
  simp only [execLocalRule, Assumptions.numeric, List.findSome?_cons, hi, ha, he]

/-- At a correction pc an ideal floating form is read by the ideal rule. -/
theorem idealAt_float_corr {L : Launch} {g : Nat} {t : TState} {op : Op}
    {form : Assumption.FloatForm} (hpc : 7746 ≤ t.pc)
    (hmem : form ∈ Assumptions.arithScope.float)
    (hf : Assumption.FloatForm.ofOp op = some form) {r : Exec TState}
    (hr : Assumption.execIdealFloat L g t op = some r) :
    execLocalA Assumptions.all L g t op = r := by
  rw [Assumptions.execLocalA_all_eq_numeric]
  exact Assumption.idealAt_head hmem (segFree_numeric hpc).tail op hf r hr

theorem tau_of_execLocalA {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (hcode : kernel.code[t.pc]? = some ⟨none, op⟩) (hflt : t.fault = none)
    (hloc : op.isLocal = true) (he : execLocalA Assumptions.all L g t op = .ok u) :
    Tau kernel Assumptions.all L g t u := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt hloc
  rwa [he] at hstep

theorem setReg_regs_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

/-- `setp.ne.f32 d, a, 0f00000000`. -/
abbrev setpNeInstr (d a : Nat) : FloatInstr :=
  { op := .setp (.ord .ne) none, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := [.reg a, .f32imm 0] }

theorem zero_read :
    Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok ((0 : ℝ) : EReal)) := by
  have hv : valFloat .f32 (b32 0) = .ok ((0 : ℚ) : ℝ) :=
    valFloat_b32 (by decide +kernel) (by decide)
  simpa [b32] using readEReal_of_valFloat hv

theorem tau_setp_f32_ne_zero {L : Launch} {g d a : Nat} {x : ℝ} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (setpNeInstr d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fv x)) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (.pred (Assumption.erealCompare .ne (x : EReal) (0 : ℝ))))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  refine idealAt_float_corr (form := .setp .f32) hpc (by decide) rfl ?_
  have hx := readEReal_float x
  simp only [f32] at hx
  simp [Assumption.execIdealFloat, Assumption.readERealOpnd, readReg, ha, fv, hx, zero_read,
    Assumption.bindRead, pure, Except.pure]

theorem tau_selp_f32 {L : Launch} {g d p : Nat} {a b : Opnd} {va vb : Value} {bv : Bool}
    {t : TState} (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some d],
      [a, b, .reg p]⟩⟩)
    (hflt : t.fault = none) (hp : t.regs p = some (.pred bv))
    (ha : readValue L g t 32 a = .ok va) (hb : readValue L g t 32 b = .ok vb)
    (hwa : va.bytes = 4) (hwb : vb.bytes = 4)
    (hloc : (Op.int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩).isLocal = true) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (if bv then va else vb))) := by
  refine tau_of_execLocalA hcode hflt hloc ?_
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) rfl, execLocalA_nil]
  exact execLocal_selp_of hp ha hb hwa hwb

theorem fRecip_eq_inv_recipV (x : ℝ) : fRecip x = (recipV x)⁻¹ := by
  unfold fRecip recipV
  by_cases h : x = 0 <;> simp [h]

theorem tau_rcp_of {L : Launch} {g d a : Nat} {x : ℝ} {va : Value} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (rcpInstr true d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some va) (hx : valFloat .f32 va = .ok (recipV x)) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (fv (fRecip x)))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  rw [exec_rcp_fin (approxAt_rcp_corr hpc) ha hx (recipV_ne_zero x), fRecip_eq_inv_recipV,
    one_div]
  rfl

theorem tau_rcp_recipV {L : Launch} {g d a : Nat} {x : ℝ} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (rcpInstr true d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fv (recipV x))) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (fv (fRecip x)))) :=
  tau_rcp_of hpc hcode hflt ha (valFloat_fl _)

theorem lg2_rules_none {L : Launch} {g d a : Nat} {t : TState} :
    Assumptions.idealArith.localRule L g t (.float (lg2Instr true d a)) = none ∧
    Assumptions.approx.localRule L g t (.float (lg2Instr true d a)) = none ∧
    Assumptions.bf16Convert.localRule L g t (.float (lg2Instr true d a)) = none ∧
    Assumptions.swExp2.localRule L g t (.float (lg2Instr true d a)) = none :=
  ⟨Assumption.idealReal_localRule_none fun f hf => by simp [Assumption.FloatForm.ofOp] at hf,
   Assumption.approxExact_localRule_none fun f hf => by simp [Assumption.ApproxForm.ofOp] at hf,
   rfl, rfl⟩

theorem tau_lg2_nonneg {L : Launch} {g d a : Nat} {x : ℝ} {t : TState}
    (hpc : t.pc = 9061 ∨ t.pc = 9075)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (lg2Instr true d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fv x)) (hx : 0 ≤ x) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (lg2V (Real.logb 2) x))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  have hge : 7746 ≤ t.pc := by rcases hpc with h | h <;> omega
  have hmem : Assumptions.lg2Sites.contains t.pc = true := by
    rcases hpc with h | h <;> simp [h, Assumptions.lg2Sites]
  have hmem' : t.pc ∈ Assumptions.lg2Sites := List.contains_iff_mem.mp hmem
  obtain ⟨h1, h2, h4, h5⟩ := lg2_rules_none (L := L) (g := g) (d := d) (a := a) (t := t)
  have hrd : Assumption.readERealOpnd t .f32 (.reg a) = some (.ok (x : EReal)) := by
    have hx' := readEReal_float x
    simp only [f32] at hx'
    simp [Assumption.readERealOpnd, readReg, ha, fv, hx', pure, Except.pure]
  refine exec_lg2_nonneg ha (fun hpos => ?_) (fun h0 => ?_) hx
  · rw [Assumptions.execLocalA_all_eq_numeric, ((segFree_numeric hge).at rfl).exec]
    simp [execLocalRule, Assumptions.numeric, h1, h2, Assumptions.lg2,
      Assumptions.lg2Operands, Assumption.readFinite, hrd, Assumption.bindRead, hpos,
      EReal.coe_ne_top, EReal.coe_ne_bot, pure, Except.pure, f32, hmem']
  · rw [Assumptions.execLocalA_all_eq_numeric, ((segFree_numeric hge).at rfl).exec]
    apply execLocalRule_of_none
    intro r hr
    simp only [Assumptions.numeric, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · simp [Assumptions.lg2, Assumptions.lg2Operands, Assumption.readFinite, hrd,
        Assumption.bindRead, h0, pure, Except.pure]
    · exact h4
    · exact h5

theorem scale_read {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    0 < scaleR p ∧
    Assumption.readEReal .f32 (w32 (paramW p.scaleLog2Bits)) =
      some (.ok ((scaleR p : ℝ) : EReal)) := by
  obtain ⟨s, -, hs, -, hspos, -⟩ := hp.scales
  have hlt : p.scaleLog2Bits < 2 ^ 32 :=
    (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1
  have hsr : scaleR p = (s : ℝ) := by simp [scaleR, hs]
  refine ⟨by rw [hsr]; exact_mod_cast hspos, ?_⟩
  have htr : truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits) = BitVec.ofNat 64 p.scaleLog2Bits := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by decide), Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega)]
  have hv := readEReal_of_valFloat (valFloat_b32 hs (by omega))
  simpa [w32, paramW, htr, hsr, b32] using hv

theorem ln2F_read :
    Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1060205080)) =
      some (.ok ((ln2F : ℝ) : EReal)) := by
  have hv : valFloat .f32 (b32 1060205080) = .ok (((1453635 / 2097152 : ℚ)) : ℝ) :=
    valFloat_b32 (by decide +kernel) (by decide)
  have h := readEReal_of_valFloat hv
  simp only [b32] at h
  rw [h]
  norm_num [ln2F]

abbrev fmaInstr (d a b c : Nat) : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 1⟩, rnd := some .rn, dsts := [some d],
    srcs := [.reg a, .reg b, .reg c] }

abbrev mulImmInstr (d a : Nat) (k : Nat) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := [.reg a, .f32imm k] }

theorem erealRead (e : EReal) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 e) = some (.ok e) := by
  unfold Assumption.erealValue
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · simp only [Assumption.readEReal, ite_true, pure, Except.pure, EReal.coe_toReal h1 h2]

theorem lg2V_read (rs : ℝ) :
    Assumption.readEReal .f32 (lg2V (Real.logb 2) rs) =
      some (.ok (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal))) := by
  by_cases h0 : rs = 0
  · simp only [lg2V, h0, ↓reduceIte, readEReal_negInf]
  · simp only [lg2V, h0, ↓reduceIte, readEReal_float]

theorem scale_mul_ne_top {s : ℝ} (hs : 0 < s) (x : Mx) : (s : EReal) * x.1 ≠ ⊤ := by
  rcases x with ⟨x, hnt⟩
  induction x using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hs]; exact bot_ne_top
  | top => exact absurd rfl hnt
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _

theorem mulE_coe_left {s : ℝ} (hs : s ≠ 0) (x : EReal) :
    Assumption.mulEReal (s : EReal) x = some (s * x) := by
  unfold Assumption.mulEReal
  split_ifs with h
  · exfalso
    rcases h with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact hs (EReal.coe_eq_zero.mp h)
    · exact EReal.coe_ne_top _ h
    · exact EReal.coe_ne_bot _ h
  · rfl

theorem mulE_coe_right {s : ℝ} (hs : s ≠ 0) (x : EReal) :
    Assumption.mulEReal x (s : EReal) = some (x * s) := by
  unfold Assumption.mulEReal
  split_ifs with h
  · exfalso
    rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact EReal.coe_ne_top _ h
    · exact EReal.coe_ne_bot _ h
    · exact hs (EReal.coe_eq_zero.mp h)
  · rfl

theorem addE_of_ne_top {x y : EReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    Assumption.addEReal x y = some (x + y) := by
  unfold Assumption.addEReal
  split_ifs with h
  · exfalso
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hx h
    · exact hy h
  · rfl

theorem lse_seq_val {p : Params} {rs : ℝ} {rm : Mx} :
    (if Assumption.erealCompare .ne (rs : EReal) (0 : ℝ) = true then
      Assumption.erealValue .f32
        (((scaleR p : EReal) * rm.1 + (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal))) *
          (ln2F : ℝ))
     else Value.bits 32 (BitVec.ofNat 64 4286578688)) = lseSel p rs rm := by
  by_cases h0 : rs = 0
  · simp [lseSel, h0, Assumption.erealCompare]
  · simp [lseSel, h0, lseOf, Assumption.erealCompare]

theorem tau_lse_seq {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {t : TState} {dLg dFma dMul dSel rSum rMax rPred : Nat}
    {rs : ℝ} {rm : Mx}
    (hpc : t.pc = 9061 ∨ t.pc = 9075) (hflt : t.fault = none) (hrs : 0 ≤ rs)
    (hcLg : kernel.code[t.pc]? = some ⟨none, .float (lg2Instr true dLg rSum)⟩)
    (hcFma : kernel.code[t.pc + 1]? = some ⟨none, .float (fmaInstr dFma 7134 rMax dLg)⟩)
    (hcMul : kernel.code[t.pc + 2]? = some ⟨none, .float (mulImmInstr dMul dFma 1060205080)⟩)
    (hcSel : kernel.code[t.pc + 3]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some dSel],
      [.reg dMul, .f32imm 4286578688, .reg rPred]⟩⟩)
    (hsum : t.regs rSum = some (fv rs))
    (hmax : t.regs rMax = some (mxVal rm))
    (hsc : t.regs 7134 = some (w32 (paramW p.scaleLog2Bits)))
    (hpred : t.regs rPred = some (.pred (Assumption.erealCompare .ne (rs : EReal) (0 : ℝ))))
    (hne1 : dLg ≠ 7134 ∧ dLg ≠ rMax ∧ dLg ≠ rPred)
    (hne2 : dFma ≠ rPred) (hne3 : dMul ≠ rPred) :
    ∃ t4, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t4 ∧
      t4.pc = t.pc + 4 ∧ t4.fault = none ∧
      t4.regs dSel = some (lseSel p rs rm) ∧
      ∀ r, r ≠ dLg → r ≠ dFma → r ≠ dMul → r ≠ dSel → t4.regs r = t.regs r := by
  obtain ⟨hspos, hscR⟩ := scale_read hp
  have hge : 7746 ≤ t.pc := by rcases hpc with h | h <;> omega
  let fmaE : EReal :=
    (scaleR p : EReal) * rm.1 + (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal))
  have hlg_ne_top : (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal)) ≠ ⊤ := by
    split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top _
  have h1 := tau_lg2_nonneg (L := L) (g := g) hpc hcLg hflt hsum hrs
  have h2 := tau_of_execLocalA (L := L) (g := g)
    (t := PTX.next (setReg t dLg (lg2V (Real.logb 2) rs))) hcFma hflt rfl
    (idealAt_float_corr (form := .fma .f32) (by simp only [PTX.next, setReg]; omega)
      (by decide) rfl
      (by
        simp only [Assumption.execIdealFloat]
        rw [readERealOpnd_reg (v := w32 (paramW p.scaleLog2Bits))
            (by simp [PTX.next, setReg_regs_ne hne1.1.symm, hsc]),
          readERealOpnd_reg (v := mxVal rm)
            (by simp [PTX.next, setReg_regs_ne hne1.2.1.symm, hmax]),
          readERealOpnd_reg (v := lg2V (Real.logb 2) rs) (by simp [PTX.next, setReg]), hscR,
          erealRead, lg2V_read]
        simp only [Assumption.bindRead, mulE_coe_left hspos.ne', Option.bind_some,
          addE_of_ne_top (scale_mul_ne_top hspos rm) hlg_ne_top, Option.map_some]
        rfl))
  have h3 := tau_of_execLocalA (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg t dLg (lg2V (Real.logb 2) rs))) dFma
      (Assumption.erealValue .f32 fmaE))) hcMul hflt rfl
    (idealAt_float_corr (form := .mul .f32) (by simp only [PTX.next, setReg]; omega)
      (by decide) rfl
      (by
        simp only [Assumption.execIdealFloat]
        rw [readERealOpnd_reg (v := Assumption.erealValue .f32 fmaE) (by simp [PTX.next, setReg])]
        simp only [Assumption.readERealOpnd, erealRead, ln2F_read, Assumption.bindRead,
          mulE_coe_right (show (ln2F : ℝ) ≠ 0 by norm_num [ln2F]), Option.map_some]
        rfl))
  have h4 := tau_selp_f32 (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg (PTX.next (setReg t dLg (lg2V (Real.logb 2) rs)))
      dFma (Assumption.erealValue .f32 fmaE))) dMul
      (Assumption.erealValue .f32 (fmaE * (ln2F : ℝ)))))
    (bv := Assumption.erealCompare .ne (rs : EReal) ((0 : ℝ) : EReal))
    (by simp only [PTX.next, setReg]; omega) hcSel hflt
    (by simp [PTX.next, setReg_regs_ne hne3.symm, setReg_regs_ne hne2.symm,
      setReg_regs_ne hne1.2.2.symm, hpred])
    (readValue_reg (v := Assumption.erealValue .f32 (fmaE * (ln2F : ℝ)))
      (by simp [PTX.next, setReg])) rfl
    (by simp [Assumption.erealValue]; split_ifs <;> rfl) rfl rfl
  refine ⟨_, .head h1 (.head h2 (.head h3 (.head h4 .refl))), ?_, hflt, ?_, ?_⟩
  · simp only [PTX.next, setReg]
  · simp only [PTX.next, setReg, Function.update_self]
    rw [lse_seq_val]
  · intro r h1' h2' h3' h4'
    simp only [PTX.next, setReg_regs_ne h4', setReg_regs_ne h3', setReg_regs_ne h2',
      setReg_regs_ne h1']

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict.Vals

/-! ## Event tags from the value machine's step -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent

noncomputable section

theorem word32_some {v : Value} {f : BitVec 64 → Correction.D} {d : Correction.D}
    (h : Correction.word32 v f = some (some d)) : ∃ x, v = .bits 32 x := by
  unfold Correction.word32 at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem real32_some {v : Value} {f : ℝ → Correction.D} {d : Correction.D}
    (h : Correction.real32 v f = some (some d)) : ∃ x, v = .float .f32 x := by
  unfold Correction.real32 at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem scale32_some {v : Value} {f : Correction.Sc → Correction.D} {d : Correction.D}
    (h : Correction.scale32 v f = some (some d)) : (VTag.floatData .f32).sat v := by
  unfold Correction.scale32 at h
  split at h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · cases h

theorem max32_some {v : Value} {f : Correction.Mx → Correction.D} {d : Correction.D}
    (h : Correction.max32 v f = some (some d)) : VTag.floatOrNegInf.sat v := by
  unfold Correction.max32 at h
  split at h
  · rename_i hx
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨x, hnt⟩ := x
    unfold Assumption.erealValue
    split_ifs with h1 h2
    · exact absurd h1 hnt
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · cases h

theorem flN_all {n : Nat} {vals : List Value} {f : Nat → ℝ} (h : Correction.flN n vals = some f)
    (hl : vals.length = n) : ∀ v ∈ vals, ∃ x, v = .float .f32 x := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  unfold Correction.flN at h
  split_ifs at h with hall
  have hm := List.all_eq_true.mp hall i (List.mem_range.mpr (by omega))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hm
  revert hm
  generalize vals[i] = w
  intro hm
  unfold Correction.fl32 at hm
  split at hm
  · exact ⟨_, rfl⟩
  · cases hm

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## The landings of every correction site -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site)

noncomputable section

/-- The sites whose landings need value facts beyond the carried tags. -/
@[expose] def handSite : Site → Bool
  | .tiles false | .farr _ | .total _ => true
  | .fdone st k => st.val == 1 && k.val == 1
  | .lse h => h.val == 0
  | _ => false

theorem f_arr : ∀ k : Fin 2, nwS (Site.pc (.arr k)) startEnv = true ∧
    Site.pc (.arr k) ∈ regList := by decide +kernel
theorem f_nb : ∀ k : Fin 2, nwS (Site.pc (.nb k)) startEnv = true ∧
    Site.pc (.nb k) ∈ regList := by decide +kernel
theorem f_rbar : ∀ k : Fin 2, nwS (Site.pc (.rbar k)) startEnv = true ∧
    Site.pc (.rbar k) ∈ regList := by decide +kernel
theorem f_rwait : ∀ k : Fin 2, nwS (Site.pc (.rwait k)) startEnv = true ∧
    Site.pc (.rwait k) ∈ regList := by decide +kernel
theorem f_rarr : ∀ st k : Fin 2, nwS (Site.pc (.rarr st k)) startEnv = true ∧
    Site.pc (.rarr st k) ∈ regList := by decide +kernel
theorem f_rst : ∀ (st : Fin 2) (c : Fin 8), nwS (Site.pc (.rst st c)) startEnv = true ∧
    Site.pc (.rst st c) ∈ regList := by decide +kernel
theorem f_fbar : ∀ k : Fin 2, nwS (Site.pc (.fbar k)) startEnv = true ∧
    Site.pc (.fbar k) ∈ regList := by decide +kernel
theorem f_fwl : ∀ (st : Fin 2) (j : Fin 16), nwS (Site.pc (.fwl st j)) startEnv = true ∧
    Site.pc (.fwl st j) ∈ regList := by decide +kernel
theorem f_fst : ∀ (st : Fin 2) (j : Fin 16) (h : Fin 2),
    nwS (Site.pc (.fst st j h)) startEnv = true ∧ Site.pc (.fst st j h) ∈ regList := by
  decide +kernel
theorem f_fence : ∀ k : Fin 2, nwS (Site.pc (.fence k)) startEnv = true ∧
    Site.pc (.fence k) ∈ regList := by decide +kernel
theorem f_fdone : ∀ st k : Fin 2, ¬ (st.val = 1 ∧ k.val = 1) →
    nwS (Site.pc (.fdone st k)) startEnv = true ∧ Site.pc (.fdone st k) ∈ regList := by
  decide +kernel
theorem f_lse1 : nwS (Site.pc (.lse 1)) startEnv = true ∧ Site.pc (.lse 1) ∈ regList := by
  decide +kernel
theorem f_barEnd : ∀ l : Bool, nwS (Site.pc (.barEnd l)) startEnv = true ∧
    Site.pc (.barEnd l) ∈ regList := by decide +kernel
theorem f_single : nwS (Site.pc .bar1) startEnv = true ∧ Site.pc .bar1 ∈ regList ∧
    nwS (Site.pc .free) startEnv = true ∧ Site.pc .free ∈ regList ∧
    nwS (Site.pc .farr0) startEnv = true ∧ Site.pc .farr0 ∈ regList ∧
    nwS (Site.pc .setmax) ([(7277, .bits 32)] ++ startEnv) = true := by decide +kernel

theorem f_word : ∀ k, ldS (Site.pc (.word k)) (wrE (Site.pc (.word k))).head! (.bits 32)
    startEnv = true ∧ Site.pc (.word k) ∈ regList := by intro k; cases k <;> decide +kernel
theorem f_q : ldS (Site.pc .q0) (wrE (Site.pc .q0)).head! (.bits 32) startEnv = true ∧
    Site.pc .q0 ∈ regList ∧
    ldS (Site.pc .q1) (wrE (Site.pc .q1)).head! (.bits 32) startEnv = true ∧
    Site.pc .q1 ∈ regList ∧
    ldS (Site.pc .uk) (wrE (Site.pc .uk)).head! (.bits 32) startEnv = true ∧
    Site.pc .uk ∈ regList := by
  decide +kernel
theorem f_rscale : ∀ st : Fin 2, ldS (Site.pc (.rscale st)) (if st.val = 0 then 1651 else 1652)
    (.floatData .f32) startEnv = true ∧ Site.pc (.rscale st) ∈ regList := by decide +kernel
theorem f_fsum : ∀ st : Fin 2, ldS (Site.pc (.fsum st)) (wrE (Site.pc (.fsum st))).head!
    (.float .f32) startEnv = true ∧ Site.pc (.fsum st) ∈ regList := by decide +kernel
theorem f_fmax : ∀ st : Fin 2, ldS (Site.pc (.fmax st)) (wrE (Site.pc (.fmax st))).head!
    .floatOrNegInf startEnv = true ∧ Site.pc (.fmax st) ∈ regList := by decide +kernel
theorem f_down : ∀ k, shS (Site.pc (.down k)) (wrE (Site.pc (.down k))).head! startEnv = true ∧
    Site.pc (.down k) ∈ regList := by intro k; cases k <;> decide +kernel
theorem f_up : ∀ k (j : Fin 5), shS (Site.pc (.up k j)) (wrE (Site.pc (.up k j))).head!
    startEnv = true ∧ Site.pc (.up k j) ∈ regList := by intro k; cases k <;> decide +kernel
theorem f_pre : ∀ l, shS (Site.pc (.pre l)) (wrE (Site.pc (.pre l))).head! startEnv = true ∧
    Site.pc (.pre l) ∈ regList := by decide +kernel
theorem f_tiles : shS (Site.pc (.tiles true)) 7130 startEnv = true ∧
    Site.pc (.tiles true) ∈ regList := by decide +kernel
theorem f_vote : ∀ l, vtS (Site.pc (.vote l)) (wrE (Site.pc (.vote l))).head! startEnv = true ∧
    Site.pc (.vote l) ∈ regList := by decide +kernel
theorem f_rvote : ∀ st : Fin 2, vtS (Site.pc (.rvote st)) (wrE (Site.pc (.rvote st))).head!
    startEnv = true ∧ Site.pc (.rvote st) ∈ regList := by decide +kernel
theorem f_fw : ∀ st k : Fin 2, wtS (Site.pc (.fw st k)) (wrE (Site.pc (.fw st k))).head!
    startEnv = true ∧ Site.pc (.fw st k) ∈ regList := by decide +kernel
theorem f_wend : ∀ l, wtS (Site.pc (.wend l)) (wrE (Site.pc (.wend l))).head! startEnv = true ∧
    Site.pc (.wend l) ∈ regList := by decide +kernel
theorem f_fld : ∀ (st : Fin 2) (j : Fin 16), tlS (Site.pc (.fld st j)) startEnv = true ∧
    Site.pc (.fld st j) ∈ regList ∧ (wrE (Site.pc (.fld st j))).length = 8 := by decide +kernel
theorem f_rldw : ∀ (st : Fin 2) (c : Fin 8),
    evT (Site.pc (.rldw st c)) = ((List.range 16).map
      (Correction.tcDstRegAt (Correction.rldPc st c))).map (·, .float .f32) ∧
    Correction.rScaleRegAt st = (if st.val = 0 then 1651 else 1652) ∧
    Correction.rPairRegAt st = (if st.val = 0 then 9003 else 9134) := by decide +kernel
theorem f_rld : ∀ (st : Fin 2) (c : Fin 8),
    rldS (Site.pc (.rld st c)) (atdF st.val c.val ++ startEnv) = true ∧
    rldS (Site.pc (.rld st c)) (atdB st.val c.val ++ startEnv) = true := by decide +kernel

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

/-! ## The landing obligation of every correction site -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps PTX.V5.Core
open PTX.Kernels.TmlFa4Fwd.Proof.StrictEvent
open PTX.Kernels.TmlFa4Fwd.Proof.Correction (Site)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The carried invariant of the correction lanes. -/
@[expose] def QC (t : TState) : Prop := EnvTyped (qtab t.pc) t

theorem dst7745 : Correction.dstRegAt 7745 = 7277 := by kernel_rfl

end
end PTX.Kernels.TmlFa4Fwd.Proof.CorrStrict

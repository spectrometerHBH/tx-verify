-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftMath
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrictBase

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
section
set_option maxRecDepth 200000
/-- An anchored state of the crossing after site 7457. -/
@[expose] def aS7457_197 : SX :=
  ([
    (1604, .float .f32), (1603, .float .f32), (1602, .float .f32), (1601, .float .f32),
    (1600, .float .f32), (1599, .float .f32), (1598, .float .f32), (1597, .float .f32),
    (1596, .float .f32), (1595, .float .f32), (1594, .float .f32), (1593, .float .f32),
    (1592, .float .f32), (1591, .float .f32), (1590, .float .f32), (1589, .float .f32),
    (1588, .float .f32), (1587, .float .f32), (1586, .float .f32), (1585, .float .f32),
    (1584, .float .f32), (1583, .float .f32), (1582, .float .f32), (1581, .float .f32),
    (1580, .float .f32), (1579, .float .f32), (1578, .float .f32), (1577, .float .f32),
    (1576, .float .f32), (1575, .float .f32), (1574, .float .f32), (1573, .float .f32),
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (5146, .float .f32), (5149, .float .f32), (5140, .float .f32), (5143, .float .f32),
    (1548, .float .f32), (1547, .float .f32), (1546, .float .f32), (1545, .float .f32),
    (1544, .float .f32), (1543, .float .f32), (1542, .float .f32), (1541, .float .f32),
    (1540, .float .f32), (1539, .float .f32), (1538, .float .f32), (1537, .float .f32),
    (5134, .float .f32), (5137, .float .f32), (5128, .float .f32), (5131, .float .f32),
    (1536, .float .f32), (1535, .float .f32), (1534, .float .f32), (1533, .float .f32),
    (1532, .float .f32), (1531, .float .f32), (1530, .float .f32), (1529, .float .f32),
    (1528, .float .f32), (1527, .float .f32), (1526, .float .f32), (1525, .float .f32),
    (1524, .float .f32), (1523, .float .f32), (1522, .float .f32), (1521, .float .f32),
    (1520, .float .f32), (1519, .float .f32), (1518, .float .f32), (1517, .float .f32),
    (1516, .float .f32), (1515, .float .f32), (1514, .float .f32), (1513, .float .f32),
    (1512, .float .f32), (1511, .float .f32), (1510, .float .f32), (1509, .float .f32),
    (1508, .float .f32), (1507, .float .f32), (1506, .float .f32), (1505, .float .f32),
    (1504, .float .f32), (1503, .float .f32), (1502, .float .f32), (1501, .float .f32),
    (1500, .float .f32), (1499, .float .f32), (1498, .float .f32), (1497, .float .f32),
    (1496, .float .f32), (1495, .float .f32), (1494, .float .f32), (1493, .float .f32),
    (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7463. -/
@[expose] def aS7463_198 : SX :=
  ([
    (8949, .floatPair .f32), (8947, .floatPair .f32), (8945, .floatPair .f32),
    (8943, .floatPair .f32), (1062, .bits 32), (2535, .bits 32), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (7256, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (1230, .float .f32),
    prdS 441, (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7463. -/
@[expose] def aS7463_199 : SX :=
  ([
    (7255, .floatOrNegInf), prdS 651, (7254, .bits 32), (7254, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7253, .bits 32), (7253, .bits 32), (7257, .float .f32), (1062, .bits 32),
    (2535, .bits 32), (7256, .floatOrNegInf), (7133, .bits 32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7463. -/
@[expose] def aS7463_200 : SX :=
  ([
    (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf), (7254, .bits 32),
    (7254, .bits 32), (7258, .bits 32), (7258, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (7257, .float .f32), (7133, .bits 32), (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7463. -/
@[expose] def aS7463_201 : SX :=
  ([
    prdS 652, (7151, .bits 32), (7257, .float .f32), (7256, .floatOrNegInf), prdS 441,
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7616. -/
@[expose] def aS7616_202 : SX :=
  ([
    (7259, .bits 32), (7506, .bits 64), prdS 652, (7151, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7616. -/
@[expose] def aS7616_203 : SX :=
  ([
    (7151, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7622. -/
@[expose] def aS7622_204 : SX :=
  ([
    (7262, .bits 32), (1605, .bits 32), (7151, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7622. -/
@[expose] def aS7622_205 : SX :=
  ([
    prdS 661, prdS 660, prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7262, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7622. -/
@[expose] def aS7622_206 : SX :=
  ([
    prdS 661, prdS 660, prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7262, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7642. -/
@[expose] def aS7642_207 : SX :=
  ([
    (5824, .bits 32), prdS 660, prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7645. -/
@[expose] def aS7645_208 : SX :=
  ([
    (5827, .bits 32), prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7648. -/
@[expose] def aS7648_209 : SX :=
  ([
    (5830, .bits 32), prdS 658, prdS 657, (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7651. -/
@[expose] def aS7651_210 : SX :=
  ([
    (5833, .bits 32), prdS 657, (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7654. -/
@[expose] def aS7654_211 : SX :=
  ([
    (7263, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_212 : SX :=
  ([
    (7265, .bits 32), prdS 662, (1606, .bits 32), (7266, .bits 32), (7264, .bits 32),
    (1062, .bits 32), (2535, .bits 32), (7506, .bits 64), (7263, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_213 : SX :=
  ([
    prdS 677, (1606, .bits 32), (7266, .bits 32), (7264, .bits 32), (1062, .bits 32),
    (2535, .bits 32), (7263, .bits 32), (7141, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_214 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_215 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_216 : SX :=
  ([
    (7266, .bits 32), (7266, .bits 32), (7265, .bits 32), (7265, .bits 32), prdS 663,
    (1608, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7264, .bits 32),
    (1062, .bits 32), (2535, .bits 32), (7506, .bits 64), (7263, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_217 : SX :=
  ([
    (7260, .bits 32), (7260, .bits 32), prdS 676, (7266, .bits 32), (7266, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (1607, .bits 32), (1606, .bits 32), (7264, .bits 32),
    (1062, .bits 32), (2535, .bits 32), (7506, .bits 64), (7263, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_218 : SX :=
  ([
    (7266, .bits 32), (7266, .bits 32), (7266, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), prdS 663, (1608, .bits 32), (7260, .bits 32), (7260, .bits 32),
    (1607, .bits 32), (1606, .bits 32), (7264, .bits 32), (1062, .bits 32), (2535, .bits 32),
    (7506, .bits 64), (7263, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_219 : SX :=
  ([
    (7261, .bits 32), prdS 664, (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7506, .bits 64), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_220 : SX :=
  ([
    prdS 665, (7261, .bits 32), (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_221 : SX :=
  ([
    (1609, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32), (7260, .bits 32),
    (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_222 : SX :=
  ([
    prdS 677, (7266, .bits 32), (7266, .bits 32), (1606, .bits 32), (7264, .bits 32),
    (1062, .bits 32), (2535, .bits 32), (7263, .bits 32), (7141, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_223 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_224 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_225 : SX :=
  ([
    (7261, .bits 32), prdS 664, (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7506, .bits 64), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_226 : SX :=
  ([
    prdS 665, (7261, .bits 32), (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7657. -/
@[expose] def aS7657_227 : SX :=
  ([
    (1609, .bits 32), (7265, .bits 32), (7265, .bits 32), (7260, .bits 32), (1607, .bits 32),
    (1606, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7677. -/
@[expose] def aS7677_228 : SX :=
  ([
    prdS 665, (7261, .bits 32), (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7679. -/
@[expose] def aS7679_229 : SX :=
  ([
    prdS 667, (7262, .bits 32), (1610, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7679. -/
@[expose] def aS7679_230 : SX :=
  ([
    prdS 675, prdS 674, prdS 673, prdS 672, prdS 671, (7262, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32),
    (1606, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7679. -/
@[expose] def aS7679_231 : SX :=
  ([
    prdS 675, prdS 674, prdS 673, prdS 672, prdS 671, (7262, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32),
    (1606, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7700. -/
@[expose] def aS7700_232 : SX :=
  ([
    (5845, .bits 32), prdS 674, prdS 673, prdS 672, prdS 671, (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7703. -/
@[expose] def aS7703_233 : SX :=
  ([
    (5848, .bits 32), prdS 673, prdS 672, prdS 671, (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7706. -/
@[expose] def aS7706_234 : SX :=
  ([
    (5851, .bits 32), prdS 672, prdS 671, (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7709. -/
@[expose] def aS7709_235 : SX :=
  ([
    (5854, .bits 32), prdS 671, (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7712. -/
@[expose] def aS7712_236 : SX :=
  ([
    (7263, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32), (7260, .bits 32),
    (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_237 : SX :=
  ([
    (7260, .bits 32), (7260, .bits 32), (7260, .bits 32), prdS 676, (7266, .bits 32),
    (7264, .bits 32), (1062, .bits 32), (2535, .bits 32), (7506, .bits 64), (7263, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (7265, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_238 : SX :=
  ([
    (7266, .bits 32), (7266, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), prdS 663, (1608, .bits 32), (7260, .bits 32), (7260, .bits 32),
    (7260, .bits 32), (7264, .bits 32), (1062, .bits 32), (2535, .bits 32), (7506, .bits 64),
    (7263, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_239 : SX :=
  ([
    (7260, .bits 32), (7260, .bits 32), (7260, .bits 32), (7260, .bits 32), prdS 676,
    (7266, .bits 32), (7266, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7264, .bits 32), (1062, .bits 32), (2535, .bits 32), (7506, .bits 64),
    (7263, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_240 : SX :=
  ([
    prdS 677, (7266, .bits 32), (7266, .bits 32), (7264, .bits 32), (1062, .bits 32),
    (2535, .bits 32), (7263, .bits 32), (1606, .bits 32), (7141, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_241 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_242 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_243 : SX :=
  ([
    (7261, .bits 32), prdS 664, (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (7260, .bits 32),
    (7506, .bits 64), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_244 : SX :=
  ([
    prdS 665, (7261, .bits 32), (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (7260, .bits 32),
    (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_245 : SX :=
  ([
    (1609, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_246 : SX :=
  ([
    prdS 677, (7266, .bits 32), (7264, .bits 32), (1062, .bits 32), (2535, .bits 32),
    (7263, .bits 32), (1606, .bits 32), (7141, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_247 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7715. -/
@[expose] def aS7715_248 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7726. -/
@[expose] def aS7726_249 : SX :=
  ([
    prdS 679, (1611, .bits 32)],
  [])
/-- An anchored state of the crossing after site 7726. -/
@[expose] def aS7726_250 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7732. -/
@[expose] def aS7732_251 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 7741. -/
@[expose] def aS7741_252 : SX :=
  ([
    prdS 681],
  [])
/-- An anchored state of the crossing after site 7741. -/
@[expose] def aS7741_253 : SX :=
  ([],
  [])
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
theorem caS7457_197 : chkA 7458 7463 (inS 7457) aS7457_197 = true := by
  decide +kernel
theorem caS7463_198 : chkA 7466 7566 (inS 7463) aS7463_198 = true := by
  decide +kernel
theorem caS7463_199 : chkA 7566 7604 (aS7463_198) aS7463_199 = true := by
  decide +kernel
theorem caS7463_200 : chkA 6661 6676 (aS7463_199) aS7463_200 = true := by
  decide +kernel
theorem caS7463_201 : chkA 7605 7614 (aS7463_199) aS7463_201 = true := by
  decide +kernel
theorem caS7616_202 : chkA 7617 7618 (inS 7616) aS7616_202 = true := by
  decide +kernel
theorem caS7616_203 : chkA 7619 7621 (aS7616_202) aS7616_203 = true := by
  decide +kernel
theorem caS7622_204 : chkA 7623 7625 (inS 7622) aS7622_204 = true := by
  decide +kernel
theorem caS7622_205 : chkA 7636 7642 (aS7622_204) aS7622_205 = true := by
  decide +kernel
theorem caS7622_206 : chkA 7626 7642 (aS7622_204) aS7622_206 = true := by
  decide +kernel
theorem caS7642_207 : chkA 7643 7645 (inS 7642) aS7642_207 = true := by
  decide +kernel
theorem caS7645_208 : chkA 7646 7648 (inS 7645) aS7645_208 = true := by
  decide +kernel
theorem caS7648_209 : chkA 7649 7651 (inS 7648) aS7648_209 = true := by
  decide +kernel
theorem caS7651_210 : chkA 7652 7654 (inS 7651) aS7651_210 = true := by
  decide +kernel
theorem caS7654_211 : chkA 7655 7657 (inS 7654) aS7654_211 = true := by
  decide +kernel
theorem caS7657_212 : chkA 7658 7662 (inS 7657) aS7657_212 = true := by
  decide +kernel
theorem caS7657_213 : chkA 7720 7721 (aS7657_212) aS7657_213 = true := by
  decide +kernel
theorem caS7657_214 : chkA 7733 7738 (aS7657_213) aS7657_214 = true := by
  decide +kernel
theorem caS7657_215 : chkA 7722 7726 (aS7657_213) aS7657_215 = true := by
  decide +kernel
theorem caS7657_216 : chkA 7663 7670 (aS7657_212) aS7657_216 = true := by
  decide +kernel
theorem caS7657_217 : chkA 7717 7719 (aS7657_216) aS7657_217 = true := by
  decide +kernel
theorem caS7657_218 : chkA 7666 7670 (aS7657_217) aS7657_218 = true := by
  decide +kernel
theorem caS7657_219 : chkA 7671 7674 (aS7657_218) aS7657_219 = true := by
  decide +kernel
theorem caS7657_220 : chkA 7678 7679 (aS7657_219) aS7657_220 = true := by
  decide +kernel
theorem caS7657_221 : chkA 7675 7677 (aS7657_219) aS7657_221 = true := by
  decide +kernel
theorem caS7657_222 : chkA 7720 7721 (aS7657_217) aS7657_222 = true := by
  decide +kernel
theorem caS7657_223 : chkA 7733 7738 (aS7657_222) aS7657_223 = true := by
  decide +kernel
theorem caS7657_224 : chkA 7722 7726 (aS7657_222) aS7657_224 = true := by
  decide +kernel
theorem caS7657_225 : chkA 7671 7674 (aS7657_216) aS7657_225 = true := by
  decide +kernel
theorem caS7657_226 : chkA 7678 7679 (aS7657_225) aS7657_226 = true := by
  decide +kernel
theorem caS7657_227 : chkA 7675 7677 (aS7657_225) aS7657_227 = true := by
  decide +kernel
theorem caS7677_228 : chkA 7678 7679 (inS 7677) aS7677_228 = true := by
  decide +kernel
theorem caS7679_229 : chkA 7680 7684 (inS 7679) aS7679_229 = true := by
  decide +kernel
theorem caS7679_230 : chkA 7695 7700 (aS7679_229) aS7679_230 = true := by
  decide +kernel
theorem caS7679_231 : chkA 7685 7700 (aS7679_229) aS7679_231 = true := by
  decide +kernel
theorem caS7700_232 : chkA 7701 7703 (inS 7700) aS7700_232 = true := by
  decide +kernel
theorem caS7703_233 : chkA 7704 7706 (inS 7703) aS7703_233 = true := by
  decide +kernel
theorem caS7706_234 : chkA 7707 7709 (inS 7706) aS7706_234 = true := by
  decide +kernel
theorem caS7709_235 : chkA 7710 7712 (inS 7709) aS7709_235 = true := by
  decide +kernel
theorem caS7712_236 : chkA 7713 7715 (inS 7712) aS7712_236 = true := by
  decide +kernel
theorem caS7715_237 : chkA 7716 7719 (inS 7715) aS7715_237 = true := by
  decide +kernel
theorem caS7715_238 : chkA 7666 7670 (aS7715_237) aS7715_238 = true := by
  decide +kernel
theorem caS7715_239 : chkA 7717 7719 (aS7715_238) aS7715_239 = true := by
  decide +kernel
theorem caS7715_240 : chkA 7720 7721 (aS7715_239) aS7715_240 = true := by
  decide +kernel
theorem caS7715_241 : chkA 7733 7738 (aS7715_240) aS7715_241 = true := by
  decide +kernel
theorem caS7715_242 : chkA 7722 7726 (aS7715_240) aS7715_242 = true := by
  decide +kernel
theorem caS7715_243 : chkA 7671 7674 (aS7715_238) aS7715_243 = true := by
  decide +kernel
theorem caS7715_244 : chkA 7678 7679 (aS7715_243) aS7715_244 = true := by
  decide +kernel
theorem caS7715_245 : chkA 7675 7677 (aS7715_243) aS7715_245 = true := by
  decide +kernel
theorem caS7715_246 : chkA 7720 7721 (aS7715_237) aS7715_246 = true := by
  decide +kernel
theorem caS7715_247 : chkA 7733 7738 (aS7715_246) aS7715_247 = true := by
  decide +kernel
theorem caS7715_248 : chkA 7722 7726 (aS7715_246) aS7715_248 = true := by
  decide +kernel
theorem caS7726_249 : chkA 7727 7729 (inS 7726) aS7726_249 = true := by
  decide +kernel
theorem caS7726_250 : chkA 7730 7731 (aS7726_249) aS7726_250 = true := by
  decide +kernel
theorem caS7732_251 : chkA 7733 7738 (inS 7732) aS7732_251 = true := by
  decide +kernel
theorem caS7741_252 : chkA 7742 7744 (inS 7741) aS7741_252 = true := by
  decide +kernel
theorem caS7741_253 : chkA 7745 7746 (aS7741_252) aS7741_253 = true := by
  decide +kernel
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section
theorem loopN7657 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∀ w : TState, (w.pc = 7717 ∧ w.fault = none ∧ w.sub = 0 ∧ w.acc = [] ∧
      EnvTyped (aS7657_216).1 w ∧ XTyped p (aS7657_216).2 w) → Term L g w → LandS p L g w :=
  landS_loop fun _ ⟨hp0, hf0, hs0, ha0, he0, hx0⟩ IH =>
  LandS.runAR hp (lo := 7717) (hi := 7719) (st := aS7657_216) aS7657_217 caS7657_217
        hp0 hf0 hs0 ha0 he0 hx0  fun _ Ra4 p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 7719) (pr := 676) (tgt := 7666) (neg := false) (uni := false)
        (env := (aS7657_217).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ Rb5 p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 7666) (hi := 7670) (st := aS7657_217) aS7657_218 caS7657_218
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ Ra6 p6 f6 s6 a6 e6 x6 =>
        LandX.gbraR (pc := 7670) (pr := 663) (tgt := 7717) (neg := false) (uni := false)
          (env := (aS7657_218).1) (by decide +kernel) (by decide +kernel) p6 f6 e6 s6 a6
          (fun _ Rb7 p7 f7 r7 s7 a7 =>
          IH _ (Relation.TransGen.tail' ((Ra4.tail Rb5).trans Ra6) Rb7)
          ⟨p7, f7, s7, a7, envTyped_regs' r7 (envEntails_sound (by decide +kernel) e6),
          xTyped_regs r7 (xEntails_sound (by decide +kernel) x6)⟩)
          (fun _ _ q7 g7 w7 t7 b7 =>
          LandS.runAR hp (lo := 7671) (hi := 7674) (st := aS7657_218) aS7657_219 caS7657_219
            q7 g7 t7 b7 (envTyped_regs' w7 e6) (xTyped_regs w7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.gbraR (pc := 7674) (pr := 664) (tgt := 7678) (neg := false) (uni := false)
            (env := (aS7657_219).1) (by decide +kernel) (by decide +kernel) p8 f8 e8 s8 a8
            (fun _ _ p9 f9 r9 s9 a9 =>
            LandS.runAR hp (lo := 7678) (hi := 7679) (st := aS7657_219) aS7657_220 caS7657_220
              p9 f9 s9 a9 (envTyped_regs' r9 e8) (xTyped_regs r9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 7679) (by decide +kernel) (env := (aS7657_220).1)
              (xs := (aS7657_220).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10)
            (fun _ _ q9 g9 w9 t9 b9 =>
            LandS.runAR hp (lo := 7675) (hi := 7677) (st := aS7657_219) aS7657_221 caS7657_221
              q9 g9 t9 b9 (envTyped_regs' w9 e8) (xTyped_regs w9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 7677) (by decide +kernel) (env := (aS7657_221).1)
              (xs := (aS7657_221).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10)))
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 7720) (hi := 7721) (st := aS7657_217) aS7657_222 caS7657_222
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ Ra6 p6 f6 s6 a6 e6 x6 =>
        LandX.gbraR (pc := 7721) (pr := 677) (tgt := 7733) (neg := false) (uni := false)
          (env := (aS7657_222).1) (by decide +kernel) (by decide +kernel) p6 f6 e6 s6 a6
          (fun _ Rb7 p7 f7 r7 s7 a7 =>
          LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS7657_222) aS7657_223 caS7657_223
            p7 f7 s7 a7 (envTyped_regs' r7 e6) (xTyped_regs r7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.stop (pc := 7738) (by decide +kernel) (env := (aS7657_223).1)
            (xs := (aS7657_223).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8)
          (fun _ _ q7 g7 w7 t7 b7 =>
          LandS.runAR hp (lo := 7722) (hi := 7726) (st := aS7657_222) aS7657_224 caS7657_224
            q7 g7 t7 b7 (envTyped_regs' w7 e6) (xTyped_regs w7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.stop (pc := 7726) (by decide +kernel) (env := (aS7657_224).1)
            (xs := (aS7657_224).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8))

theorem landN7657 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7658) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7657).1 u) (hX : XTyped p (inS 7657).2 u)
    (hT : Term L g u) :
    LandS p L g u :=
  LandS.runAR hp (lo := 7658) (hi := 7662) (st := inS 7657) aS7657_212 caS7657_212
    hpc hf hsub hac ht hX fun _ Ra0 p0 f0 s0 a0 e0 x0 =>
  LandX.gbraR (pc := 7662) (pr := 662) (tgt := 7720) (neg := false) (uni := false)
    (env := (aS7657_212).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ _ p1 f1 r1 s1 a1 =>
    LandS.runAR hp (lo := 7720) (hi := 7721) (st := aS7657_212) aS7657_213 caS7657_213
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ Ra2 p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 7721) (pr := 677) (tgt := 7733) (neg := false) (uni := false)
      (env := (aS7657_213).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ Rb3 p3 f3 r3 s3 a3 =>
      LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS7657_213) aS7657_214 caS7657_214
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 7738) (by decide +kernel) (env := (aS7657_214).1)
        (xs := (aS7657_214).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4)
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 7722) (hi := 7726) (st := aS7657_213) aS7657_215 caS7657_215
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 7726) (by decide +kernel) (env := (aS7657_215).1)
        (xs := (aS7657_215).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4))
    (fun _ Rc1 q1 g1 w1 t1 b1 =>
    LandS.runAR hp (lo := 7663) (hi := 7670) (st := aS7657_212) aS7657_216 caS7657_216
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ Ra2 p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 7670) (pr := 663) (tgt := 7717) (neg := false) (uni := false)
      (env := (aS7657_216).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ Rb3 p3 f3 r3 s3 a3 =>
      loopN7657 hp _ ⟨p3, f3, s3, a3, envTyped_regs' r3 e2, xTyped_regs r3 x2⟩
      (hT.of_rtg (((Ra0.tail Rc1).trans Ra2).tail Rb3)))
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 7671) (hi := 7674) (st := aS7657_216) aS7657_225 caS7657_225
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 7674) (pr := 664) (tgt := 7678) (neg := false) (uni := false)
        (env := (aS7657_225).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ _ p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 7678) (hi := 7679) (st := aS7657_225) aS7657_226 caS7657_226
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7679) (by decide +kernel) (env := (aS7657_226).1)
          (xs := (aS7657_226).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 7675) (hi := 7677) (st := aS7657_225) aS7657_227 caS7657_227
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7677) (by decide +kernel) (env := (aS7657_227).1)
          (xs := (aS7657_227).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)))


theorem loopN7715 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∀ w : TState, (w.pc = 7666 ∧ w.fault = none ∧ w.sub = 0 ∧ w.acc = [] ∧
      EnvTyped (aS7715_237).1 w ∧ XTyped p (aS7715_237).2 w) → Term L g w → LandS p L g w :=
  landS_loop fun _ ⟨hp0, hf0, hs0, ha0, he0, hx0⟩ IH =>
  LandS.runAR hp (lo := 7666) (hi := 7670) (st := aS7715_237) aS7715_238 caS7715_238
      hp0 hf0 hs0 ha0 he0 hx0  fun _ Ra2 p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 7670) (pr := 663) (tgt := 7717) (neg := false) (uni := false)
      (env := (aS7715_238).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ Rb3 p3 f3 r3 s3 a3 =>
      LandS.runAR hp (lo := 7717) (hi := 7719) (st := aS7715_238) aS7715_239 caS7715_239
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ Ra4 p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 7719) (pr := 676) (tgt := 7666) (neg := false) (uni := false)
        (env := (aS7715_239).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ Rb5 p5 f5 r5 s5 a5 =>
        IH _ (Relation.TransGen.tail' ((Ra2.tail Rb3).trans Ra4) Rb5)
          ⟨p5, f5, s5, a5, envTyped_regs' r5 (envEntails_sound (by decide +kernel) e4),
          xTyped_regs r5 (xEntails_sound (by decide +kernel) x4)⟩)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 7720) (hi := 7721) (st := aS7715_239) aS7715_240 caS7715_240
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.gbraR (pc := 7721) (pr := 677) (tgt := 7733) (neg := false) (uni := false)
          (env := (aS7715_240).1) (by decide +kernel) (by decide +kernel) p6 f6 e6 s6 a6
          (fun _ _ p7 f7 r7 s7 a7 =>
          LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS7715_240) aS7715_241 caS7715_241
            p7 f7 s7 a7 (envTyped_regs' r7 e6) (xTyped_regs r7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.stop (pc := 7738) (by decide +kernel) (env := (aS7715_241).1)
            (xs := (aS7715_241).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8)
          (fun _ _ q7 g7 w7 t7 b7 =>
          LandS.runAR hp (lo := 7722) (hi := 7726) (st := aS7715_240) aS7715_242 caS7715_242
            q7 g7 t7 b7 (envTyped_regs' w7 e6) (xTyped_regs w7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.stop (pc := 7726) (by decide +kernel) (env := (aS7715_242).1)
            (xs := (aS7715_242).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8)))
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 7671) (hi := 7674) (st := aS7715_238) aS7715_243 caS7715_243
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ Ra4 p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 7674) (pr := 664) (tgt := 7678) (neg := false) (uni := false)
        (env := (aS7715_243).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ Rb5 p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 7678) (hi := 7679) (st := aS7715_243) aS7715_244 caS7715_244
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7679) (by decide +kernel) (env := (aS7715_244).1)
          (xs := (aS7715_244).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 7675) (hi := 7677) (st := aS7715_243) aS7715_245 caS7715_245
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7677) (by decide +kernel) (env := (aS7715_245).1)
          (xs := (aS7715_245).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6))

theorem landN7715 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7716) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7715).1 u) (hX : XTyped p (inS 7715).2 u)
    (hT : Term L g u) :
    LandS p L g u :=
  LandS.runAR hp (lo := 7716) (hi := 7719) (st := inS 7715) aS7715_237 caS7715_237
    hpc hf hsub hac ht hX fun _ Ra0 p0 f0 s0 a0 e0 x0 =>
  LandX.gbraR (pc := 7719) (pr := 676) (tgt := 7666) (neg := false) (uni := false)
    (env := (aS7715_237).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ Rb1 p1 f1 r1 s1 a1 =>
    loopN7715 hp _ ⟨p1, f1, s1, a1, envTyped_regs' r1 e0, xTyped_regs r1 x0⟩
      (hT.of_rtg (Ra0.tail Rb1)))
    (fun _ _ q1 g1 w1 t1 b1 =>
    LandS.runAR hp (lo := 7720) (hi := 7721) (st := aS7715_237) aS7715_246 caS7715_246
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ _ p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 7721) (pr := 677) (tgt := 7733) (neg := false) (uni := false)
      (env := (aS7715_246).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ _ p3 f3 r3 s3 a3 =>
      LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS7715_246) aS7715_247 caS7715_247
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 7738) (by decide +kernel) (env := (aS7715_247).1)
        (xs := (aS7715_247).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4)
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 7722) (hi := 7726) (st := aS7715_246) aS7715_248 caS7715_248
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 7726) (by decide +kernel) (env := (aS7715_248).1)
        (xs := (aS7715_248).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4))


end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== SLt =====
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem landN7457 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7458) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7457).1 u) (hX : XTyped p (inS 7457).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7458) (hi := 7463) (st := inS 7457) aS7457_197 caS7457_197
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7463) (by decide +kernel) (env := (aS7457_197).1)
    (xs := (aS7457_197).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7463 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7464) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7463).1 u) (hX : XTyped p (inS 7463).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 7464) (pr := 9886) (tgt := 7466) (neg := false) (uni := true)
    (env := (inS 7463).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 7466) (hi := 7566) (st := inS 7463) aS7463_198 caS7463_198
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandS.runA hp (lo := 7566) (hi := 7604) (st := aS7463_198) aS7463_199 caS7463_199
      p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.gbra (pc := 7604) (pr := 651) (tgt := 6661) (neg := false) (uni := false)
      (env := (aS7463_199).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ p3 f3 r3 s3 a3 =>
      LandS.runA hp (lo := 6661) (hi := 6676) (st := aS7463_199) aS7463_200 caS7463_200
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 6676) (by decide +kernel) (env := (aS7463_200).1)
        (xs := (aS7463_200).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4)
      (fun _ q3 g3 w3 t3 b3 =>
      LandS.runA hp (lo := 7605) (hi := 7614) (st := aS7463_199) aS7463_201 caS7463_201
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 7614) (by decide +kernel) (env := (aS7463_201).1)
        (xs := (aS7463_201).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 7465) (tgt := 7463) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 7463) (by decide +kernel) (env := (inS 7463).1)
      (xs := (inS 7463).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN7614 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7615) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7614).1 u) (hX : XTyped p (inS 7614).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7615) (by decide +kernel) (env := (inS 7614).1)
    (xs := (inS 7614).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7615 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7616) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7615).1 u) (hX : XTyped p (inS 7615).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7616) (by decide +kernel) (env := (inS 7615).1)
    (xs := (inS 7615).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7616 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7617) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7616).1 u) (hX : XTyped p (inS 7616).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7617) (hi := 7618) (st := inS 7616) aS7616_202 caS7616_202
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 7618) (pr := 652) (tgt := 7622) (neg := false) (uni := false)
    (env := (aS7616_202).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 7622) (by decide +kernel) (env := (aS7616_202).1)
      (xs := (aS7616_202).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1 e0)
        (xTyped_regs r1 x0))
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 7619) (hi := 7621) (st := aS7616_202) aS7616_203 caS7616_203
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7621) (by decide +kernel) (env := (aS7616_203).1)
      (xs := (aS7616_203).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN7621 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7622) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7621).1 u) (hX : XTyped p (inS 7621).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7622) (by decide +kernel) (env := (inS 7621).1)
    (xs := (inS 7621).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7622 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7623) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7622).1 u) (hX : XTyped p (inS 7622).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7623) (hi := 7625) (st := inS 7622) aS7622_204 caS7622_204
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 7625) (pr := 441) (tgt := 7636) (neg := false) (uni := false)
    (env := (aS7622_204).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 7636) (hi := 7642) (st := aS7622_204) aS7622_205 caS7622_205
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7642) (by decide +kernel) (env := (aS7622_205).1)
      (xs := (aS7622_205).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 7626) (hi := 7642) (st := aS7622_204) aS7622_206 caS7622_206
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7642) (by decide +kernel) (env := (aS7622_206).1)
      (xs := (aS7622_206).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN7642 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7643) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7642).1 u) (hX : XTyped p (inS 7642).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7643) (hi := 7645) (st := inS 7642) aS7642_207 caS7642_207
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7645) (by decide +kernel) (env := (aS7642_207).1)
    (xs := (aS7642_207).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7645 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7646) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7645).1 u) (hX : XTyped p (inS 7645).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7646) (hi := 7648) (st := inS 7645) aS7645_208 caS7645_208
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7648) (by decide +kernel) (env := (aS7645_208).1)
    (xs := (aS7645_208).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7648 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7649) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7648).1 u) (hX : XTyped p (inS 7648).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7649) (hi := 7651) (st := inS 7648) aS7648_209 caS7648_209
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7651) (by decide +kernel) (env := (aS7648_209).1)
    (xs := (aS7648_209).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7651 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7652) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7651).1 u) (hX : XTyped p (inS 7651).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7652) (hi := 7654) (st := inS 7651) aS7651_210 caS7651_210
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7654) (by decide +kernel) (env := (aS7651_210).1)
    (xs := (aS7651_210).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7654 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7655) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7654).1 u) (hX : XTyped p (inS 7654).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7655) (hi := 7657) (st := inS 7654) aS7654_211 caS7654_211
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7657) (by decide +kernel) (env := (aS7654_211).1)
    (xs := (aS7654_211).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7677 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7678) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7677).1 u) (hX : XTyped p (inS 7677).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7678) (hi := 7679) (st := inS 7677) aS7677_228 caS7677_228
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7679) (by decide +kernel) (env := (aS7677_228).1)
    (xs := (aS7677_228).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7679 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7680) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7679).1 u) (hX : XTyped p (inS 7679).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7680) (hi := 7684) (st := inS 7679) aS7679_229 caS7679_229
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 7684) (pr := 667) (tgt := 7695) (neg := false) (uni := false)
    (env := (aS7679_229).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 7695) (hi := 7700) (st := aS7679_229) aS7679_230 caS7679_230
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7700) (by decide +kernel) (env := (aS7679_230).1)
      (xs := (aS7679_230).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 7685) (hi := 7700) (st := aS7679_229) aS7679_231 caS7679_231
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7700) (by decide +kernel) (env := (aS7679_231).1)
      (xs := (aS7679_231).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN7700 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7701) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7700).1 u) (hX : XTyped p (inS 7700).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7701) (hi := 7703) (st := inS 7700) aS7700_232 caS7700_232
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7703) (by decide +kernel) (env := (aS7700_232).1)
    (xs := (aS7700_232).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7703 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7704) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7703).1 u) (hX : XTyped p (inS 7703).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7704) (hi := 7706) (st := inS 7703) aS7703_233 caS7703_233
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7706) (by decide +kernel) (env := (aS7703_233).1)
    (xs := (aS7703_233).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7706 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7707) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7706).1 u) (hX : XTyped p (inS 7706).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7707) (hi := 7709) (st := inS 7706) aS7706_234 caS7706_234
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7709) (by decide +kernel) (env := (aS7706_234).1)
    (xs := (aS7706_234).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7709 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7710) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7709).1 u) (hX : XTyped p (inS 7709).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7710) (hi := 7712) (st := inS 7709) aS7709_235 caS7709_235
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7712) (by decide +kernel) (env := (aS7709_235).1)
    (xs := (aS7709_235).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7712 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7713) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7712).1 u) (hX : XTyped p (inS 7712).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7713) (hi := 7715) (st := inS 7712) aS7712_236 caS7712_236
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7715) (by decide +kernel) (env := (aS7712_236).1)
    (xs := (aS7712_236).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7726 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7727) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7726).1 u) (hX : XTyped p (inS 7726).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7727) (hi := 7729) (st := inS 7726) aS7726_249 caS7726_249
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 7729) (pr := 679) (tgt := 7732) (neg := false) (uni := false)
    (env := (aS7726_249).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 7732) (by decide +kernel) (env := (aS7726_249).1)
      (xs := (aS7726_249).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1 e0)
        (xTyped_regs r1 x0))
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 7730) (hi := 7731) (st := aS7726_249) aS7726_250 caS7726_250
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7731) (by decide +kernel) (env := (aS7726_250).1)
      (xs := (aS7726_250).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN7731 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7732) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7731).1 u) (hX : XTyped p (inS 7731).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7732) (by decide +kernel) (env := (inS 7731).1)
    (xs := (inS 7731).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7732 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7733) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7732).1 u) (hX : XTyped p (inS 7732).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7733) (hi := 7738) (st := inS 7732) aS7732_251 caS7732_251
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7738) (by decide +kernel) (env := (aS7732_251).1)
    (xs := (aS7732_251).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7738 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7739) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7738).1 u) (hX : XTyped p (inS 7738).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 7739) (pr := 9887) (tgt := 7741) (neg := false) (uni := true)
    (env := (inS 7738).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandX.stop (pc := 7741) (by decide +kernel) (env := (inS 7738).1)
      (xs := (inS 7738).2) (by decide +kernel) (by decide +kernel) p0 f0 (envTyped_regs' r0 ht)
        (xTyped_regs r0 hX))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 7740) (tgt := 7738) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 7738) (by decide +kernel) (env := (inS 7738).1)
      (xs := (inS 7738).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN7741 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7742) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7741).1 u) (hX : XTyped p (inS 7741).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7742) (hi := 7744) (st := inS 7741) aS7741_252 caS7741_252
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 7744) (pr := 681) (tgt := 9205) (neg := false) (uni := false)
    (env := (aS7741_252).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 9205) (by decide +kernel) (env := (aS7741_252).1)
      (xs := (aS7741_252).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1 e0)
        (xTyped_regs r1 x0))
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 7745) (hi := 7746) (st := aS7741_252) aS7741_253 caS7741_253
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7746) (by decide +kernel) (env := (aS7741_253).1)
      (xs := (aS7741_253).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Br1 =====
/-! # Bridging the softmax data steps to the generated crossings, part 1:
crossing and frame combinators -/

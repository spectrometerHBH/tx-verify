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
/-- An anchored state of the crossing after site 6508. -/
@[expose] def aS6508_167 : SX :=
  ([
    (5079, .floatData .f32), (5078, .floatData .f32), (5077, .floatData .f32),
    (5076, .floatData .f32), (5075, .floatData .f32), (5074, .floatData .f32),
    (5073, .floatData .f32), (5072, .floatData .f32), (5071, .floatData .f32),
    (5070, .floatData .f32), (5069, .floatData .f32), (5068, .floatData .f32),
    (5067, .floatData .f32), (5066, .floatData .f32), (5065, .floatData .f32),
    (5064, .floatData .f32), (8586, .floatDataPair), (8585, .floatDataPair),
    (8584, .floatDataPair), (8583, .floatDataPair), (8582, .floatDataPair),
    (8581, .floatDataPair), (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32),
    (8578, .floatDataPair), (8577, .floatDataPair), (8576, .floatDataPair),
    (8575, .floatDataPair), (8574, .floatDataPair), (8573, .floatDataPair),
    (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), prdS 637, (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6517. -/
@[expose] def aS6517_168 : SX :=
  ([
    (5095, .floatData .f32), (5094, .floatData .f32), (5093, .floatData .f32),
    (5092, .floatData .f32), (5091, .floatData .f32), (5090, .floatData .f32),
    (5089, .floatData .f32), (5088, .floatData .f32), (5087, .floatData .f32),
    (5086, .floatData .f32), (5085, .floatData .f32), (5084, .floatData .f32),
    (5083, .floatData .f32), (5082, .floatData .f32), (5081, .floatData .f32),
    (5080, .floatData .f32), (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair),
    (8576, .floatDataPair), (8575, .floatDataPair), (8574, .floatDataPair),
    (8573, .floatDataPair), (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32),
    (4887, .float .f32), (4884, .float .f32), (4883, .float .f32), (4880, .float .f32),
    (4879, .float .f32), (4876, .float .f32), (4875, .float .f32), (4872, .float .f32),
    (4871, .float .f32), (4868, .float .f32), (4867, .float .f32), (4864, .float .f32),
    (4863, .float .f32), (4860, .float .f32), (4859, .float .f32), (4856, .float .f32),
    (4855, .float .f32), (4852, .float .f32), (4851, .float .f32), (4848, .float .f32),
    (4847, .float .f32), (4844, .float .f32), (4843, .float .f32), (4840, .float .f32),
    (4839, .float .f32), (4836, .float .f32), (4835, .float .f32), (4832, .float .f32),
    (4831, .float .f32), (4828, .float .f32), (4827, .float .f32), (7252, .float .f32),
    (9555, .floatPair .f32), (9554, .floatPair .f32), (9553, .floatPair .f32),
    (9552, .floatPair .f32), (9551, .floatPair .f32), (9550, .floatPair .f32),
    (9549, .floatPair .f32), (9548, .floatPair .f32), (9547, .floatPair .f32),
    (9546, .floatPair .f32), (9545, .floatPair .f32), (9544, .floatPair .f32),
    (9543, .floatPair .f32), (9542, .floatPair .f32), (9541, .floatPair .f32),
    (9604, .floatPair .f32), (9603, .floatPair .f32), (9602, .floatPair .f32),
    (9601, .floatPair .f32), (9600, .floatPair .f32), (9599, .floatPair .f32),
    (9598, .floatPair .f32), (9597, .floatPair .f32), (9596, .floatPair .f32),
    (9595, .floatPair .f32), (9594, .floatPair .f32), (9593, .floatPair .f32),
    (9592, .floatPair .f32), (9591, .floatPair .f32), (9590, .floatPair .f32),
    (9589, .floatPair .f32), (9573, .floatPair .f32), (9574, .floatPair .f32),
    (9575, .floatPair .f32), (9576, .floatPair .f32), (9577, .floatPair .f32),
    (9578, .floatPair .f32), (9579, .floatPair .f32), (9580, .floatPair .f32),
    (9581, .floatPair .f32), (9582, .floatPair .f32), (9583, .floatPair .f32),
    (9584, .floatPair .f32), (9585, .floatPair .f32), (9586, .floatPair .f32),
    (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637, (7256, .floatOrNegInf),
    (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6527. -/
@[expose] def aS6527_169 : SX :=
  ([
    (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair), (8576, .floatDataPair),
    (8575, .floatDataPair), (8574, .floatDataPair), (8573, .floatDataPair),
    (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6532. -/
@[expose] def aS6532_170 : SX :=
  ([
    (5114, .floatData .f32), (5113, .floatData .f32), (5112, .floatData .f32),
    (5111, .floatData .f32), (5110, .floatData .f32), (5109, .floatData .f32),
    (5108, .floatData .f32), (5107, .floatData .f32), (5106, .floatData .f32),
    (5105, .floatData .f32), (5104, .floatData .f32), (5103, .floatData .f32),
    (5102, .floatData .f32), (5101, .floatData .f32), (5100, .floatData .f32),
    (5099, .floatData .f32), (4905, .float .f32), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6544. -/
@[expose] def aS6544_171 : SX :=
  ([
    prdS 639, (1062, .bits 32), (2535, .bits 32), (4905, .float .f32), (4888, .float .f32),
    (4887, .float .f32), (4884, .float .f32), (4883, .float .f32), (4880, .float .f32),
    (4879, .float .f32), (4876, .float .f32), (4875, .float .f32), (4872, .float .f32),
    (4871, .float .f32), (4868, .float .f32), (4867, .float .f32), (4864, .float .f32),
    (4863, .float .f32), (4860, .float .f32), (4859, .float .f32), (4856, .float .f32),
    (4855, .float .f32), (4852, .float .f32), (4851, .float .f32), (4848, .float .f32),
    (4847, .float .f32), (4844, .float .f32), (4843, .float .f32), (4840, .float .f32),
    (4839, .float .f32), (4836, .float .f32), (4835, .float .f32), (4832, .float .f32),
    (4831, .float .f32), (4828, .float .f32), (4827, .float .f32), (7252, .float .f32),
    (9555, .floatPair .f32), (9554, .floatPair .f32), (9553, .floatPair .f32),
    (9552, .floatPair .f32), (9551, .floatPair .f32), (9550, .floatPair .f32),
    (9549, .floatPair .f32), (9548, .floatPair .f32), (9547, .floatPair .f32),
    (9546, .floatPair .f32), (9545, .floatPair .f32), (9544, .floatPair .f32),
    (9543, .floatPair .f32), (9542, .floatPair .f32), (9541, .floatPair .f32),
    (9604, .floatPair .f32), (9603, .floatPair .f32), (9602, .floatPair .f32),
    (9601, .floatPair .f32), (9600, .floatPair .f32), (9599, .floatPair .f32),
    (9598, .floatPair .f32), (9597, .floatPair .f32), (9596, .floatPair .f32),
    (9595, .floatPair .f32), (9594, .floatPair .f32), (9593, .floatPair .f32),
    (9592, .floatPair .f32), (9591, .floatPair .f32), (9590, .floatPair .f32),
    (9589, .floatPair .f32), (9573, .floatPair .f32), (9574, .floatPair .f32),
    (9575, .floatPair .f32), (9576, .floatPair .f32), (9577, .floatPair .f32),
    (9578, .floatPair .f32), (9579, .floatPair .f32), (9580, .floatPair .f32),
    (9581, .floatPair .f32), (9582, .floatPair .f32), (9583, .floatPair .f32),
    (9584, .floatPair .f32), (9585, .floatPair .f32), (9586, .floatPair .f32),
    (9587, .floatPair .f32), (9588, .floatPair .f32), (7256, .floatOrNegInf), (7249, .bits 32),
    (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32),
    (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6544. -/
@[expose] def aS6544_172 : SX :=
  ([
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6544. -/
@[expose] def aS6544_173 : SX :=
  ([
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6552. -/
@[expose] def aS6552_174 : SX :=
  ([
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6558. -/
@[expose] def aS6558_175 : SX :=
  ([
    (7251, .floatOrNegInf), prdS 642, (7248, .bits 32), (7248, .bits 32), (7253, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (7250, .bits 32), (7250, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7257, .float .f32), (1062, .bits 32), (2535, .bits 32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (1361, .bits 32),
    (1359, .bits 32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6558. -/
@[expose] def aS6558_176 : SX :=
  ([
    (4037, .bits 32), (7249, .bits 32), (7249, .bits 32), (7249, .bits 32), prdS 632,
    (3977, .bits 32), (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7248, .bits 32),
    (7248, .bits 32), (7253, .bits 32), (7253, .bits 32), (7253, .bits 32), (7250, .bits 32),
    (7250, .bits 32), (7258, .bits 32), (7258, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1361, .bits 32), (1359, .bits 32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 6558. -/
@[expose] def aS6558_177 : SX :=
  ([
    prdS 643, (1491, .bits 32), (7253, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7258, .bits 32), (7257, .float .f32), (1062, .bits 32),
    (2535, .bits 32), (7256, .floatOrNegInf), (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 6558. -/
@[expose] def aS6558_178 : SX :=
  ([
    prdS 652, (7151, .bits 32), (7257, .float .f32), (7256, .floatOrNegInf), prdS 441,
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 6558. -/
@[expose] def aS6558_179 : SX :=
  ([
    (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7253, .bits 32), (7253, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6679. -/
@[expose] def aS6679_180 : SX :=
  ([
    (8690, .floatPair .f32), (8689, .floatPair .f32), (8688, .floatPair .f32),
    (8687, .floatPair .f32), (7431, .floatPair .f32), (7432, .floatPair .f32),
    (7433, .floatPair .f32), (7434, .floatPair .f32), (7435, .floatPair .f32),
    (7436, .floatPair .f32), (7437, .floatPair .f32), (7438, .floatPair .f32),
    (7439, .floatPair .f32), (7440, .floatPair .f32), (7441, .floatPair .f32),
    (7442, .floatPair .f32), (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6696. -/
@[expose] def aS6696_181 : SX :=
  ([
    (7443, .floatPair .f32), (7444, .floatPair .f32), (7445, .floatPair .f32),
    (7446, .floatPair .f32), (7447, .floatPair .f32), (7448, .floatPair .f32),
    (7449, .floatPair .f32), (7450, .floatPair .f32), (7451, .floatPair .f32),
    (7452, .floatPair .f32), (7453, .floatPair .f32), (7454, .floatPair .f32),
    (7455, .floatPair .f32), (7456, .floatPair .f32), (7457, .floatPair .f32),
    (7458, .floatPair .f32), (8690, .floatPair .f32), (8689, .floatPair .f32),
    (8688, .floatPair .f32), (8687, .floatPair .f32), (7431, .floatPair .f32),
    (7432, .floatPair .f32), (7433, .floatPair .f32), (7434, .floatPair .f32),
    (7435, .floatPair .f32), (7436, .floatPair .f32), (7437, .floatPair .f32),
    (7438, .floatPair .f32), (7439, .floatPair .f32), (7440, .floatPair .f32),
    (7441, .floatPair .f32), (7442, .floatPair .f32), (5177, .bits 32), (5176, .bits 32),
    (7255, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6713. -/
@[expose] def aS6713_182 : SX :=
  ([
    (7459, .floatPair .f32), (7460, .floatPair .f32), (7461, .floatPair .f32),
    (7462, .floatPair .f32), (7463, .floatPair .f32), (7464, .floatPair .f32),
    (7465, .floatPair .f32), (7466, .floatPair .f32), (7467, .floatPair .f32),
    (7468, .floatPair .f32), (7469, .floatPair .f32), (7470, .floatPair .f32),
    (7471, .floatPair .f32), (7472, .floatPair .f32), (7473, .floatPair .f32),
    (7474, .floatPair .f32), (7443, .floatPair .f32), (7444, .floatPair .f32),
    (7445, .floatPair .f32), (7446, .floatPair .f32), (7447, .floatPair .f32),
    (7448, .floatPair .f32), (7449, .floatPair .f32), (7450, .floatPair .f32),
    (7451, .floatPair .f32), (7452, .floatPair .f32), (7453, .floatPair .f32),
    (7454, .floatPair .f32), (7455, .floatPair .f32), (7456, .floatPair .f32),
    (7457, .floatPair .f32), (7458, .floatPair .f32), (8690, .floatPair .f32),
    (8689, .floatPair .f32), (8688, .floatPair .f32), (8687, .floatPair .f32),
    (7431, .floatPair .f32), (7432, .floatPair .f32), (7433, .floatPair .f32),
    (7434, .floatPair .f32), (7435, .floatPair .f32), (7436, .floatPair .f32),
    (7437, .floatPair .f32), (7438, .floatPair .f32), (7439, .floatPair .f32),
    (7440, .floatPair .f32), (7441, .floatPair .f32), (7442, .floatPair .f32), (5177, .bits 32),
    (5176, .bits 32), (7255, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6730. -/
@[expose] def aS6730_183 : SX :=
  ([
    (5441, .float .f32), (5438, .floatOrNegInf), (5435, .float .f32), (5432, .float .f32),
    (7475, .floatPair .f32), (7476, .floatPair .f32), (7477, .floatPair .f32),
    (7478, .floatPair .f32), (7479, .floatPair .f32), (7480, .floatPair .f32),
    (7481, .floatPair .f32), (7482, .floatPair .f32), (7483, .floatPair .f32),
    (7484, .floatPair .f32), (7485, .floatPair .f32), (7486, .floatPair .f32),
    (7487, .floatPair .f32), (7488, .floatPair .f32), (7489, .floatPair .f32),
    (7490, .floatPair .f32), (2535, .bits 32), (7459, .floatPair .f32), (7460, .floatPair .f32),
    (7461, .floatPair .f32), (7462, .floatPair .f32), (7463, .floatPair .f32),
    (7464, .floatPair .f32), (7465, .floatPair .f32), (7466, .floatPair .f32),
    (7467, .floatPair .f32), (7468, .floatPair .f32), (7469, .floatPair .f32),
    (7470, .floatPair .f32), (7471, .floatPair .f32), (7472, .floatPair .f32),
    (7473, .floatPair .f32), (7474, .floatPair .f32), (7443, .floatPair .f32),
    (7444, .floatPair .f32), (7445, .floatPair .f32), (7446, .floatPair .f32),
    (7447, .floatPair .f32), (7448, .floatPair .f32), (7449, .floatPair .f32),
    (7450, .floatPair .f32), (7451, .floatPair .f32), (7452, .floatPair .f32),
    (7453, .floatPair .f32), (7454, .floatPair .f32), (7455, .floatPair .f32),
    (7456, .floatPair .f32), (7457, .floatPair .f32), (7458, .floatPair .f32),
    (8690, .floatPair .f32), (8689, .floatPair .f32), (8688, .floatPair .f32),
    (8687, .floatPair .f32), (7431, .floatPair .f32), (7432, .floatPair .f32),
    (7433, .floatPair .f32), (7434, .floatPair .f32), (7435, .floatPair .f32),
    (7436, .floatPair .f32), (7437, .floatPair .f32), (7438, .floatPair .f32),
    (7439, .floatPair .f32), (7440, .floatPair .f32), (7441, .floatPair .f32),
    (7442, .floatPair .f32), (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6730. -/
@[expose] def aS6730_184 : SX :=
  ([
    (7256, .floatOrNegInf), (7475, .floatPair .f32), (7476, .floatPair .f32),
    (7477, .floatPair .f32), (7478, .floatPair .f32), (7479, .floatPair .f32),
    (7480, .floatPair .f32), (7481, .floatPair .f32), (7482, .floatPair .f32),
    (7483, .floatPair .f32), (7484, .floatPair .f32), (7485, .floatPair .f32),
    (7486, .floatPair .f32), (7487, .floatPair .f32), (7488, .floatPair .f32),
    (7489, .floatPair .f32), (7490, .floatPair .f32), (7459, .floatPair .f32),
    (7460, .floatPair .f32), (7461, .floatPair .f32), (7462, .floatPair .f32),
    (7463, .floatPair .f32), (7464, .floatPair .f32), (7465, .floatPair .f32),
    (7466, .floatPair .f32), (7467, .floatPair .f32), (7468, .floatPair .f32),
    (7469, .floatPair .f32), (7470, .floatPair .f32), (7471, .floatPair .f32),
    (7472, .floatPair .f32), (7473, .floatPair .f32), (7474, .floatPair .f32),
    (7443, .floatPair .f32), (7444, .floatPair .f32), (7445, .floatPair .f32),
    (7446, .floatPair .f32), (7447, .floatPair .f32), (7448, .floatPair .f32),
    (7449, .floatPair .f32), (7450, .floatPair .f32), (7451, .floatPair .f32),
    (7452, .floatPair .f32), (7453, .floatPair .f32), (7454, .floatPair .f32),
    (7455, .floatPair .f32), (7456, .floatPair .f32), (7457, .floatPair .f32),
    (7458, .floatPair .f32), (8690, .floatPair .f32), (8689, .floatPair .f32),
    (8688, .floatPair .f32), (8687, .floatPair .f32), (7431, .floatPair .f32),
    (7432, .floatPair .f32), (7433, .floatPair .f32), (7434, .floatPair .f32),
    (7435, .floatPair .f32), (7436, .floatPair .f32), (7437, .floatPair .f32),
    (7438, .floatPair .f32), (7439, .floatPair .f32), (7440, .floatPair .f32),
    (7441, .floatPair .f32), (7442, .floatPair .f32), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (5514, .zf), (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6891. -/
@[expose] def aS6891_185 : SX :=
  ([
    (5617, .float .f32), (5616, .float .f32), (5615, .float .f32), (5614, .float .f32),
    (5613, .float .f32), (5612, .float .f32), (5611, .float .f32), (5610, .float .f32),
    (5609, .float .f32), (5608, .float .f32), (5607, .float .f32), (5606, .float .f32),
    (5605, .float .f32), (5604, .float .f32), (5603, .float .f32), (5602, .float .f32),
    (5601, .float .f32), (5600, .float .f32), (5599, .float .f32), (5598, .float .f32),
    (5597, .float .f32), (5596, .float .f32), (5595, .float .f32), (5594, .float .f32),
    (5593, .float .f32), (5592, .float .f32), (5591, .float .f32), (5590, .float .f32),
    (5589, .float .f32), (5588, .float .f32), (5587, .float .f32), (5586, .float .f32),
    (5585, .float .f32), (5584, .float .f32), (5583, .float .f32), (5582, .float .f32),
    (5581, .float .f32), (5580, .float .f32), (5579, .float .f32), (5578, .float .f32),
    (5577, .float .f32), (5576, .float .f32), (5575, .float .f32), (5574, .float .f32),
    (5573, .float .f32), (5572, .float .f32), (5571, .float .f32), (5570, .float .f32),
    (5569, .float .f32), (5568, .float .f32), (5567, .float .f32), (5566, .float .f32),
    (5565, .float .f32), (5564, .float .f32), (5563, .float .f32), (5562, .float .f32),
    (5561, .float .f32), (5560, .float .f32), (5559, .float .f32), (5558, .float .f32),
    (5557, .float .f32), (5556, .float .f32), (5555, .float .f32), (5554, .float .f32),
    (5553, .float .f32), (5552, .float .f32), (5551, .float .f32), (5550, .float .f32),
    (5549, .float .f32), (5548, .float .f32), (5547, .float .f32), (5546, .float .f32),
    (5545, .float .f32), (5544, .float .f32), (5543, .float .f32), (5542, .float .f32),
    (5541, .float .f32), (5540, .float .f32), (5539, .float .f32), (5538, .float .f32),
    (5537, .float .f32), (5536, .float .f32), (5535, .float .f32), (5534, .float .f32),
    (5533, .float .f32), (5532, .float .f32), (5531, .float .f32), (5530, .float .f32),
    (5529, .float .f32), (5528, .float .f32), (5527, .float .f32), (5526, .float .f32),
    (5525, .float .f32), (5524, .float .f32), (5523, .float .f32), (5522, .float .f32),
    (5521, .float .f32), (5520, .float .f32), (8691, .floatPair .f32), (7256, .floatOrNegInf),
    (7476, .floatPair .f32), (7477, .floatPair .f32), (7478, .floatPair .f32),
    (7479, .floatPair .f32), (7480, .floatPair .f32), (7481, .floatPair .f32),
    (7482, .floatPair .f32), (7483, .floatPair .f32), (7484, .floatPair .f32),
    (7485, .floatPair .f32), (7486, .floatPair .f32), (7487, .floatPair .f32),
    (7488, .floatPair .f32), (7489, .floatPair .f32), (7490, .floatPair .f32), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6891. -/
@[expose] def aS6891_186 : SX :=
  ([
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (8764, .floatDataPair), (8763, .floatDataPair),
    (8762, .floatDataPair), (8761, .floatDataPair), (8760, .floatDataPair),
    (8759, .floatDataPair), (8758, .floatDataPair), (8757, .floatDataPair), (1524, .float .f32),
    (1523, .float .f32), (1522, .float .f32), (1521, .float .f32), (1520, .float .f32),
    (1519, .float .f32), (1518, .float .f32), (1517, .float .f32), (1516, .float .f32),
    (1515, .float .f32), (1514, .float .f32), (1513, .float .f32), (1512, .float .f32),
    (1511, .float .f32), (1510, .float .f32), (1509, .float .f32), (1508, .float .f32),
    (1507, .float .f32), (1506, .float .f32), (1505, .float .f32), (1504, .float .f32),
    (1503, .float .f32), (1502, .float .f32), (1501, .float .f32), (1500, .float .f32),
    (1499, .float .f32), (1498, .float .f32), (1497, .float .f32), (1496, .float .f32),
    (1495, .float .f32), (1494, .float .f32), (1493, .float .f32), (5647, .float .f32),
    (5646, .float .f32), (5645, .float .f32), (5644, .float .f32), (5643, .float .f32),
    (5642, .float .f32), (5641, .float .f32), (5640, .float .f32), (5639, .float .f32),
    (5638, .float .f32), (5637, .float .f32), (5636, .float .f32), (5635, .float .f32),
    (5634, .float .f32), (5633, .float .f32), (5632, .float .f32), (5631, .float .f32),
    (5630, .float .f32), (5629, .float .f32), (5628, .float .f32), (5627, .float .f32),
    (5626, .float .f32), (5625, .float .f32), (5624, .float .f32), (5623, .float .f32),
    (5622, .float .f32), (5621, .float .f32), (5620, .float .f32), (5619, .float .f32),
    (5618, .float .f32), (5617, .float .f32), (5616, .float .f32), (5615, .float .f32),
    (5614, .float .f32), (5613, .float .f32), (5612, .float .f32), (5611, .float .f32),
    (5610, .float .f32), (5609, .float .f32), (5608, .float .f32), (5607, .float .f32),
    (5606, .float .f32), (5605, .float .f32), (5604, .float .f32), (5603, .float .f32),
    (5602, .float .f32), (5601, .float .f32), (5600, .float .f32), (5599, .float .f32),
    (5598, .float .f32), (5597, .float .f32), (5596, .float .f32), (5595, .float .f32),
    (5594, .float .f32), (5593, .float .f32), (5592, .float .f32), (5591, .float .f32),
    (5590, .float .f32), (5589, .float .f32), (5588, .float .f32), (5587, .float .f32),
    (5586, .float .f32), (5585, .float .f32), (5584, .float .f32), (5583, .float .f32),
    (5582, .float .f32), (5581, .float .f32), (5580, .float .f32), (5579, .float .f32),
    (5578, .float .f32), (5577, .float .f32), (5576, .float .f32), (5575, .float .f32),
    (5574, .float .f32), (5573, .float .f32), (5572, .float .f32), (5571, .float .f32),
    (5570, .float .f32), (5569, .float .f32), (5568, .float .f32), (5567, .float .f32),
    (5566, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (8766, .k 11), (8770, .k 13), (8771, .k 15), (8773, .k 17), (8775, .k 19), (1492, .f1),
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6891. -/
@[expose] def aS6891_187 : SX :=
  ([
    (1549, .float .f32), (8805, .floatDataPair), (8804, .floatDataPair), (8803, .floatDataPair),
    (8802, .floatDataPair), (8801, .floatDataPair), (8800, .floatDataPair),
    (8799, .floatDataPair), (8798, .floatDataPair), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (8764, .floatDataPair), (8763, .floatDataPair),
    (8762, .floatDataPair), (8761, .floatDataPair), (8760, .floatDataPair),
    (8759, .floatDataPair), (8758, .floatDataPair), (8757, .floatDataPair), (1524, .float .f32),
    (1523, .float .f32), (1522, .float .f32), (1521, .float .f32), (1520, .float .f32),
    (1519, .float .f32), (1518, .float .f32), (1517, .float .f32), (1516, .float .f32),
    (1515, .float .f32), (1514, .float .f32), (1513, .float .f32), (1512, .float .f32),
    (1511, .float .f32), (1510, .float .f32), (1509, .float .f32), (1508, .float .f32),
    (1507, .float .f32), (1506, .float .f32), (1505, .float .f32), (1504, .float .f32),
    (1503, .float .f32), (1502, .float .f32), (1501, .float .f32), (1500, .float .f32),
    (1499, .float .f32), (1498, .float .f32), (1497, .float .f32), (1496, .float .f32),
    (1495, .float .f32), (1494, .float .f32), (1493, .float .f32), (5647, .float .f32),
    (5646, .float .f32), (5645, .float .f32), (5644, .float .f32), (5643, .float .f32),
    (5642, .float .f32), (5641, .float .f32), (5640, .float .f32), (5639, .float .f32),
    (5638, .float .f32), (5637, .float .f32), (5636, .float .f32), (5635, .float .f32),
    (5634, .float .f32), (5633, .float .f32), (5632, .float .f32), (5631, .float .f32),
    (5630, .float .f32), (5629, .float .f32), (5628, .float .f32), (5627, .float .f32),
    (5626, .float .f32), (5625, .float .f32), (5624, .float .f32), (5623, .float .f32),
    (5622, .float .f32), (5621, .float .f32), (5620, .float .f32), (5619, .float .f32),
    (5618, .float .f32), (5617, .float .f32), (5616, .float .f32), (5615, .float .f32),
    (5614, .float .f32), (5613, .float .f32), (5612, .float .f32), (5611, .float .f32),
    (5610, .float .f32), (5609, .float .f32), (5608, .float .f32), (5607, .float .f32),
    (5606, .float .f32), (5605, .float .f32), (5604, .float .f32), (5603, .float .f32),
    (5602, .float .f32), (5601, .float .f32), (5600, .float .f32), (5599, .float .f32),
    (5598, .float .f32), (5597, .float .f32), (5596, .float .f32), (5595, .float .f32),
    (5594, .float .f32), (5593, .float .f32), (5592, .float .f32), (5591, .float .f32),
    (5590, .float .f32), (5589, .float .f32), (5588, .float .f32), (5587, .float .f32),
    (5586, .float .f32), (5585, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (8766, .k 11), (8770, .k 13), (8771, .k 15), (8773, .k 17), (8775, .k 19), (1492, .f1),
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6891. -/
@[expose] def aS6891_188 : SX :=
  ([
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (8805, .floatDataPair), (8804, .floatDataPair), (8803, .floatDataPair),
    (8802, .floatDataPair), (8801, .floatDataPair), (8800, .floatDataPair),
    (8799, .floatDataPair), (8798, .floatDataPair), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (8764, .floatDataPair), (8763, .floatDataPair),
    (8762, .floatDataPair), (8761, .floatDataPair), (8760, .floatDataPair),
    (8759, .floatDataPair), (8758, .floatDataPair), (8757, .floatDataPair), (1524, .float .f32),
    (1523, .float .f32), (1522, .float .f32), (1521, .float .f32), (1520, .float .f32),
    (1519, .float .f32), (1518, .float .f32), (1517, .float .f32), (1516, .float .f32),
    (1515, .float .f32), (1514, .float .f32), (1513, .float .f32), (1512, .float .f32),
    (1511, .float .f32), (1510, .float .f32), (1509, .float .f32), (1508, .float .f32),
    (1507, .float .f32), (1506, .float .f32), (1505, .float .f32), (1504, .float .f32),
    (1503, .float .f32), (1502, .float .f32), (1501, .float .f32), (1500, .float .f32),
    (1499, .float .f32), (1498, .float .f32), (1497, .float .f32), (1496, .float .f32),
    (1495, .float .f32), (1494, .float .f32), (1493, .float .f32), (5647, .float .f32),
    (5646, .float .f32), (5645, .float .f32), (5644, .float .f32), (5643, .float .f32),
    (5642, .float .f32), (5641, .float .f32), (5640, .float .f32), (5639, .float .f32),
    (5638, .float .f32), (5637, .float .f32), (5636, .float .f32), (5635, .float .f32),
    (5634, .float .f32), (5633, .float .f32), (5632, .float .f32), (5631, .float .f32),
    (5630, .float .f32), (5629, .float .f32), (5628, .float .f32), (5627, .float .f32),
    (5626, .float .f32), (5625, .float .f32), (5624, .float .f32), (5623, .float .f32),
    (5622, .float .f32), (5621, .float .f32), (5620, .float .f32), (5619, .float .f32),
    (5618, .float .f32), (5617, .float .f32), (5616, .float .f32), (7256, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 6891. -/
@[expose] def aS6891_189 : SX :=
  ([
    (5748, .floatData .f32), (5747, .floatData .f32), (5746, .floatData .f32),
    (5745, .floatData .f32), (5744, .floatData .f32), (5743, .floatData .f32),
    (5742, .floatData .f32), (5741, .floatData .f32), (5740, .floatData .f32),
    (5739, .floatData .f32), (5738, .floatData .f32), (5737, .floatData .f32),
    (5736, .floatData .f32), (5735, .floatData .f32), (5734, .floatData .f32),
    (5733, .floatData .f32), (8849, .floatDataPair), (8848, .floatDataPair),
    (8847, .floatDataPair), (8846, .floatDataPair), (8845, .floatDataPair),
    (8844, .floatDataPair), (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (1576, .float .f32),
    (1575, .float .f32), (1574, .float .f32), (1573, .float .f32), (8841, .floatDataPair),
    (8840, .floatDataPair), (8839, .floatDataPair), (8838, .floatDataPair),
    (8837, .floatDataPair), (8836, .floatDataPair), (8835, .floatDataPair),
    (8834, .floatDataPair), (5170, .float .f32), (5173, .float .f32), (5164, .float .f32),
    (5167, .float .f32), (1572, .float .f32), (1571, .float .f32), (1570, .float .f32),
    (1569, .float .f32), (1568, .float .f32), (1567, .float .f32), (1566, .float .f32),
    (1565, .float .f32), (1564, .float .f32), (1563, .float .f32), (1562, .float .f32),
    (1561, .float .f32), (5158, .float .f32), (5161, .float .f32), (5152, .float .f32),
    (5155, .float .f32), (1560, .float .f32), (1559, .float .f32), (1558, .float .f32),
    (1557, .float .f32), (1556, .float .f32), (1555, .float .f32), (1554, .float .f32),
    (1553, .float .f32), (1552, .float .f32), (1551, .float .f32), (1550, .float .f32),
    (1549, .float .f32), (8805, .floatDataPair), (8804, .floatDataPair), (8803, .floatDataPair),
    (8802, .floatDataPair), (8801, .floatDataPair), (8800, .floatDataPair),
    (8799, .floatDataPair), (8798, .floatDataPair), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (1524, .float .f32), (1523, .float .f32),
    (1522, .float .f32), (1521, .float .f32), (1520, .float .f32), (1519, .float .f32),
    (1518, .float .f32), (1517, .float .f32), (1516, .float .f32), (1515, .float .f32),
    (1514, .float .f32), (1513, .float .f32), (1512, .float .f32), (1511, .float .f32),
    (1510, .float .f32), (1509, .float .f32), (1508, .float .f32), (1507, .float .f32),
    (1506, .float .f32), (1505, .float .f32), (1504, .float .f32), (1503, .float .f32),
    (1502, .float .f32), (1501, .float .f32), (1500, .float .f32), (1499, .float .f32),
    (1498, .float .f32), (1497, .float .f32), (1496, .float .f32), (1495, .float .f32),
    (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7416. -/
@[expose] def aS7416_190 : SX :=
  ([
    (5764, .floatData .f32), (5763, .floatData .f32), (5762, .floatData .f32),
    (5761, .floatData .f32), (5760, .floatData .f32), (5759, .floatData .f32),
    (5758, .floatData .f32), (5757, .floatData .f32), (5756, .floatData .f32),
    (5755, .floatData .f32), (5754, .floatData .f32), (5753, .floatData .f32),
    (5752, .floatData .f32), (5751, .floatData .f32), (5750, .floatData .f32),
    (5749, .floatData .f32), (8849, .floatDataPair), (8848, .floatDataPair),
    (8847, .floatDataPair), (8846, .floatDataPair), (8845, .floatDataPair),
    (8844, .floatDataPair), (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (1576, .float .f32),
    (1575, .float .f32), (1574, .float .f32), (1573, .float .f32), (8841, .floatDataPair),
    (8840, .floatDataPair), (8839, .floatDataPair), (8838, .floatDataPair),
    (8837, .floatDataPair), (8836, .floatDataPair), (8835, .floatDataPair),
    (8834, .floatDataPair), (5170, .float .f32), (5173, .float .f32), (5164, .float .f32),
    (5167, .float .f32), (1572, .float .f32), (1571, .float .f32), (1570, .float .f32),
    (1569, .float .f32), (1568, .float .f32), (1567, .float .f32), (1566, .float .f32),
    (1565, .float .f32), (1564, .float .f32), (1563, .float .f32), (1562, .float .f32),
    (1561, .float .f32), (5158, .float .f32), (5161, .float .f32), (5152, .float .f32),
    (5155, .float .f32), (1560, .float .f32), (1559, .float .f32), (1558, .float .f32),
    (1557, .float .f32), (1556, .float .f32), (1555, .float .f32), (1554, .float .f32),
    (1553, .float .f32), (1552, .float .f32), (1551, .float .f32), (1550, .float .f32),
    (1549, .float .f32), (5146, .float .f32), (5149, .float .f32), (5140, .float .f32),
    (5143, .float .f32), (1548, .float .f32), (1547, .float .f32), (1546, .float .f32),
    (1545, .float .f32), (1544, .float .f32), (1543, .float .f32), (1542, .float .f32),
    (1541, .float .f32), (1540, .float .f32), (1539, .float .f32), (1538, .float .f32),
    (1537, .float .f32), (5134, .float .f32), (5137, .float .f32), (5128, .float .f32),
    (5131, .float .f32), (1536, .float .f32), (1535, .float .f32), (1534, .float .f32),
    (1533, .float .f32), (1532, .float .f32), (1531, .float .f32), (1530, .float .f32),
    (1529, .float .f32), (1528, .float .f32), (1527, .float .f32), (1526, .float .f32),
    (1525, .float .f32), (1524, .float .f32), (1523, .float .f32), (1522, .float .f32),
    (1521, .float .f32), (1520, .float .f32), (1519, .float .f32), (1518, .float .f32),
    (1517, .float .f32), (1516, .float .f32), (1515, .float .f32), (1514, .float .f32),
    (1513, .float .f32), (1512, .float .f32), (1511, .float .f32), (1510, .float .f32),
    (1509, .float .f32), (1508, .float .f32), (1507, .float .f32), (1506, .float .f32),
    (1505, .float .f32), (1504, .float .f32), (1503, .float .f32), (1502, .float .f32),
    (1501, .float .f32), (1500, .float .f32), (1499, .float .f32), (1498, .float .f32),
    (1497, .float .f32), (1496, .float .f32), (1495, .float .f32), (1494, .float .f32),
    (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7425. -/
@[expose] def aS7425_191 : SX :=
  ([
    (5780, .floatData .f32), (5779, .floatData .f32), (5778, .floatData .f32),
    (5777, .floatData .f32), (5776, .floatData .f32), (5775, .floatData .f32),
    (5774, .floatData .f32), (5773, .floatData .f32), (5772, .floatData .f32),
    (5771, .floatData .f32), (5770, .floatData .f32), (5769, .floatData .f32),
    (5768, .floatData .f32), (5767, .floatData .f32), (5766, .floatData .f32),
    (5765, .floatData .f32), (8849, .floatDataPair), (8848, .floatDataPair),
    (8847, .floatDataPair), (8846, .floatDataPair), (8845, .floatDataPair),
    (8844, .floatDataPair), (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (1576, .float .f32),
    (1575, .float .f32), (1574, .float .f32), (1573, .float .f32), (5170, .float .f32),
    (5173, .float .f32), (5164, .float .f32), (5167, .float .f32), (1572, .float .f32),
    (1571, .float .f32), (1570, .float .f32), (1569, .float .f32), (1568, .float .f32),
    (1567, .float .f32), (1566, .float .f32), (1565, .float .f32), (1564, .float .f32),
    (1563, .float .f32), (1562, .float .f32), (1561, .float .f32), (5158, .float .f32),
    (5161, .float .f32), (5152, .float .f32), (5155, .float .f32), (1560, .float .f32),
    (1559, .float .f32), (1558, .float .f32), (1557, .float .f32), (1556, .float .f32),
    (1555, .float .f32), (1554, .float .f32), (1553, .float .f32), (1552, .float .f32),
    (1551, .float .f32), (1550, .float .f32), (1549, .float .f32), (5146, .float .f32),
    (5149, .float .f32), (5140, .float .f32), (5143, .float .f32), (1548, .float .f32),
    (1547, .float .f32), (1546, .float .f32), (1545, .float .f32), (1544, .float .f32),
    (1543, .float .f32), (1542, .float .f32), (1541, .float .f32), (1540, .float .f32),
    (1539, .float .f32), (1538, .float .f32), (1537, .float .f32), (5134, .float .f32),
    (5137, .float .f32), (5128, .float .f32), (5131, .float .f32), (1536, .float .f32),
    (1535, .float .f32), (1534, .float .f32), (1533, .float .f32), (1532, .float .f32),
    (1531, .float .f32), (1530, .float .f32), (1529, .float .f32), (1528, .float .f32),
    (1527, .float .f32), (1526, .float .f32), (1525, .float .f32), (1524, .float .f32),
    (1523, .float .f32), (1522, .float .f32), (1521, .float .f32), (1520, .float .f32),
    (1519, .float .f32), (1518, .float .f32), (1517, .float .f32), (1516, .float .f32),
    (1515, .float .f32), (1514, .float .f32), (1513, .float .f32), (1512, .float .f32),
    (1511, .float .f32), (1510, .float .f32), (1509, .float .f32), (1508, .float .f32),
    (1507, .float .f32), (1506, .float .f32), (1505, .float .f32), (1504, .float .f32),
    (1503, .float .f32), (1502, .float .f32), (1501, .float .f32), (1500, .float .f32),
    (1499, .float .f32), (1498, .float .f32), (1497, .float .f32), (1496, .float .f32),
    (1495, .float .f32), (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7435. -/
@[expose] def aS7435_192 : SX :=
  ([
    (8849, .floatDataPair), (8848, .floatDataPair), (8847, .floatDataPair),
    (8846, .floatDataPair), (8845, .floatDataPair), (8844, .floatDataPair),
    (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32), (1603, .float .f32),
    (1602, .float .f32), (1601, .float .f32), (1600, .float .f32), (1599, .float .f32),
    (1598, .float .f32), (1597, .float .f32), (1596, .float .f32), (1595, .float .f32),
    (1594, .float .f32), (1593, .float .f32), (1592, .float .f32), (1591, .float .f32),
    (1590, .float .f32), (1589, .float .f32), (1588, .float .f32), (1587, .float .f32),
    (1586, .float .f32), (1585, .float .f32), (1584, .float .f32), (1583, .float .f32),
    (1582, .float .f32), (1581, .float .f32), (1580, .float .f32), (1579, .float .f32),
    (1578, .float .f32), (1577, .float .f32), (1576, .float .f32), (1575, .float .f32),
    (1574, .float .f32), (1573, .float .f32), (5170, .float .f32), (5173, .float .f32),
    (5164, .float .f32), (5167, .float .f32), (1572, .float .f32), (1571, .float .f32),
    (1570, .float .f32), (1569, .float .f32), (1568, .float .f32), (1567, .float .f32),
    (1566, .float .f32), (1565, .float .f32), (1564, .float .f32), (1563, .float .f32),
    (1562, .float .f32), (1561, .float .f32), (5158, .float .f32), (5161, .float .f32),
    (5152, .float .f32), (5155, .float .f32), (1560, .float .f32), (1559, .float .f32),
    (1558, .float .f32), (1557, .float .f32), (1556, .float .f32), (1555, .float .f32),
    (1554, .float .f32), (1553, .float .f32), (1552, .float .f32), (1551, .float .f32),
    (1550, .float .f32), (1549, .float .f32), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (1524, .float .f32), (1523, .float .f32),
    (1522, .float .f32), (1521, .float .f32), (1520, .float .f32), (1519, .float .f32),
    (1518, .float .f32), (1517, .float .f32), (1516, .float .f32), (1515, .float .f32),
    (1514, .float .f32), (1513, .float .f32), (1512, .float .f32), (1511, .float .f32),
    (1510, .float .f32), (1509, .float .f32), (1508, .float .f32), (1507, .float .f32),
    (1506, .float .f32), (1505, .float .f32), (1504, .float .f32), (1503, .float .f32),
    (1502, .float .f32), (1501, .float .f32), (1500, .float .f32), (1499, .float .f32),
    (1498, .float .f32), (1497, .float .f32), (1496, .float .f32), (1495, .float .f32),
    (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7437. -/
@[expose] def aS7437_193 : SX :=
  ([
    (5797, .floatData .f32), (5796, .floatData .f32), (5795, .floatData .f32),
    (5794, .floatData .f32), (5793, .floatData .f32), (5792, .floatData .f32),
    (5791, .floatData .f32), (5790, .floatData .f32), (5789, .floatData .f32),
    (5788, .floatData .f32), (5787, .floatData .f32), (5786, .floatData .f32),
    (5785, .floatData .f32), (5784, .floatData .f32), (5783, .floatData .f32),
    (5782, .floatData .f32), (1604, .float .f32), (1603, .float .f32), (1602, .float .f32),
    (1601, .float .f32), (1600, .float .f32), (1599, .float .f32), (1598, .float .f32),
    (1597, .float .f32), (1596, .float .f32), (1595, .float .f32), (1594, .float .f32),
    (1593, .float .f32), (1592, .float .f32), (1591, .float .f32), (1590, .float .f32),
    (1589, .float .f32), (1588, .float .f32), (1587, .float .f32), (1586, .float .f32),
    (1585, .float .f32), (1584, .float .f32), (1583, .float .f32), (1582, .float .f32),
    (1581, .float .f32), (1580, .float .f32), (1579, .float .f32), (1578, .float .f32),
    (1577, .float .f32), (1576, .float .f32), (1575, .float .f32), (1574, .float .f32),
    (1573, .float .f32), (5170, .float .f32), (5173, .float .f32), (5164, .float .f32),
    (5167, .float .f32), (1572, .float .f32), (1571, .float .f32), (1570, .float .f32),
    (1569, .float .f32), (1568, .float .f32), (1567, .float .f32), (1566, .float .f32),
    (1565, .float .f32), (1564, .float .f32), (1563, .float .f32), (1562, .float .f32),
    (1561, .float .f32), (5158, .float .f32), (5161, .float .f32), (5152, .float .f32),
    (5155, .float .f32), (1560, .float .f32), (1559, .float .f32), (1558, .float .f32),
    (1557, .float .f32), (1556, .float .f32), (1555, .float .f32), (1554, .float .f32),
    (1553, .float .f32), (1552, .float .f32), (1551, .float .f32), (1550, .float .f32),
    (1549, .float .f32), (5146, .float .f32), (5149, .float .f32), (5140, .float .f32),
    (5143, .float .f32), (1548, .float .f32), (1547, .float .f32), (1546, .float .f32),
    (1545, .float .f32), (1544, .float .f32), (1543, .float .f32), (1542, .float .f32),
    (1541, .float .f32), (1540, .float .f32), (1539, .float .f32), (1538, .float .f32),
    (1537, .float .f32), (5134, .float .f32), (5137, .float .f32), (5128, .float .f32),
    (5131, .float .f32), (1536, .float .f32), (1535, .float .f32), (1534, .float .f32),
    (1533, .float .f32), (1532, .float .f32), (1531, .float .f32), (1530, .float .f32),
    (1529, .float .f32), (1528, .float .f32), (1527, .float .f32), (1526, .float .f32),
    (1525, .float .f32), (1524, .float .f32), (1523, .float .f32), (1522, .float .f32),
    (1521, .float .f32), (1520, .float .f32), (1519, .float .f32), (1518, .float .f32),
    (1517, .float .f32), (1516, .float .f32), (1515, .float .f32), (1514, .float .f32),
    (1513, .float .f32), (1512, .float .f32), (1511, .float .f32), (1510, .float .f32),
    (1509, .float .f32), (1508, .float .f32), (1507, .float .f32), (1506, .float .f32),
    (1505, .float .f32), (1504, .float .f32), (1503, .float .f32), (1502, .float .f32),
    (1501, .float .f32), (1500, .float .f32), (1499, .float .f32), (1498, .float .f32),
    (1497, .float .f32), (1496, .float .f32), (1495, .float .f32), (1494, .float .f32),
    (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7449. -/
@[expose] def aS7449_194 : SX :=
  ([
    prdS 648, (1062, .bits 32), (2535, .bits 32), (1604, .float .f32), (1603, .float .f32),
    (1602, .float .f32), (1601, .float .f32), (1600, .float .f32), (1599, .float .f32),
    (1598, .float .f32), (1597, .float .f32), (1596, .float .f32), (1595, .float .f32),
    (1594, .float .f32), (1593, .float .f32), (1592, .float .f32), (1591, .float .f32),
    (1590, .float .f32), (1589, .float .f32), (1588, .float .f32), (1587, .float .f32),
    (1586, .float .f32), (1585, .float .f32), (1584, .float .f32), (1583, .float .f32),
    (1582, .float .f32), (1581, .float .f32), (1580, .float .f32), (1579, .float .f32),
    (1578, .float .f32), (1577, .float .f32), (1576, .float .f32), (1575, .float .f32),
    (1574, .float .f32), (1573, .float .f32), (5170, .float .f32), (5173, .float .f32),
    (5164, .float .f32), (5167, .float .f32), (1572, .float .f32), (1571, .float .f32),
    (1570, .float .f32), (1569, .float .f32), (1568, .float .f32), (1567, .float .f32),
    (1566, .float .f32), (1565, .float .f32), (1564, .float .f32), (1563, .float .f32),
    (1562, .float .f32), (1561, .float .f32), (5158, .float .f32), (5161, .float .f32),
    (5152, .float .f32), (5155, .float .f32), (1560, .float .f32), (1559, .float .f32),
    (1558, .float .f32), (1557, .float .f32), (1556, .float .f32), (1555, .float .f32),
    (1554, .float .f32), (1553, .float .f32), (1552, .float .f32), (1551, .float .f32),
    (1550, .float .f32), (1549, .float .f32), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (1524, .float .f32), (1523, .float .f32),
    (1522, .float .f32), (1521, .float .f32), (1520, .float .f32), (1519, .float .f32),
    (1518, .float .f32), (1517, .float .f32), (1516, .float .f32), (1515, .float .f32),
    (1514, .float .f32), (1513, .float .f32), (1512, .float .f32), (1511, .float .f32),
    (1510, .float .f32), (1509, .float .f32), (1508, .float .f32), (1507, .float .f32),
    (1506, .float .f32), (1505, .float .f32), (1504, .float .f32), (1503, .float .f32),
    (1502, .float .f32), (1501, .float .f32), (1500, .float .f32), (1499, .float .f32),
    (1498, .float .f32), (1497, .float .f32), (1496, .float .f32), (1495, .float .f32),
    (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 7449. -/
@[expose] def aS7449_195 : SX :=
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
/-- An anchored state of the crossing after site 7449. -/
@[expose] def aS7449_196 : SX :=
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
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
theorem caS6508_167 : chkA 6509 6517 (inS 6508) aS6508_167 = true := by
  decide +kernel
theorem caS6517_168 : chkA 6518 6526 (inS 6517) aS6517_168 = true := by
  decide +kernel
theorem caS6527_169 : chkA 6528 6532 (inS 6527) aS6527_169 = true := by
  decide +kernel
theorem caS6532_170 : chkA 6533 6541 (inS 6532) aS6532_170 = true := by
  decide +kernel
theorem caS6544_171 : chkA 6545 6546 (inS 6544) aS6544_171 = true := by
  decide +kernel
theorem caS6544_172 : chkA 6553 6558 (aS6544_171) aS6544_172 = true := by
  decide +kernel
theorem caS6544_173 : chkA 6547 6552 (aS6544_171) aS6544_173 = true := by
  decide +kernel
theorem caS6552_174 : chkA 6553 6558 (inS 6552) aS6552_174 = true := by
  decide +kernel
theorem caS6558_175 : chkA 6561 6653 (inS 6558) aS6558_175 = true := by
  decide +kernel
theorem caS6558_176 : chkA 5032 5109 (aS6558_175) aS6558_176 = true := by
  decide +kernel
theorem caS6558_177 : chkA 6654 6656 (aS6558_175) aS6558_177 = true := by
  decide +kernel
theorem caS6558_178 : chkA 7605 7614 (aS6558_177) aS6558_178 = true := by
  decide +kernel
theorem caS6558_179 : chkA 6657 6676 (aS6558_177) aS6558_179 = true := by
  decide +kernel
theorem caS6679_180 : chkA 6680 6696 (inS 6679) aS6679_180 = true := by
  decide +kernel
theorem caS6696_181 : chkA 6697 6713 (inS 6696) aS6696_181 = true := by
  decide +kernel
theorem caS6713_182 : chkA 6714 6730 (inS 6713) aS6713_182 = true := by
  decide +kernel
theorem caS6730_183 : chkA 6731 6831 (inS 6730) aS6730_183 = true := by
  decide +kernel
theorem caS6730_184 : chkA 6831 6890 (aS6730_183) aS6730_184 = true := by
  decide +kernel
theorem caS6891_185 : chkA 6892 6992 (inS 6891) aS6891_185 = true := by
  decide +kernel
theorem caS6891_186 : chkA 6992 7121 (aS6891_185) aS6891_186 = true := by
  decide +kernel
theorem caS6891_187 : chkA 7121 7221 (aS6891_186) aS6891_187 = true := by
  decide +kernel
theorem caS6891_188 : chkA 7221 7328 (aS6891_187) aS6891_188 = true := by
  decide +kernel
theorem caS6891_189 : chkA 7328 7416 (aS6891_188) aS6891_189 = true := by
  decide +kernel
theorem caS7416_190 : chkA 7417 7425 (inS 7416) aS7416_190 = true := by
  decide +kernel
theorem caS7425_191 : chkA 7426 7434 (inS 7425) aS7425_191 = true := by
  decide +kernel
theorem caS7435_192 : chkA 7436 7437 (inS 7435) aS7435_192 = true := by
  decide +kernel
theorem caS7437_193 : chkA 7438 7446 (inS 7437) aS7437_193 = true := by
  decide +kernel
theorem caS7449_194 : chkA 7450 7451 (inS 7449) aS7449_194 = true := by
  decide +kernel
theorem caS7449_195 : chkA 7458 7463 (aS7449_194) aS7449_195 = true := by
  decide +kernel
theorem caS7449_196 : chkA 7452 7457 (aS7449_194) aS7449_196 = true := by
  decide +kernel
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem landN6508 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6509) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6508).1 u) (hX : XTyped p (inS 6508).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6509) (hi := 6517) (st := inS 6508) aS6508_167 caS6508_167
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6517) (by decide +kernel) (env := (aS6508_167).1)
    (xs := (aS6508_167).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6517 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6518) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6517).1 u) (hX : XTyped p (inS 6517).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6518) (hi := 6526) (st := inS 6517) aS6517_168 caS6517_168
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6526) (by decide +kernel) (env := (aS6517_168).1)
    (xs := (aS6517_168).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6526 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6527) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 6526).1 u) (hX : XTyped p (inS 6526).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 6527) (by decide +kernel) (env := (inS 6526).1)
    (xs := (inS 6526).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN6527 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6528) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6527).1 u) (hX : XTyped p (inS 6527).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6528) (hi := 6532) (st := inS 6527) aS6527_169 caS6527_169
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6532) (by decide +kernel) (env := (aS6527_169).1)
    (xs := (aS6527_169).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6532 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6533) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6532).1 u) (hX : XTyped p (inS 6532).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6533) (hi := 6541) (st := inS 6532) aS6532_170 caS6532_170
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6541) (by decide +kernel) (env := (aS6532_170).1)
    (xs := (aS6532_170).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6541 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6542) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 6541).1 u) (hX : XTyped p (inS 6541).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 6542) (by decide +kernel) (env := (inS 6541).1)
    (xs := (inS 6541).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN6542 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6543) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 6542).1 u) (hX : XTyped p (inS 6542).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 6543) (by decide +kernel) (env := (inS 6542).1)
    (xs := (inS 6542).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN6543 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6544) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 6543).1 u) (hX : XTyped p (inS 6543).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 6544) (by decide +kernel) (env := (inS 6543).1)
    (xs := (inS 6543).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN6544 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6545) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6544).1 u) (hX : XTyped p (inS 6544).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6545) (hi := 6546) (st := inS 6544) aS6544_171 caS6544_171
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 6546) (pr := 639) (tgt := 6553) (neg := false) (uni := false)
    (env := (aS6544_171).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 6553) (hi := 6558) (st := aS6544_171) aS6544_172 caS6544_172
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 6558) (by decide +kernel) (env := (aS6544_172).1)
      (xs := (aS6544_172).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 6547) (hi := 6552) (st := aS6544_171) aS6544_173 caS6544_173
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 6552) (by decide +kernel) (env := (aS6544_173).1)
      (xs := (aS6544_173).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN6552 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6553) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6552).1 u) (hX : XTyped p (inS 6552).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6553) (hi := 6558) (st := inS 6552) aS6552_174 caS6552_174
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6558) (by decide +kernel) (env := (aS6552_174).1)
    (xs := (aS6552_174).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6558 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6559) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6558).1 u) (hX : XTyped p (inS 6558).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 6559) (pr := 9820) (tgt := 6561) (neg := false) (uni := true)
    (env := (inS 6558).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 6561) (hi := 6653) (st := inS 6558) aS6558_175 caS6558_175
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandX.gbra (pc := 6653) (pr := 642) (tgt := 5032) (neg := false) (uni := false)
      (env := (aS6558_175).1) (by decide +kernel) (by decide +kernel) p1 f1 e1 s1 a1
      (fun _ p2 f2 r2 s2 a2 =>
      LandS.runA hp (lo := 5032) (hi := 5109) (st := aS6558_175) aS6558_176 caS6558_176
        p2 f2 s2 a2 (envTyped_regs' r2 e1) (xTyped_regs r2 x1) fun _ p3 f3 s3 a3 e3 x3 =>
      LandX.stop (pc := 5109) (by decide +kernel) (env := (aS6558_176).1)
        (xs := (aS6558_176).2) (by decide +kernel) (by decide +kernel) p3 f3 e3 x3)
      (fun _ q2 g2 w2 t2 b2 =>
      LandS.runA hp (lo := 6654) (hi := 6656) (st := aS6558_175) aS6558_177 caS6558_177
        q2 g2 t2 b2 (envTyped_regs' w2 e1) (xTyped_regs w2 x1) fun _ p3 f3 s3 a3 e3 x3 =>
      LandX.gbra (pc := 6656) (pr := 643) (tgt := 7605) (neg := false) (uni := false)
        (env := (aS6558_177).1) (by decide +kernel) (by decide +kernel) p3 f3 e3 s3 a3
        (fun _ p4 f4 r4 s4 a4 =>
        LandS.runA hp (lo := 7605) (hi := 7614) (st := aS6558_177) aS6558_178 caS6558_178
          p4 f4 s4 a4 (envTyped_regs' r4 e3) (xTyped_regs r4 x3) fun _ p5 f5 s5 a5 e5 x5 =>
        LandX.stop (pc := 7614) (by decide +kernel) (env := (aS6558_178).1)
          (xs := (aS6558_178).2) (by decide +kernel) (by decide +kernel) p5 f5 e5 x5)
        (fun _ q4 g4 w4 t4 b4 =>
        LandS.runA hp (lo := 6657) (hi := 6676) (st := aS6558_177) aS6558_179 caS6558_179
          q4 g4 t4 b4 (envTyped_regs' w4 e3) (xTyped_regs w4 x3) fun _ p5 f5 s5 a5 e5 x5 =>
        LandX.stop (pc := 6676) (by decide +kernel) (env := (aS6558_179).1)
          (xs := (aS6558_179).2) (by decide +kernel) (by decide +kernel) p5 f5 e5 x5)))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 6560) (tgt := 6558) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 6558) (by decide +kernel) (env := (inS 6558).1)
      (xs := (inS 6558).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN6676 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6677) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6676).1 u) (hX : XTyped p (inS 6676).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 6677) (pr := 9821) (tgt := 6679) (neg := false) (uni := true)
    (env := (inS 6676).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandX.stop (pc := 6679) (by decide +kernel) (env := (inS 6676).1)
      (xs := (inS 6676).2) (by decide +kernel) (by decide +kernel) p0 f0 (envTyped_regs' r0 ht)
        (xTyped_regs r0 hX))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 6678) (tgt := 6676) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 6676) (by decide +kernel) (env := (inS 6676).1)
      (xs := (inS 6676).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN6679 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6680) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6679).1 u) (hX : XTyped p (inS 6679).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6680) (hi := 6696) (st := inS 6679) aS6679_180 caS6679_180
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6696) (by decide +kernel) (env := (aS6679_180).1)
    (xs := (aS6679_180).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6696 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6697) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6696).1 u) (hX : XTyped p (inS 6696).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6697) (hi := 6713) (st := inS 6696) aS6696_181 caS6696_181
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6713) (by decide +kernel) (env := (aS6696_181).1)
    (xs := (aS6696_181).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6713 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6714) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6713).1 u) (hX : XTyped p (inS 6713).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6714) (hi := 6730) (st := inS 6713) aS6713_182 caS6713_182
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 6730) (by decide +kernel) (env := (aS6713_182).1)
    (xs := (aS6713_182).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN6730 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6731) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6730).1 u) (hX : XTyped p (inS 6730).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6731) (hi := 6831) (st := inS 6730) aS6730_183 caS6730_183
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandS.runA hp (lo := 6831) (hi := 6890) (st := aS6730_183) aS6730_184 caS6730_184
    p0 f0 s0 a0 e0 x0 fun _ p1 f1 s1 a1 e1 x1 =>
  LandX.stop (pc := 6890) (by decide +kernel) (env := (aS6730_184).1)
    (xs := (aS6730_184).2) (by decide +kernel) (by decide +kernel) p1 f1 e1 x1

theorem landN6890 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6891) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 6890).1 u) (hX : XTyped p (inS 6890).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 6891) (by decide +kernel) (env := (inS 6890).1)
    (xs := (inS 6890).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN6891 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 6892) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 6891).1 u) (hX : XTyped p (inS 6891).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 6892) (hi := 6992) (st := inS 6891) aS6891_185 caS6891_185
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandS.runA hp (lo := 6992) (hi := 7121) (st := aS6891_185) aS6891_186 caS6891_186
    p0 f0 s0 a0 e0 x0 fun _ p1 f1 s1 a1 e1 x1 =>
  LandS.runA hp (lo := 7121) (hi := 7221) (st := aS6891_186) aS6891_187 caS6891_187
    p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
  LandS.runA hp (lo := 7221) (hi := 7328) (st := aS6891_187) aS6891_188 caS6891_188
    p2 f2 s2 a2 e2 x2 fun _ p3 f3 s3 a3 e3 x3 =>
  LandS.runA hp (lo := 7328) (hi := 7416) (st := aS6891_188) aS6891_189 caS6891_189
    p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
  LandX.stop (pc := 7416) (by decide +kernel) (env := (aS6891_189).1)
    (xs := (aS6891_189).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4

theorem landN7416 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7417) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7416).1 u) (hX : XTyped p (inS 7416).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7417) (hi := 7425) (st := inS 7416) aS7416_190 caS7416_190
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7425) (by decide +kernel) (env := (aS7416_190).1)
    (xs := (aS7416_190).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7425 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7426) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7425).1 u) (hX : XTyped p (inS 7425).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7426) (hi := 7434) (st := inS 7425) aS7425_191 caS7425_191
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7434) (by decide +kernel) (env := (aS7425_191).1)
    (xs := (aS7425_191).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7434 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7435) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7434).1 u) (hX : XTyped p (inS 7434).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7435) (by decide +kernel) (env := (inS 7434).1)
    (xs := (inS 7434).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7435 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7436) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7435).1 u) (hX : XTyped p (inS 7435).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7436) (hi := 7437) (st := inS 7435) aS7435_192 caS7435_192
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7437) (by decide +kernel) (env := (aS7435_192).1)
    (xs := (aS7435_192).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7437 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7438) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7437).1 u) (hX : XTyped p (inS 7437).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7438) (hi := 7446) (st := inS 7437) aS7437_193 caS7437_193
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 7446) (by decide +kernel) (env := (aS7437_193).1)
    (xs := (aS7437_193).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN7446 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7447) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7446).1 u) (hX : XTyped p (inS 7446).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7447) (by decide +kernel) (env := (inS 7446).1)
    (xs := (inS 7446).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7447 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7448) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7447).1 u) (hX : XTyped p (inS 7447).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7448) (by decide +kernel) (env := (inS 7447).1)
    (xs := (inS 7447).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7448 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7449) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 7448).1 u) (hX : XTyped p (inS 7448).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 7449) (by decide +kernel) (env := (inS 7448).1)
    (xs := (inS 7448).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN7449 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 7450) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 7449).1 u) (hX : XTyped p (inS 7449).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 7450) (hi := 7451) (st := inS 7449) aS7449_194 caS7449_194
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 7451) (pr := 648) (tgt := 7458) (neg := false) (uni := false)
    (env := (aS7449_194).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 7458) (hi := 7463) (st := aS7449_194) aS7449_195 caS7449_195
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7463) (by decide +kernel) (env := (aS7449_195).1)
      (xs := (aS7449_195).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 7452) (hi := 7457) (st := aS7449_194) aS7449_196 caS7449_196
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 7457) (by decide +kernel) (env := (aS7449_196).1)
      (xs := (aS7449_196).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

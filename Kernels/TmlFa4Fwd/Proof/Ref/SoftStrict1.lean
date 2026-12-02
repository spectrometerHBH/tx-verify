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
/-- An anchored state of the crossing after site 3463. -/
@[expose] def aS3463_64 : SX :=
  ([
    (7335, .floatPair .f32), (7336, .floatPair .f32), (7337, .floatPair .f32),
    (7338, .floatPair .f32), (7339, .floatPair .f32), (7340, .floatPair .f32),
    (7341, .floatPair .f32), (7342, .floatPair .f32), (7343, .floatPair .f32),
    (7344, .floatPair .f32), (7345, .floatPair .f32), (7346, .floatPair .f32),
    (7347, .floatPair .f32), (7348, .floatPair .f32), (7349, .floatPair .f32),
    (7350, .floatPair .f32), (7319, .floatPair .f32), (7320, .floatPair .f32),
    (7321, .floatPair .f32), (7322, .floatPair .f32), (7323, .floatPair .f32),
    (7324, .floatPair .f32), (7325, .floatPair .f32), (7326, .floatPair .f32),
    (7327, .floatPair .f32), (7328, .floatPair .f32), (7329, .floatPair .f32),
    (7330, .floatPair .f32), (7331, .floatPair .f32), (7332, .floatPair .f32),
    (7333, .floatPair .f32), (7334, .floatPair .f32), (7303, .floatPair .f32),
    (7304, .floatPair .f32), (7305, .floatPair .f32), (7306, .floatPair .f32),
    (7307, .floatPair .f32), (7308, .floatPair .f32), (7309, .floatPair .f32),
    (7310, .floatPair .f32), (7311, .floatPair .f32), (7312, .floatPair .f32),
    (7313, .floatPair .f32), (7314, .floatPair .f32), (7315, .floatPair .f32),
    (7316, .floatPair .f32), (7317, .floatPair .f32), (7318, .floatPair .f32), (1229, .bits 32),
    (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32),
    (1223, .bits 32), prdS 482, prdS 481, prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3481. -/
@[expose] def aS3481_65 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3501. -/
@[expose] def aS3501_66 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3506. -/
@[expose] def aS3506_67 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3511. -/
@[expose] def aS3511_68 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3516. -/
@[expose] def aS3516_69 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3521. -/
@[expose] def aS3521_70 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3526. -/
@[expose] def aS3526_71 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3531. -/
@[expose] def aS3531_72 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3536. -/
@[expose] def aS3536_73 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3541. -/
@[expose] def aS3541_74 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3546. -/
@[expose] def aS3546_75 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3551. -/
@[expose] def aS3551_76 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3556. -/
@[expose] def aS3556_77 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3561. -/
@[expose] def aS3561_78 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3566. -/
@[expose] def aS3566_79 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3571. -/
@[expose] def aS3571_80 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3576. -/
@[expose] def aS3576_81 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3581. -/
@[expose] def aS3581_82 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 441,
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_83 : SX :=
  ([
    (3136, .floatOrNegInf), (7132, .bits 32), (1062, .bits 32), (2535, .bits 32),
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7327, .floatPair .f32),
    (7328, .floatPair .f32), (7329, .floatPair .f32), (7330, .floatPair .f32),
    (7331, .floatPair .f32), (7332, .floatPair .f32), (7333, .floatPair .f32),
    (7334, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7943, .pni), (7941, .pni), (7939, .pni), (7937, .pni), (7935, .pni), (7933, .pni),
    (7931, .pni), (7929, .pni), (7927, .pni), (7925, .pni), (7923, .pni), (7921, .pni),
    (7919, .pni), (7917, .pni), (7915, .pni), (7913, .pni), (7911, .pni), (7909, .pni),
    (7907, .pni), (7905, .pni), (7903, .pni), (7901, .pni), (7899, .pni), (7897, .pni),
    (7896, .k 3), (7132, .k 0), (840, .half), (839, .half), (838, .half), (837, .half),
    (836, .half), (835, .half), (834, .half), (849, .half), (848, .half), (847, .half),
    (846, .half), (845, .half), (844, .half), (843, .half), (842, .half), (857, .half),
    (856, .half), (855, .half), (854, .half), (853, .half), (852, .half), (851, .half),
    (850, .half), (865, .half), (864, .half), (863, .half), (862, .half), (861, .half),
    (860, .half), (859, .half), (858, .half), (873, .half), (872, .half), (871, .half),
    (870, .half), (869, .half), (868, .half), (867, .half), (866, .half), (881, .half),
    (880, .half), (879, .half), (878, .half), (877, .half), (876, .half), (875, .half),
    (874, .half), (889, .half), (888, .half), (887, .half), (886, .half), (885, .half),
    (884, .half), (883, .half), (882, .half), (897, .half), (896, .half), (895, .half),
    (894, .half), (893, .half), (892, .half), (891, .half), (890, .half), (905, .half),
    (904, .half), (903, .half), (902, .half), (901, .half), (900, .half), (899, .half),
    (898, .half), (913, .half), (912, .half), (911, .half), (910, .half), (909, .half),
    (908, .half), (907, .half), (906, .half)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_84 : SX :=
  ([
    (3186, .floatOrNegInf), (7132, .bits 32), (1062, .bits 32), (2535, .bits 32),
    (7352, .floatPair .f32), (7353, .floatPair .f32), (7354, .floatPair .f32),
    (7355, .floatPair .f32), (7356, .floatPair .f32), (7357, .floatPair .f32),
    (7358, .floatPair .f32), (7359, .floatPair .f32), (7360, .floatPair .f32),
    (7361, .floatPair .f32), (7362, .floatPair .f32), (7363, .floatPair .f32),
    (7364, .floatPair .f32), (7365, .floatPair .f32), (7366, .floatPair .f32), (1229, .bits 32),
    (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32),
    (1223, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7993, .pni), (7991, .pni), (7989, .pni), (7987, .pni), (7985, .pni), (7983, .pni),
    (7981, .pni), (7979, .pni), (7977, .pni), (7975, .pni), (7973, .pni), (7971, .pni),
    (7969, .pni), (7967, .pni), (7965, .pni), (7963, .pni), (7961, .pni), (7959, .pni),
    (7957, .pni), (7955, .pni), (7953, .pni), (7951, .pni), (7949, .pni), (7947, .pni),
    (7945, .pni), (7943, .pni), (7941, .pni), (7939, .pni), (7937, .pni), (7935, .pni),
    (7933, .pni), (7931, .pni), (7929, .pni), (7927, .pni), (7925, .pni), (7923, .pni),
    (7921, .pni), (7919, .pni), (7917, .pni), (7915, .pni), (7913, .pni), (7911, .pni),
    (7909, .pni), (7907, .pni), (7905, .pni), (7903, .pni), (7901, .pni), (7899, .pni),
    (7897, .pni), (7896, .k 3), (7132, .k 0), (886, .half), (885, .half), (884, .half),
    (883, .half), (882, .half), (897, .half), (896, .half), (895, .half), (894, .half),
    (893, .half), (892, .half), (891, .half), (890, .half), (905, .half), (904, .half),
    (903, .half), (902, .half), (901, .half), (900, .half), (899, .half), (898, .half),
    (913, .half), (912, .half), (911, .half), (910, .half), (909, .half), (908, .half),
    (907, .half), (906, .half)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_85 : SX :=
  ([
    (3249, .bits 32), (3248, .floatOrNegInf), (3246, .floatOrNegInf), (3242, .floatOrNegInf),
    (3240, .floatOrNegInf), (3079, .bits 32), (3080, .bits 32), (3235, .bits 32),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (8023, .pni), (8021, .pni), (8019, .pni), (8017, .pni), (8015, .pni), (8013, .pni),
    (8011, .pni), (8009, .pni), (8007, .pni), (8005, .pni), (8003, .pni), (8001, .pni),
    (7999, .pni), (7997, .pni), (7995, .pni), (7993, .pni), (7991, .pni), (7989, .pni),
    (7987, .pni), (7985, .pni), (7983, .pni), (7981, .pni), (7979, .pni), (7977, .pni),
    (7975, .pni), (7973, .pni), (7971, .pni), (7969, .pni), (7967, .pni), (7965, .pni),
    (7963, .pni), (7961, .pni), (7959, .pni), (7957, .pni), (7955, .pni), (7953, .pni),
    (7951, .pni), (7949, .pni), (7947, .pni), (7945, .pni), (7943, .pni), (7941, .pni),
    (7939, .pni), (7937, .pni), (7935, .pni), (7933, .pni), (7931, .pni), (7929, .pni),
    (7927, .pni), (7925, .pni), (7923, .pni), (7921, .pni), (7919, .pni), (7917, .pni),
    (7915, .pni), (7913, .pni), (7911, .pni), (7909, .pni), (7907, .pni), (7905, .pni),
    (7903, .pni), (7901, .pni), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_86 : SX :=
  ([
    (3333, .bits 32), (3082, .bits 32), (3331, .floatOrNegInf), (3330, .floatOrNegInf),
    (3326, .floatOrNegInf), (3324, .floatOrNegInf), (3320, .floatOrNegInf),
    (3318, .floatOrNegInf), (3314, .floatOrNegInf), (3312, .floatOrNegInf),
    (3308, .floatOrNegInf), (3306, .floatOrNegInf), (3302, .floatOrNegInf),
    (3300, .floatOrNegInf), (3296, .floatOrNegInf), (3294, .floatOrNegInf),
    (3290, .floatOrNegInf), (3288, .floatOrNegInf), (3284, .floatOrNegInf),
    (3282, .floatOrNegInf), (3278, .floatOrNegInf), (3276, .floatOrNegInf),
    (3272, .floatOrNegInf), (3270, .floatOrNegInf), (3266, .floatOrNegInf),
    (3264, .floatOrNegInf), (3260, .floatOrNegInf), (3258, .floatOrNegInf),
    (3254, .floatOrNegInf), (3252, .floatOrNegInf), (3248, .floatOrNegInf),
    (3246, .floatOrNegInf), (3242, .floatOrNegInf), (3240, .floatOrNegInf), (3080, .bits 32),
    (3235, .bits 32), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32),
    (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8023, .pni), (8021, .pni), (8019, .pni), (8017, .pni), (8015, .pni), (8013, .pni),
    (8011, .pni), (8009, .pni), (8007, .pni), (8005, .pni), (8003, .pni), (8001, .pni),
    (7999, .pni), (7997, .pni), (7995, .pni), (7993, .pni), (7991, .pni), (7989, .pni),
    (7987, .pni), (7985, .pni), (7983, .pni), (7981, .pni), (7979, .pni), (7977, .pni),
    (7975, .pni), (7973, .pni), (7971, .pni), (7969, .pni), (7967, .pni), (7965, .pni),
    (7963, .pni), (7961, .pni), (7959, .pni), (7957, .pni), (7955, .pni), (7953, .pni),
    (7951, .pni), (7949, .pni), (7947, .pni), (7945, .pni), (7943, .pni), (7941, .pni),
    (7939, .pni), (7937, .pni), (7935, .pni), (7933, .pni), (7931, .pni), (7929, .pni),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_87 : SX :=
  ([
    (3418, .floatOrNegInf), (3419, .floatOrNegInf), prdS 554, (3416, .floatOrNegInf),
    (3414, .floatOrNegInf), (3410, .floatOrNegInf), (3408, .floatOrNegInf),
    (3404, .floatOrNegInf), (3402, .floatOrNegInf), (3398, .floatOrNegInf),
    (3396, .floatOrNegInf), (3392, .floatOrNegInf), (3390, .floatOrNegInf),
    (3386, .floatOrNegInf), (3384, .floatOrNegInf), (3380, .floatOrNegInf),
    (3378, .floatOrNegInf), (3374, .floatOrNegInf), (3372, .floatOrNegInf),
    (3368, .floatOrNegInf), (3366, .floatOrNegInf), (3362, .floatOrNegInf),
    (3360, .floatOrNegInf), (3356, .floatOrNegInf), (3354, .floatOrNegInf),
    (3350, .floatOrNegInf), (3348, .floatOrNegInf), (3344, .floatOrNegInf),
    (3342, .floatOrNegInf), (3338, .floatOrNegInf), (3336, .floatOrNegInf), (3082, .bits 32),
    (3331, .floatOrNegInf), (3330, .floatOrNegInf), (3326, .floatOrNegInf),
    (3324, .floatOrNegInf), (3320, .floatOrNegInf), (3318, .floatOrNegInf),
    (3314, .floatOrNegInf), (3312, .floatOrNegInf), (3308, .floatOrNegInf),
    (3306, .floatOrNegInf), (3302, .floatOrNegInf), (3300, .floatOrNegInf),
    (3296, .floatOrNegInf), (3294, .floatOrNegInf), (3290, .floatOrNegInf),
    (3288, .floatOrNegInf), (3284, .floatOrNegInf), (3282, .floatOrNegInf),
    (3278, .floatOrNegInf), (3276, .floatOrNegInf), (3272, .floatOrNegInf),
    (3270, .floatOrNegInf), (3266, .floatOrNegInf), (3264, .floatOrNegInf),
    (3260, .floatOrNegInf), (3258, .floatOrNegInf), (3254, .floatOrNegInf),
    (3252, .floatOrNegInf), (3248, .floatOrNegInf), (3246, .floatOrNegInf),
    (3242, .floatOrNegInf), (3240, .floatOrNegInf), (3080, .bits 32), (3235, .bits 32),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (8023, .pni), (8021, .pni), (8019, .pni), (8017, .pni), (8015, .pni), (8013, .pni),
    (8011, .pni), (8009, .pni), (8007, .pni), (8005, .pni), (8003, .pni), (8001, .pni),
    (7999, .pni), (7997, .pni), (7995, .pni), (7993, .pni), (7991, .pni), (7989, .pni),
    (7987, .pni), (7985, .pni), (7983, .pni), (7981, .pni), (7979, .pni), (7977, .pni),
    (7975, .pni), (7973, .pni), (7971, .pni), (7969, .pni), (7967, .pni), (7965, .pni),
    (7963, .pni), (7961, .pni), (7959, .pni), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_88 : SX :=
  ([
    (3502, .floatOrNegInf), (3503, .floatOrNegInf), prdS 582, (3500, .floatOrNegInf),
    (3498, .floatOrNegInf), (3494, .floatOrNegInf), (3492, .floatOrNegInf),
    (3488, .floatOrNegInf), (3486, .floatOrNegInf), (3482, .floatOrNegInf),
    (3480, .floatOrNegInf), (3476, .floatOrNegInf), (3474, .floatOrNegInf),
    (3470, .floatOrNegInf), (3468, .floatOrNegInf), (3464, .floatOrNegInf),
    (3462, .floatOrNegInf), (3458, .floatOrNegInf), (3456, .floatOrNegInf),
    (3452, .floatOrNegInf), (3450, .floatOrNegInf), (3446, .floatOrNegInf),
    (3444, .floatOrNegInf), (3440, .floatOrNegInf), (3438, .floatOrNegInf),
    (3434, .floatOrNegInf), (3432, .floatOrNegInf), (3084, .bits 32), (3427, .floatOrNegInf),
    (3426, .floatOrNegInf), (3422, .floatOrNegInf), (3420, .floatOrNegInf),
    (3416, .floatOrNegInf), (3414, .floatOrNegInf), (3410, .floatOrNegInf),
    (3408, .floatOrNegInf), (3404, .floatOrNegInf), (3402, .floatOrNegInf),
    (3398, .floatOrNegInf), (3396, .floatOrNegInf), (3392, .floatOrNegInf),
    (3390, .floatOrNegInf), (3386, .floatOrNegInf), (3384, .floatOrNegInf),
    (3380, .floatOrNegInf), (3378, .floatOrNegInf), (3374, .floatOrNegInf),
    (3372, .floatOrNegInf), (3368, .floatOrNegInf), (3366, .floatOrNegInf),
    (3362, .floatOrNegInf), (3360, .floatOrNegInf), (3356, .floatOrNegInf),
    (3354, .floatOrNegInf), (3350, .floatOrNegInf), (3348, .floatOrNegInf),
    (3344, .floatOrNegInf), (3342, .floatOrNegInf), (3338, .floatOrNegInf),
    (3336, .floatOrNegInf), (3331, .floatOrNegInf), (3330, .floatOrNegInf),
    (3326, .floatOrNegInf), (3324, .floatOrNegInf), (3320, .floatOrNegInf),
    (3318, .floatOrNegInf), (3314, .floatOrNegInf), (3312, .floatOrNegInf),
    (3308, .floatOrNegInf), (3306, .floatOrNegInf), (3302, .floatOrNegInf),
    (3300, .floatOrNegInf), (3296, .floatOrNegInf), (3294, .floatOrNegInf),
    (3290, .floatOrNegInf), (3288, .floatOrNegInf), (3284, .floatOrNegInf),
    (3282, .floatOrNegInf), (3278, .floatOrNegInf), (3276, .floatOrNegInf),
    (3272, .floatOrNegInf), (3270, .floatOrNegInf), (3266, .floatOrNegInf),
    (3264, .floatOrNegInf), (3260, .floatOrNegInf), (3258, .floatOrNegInf),
    (3254, .floatOrNegInf), (3252, .floatOrNegInf), (3248, .floatOrNegInf),
    (3246, .floatOrNegInf), (3242, .floatOrNegInf), (3240, .floatOrNegInf), (3080, .bits 32),
    (3235, .bits 32), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32),
    (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8023, .pni), (8021, .pni), (8019, .pni), (8017, .pni), (8015, .pni), (8013, .pni),
    (8011, .pni), (8009, .pni), (8007, .pni), (8005, .pni), (8003, .pni), (8001, .pni),
    (7999, .pni), (7997, .pni), (7995, .pni), (7993, .pni), (7991, .pni), (7989, .pni),
    (7987, .pni), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_89 : SX :=
  ([
    (3586, .floatOrNegInf), (3587, .floatOrNegInf), prdS 610, (3584, .floatOrNegInf),
    (3582, .floatOrNegInf), (3578, .floatOrNegInf), (3576, .floatOrNegInf),
    (3572, .floatOrNegInf), (3570, .floatOrNegInf), (3566, .floatOrNegInf),
    (3564, .floatOrNegInf), (3560, .floatOrNegInf), (3558, .floatOrNegInf),
    (3554, .floatOrNegInf), (3552, .floatOrNegInf), (3548, .floatOrNegInf),
    (3546, .floatOrNegInf), (3542, .floatOrNegInf), (3540, .floatOrNegInf),
    (3536, .floatOrNegInf), (3534, .floatOrNegInf), (3530, .floatOrNegInf),
    (3528, .floatOrNegInf), (3086, .bits 32), (3523, .floatOrNegInf), (3522, .floatOrNegInf),
    (3518, .floatOrNegInf), (3516, .floatOrNegInf), (3512, .floatOrNegInf),
    (3510, .floatOrNegInf), (3506, .floatOrNegInf), (3504, .floatOrNegInf),
    (3500, .floatOrNegInf), (3498, .floatOrNegInf), (3494, .floatOrNegInf),
    (3492, .floatOrNegInf), (3488, .floatOrNegInf), (3486, .floatOrNegInf),
    (3482, .floatOrNegInf), (3480, .floatOrNegInf), (3476, .floatOrNegInf),
    (3474, .floatOrNegInf), (3470, .floatOrNegInf), (3468, .floatOrNegInf),
    (3464, .floatOrNegInf), (3462, .floatOrNegInf), (3458, .floatOrNegInf),
    (3456, .floatOrNegInf), (3452, .floatOrNegInf), (3450, .floatOrNegInf),
    (3446, .floatOrNegInf), (3444, .floatOrNegInf), (3440, .floatOrNegInf),
    (3438, .floatOrNegInf), (3434, .floatOrNegInf), (3432, .floatOrNegInf),
    (3427, .floatOrNegInf), (3426, .floatOrNegInf), (3422, .floatOrNegInf),
    (3420, .floatOrNegInf), (3416, .floatOrNegInf), (3414, .floatOrNegInf),
    (3410, .floatOrNegInf), (3408, .floatOrNegInf), (3404, .floatOrNegInf),
    (3402, .floatOrNegInf), (3398, .floatOrNegInf), (3396, .floatOrNegInf),
    (3392, .floatOrNegInf), (3390, .floatOrNegInf), (3386, .floatOrNegInf),
    (3384, .floatOrNegInf), (3380, .floatOrNegInf), (3378, .floatOrNegInf),
    (3374, .floatOrNegInf), (3372, .floatOrNegInf), (3368, .floatOrNegInf),
    (3366, .floatOrNegInf), (3362, .floatOrNegInf), (3360, .floatOrNegInf),
    (3356, .floatOrNegInf), (3354, .floatOrNegInf), (3350, .floatOrNegInf),
    (3348, .floatOrNegInf), (3344, .floatOrNegInf), (3342, .floatOrNegInf),
    (3338, .floatOrNegInf), (3336, .floatOrNegInf), (3331, .floatOrNegInf),
    (3330, .floatOrNegInf), (3326, .floatOrNegInf), (3324, .floatOrNegInf),
    (3320, .floatOrNegInf), (3318, .floatOrNegInf), (3314, .floatOrNegInf),
    (3312, .floatOrNegInf), (3308, .floatOrNegInf), (3306, .floatOrNegInf),
    (3302, .floatOrNegInf), (3300, .floatOrNegInf), (3296, .floatOrNegInf),
    (3294, .floatOrNegInf), (3290, .floatOrNegInf), (3288, .floatOrNegInf),
    (3284, .floatOrNegInf), (3282, .floatOrNegInf), (3278, .floatOrNegInf),
    (3276, .floatOrNegInf), (3272, .floatOrNegInf), (3270, .floatOrNegInf),
    (3266, .floatOrNegInf), (3264, .floatOrNegInf), (3260, .floatOrNegInf),
    (3258, .floatOrNegInf), (3254, .floatOrNegInf), (3252, .floatOrNegInf),
    (3248, .floatOrNegInf), (3246, .floatOrNegInf), (3242, .floatOrNegInf),
    (3240, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32),
    (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8023, .pni), (8021, .pni), (8019, .pni), (8017, .pni), (8015, .pni), (7896, .k 3),
    (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_90 : SX :=
  ([
    (3681, .floatOrNegInf), (3680, .floatOrNegInf), (3679, .floatOrNegInf),
    (3678, .floatOrNegInf), (3619, .floatOrNegInf), (3618, .floatOrNegInf),
    (3614, .floatOrNegInf), (3612, .floatOrNegInf), (3608, .floatOrNegInf),
    (3606, .floatOrNegInf), (3602, .floatOrNegInf), (3600, .floatOrNegInf),
    (3596, .floatOrNegInf), (3594, .floatOrNegInf), (3590, .floatOrNegInf),
    (3588, .floatOrNegInf), (3584, .floatOrNegInf), (3582, .floatOrNegInf),
    (3578, .floatOrNegInf), (3576, .floatOrNegInf), (3572, .floatOrNegInf),
    (3570, .floatOrNegInf), (3566, .floatOrNegInf), (3564, .floatOrNegInf),
    (3560, .floatOrNegInf), (3558, .floatOrNegInf), (3554, .floatOrNegInf),
    (3552, .floatOrNegInf), (3548, .floatOrNegInf), (3546, .floatOrNegInf),
    (3542, .floatOrNegInf), (3540, .floatOrNegInf), (3536, .floatOrNegInf),
    (3534, .floatOrNegInf), (3530, .floatOrNegInf), (3528, .floatOrNegInf),
    (3523, .floatOrNegInf), (3522, .floatOrNegInf), (3518, .floatOrNegInf),
    (3516, .floatOrNegInf), (3512, .floatOrNegInf), (3510, .floatOrNegInf),
    (3506, .floatOrNegInf), (3504, .floatOrNegInf), (3500, .floatOrNegInf),
    (3498, .floatOrNegInf), (3494, .floatOrNegInf), (3492, .floatOrNegInf),
    (3488, .floatOrNegInf), (3486, .floatOrNegInf), (3482, .floatOrNegInf),
    (3480, .floatOrNegInf), (3476, .floatOrNegInf), (3474, .floatOrNegInf),
    (3470, .floatOrNegInf), (3468, .floatOrNegInf), (3464, .floatOrNegInf),
    (3462, .floatOrNegInf), (3458, .floatOrNegInf), (3456, .floatOrNegInf),
    (3452, .floatOrNegInf), (3450, .floatOrNegInf), (3446, .floatOrNegInf),
    (3444, .floatOrNegInf), (3440, .floatOrNegInf), (3438, .floatOrNegInf),
    (3434, .floatOrNegInf), (3432, .floatOrNegInf), (3427, .floatOrNegInf),
    (3426, .floatOrNegInf), (3422, .floatOrNegInf), (3420, .floatOrNegInf),
    (3416, .floatOrNegInf), (3414, .floatOrNegInf), (3410, .floatOrNegInf),
    (3408, .floatOrNegInf), (3404, .floatOrNegInf), (3402, .floatOrNegInf),
    (3398, .floatOrNegInf), (3396, .floatOrNegInf), (3392, .floatOrNegInf),
    (3390, .floatOrNegInf), (3386, .floatOrNegInf), (3384, .floatOrNegInf),
    (3380, .floatOrNegInf), (3378, .floatOrNegInf), (3374, .floatOrNegInf),
    (3372, .floatOrNegInf), (3368, .floatOrNegInf), (3366, .floatOrNegInf),
    (3362, .floatOrNegInf), (3360, .floatOrNegInf), (3356, .floatOrNegInf),
    (3354, .floatOrNegInf), (3350, .floatOrNegInf), (3348, .floatOrNegInf),
    (3344, .floatOrNegInf), (3342, .floatOrNegInf), (3338, .floatOrNegInf),
    (3336, .floatOrNegInf), (3331, .floatOrNegInf), (3330, .floatOrNegInf),
    (3326, .floatOrNegInf), (3324, .floatOrNegInf), (3320, .floatOrNegInf),
    (3318, .floatOrNegInf), (3314, .floatOrNegInf), (3312, .floatOrNegInf),
    (3308, .floatOrNegInf), (3306, .floatOrNegInf), (3302, .floatOrNegInf),
    (3300, .floatOrNegInf), (3296, .floatOrNegInf), (3294, .floatOrNegInf),
    (3290, .floatOrNegInf), (3288, .floatOrNegInf), (3284, .floatOrNegInf),
    (3282, .floatOrNegInf), (3278, .floatOrNegInf), (3276, .floatOrNegInf),
    (3272, .floatOrNegInf), (3270, .floatOrNegInf), (3266, .floatOrNegInf),
    (3264, .floatOrNegInf), (3260, .floatOrNegInf), (3258, .floatOrNegInf),
    (3254, .floatOrNegInf), (3252, .floatOrNegInf), (3248, .floatOrNegInf),
    (3246, .floatOrNegInf), (3242, .floatOrNegInf), (3240, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_91 : SX :=
  ([
    (7256, .floatOrNegInf), (3619, .floatOrNegInf), (3618, .floatOrNegInf),
    (3614, .floatOrNegInf), (3612, .floatOrNegInf), (3608, .floatOrNegInf),
    (3606, .floatOrNegInf), (3602, .floatOrNegInf), (3600, .floatOrNegInf),
    (3596, .floatOrNegInf), (3594, .floatOrNegInf), (3590, .floatOrNegInf),
    (3588, .floatOrNegInf), (3584, .floatOrNegInf), (3582, .floatOrNegInf),
    (3578, .floatOrNegInf), (3576, .floatOrNegInf), (3572, .floatOrNegInf),
    (3570, .floatOrNegInf), (3566, .floatOrNegInf), (3564, .floatOrNegInf),
    (3560, .floatOrNegInf), (3558, .floatOrNegInf), (3554, .floatOrNegInf),
    (3552, .floatOrNegInf), (3548, .floatOrNegInf), (3546, .floatOrNegInf),
    (3542, .floatOrNegInf), (3540, .floatOrNegInf), (3536, .floatOrNegInf),
    (3534, .floatOrNegInf), (3530, .floatOrNegInf), (3528, .floatOrNegInf),
    (3523, .floatOrNegInf), (3522, .floatOrNegInf), (3518, .floatOrNegInf),
    (3516, .floatOrNegInf), (3512, .floatOrNegInf), (3510, .floatOrNegInf),
    (3506, .floatOrNegInf), (3504, .floatOrNegInf), (3500, .floatOrNegInf),
    (3498, .floatOrNegInf), (3494, .floatOrNegInf), (3492, .floatOrNegInf),
    (3488, .floatOrNegInf), (3486, .floatOrNegInf), (3482, .floatOrNegInf),
    (3480, .floatOrNegInf), (3476, .floatOrNegInf), (3474, .floatOrNegInf),
    (3470, .floatOrNegInf), (3468, .floatOrNegInf), (3464, .floatOrNegInf),
    (3462, .floatOrNegInf), (3458, .floatOrNegInf), (3456, .floatOrNegInf),
    (3452, .floatOrNegInf), (3450, .floatOrNegInf), (3446, .floatOrNegInf),
    (3444, .floatOrNegInf), (3440, .floatOrNegInf), (3438, .floatOrNegInf),
    (3434, .floatOrNegInf), (3432, .floatOrNegInf), (3427, .floatOrNegInf),
    (3426, .floatOrNegInf), (3422, .floatOrNegInf), (3420, .floatOrNegInf),
    (3416, .floatOrNegInf), (3414, .floatOrNegInf), (3410, .floatOrNegInf),
    (3408, .floatOrNegInf), (3404, .floatOrNegInf), (3402, .floatOrNegInf),
    (3398, .floatOrNegInf), (3396, .floatOrNegInf), (3392, .floatOrNegInf),
    (3390, .floatOrNegInf), (3386, .floatOrNegInf), (3384, .floatOrNegInf),
    (3380, .floatOrNegInf), (3378, .floatOrNegInf), (3374, .floatOrNegInf),
    (3372, .floatOrNegInf), (3368, .floatOrNegInf), (3366, .floatOrNegInf),
    (3362, .floatOrNegInf), (3360, .floatOrNegInf), (3356, .floatOrNegInf),
    (3354, .floatOrNegInf), (3350, .floatOrNegInf), (3348, .floatOrNegInf),
    (3344, .floatOrNegInf), (3342, .floatOrNegInf), (3338, .floatOrNegInf),
    (3336, .floatOrNegInf), (3331, .floatOrNegInf), (3330, .floatOrNegInf),
    (3326, .floatOrNegInf), (3324, .floatOrNegInf), (3320, .floatOrNegInf),
    (3318, .floatOrNegInf), (3314, .floatOrNegInf), (3312, .floatOrNegInf),
    (3308, .floatOrNegInf), (3306, .floatOrNegInf), (3302, .floatOrNegInf),
    (3300, .floatOrNegInf), (3296, .floatOrNegInf), (3294, .floatOrNegInf),
    (3290, .floatOrNegInf), (3288, .floatOrNegInf), (3284, .floatOrNegInf),
    (3282, .floatOrNegInf), (3278, .floatOrNegInf), (3276, .floatOrNegInf),
    (3272, .floatOrNegInf), (3270, .floatOrNegInf), (3266, .floatOrNegInf),
    (3264, .floatOrNegInf), (3260, .floatOrNegInf), (3258, .floatOrNegInf),
    (3254, .floatOrNegInf), (3252, .floatOrNegInf), (3248, .floatOrNegInf),
    (3246, .floatOrNegInf), (3242, .floatOrNegInf), (3240, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (3685, .zf), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 3583. -/
@[expose] def aS3583_92 : SX :=
  ([
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 441,
    (1215, .bits 32)],
  [])
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
theorem caS3463_64 : chkA 3464 3481 (inS 3463) aS3463_64 = true := by
  decide +kernel
theorem caS3481_65 : chkA 3482 3498 (inS 3481) aS3481_65 = true := by
  decide +kernel
theorem caS3501_66 : chkA 3502 3506 (inS 3501) aS3501_66 = true := by
  decide +kernel
theorem caS3506_67 : chkA 3507 3511 (inS 3506) aS3506_67 = true := by
  decide +kernel
theorem caS3511_68 : chkA 3512 3516 (inS 3511) aS3511_68 = true := by
  decide +kernel
theorem caS3516_69 : chkA 3517 3521 (inS 3516) aS3516_69 = true := by
  decide +kernel
theorem caS3521_70 : chkA 3522 3526 (inS 3521) aS3521_70 = true := by
  decide +kernel
theorem caS3526_71 : chkA 3527 3531 (inS 3526) aS3526_71 = true := by
  decide +kernel
theorem caS3531_72 : chkA 3532 3536 (inS 3531) aS3531_72 = true := by
  decide +kernel
theorem caS3536_73 : chkA 3537 3541 (inS 3536) aS3536_73 = true := by
  decide +kernel
theorem caS3541_74 : chkA 3542 3546 (inS 3541) aS3541_74 = true := by
  decide +kernel
theorem caS3546_75 : chkA 3547 3551 (inS 3546) aS3546_75 = true := by
  decide +kernel
theorem caS3551_76 : chkA 3552 3556 (inS 3551) aS3551_76 = true := by
  decide +kernel
theorem caS3556_77 : chkA 3557 3561 (inS 3556) aS3556_77 = true := by
  decide +kernel
theorem caS3561_78 : chkA 3562 3566 (inS 3561) aS3561_78 = true := by
  decide +kernel
theorem caS3566_79 : chkA 3567 3571 (inS 3566) aS3566_79 = true := by
  decide +kernel
theorem caS3571_80 : chkA 3572 3576 (inS 3571) aS3571_80 = true := by
  decide +kernel
theorem caS3576_81 : chkA 3577 3581 (inS 3576) aS3576_81 = true := by
  decide +kernel
theorem caS3581_82 : chkA 3582 3583 (inS 3581) aS3581_82 = true := by
  decide +kernel
theorem caS3583_83 : chkA 3591 3691 (inS 3583) aS3583_83 = true := by
  decide +kernel
theorem caS3583_84 : chkA 3691 3791 (aS3583_83) aS3583_84 = true := by
  decide +kernel
theorem caS3583_85 : chkA 3791 3891 (aS3583_84) aS3583_85 = true := by
  decide +kernel
theorem caS3583_86 : chkA 3891 3991 (aS3583_85) aS3583_86 = true := by
  decide +kernel
theorem caS3583_87 : chkA 3991 4091 (aS3583_86) aS3583_87 = true := by
  decide +kernel
theorem caS3583_88 : chkA 4091 4191 (aS3583_87) aS3583_88 = true := by
  decide +kernel
theorem caS3583_89 : chkA 4191 4291 (aS3583_88) aS3583_89 = true := by
  decide +kernel
theorem caS3583_90 : chkA 4291 4391 (aS3583_89) aS3583_90 = true := by
  decide +kernel
theorem caS3583_91 : chkA 4391 4397 (aS3583_90) aS3583_91 = true := by
  decide +kernel
theorem caS3583_92 : chkA 3585 3590 (inS 3583) aS3583_92 = true := by
  decide +kernel
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem landN3463 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3464) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3463).1 u) (hX : XTyped p (inS 3463).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3464) (hi := 3481) (st := inS 3463) aS3463_64 caS3463_64
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3481) (by decide +kernel) (env := (aS3463_64).1)
    (xs := (aS3463_64).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3481 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3482) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3481).1 u) (hX : XTyped p (inS 3481).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3482) (hi := 3498) (st := inS 3481) aS3481_65 caS3481_65
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3498) (by decide +kernel) (env := (aS3481_65).1)
    (xs := (aS3481_65).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3498 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3499) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3498).1 u) (hX : XTyped p (inS 3498).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 3499) (pr := 9752) (tgt := 3501) (neg := false) (uni := true)
    (env := (inS 3498).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandX.stop (pc := 3501) (by decide +kernel) (env := (inS 3498).1)
      (xs := (inS 3498).2) (by decide +kernel) (by decide +kernel) p0 f0 (envTyped_regs' r0 ht)
        (xTyped_regs r0 hX))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 3500) (tgt := 3498) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 3498) (by decide +kernel) (env := (inS 3498).1)
      (xs := (inS 3498).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN3501 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3502) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3501).1 u) (hX : XTyped p (inS 3501).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3502) (hi := 3506) (st := inS 3501) aS3501_66 caS3501_66
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3506) (by decide +kernel) (env := (aS3501_66).1)
    (xs := (aS3501_66).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3506 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3507) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3506).1 u) (hX : XTyped p (inS 3506).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3507) (hi := 3511) (st := inS 3506) aS3506_67 caS3506_67
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3511) (by decide +kernel) (env := (aS3506_67).1)
    (xs := (aS3506_67).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3511 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3512) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3511).1 u) (hX : XTyped p (inS 3511).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3512) (hi := 3516) (st := inS 3511) aS3511_68 caS3511_68
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3516) (by decide +kernel) (env := (aS3511_68).1)
    (xs := (aS3511_68).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3516 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3517) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3516).1 u) (hX : XTyped p (inS 3516).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3517) (hi := 3521) (st := inS 3516) aS3516_69 caS3516_69
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3521) (by decide +kernel) (env := (aS3516_69).1)
    (xs := (aS3516_69).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3521 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3522) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3521).1 u) (hX : XTyped p (inS 3521).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3522) (hi := 3526) (st := inS 3521) aS3521_70 caS3521_70
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3526) (by decide +kernel) (env := (aS3521_70).1)
    (xs := (aS3521_70).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3526 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3527) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3526).1 u) (hX : XTyped p (inS 3526).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3527) (hi := 3531) (st := inS 3526) aS3526_71 caS3526_71
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3531) (by decide +kernel) (env := (aS3526_71).1)
    (xs := (aS3526_71).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3531 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3532) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3531).1 u) (hX : XTyped p (inS 3531).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3532) (hi := 3536) (st := inS 3531) aS3531_72 caS3531_72
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3536) (by decide +kernel) (env := (aS3531_72).1)
    (xs := (aS3531_72).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3536 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3537) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3536).1 u) (hX : XTyped p (inS 3536).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3537) (hi := 3541) (st := inS 3536) aS3536_73 caS3536_73
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3541) (by decide +kernel) (env := (aS3536_73).1)
    (xs := (aS3536_73).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3541 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3542) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3541).1 u) (hX : XTyped p (inS 3541).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3542) (hi := 3546) (st := inS 3541) aS3541_74 caS3541_74
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3546) (by decide +kernel) (env := (aS3541_74).1)
    (xs := (aS3541_74).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3546 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3547) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3546).1 u) (hX : XTyped p (inS 3546).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3547) (hi := 3551) (st := inS 3546) aS3546_75 caS3546_75
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3551) (by decide +kernel) (env := (aS3546_75).1)
    (xs := (aS3546_75).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3551 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3552) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3551).1 u) (hX : XTyped p (inS 3551).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3552) (hi := 3556) (st := inS 3551) aS3551_76 caS3551_76
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3556) (by decide +kernel) (env := (aS3551_76).1)
    (xs := (aS3551_76).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3556 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3557) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3556).1 u) (hX : XTyped p (inS 3556).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3557) (hi := 3561) (st := inS 3556) aS3556_77 caS3556_77
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3561) (by decide +kernel) (env := (aS3556_77).1)
    (xs := (aS3556_77).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3561 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3562) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3561).1 u) (hX : XTyped p (inS 3561).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3562) (hi := 3566) (st := inS 3561) aS3561_78 caS3561_78
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3566) (by decide +kernel) (env := (aS3561_78).1)
    (xs := (aS3561_78).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3566 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3567) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3566).1 u) (hX : XTyped p (inS 3566).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3567) (hi := 3571) (st := inS 3566) aS3566_79 caS3566_79
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3571) (by decide +kernel) (env := (aS3566_79).1)
    (xs := (aS3566_79).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3571 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3572) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3571).1 u) (hX : XTyped p (inS 3571).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3572) (hi := 3576) (st := inS 3571) aS3571_80 caS3571_80
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3576) (by decide +kernel) (env := (aS3571_80).1)
    (xs := (aS3571_80).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3576 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3577) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3576).1 u) (hX : XTyped p (inS 3576).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3577) (hi := 3581) (st := inS 3576) aS3576_81 caS3576_81
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3581) (by decide +kernel) (env := (aS3576_81).1)
    (xs := (aS3576_81).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3581 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3582) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3581).1 u) (hX : XTyped p (inS 3581).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3582) (hi := 3583) (st := inS 3581) aS3581_82 caS3581_82
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3583) (by decide +kernel) (env := (aS3581_82).1)
    (xs := (aS3581_82).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3583 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3584) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3583).1 u) (hX : XTyped p (inS 3583).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 3584) (pr := 482) (tgt := 3591) (neg := false) (uni := false)
    (env := (inS 3583).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 3591) (hi := 3691) (st := inS 3583) aS3583_83 caS3583_83
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandS.runA hp (lo := 3691) (hi := 3791) (st := aS3583_83) aS3583_84 caS3583_84
      p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
    LandS.runA hp (lo := 3791) (hi := 3891) (st := aS3583_84) aS3583_85 caS3583_85
      p2 f2 s2 a2 e2 x2 fun _ p3 f3 s3 a3 e3 x3 =>
    LandS.runA hp (lo := 3891) (hi := 3991) (st := aS3583_85) aS3583_86 caS3583_86
      p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
    LandS.runA hp (lo := 3991) (hi := 4091) (st := aS3583_86) aS3583_87 caS3583_87
      p4 f4 s4 a4 e4 x4 fun _ p5 f5 s5 a5 e5 x5 =>
    LandS.runA hp (lo := 4091) (hi := 4191) (st := aS3583_87) aS3583_88 caS3583_88
      p5 f5 s5 a5 e5 x5 fun _ p6 f6 s6 a6 e6 x6 =>
    LandS.runA hp (lo := 4191) (hi := 4291) (st := aS3583_88) aS3583_89 caS3583_89
      p6 f6 s6 a6 e6 x6 fun _ p7 f7 s7 a7 e7 x7 =>
    LandS.runA hp (lo := 4291) (hi := 4391) (st := aS3583_89) aS3583_90 caS3583_90
      p7 f7 s7 a7 e7 x7 fun _ p8 f8 s8 a8 e8 x8 =>
    LandS.runA hp (lo := 4391) (hi := 4397) (st := aS3583_90) aS3583_91 caS3583_91
      p8 f8 s8 a8 e8 x8 fun _ p9 f9 s9 a9 e9 x9 =>
    LandX.stop (pc := 4397) (by decide +kernel) (env := (aS3583_91).1)
      (xs := (aS3583_91).2) (by decide +kernel) (by decide +kernel) p9 f9 e9 x9)
    (fun _ q0 g0 w0 t0 b0 =>
    LandS.runA hp (lo := 3585) (hi := 3590) (st := inS 3583) aS3583_92 caS3583_92
      q0 g0 t0 b0 (envTyped_regs' w0 ht) (xTyped_regs w0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandX.stop (pc := 3590) (by decide +kernel) (env := (aS3583_92).1)
      (xs := (aS3583_92).2) (by decide +kernel) (by decide +kernel) p1 f1 e1 x1)
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

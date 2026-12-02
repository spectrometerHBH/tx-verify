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
/-- An anchored state of the crossing after site 5112. -/
@[expose] def aS5112_121 : SX :=
  ([
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (4037, .bits 32), (7249, .bits 32), (7249, .bits 32), prdS 632,
    (3977, .bits 32), (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5129. -/
@[expose] def aS5129_122 : SX :=
  ([
    (7383, .floatPair .f32), (7384, .floatPair .f32), (7385, .floatPair .f32),
    (7386, .floatPair .f32), (7387, .floatPair .f32), (7388, .floatPair .f32),
    (7389, .floatPair .f32), (7390, .floatPair .f32), (7391, .floatPair .f32),
    (7392, .floatPair .f32), (7393, .floatPair .f32), (7394, .floatPair .f32),
    (7395, .floatPair .f32), (7396, .floatPair .f32), (7397, .floatPair .f32),
    (7398, .floatPair .f32), (7367, .floatPair .f32), (7368, .floatPair .f32),
    (7369, .floatPair .f32), (7370, .floatPair .f32), (7371, .floatPair .f32),
    (7372, .floatPair .f32), (7373, .floatPair .f32), (7374, .floatPair .f32),
    (7375, .floatPair .f32), (7376, .floatPair .f32), (7377, .floatPair .f32),
    (7378, .floatPair .f32), (7379, .floatPair .f32), (7380, .floatPair .f32),
    (7381, .floatPair .f32), (7382, .floatPair .f32), (4037, .bits 32), (7249, .bits 32),
    (7249, .bits 32), prdS 632, (3977, .bits 32), (3976, .bits 32), prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5146. -/
@[expose] def aS5146_123 : SX :=
  ([
    (7399, .floatPair .f32), (7400, .floatPair .f32), (7401, .floatPair .f32),
    (7402, .floatPair .f32), (7403, .floatPair .f32), (7404, .floatPair .f32),
    (7405, .floatPair .f32), (7406, .floatPair .f32), (7407, .floatPair .f32),
    (7408, .floatPair .f32), (7409, .floatPair .f32), (7410, .floatPair .f32),
    (7411, .floatPair .f32), (7412, .floatPair .f32), (7413, .floatPair .f32),
    (7414, .floatPair .f32), (7383, .floatPair .f32), (7384, .floatPair .f32),
    (7385, .floatPair .f32), (7386, .floatPair .f32), (7387, .floatPair .f32),
    (7388, .floatPair .f32), (7389, .floatPair .f32), (7390, .floatPair .f32),
    (7391, .floatPair .f32), (7392, .floatPair .f32), (7393, .floatPair .f32),
    (7394, .floatPair .f32), (7395, .floatPair .f32), (7396, .floatPair .f32),
    (7397, .floatPair .f32), (7398, .floatPair .f32), (7367, .floatPair .f32),
    (7368, .floatPair .f32), (7369, .floatPair .f32), (7370, .floatPair .f32),
    (7371, .floatPair .f32), (7372, .floatPair .f32), (7373, .floatPair .f32),
    (7374, .floatPair .f32), (7375, .floatPair .f32), (7376, .floatPair .f32),
    (7377, .floatPair .f32), (7378, .floatPair .f32), (7379, .floatPair .f32),
    (7380, .floatPair .f32), (7381, .floatPair .f32), (7382, .floatPair .f32), (4037, .bits 32),
    (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32), (3976, .bits 32), prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5163. -/
@[expose] def aS5163_124 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32),
    (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5181. -/
@[expose] def aS5181_125 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5189. -/
@[expose] def aS5189_126 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5194. -/
@[expose] def aS5194_127 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5199. -/
@[expose] def aS5199_128 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5204. -/
@[expose] def aS5204_129 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5209. -/
@[expose] def aS5209_130 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5214. -/
@[expose] def aS5214_131 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5219. -/
@[expose] def aS5219_132 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5224. -/
@[expose] def aS5224_133 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5229. -/
@[expose] def aS5229_134 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5234. -/
@[expose] def aS5234_135 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5239. -/
@[expose] def aS5239_136 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5244. -/
@[expose] def aS5244_137 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5249. -/
@[expose] def aS5249_138 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5254. -/
@[expose] def aS5254_139 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5259. -/
@[expose] def aS5259_140 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5264. -/
@[expose] def aS5264_141 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5269. -/
@[expose] def aS5269_142 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, (7251, .floatOrNegInf),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5271. -/
@[expose] def aS5271_143 : SX :=
  ([
    (1062, .bits 32), (2535, .bits 32), (7415, .floatPair .f32), (7416, .floatPair .f32),
    (7417, .floatPair .f32), (7418, .floatPair .f32), (7419, .floatPair .f32),
    (7420, .floatPair .f32), (7421, .floatPair .f32), (7422, .floatPair .f32),
    (7423, .floatPair .f32), (7424, .floatPair .f32), (7425, .floatPair .f32),
    (7426, .floatPair .f32), (7427, .floatPair .f32), (7428, .floatPair .f32),
    (7429, .floatPair .f32), (7430, .floatPair .f32), (7399, .floatPair .f32),
    (7400, .floatPair .f32), (7401, .floatPair .f32), (7402, .floatPair .f32),
    (7403, .floatPair .f32), (7404, .floatPair .f32), (7405, .floatPair .f32),
    (7406, .floatPair .f32), (7407, .floatPair .f32), (7408, .floatPair .f32),
    (7409, .floatPair .f32), (7410, .floatPair .f32), (7411, .floatPair .f32),
    (7412, .floatPair .f32), (7413, .floatPair .f32), (7414, .floatPair .f32),
    (7392, .floatPair .f32), (7393, .floatPair .f32), (7394, .floatPair .f32),
    (7395, .floatPair .f32), (7396, .floatPair .f32), (7397, .floatPair .f32),
    (7398, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), (7251, .floatOrNegInf),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8365, .pni), (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni),
    (8353, .pni), (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni),
    (8341, .pni), (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni),
    (8329, .pni), (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni),
    (8317, .pni), (967, .half), (966, .half), (965, .half), (964, .half), (963, .half),
    (962, .half), (977, .half), (976, .half), (975, .half), (974, .half), (973, .half),
    (972, .half), (971, .half), (970, .half), (985, .half), (984, .half), (983, .half),
    (982, .half), (981, .half), (980, .half), (979, .half), (978, .half), (993, .half),
    (992, .half), (991, .half), (990, .half), (989, .half), (988, .half), (987, .half),
    (986, .half), (1001, .half), (1000, .half), (999, .half), (998, .half), (997, .half),
    (996, .half), (995, .half), (994, .half), (1009, .half), (1008, .half), (1007, .half),
    (1006, .half), (1005, .half), (1004, .half), (1003, .half), (1002, .half), (1017, .half),
    (1016, .half), (1015, .half), (1014, .half), (1013, .half), (1012, .half), (1011, .half),
    (1010, .half), (1025, .half), (1024, .half), (1023, .half), (1022, .half), (1021, .half),
    (1020, .half), (1019, .half), (1018, .half), (1033, .half), (1032, .half), (1031, .half),
    (1030, .half), (1029, .half), (1028, .half), (1027, .half), (1026, .half), (1041, .half),
    (1040, .half), (1039, .half), (1038, .half), (1037, .half), (1036, .half), (1035, .half),
    (1034, .half), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5271. -/
@[expose] def aS5271_144 : SX :=
  ([
    (1062, .bits 32), (2535, .bits 32), (7417, .floatPair .f32), (7418, .floatPair .f32),
    (7419, .floatPair .f32), (7420, .floatPair .f32), (7421, .floatPair .f32),
    (7422, .floatPair .f32), (7423, .floatPair .f32), (7424, .floatPair .f32),
    (7425, .floatPair .f32), (7426, .floatPair .f32), (7427, .floatPair .f32),
    (7428, .floatPair .f32), (7429, .floatPair .f32), (7430, .floatPair .f32), (7249, .bits 32),
    (7249, .bits 32), (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8415, .pni), (8413, .pni), (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni),
    (8403, .pni), (8401, .pni), (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni),
    (8391, .pni), (8389, .pni), (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni),
    (8379, .pni), (8377, .pni), (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni),
    (8367, .pni), (8365, .pni), (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni),
    (8355, .pni), (8353, .pni), (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni),
    (8343, .pni), (8341, .pni), (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni),
    (8331, .pni), (8329, .pni), (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni),
    (8319, .pni), (8317, .pni), (1013, .half), (1012, .half), (1011, .half), (1010, .half),
    (1025, .half), (1024, .half), (1023, .half), (1022, .half), (1021, .half), (1020, .half),
    (1019, .half), (1018, .half), (1033, .half), (1032, .half), (1031, .half), (1030, .half),
    (1029, .half), (1028, .half), (1027, .half), (1026, .half), (1041, .half), (1040, .half),
    (1039, .half), (1038, .half), (1037, .half), (1036, .half), (1035, .half), (1034, .half),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5271. -/
@[expose] def aS5271_145 : SX :=
  ([
    (4430, .floatOrNegInf), (4431, .floatOrNegInf), (4429, .floatOrNegInf),
    (4426, .floatOrNegInf), (4423, .floatOrNegInf), (4420, .floatOrNegInf), prdS 634,
    (1062, .bits 32), (2535, .bits 32), (7249, .bits 32), (7249, .bits 32),
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni), (8435, .pni), (8433, .pni),
    (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni), (8423, .pni), (8421, .pni),
    (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni), (8411, .pni), (8409, .pni),
    (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni), (8399, .pni), (8397, .pni),
    (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni), (8387, .pni), (8385, .pni),
    (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni), (8375, .pni), (8373, .pni),
    (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni), (8363, .pni), (8361, .pni),
    (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni), (8351, .pni), (8349, .pni),
    (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni), (8339, .pni), (8337, .pni),
    (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni), (8327, .pni), (8325, .pni),
    (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5271. -/
@[expose] def aS5271_146 : SX :=
  ([
    (4568, .bits 32), (4566, .bits 32), prdS 637, (7256, .floatOrNegInf), prdS 634,
    (2535, .bits 32), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (4565, .zf), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni),
    (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni),
    (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni),
    (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni),
    (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni),
    (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni),
    (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni),
    (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni),
    (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni),
    (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni),
    (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5271. -/
@[expose] def aS5271_147 : SX :=
  ([
    prdS 637, (7256, .floatOrNegInf), prdS 634, (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (4565, .zf), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni),
    (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni),
    (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni),
    (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni),
    (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni),
    (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni),
    (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni),
    (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni),
    (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni),
    (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni),
    (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5271. -/
@[expose] def aS5271_148 : SX :=
  ([
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), (7251, .floatOrNegInf),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5278. -/
@[expose] def aS5278_149 : SX :=
  ([
    (1062, .bits 32), (2535, .bits 32), (7415, .floatPair .f32), (7416, .floatPair .f32),
    (7417, .floatPair .f32), (7418, .floatPair .f32), (7419, .floatPair .f32),
    (7420, .floatPair .f32), (7421, .floatPair .f32), (7422, .floatPair .f32),
    (7423, .floatPair .f32), (7424, .floatPair .f32), (7425, .floatPair .f32),
    (7426, .floatPair .f32), (7427, .floatPair .f32), (7428, .floatPair .f32),
    (7429, .floatPair .f32), (7430, .floatPair .f32), (7399, .floatPair .f32),
    (7400, .floatPair .f32), (7401, .floatPair .f32), (7402, .floatPair .f32),
    (7403, .floatPair .f32), (7404, .floatPair .f32), (7405, .floatPair .f32),
    (7406, .floatPair .f32), (7407, .floatPair .f32), (7408, .floatPair .f32),
    (7409, .floatPair .f32), (7410, .floatPair .f32), (7411, .floatPair .f32),
    (7412, .floatPair .f32), (7413, .floatPair .f32), (7414, .floatPair .f32),
    (7392, .floatPair .f32), (7393, .floatPair .f32), (7394, .floatPair .f32),
    (7395, .floatPair .f32), (7396, .floatPair .f32), (7397, .floatPair .f32),
    (7398, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), (7251, .floatOrNegInf),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8365, .pni), (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni),
    (8353, .pni), (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni),
    (8341, .pni), (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni),
    (8329, .pni), (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni),
    (8317, .pni), (967, .half), (966, .half), (965, .half), (964, .half), (963, .half),
    (962, .half), (977, .half), (976, .half), (975, .half), (974, .half), (973, .half),
    (972, .half), (971, .half), (970, .half), (985, .half), (984, .half), (983, .half),
    (982, .half), (981, .half), (980, .half), (979, .half), (978, .half), (993, .half),
    (992, .half), (991, .half), (990, .half), (989, .half), (988, .half), (987, .half),
    (986, .half), (1001, .half), (1000, .half), (999, .half), (998, .half), (997, .half),
    (996, .half), (995, .half), (994, .half), (1009, .half), (1008, .half), (1007, .half),
    (1006, .half), (1005, .half), (1004, .half), (1003, .half), (1002, .half), (1017, .half),
    (1016, .half), (1015, .half), (1014, .half), (1013, .half), (1012, .half), (1011, .half),
    (1010, .half), (1025, .half), (1024, .half), (1023, .half), (1022, .half), (1021, .half),
    (1020, .half), (1019, .half), (1018, .half), (1033, .half), (1032, .half), (1031, .half),
    (1030, .half), (1029, .half), (1028, .half), (1027, .half), (1026, .half), (1041, .half),
    (1040, .half), (1039, .half), (1038, .half), (1037, .half), (1036, .half), (1035, .half),
    (1034, .half), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5278. -/
@[expose] def aS5278_150 : SX :=
  ([
    (1062, .bits 32), (2535, .bits 32), (7417, .floatPair .f32), (7418, .floatPair .f32),
    (7419, .floatPair .f32), (7420, .floatPair .f32), (7421, .floatPair .f32),
    (7422, .floatPair .f32), (7423, .floatPair .f32), (7424, .floatPair .f32),
    (7425, .floatPair .f32), (7426, .floatPair .f32), (7427, .floatPair .f32),
    (7428, .floatPair .f32), (7429, .floatPair .f32), (7430, .floatPair .f32), (7249, .bits 32),
    (7249, .bits 32), (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8415, .pni), (8413, .pni), (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni),
    (8403, .pni), (8401, .pni), (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni),
    (8391, .pni), (8389, .pni), (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni),
    (8379, .pni), (8377, .pni), (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni),
    (8367, .pni), (8365, .pni), (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni),
    (8355, .pni), (8353, .pni), (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni),
    (8343, .pni), (8341, .pni), (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni),
    (8331, .pni), (8329, .pni), (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni),
    (8319, .pni), (8317, .pni), (1013, .half), (1012, .half), (1011, .half), (1010, .half),
    (1025, .half), (1024, .half), (1023, .half), (1022, .half), (1021, .half), (1020, .half),
    (1019, .half), (1018, .half), (1033, .half), (1032, .half), (1031, .half), (1030, .half),
    (1029, .half), (1028, .half), (1027, .half), (1026, .half), (1041, .half), (1040, .half),
    (1039, .half), (1038, .half), (1037, .half), (1036, .half), (1035, .half), (1034, .half),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5278. -/
@[expose] def aS5278_151 : SX :=
  ([
    (4430, .floatOrNegInf), (4431, .floatOrNegInf), (4429, .floatOrNegInf),
    (4426, .floatOrNegInf), (4423, .floatOrNegInf), (4420, .floatOrNegInf), prdS 634,
    (1062, .bits 32), (2535, .bits 32), (7249, .bits 32), (7249, .bits 32),
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni), (8435, .pni), (8433, .pni),
    (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni), (8423, .pni), (8421, .pni),
    (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni), (8411, .pni), (8409, .pni),
    (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni), (8399, .pni), (8397, .pni),
    (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni), (8387, .pni), (8385, .pni),
    (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni), (8375, .pni), (8373, .pni),
    (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni), (8363, .pni), (8361, .pni),
    (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni), (8351, .pni), (8349, .pni),
    (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni), (8339, .pni), (8337, .pni),
    (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni), (8327, .pni), (8325, .pni),
    (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5278. -/
@[expose] def aS5278_152 : SX :=
  ([
    (4568, .bits 32), (4566, .bits 32), prdS 637, (7256, .floatOrNegInf), prdS 634,
    (2535, .bits 32), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (4565, .zf), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni),
    (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni),
    (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni),
    (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni),
    (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni),
    (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni),
    (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni),
    (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni),
    (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni),
    (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni),
    (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5278. -/
@[expose] def aS5278_153 : SX :=
  ([
    prdS 637, (7256, .floatOrNegInf), prdS 634, (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (4565, .zf), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni),
    (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni),
    (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni),
    (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni),
    (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni),
    (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni),
    (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni),
    (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni),
    (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni),
    (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni),
    (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_154 : SX :=
  ([
    (1457, .floatOrNegInf), (1458, .floatOrNegInf), (1455, .floatOrNegInf),
    (1456, .floatOrNegInf), (1453, .floatOrNegInf), (1454, .floatOrNegInf),
    (1451, .floatOrNegInf), (1452, .floatOrNegInf), (1449, .floatOrNegInf),
    (1450, .floatOrNegInf), (1447, .floatOrNegInf), (1448, .floatOrNegInf),
    (1445, .floatOrNegInf), (1446, .floatOrNegInf), (1443, .floatOrNegInf),
    (1444, .floatOrNegInf), (1441, .floatOrNegInf), (1442, .floatOrNegInf),
    (1439, .floatOrNegInf), (1440, .floatOrNegInf), (1437, .floatOrNegInf),
    (1438, .floatOrNegInf), (1435, .floatOrNegInf), (1436, .floatOrNegInf),
    (1433, .floatOrNegInf), (1434, .floatOrNegInf), (1431, .floatOrNegInf),
    (1432, .floatOrNegInf), (1429, .floatOrNegInf), (1430, .floatOrNegInf),
    (1427, .floatOrNegInf), (1428, .floatOrNegInf), (1425, .floatOrNegInf),
    (1426, .floatOrNegInf), (1423, .floatOrNegInf), (1424, .floatOrNegInf),
    (1421, .floatOrNegInf), (1422, .floatOrNegInf), (1419, .floatOrNegInf),
    (1420, .floatOrNegInf), (1417, .floatOrNegInf), (1418, .floatOrNegInf),
    (1415, .floatOrNegInf), (1416, .floatOrNegInf), (1413, .floatOrNegInf),
    (1414, .floatOrNegInf), (1411, .floatOrNegInf), (1412, .floatOrNegInf),
    (1409, .floatOrNegInf), (1410, .floatOrNegInf), (1407, .floatOrNegInf),
    (1408, .floatOrNegInf), (1405, .floatOrNegInf), (1406, .floatOrNegInf),
    (1403, .floatOrNegInf), (1404, .floatOrNegInf), (1401, .floatOrNegInf),
    (1402, .floatOrNegInf), (1399, .floatOrNegInf), (1400, .floatOrNegInf),
    (1397, .floatOrNegInf), (1398, .floatOrNegInf), (1395, .floatOrNegInf),
    (1396, .floatOrNegInf), (1393, .floatOrNegInf), (1394, .floatOrNegInf),
    (1391, .floatOrNegInf), (1392, .floatOrNegInf), (1389, .floatOrNegInf),
    (1390, .floatOrNegInf), (1387, .floatOrNegInf), (1388, .floatOrNegInf),
    (1385, .floatOrNegInf), (1386, .floatOrNegInf), (1383, .floatOrNegInf),
    (1384, .floatOrNegInf), (1381, .floatOrNegInf), (1382, .floatOrNegInf),
    (1379, .floatOrNegInf), (1380, .floatOrNegInf), (1377, .floatOrNegInf),
    (1378, .floatOrNegInf), (1375, .floatOrNegInf), (1376, .floatOrNegInf),
    (1373, .floatOrNegInf), (1374, .floatOrNegInf), (1371, .floatOrNegInf),
    (1372, .floatOrNegInf), (1369, .floatOrNegInf), (1370, .floatOrNegInf),
    (1367, .floatOrNegInf), (1368, .floatOrNegInf), (1365, .floatOrNegInf),
    (1366, .floatOrNegInf), (1363, .floatOrNegInf), (1364, .floatOrNegInf),
    (8444, .floatPair .f32), prdS 637, (7256, .floatOrNegInf), prdS 634, (7249, .bits 32),
    (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32),
    (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8494, .pni), (8445, .k 1), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni),
    (8437, .pni), (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni),
    (8425, .pni), (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_155 : SX :=
  ([
    (1489, .floatOrNegInf), (1490, .floatOrNegInf), (1487, .floatOrNegInf),
    (1488, .floatOrNegInf), (1485, .floatOrNegInf), (1486, .floatOrNegInf),
    (1483, .floatOrNegInf), (1484, .floatOrNegInf), (1481, .floatOrNegInf),
    (1482, .floatOrNegInf), (1479, .floatOrNegInf), (1480, .floatOrNegInf),
    (1477, .floatOrNegInf), (1478, .floatOrNegInf), (1475, .floatOrNegInf),
    (1476, .floatOrNegInf), (1473, .floatOrNegInf), (1474, .floatOrNegInf),
    (1471, .floatOrNegInf), (1472, .floatOrNegInf), (1469, .floatOrNegInf),
    (1470, .floatOrNegInf), (1467, .floatOrNegInf), (1468, .floatOrNegInf),
    (1465, .floatOrNegInf), (1466, .floatOrNegInf), (1463, .floatOrNegInf),
    (1464, .floatOrNegInf), (1461, .floatOrNegInf), (1462, .floatOrNegInf),
    (1459, .floatOrNegInf), (1460, .floatOrNegInf), (1457, .floatOrNegInf),
    (1458, .floatOrNegInf), (1455, .floatOrNegInf), (1456, .floatOrNegInf),
    (1453, .floatOrNegInf), (1454, .floatOrNegInf), (1451, .floatOrNegInf),
    (1452, .floatOrNegInf), (1449, .floatOrNegInf), (1450, .floatOrNegInf),
    (1447, .floatOrNegInf), (1448, .floatOrNegInf), (1445, .floatOrNegInf),
    (1446, .floatOrNegInf), (1443, .floatOrNegInf), (1444, .floatOrNegInf),
    (1441, .floatOrNegInf), (1442, .floatOrNegInf), (1439, .floatOrNegInf),
    (1440, .floatOrNegInf), (1437, .floatOrNegInf), (1438, .floatOrNegInf),
    (1435, .floatOrNegInf), (1436, .floatOrNegInf), (1433, .floatOrNegInf),
    (1434, .floatOrNegInf), (1431, .floatOrNegInf), (1432, .floatOrNegInf),
    (1429, .floatOrNegInf), (1430, .floatOrNegInf), (1427, .floatOrNegInf),
    (1428, .floatOrNegInf), (1425, .floatOrNegInf), (1426, .floatOrNegInf),
    (1423, .floatOrNegInf), (1424, .floatOrNegInf), (1421, .floatOrNegInf),
    (1422, .floatOrNegInf), (1419, .floatOrNegInf), (1420, .floatOrNegInf),
    (1417, .floatOrNegInf), (1418, .floatOrNegInf), (1415, .floatOrNegInf),
    (1416, .floatOrNegInf), (1413, .floatOrNegInf), (1414, .floatOrNegInf),
    (1411, .floatOrNegInf), (1412, .floatOrNegInf), (1409, .floatOrNegInf),
    (1410, .floatOrNegInf), (1407, .floatOrNegInf), (1408, .floatOrNegInf),
    (1405, .floatOrNegInf), (1406, .floatOrNegInf), (1403, .floatOrNegInf),
    (1404, .floatOrNegInf), (1401, .floatOrNegInf), (1402, .floatOrNegInf),
    (1399, .floatOrNegInf), (1400, .floatOrNegInf), (1397, .floatOrNegInf),
    (1398, .floatOrNegInf), (1395, .floatOrNegInf), (1396, .floatOrNegInf),
    (1393, .floatOrNegInf), (1394, .floatOrNegInf), (1391, .floatOrNegInf),
    (1392, .floatOrNegInf), (1389, .floatOrNegInf), (1390, .floatOrNegInf),
    (1387, .floatOrNegInf), (1388, .floatOrNegInf), (1385, .floatOrNegInf),
    (1386, .floatOrNegInf), (1383, .floatOrNegInf), (1384, .floatOrNegInf),
    (1381, .floatOrNegInf), (1382, .floatOrNegInf), (1379, .floatOrNegInf),
    (1380, .floatOrNegInf), (1377, .floatOrNegInf), (1378, .floatOrNegInf),
    (1375, .floatOrNegInf), (1376, .floatOrNegInf), (1373, .floatOrNegInf),
    (1374, .floatOrNegInf), (1371, .floatOrNegInf), (1372, .floatOrNegInf),
    (1369, .floatOrNegInf), (1370, .floatOrNegInf), (1367, .floatOrNegInf),
    (1368, .floatOrNegInf), (1365, .floatOrNegInf), (1366, .floatOrNegInf),
    (1363, .floatOrNegInf), (1364, .floatOrNegInf), prdS 637, (7256, .floatOrNegInf), prdS 634,
    (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_156 : SX :=
  ([
    (4668, .float .f32), (4671, .float .f32), (9594, .floatPair .f32), (9593, .floatPair .f32),
    (9592, .floatPair .f32), (9591, .floatPair .f32), (9590, .floatPair .f32),
    (9589, .floatPair .f32), (9573, .floatPair .f32), (9574, .floatPair .f32),
    (9575, .floatPair .f32), (9576, .floatPair .f32), (9577, .floatPair .f32),
    (9578, .floatPair .f32), (9579, .floatPair .f32), (9580, .floatPair .f32),
    (9581, .floatPair .f32), (9582, .floatPair .f32), (9583, .floatPair .f32),
    (9584, .floatPair .f32), (9585, .floatPair .f32), (9586, .floatPair .f32),
    (9587, .floatPair .f32), (9588, .floatPair .f32), (1457, .floatOrNegInf),
    (1458, .floatOrNegInf), (1455, .floatOrNegInf), (1456, .floatOrNegInf),
    (1453, .floatOrNegInf), (1454, .floatOrNegInf), (1451, .floatOrNegInf),
    (1452, .floatOrNegInf), (1449, .floatOrNegInf), (1450, .floatOrNegInf),
    (1447, .floatOrNegInf), (1448, .floatOrNegInf), (1445, .floatOrNegInf),
    (1446, .floatOrNegInf), (1443, .floatOrNegInf), (1444, .floatOrNegInf),
    (1441, .floatOrNegInf), (1442, .floatOrNegInf), (1439, .floatOrNegInf),
    (1440, .floatOrNegInf), (1437, .floatOrNegInf), (1438, .floatOrNegInf),
    (1435, .floatOrNegInf), (1436, .floatOrNegInf), (1433, .floatOrNegInf),
    (1434, .floatOrNegInf), (1431, .floatOrNegInf), (1432, .floatOrNegInf),
    (1429, .floatOrNegInf), (1430, .floatOrNegInf), (1427, .floatOrNegInf),
    (1428, .floatOrNegInf), (1425, .floatOrNegInf), (1426, .floatOrNegInf),
    (1423, .floatOrNegInf), (1424, .floatOrNegInf), (1421, .floatOrNegInf),
    (1422, .floatOrNegInf), (1419, .floatOrNegInf), (1420, .floatOrNegInf),
    (1417, .floatOrNegInf), (1418, .floatOrNegInf), (1415, .floatOrNegInf),
    (1416, .floatOrNegInf), (1413, .floatOrNegInf), (1414, .floatOrNegInf),
    (1411, .floatOrNegInf), (1412, .floatOrNegInf), (1409, .floatOrNegInf),
    (1410, .floatOrNegInf), prdS 637, (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8511, .k 11), (8515, .k 13), (8516, .k 15), (8518, .k 17), (8520, .k 19), (9557, .pni),
    (9558, .pni), (9559, .pni), (9560, .pni), (9561, .pni), (9562, .pni), (9563, .pni),
    (9564, .pni), (9565, .pni), (9566, .pni), (9567, .pni), (9568, .pni), (9569, .pni),
    (9570, .pni), (9571, .pni), (9572, .pni), (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_157 : SX :=
  ([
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
    (9588, .floatPair .f32), (1457, .floatOrNegInf), (1458, .floatOrNegInf),
    (1455, .floatOrNegInf), (1456, .floatOrNegInf), (1453, .floatOrNegInf),
    (1454, .floatOrNegInf), (1451, .floatOrNegInf), (1452, .floatOrNegInf),
    (1449, .floatOrNegInf), (1450, .floatOrNegInf), (1447, .floatOrNegInf),
    (1448, .floatOrNegInf), (1445, .floatOrNegInf), (1446, .floatOrNegInf),
    (1443, .floatOrNegInf), (1444, .floatOrNegInf), (1441, .floatOrNegInf),
    (1442, .floatOrNegInf), (1439, .floatOrNegInf), (1440, .floatOrNegInf),
    (1437, .floatOrNegInf), (1438, .floatOrNegInf), prdS 637, (7256, .floatOrNegInf),
    (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (8511, .k 11), (8515, .k 13), (8516, .k 15), (8518, .k 17), (8520, .k 19), (9557, .pni),
    (9558, .pni), (9559, .pni), (9560, .pni), (9561, .pni), (9562, .pni), (9563, .pni),
    (9564, .pni), (9565, .pni), (9566, .pni), (9567, .pni), (9568, .pni), (9569, .pni),
    (9570, .pni), (9571, .pni), (9572, .pni), (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_158 : SX :=
  ([
    (4710, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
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
    (1458, .floatOrNegInf), prdS 637, (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (9557, .pni), (9558, .pni), (9559, .pni), (9560, .pni), (9561, .pni), (9562, .pni),
    (9563, .pni), (9564, .pni), (9565, .pni), (9566, .pni), (9567, .pni), (9568, .pni),
    (9569, .pni), (9570, .pni), (9571, .pni), (9572, .pni), (1362, .f1), (7896, .k 3), (7132,
      .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_159 : SX :=
  ([
    (4926, .float .f32), (4925, .float .f32), (4924, .floatPair .bf16), (8581, .floatDataPair),
    (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair),
    (8577, .floatDataPair), (8576, .floatDataPair), (8575, .floatDataPair),
    (8574, .floatDataPair), (8573, .floatDataPair), (8572, .floatDataPair),
    (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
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
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637,
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_160 : SX :=
  ([
    (5046, .float .f32), (5045, .float .f32), (5044, .floatPair .bf16), (8601, .floatDataPair),
    (8600, .floatDataPair), (8599, .floatDataPair), (8598, .floatDataPair),
    (8597, .floatDataPair), (8596, .floatDataPair), (8595, .floatDataPair),
    (8594, .floatDataPair), (8593, .floatDataPair), (8592, .floatDataPair),
    (8591, .floatDataPair), (8590, .floatDataPair), (8589, .floatDataPair),
    (8588, .floatDataPair), (8587, .floatDataPair), (8586, .floatDataPair),
    (8585, .floatDataPair), (8584, .floatDataPair), (8583, .floatDataPair),
    (8582, .floatDataPair), (8581, .floatDataPair), (8580, .floatDataPair),
    (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair),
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
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_161 : SX :=
  ([
    (5063, .floatData .f32), (5062, .floatData .f32), (5061, .floatData .f32),
    (5060, .floatData .f32), (5059, .floatData .f32), (5058, .floatData .f32),
    (5057, .floatData .f32), (5056, .floatData .f32), (5055, .floatData .f32),
    (5054, .floatData .f32), (5053, .floatData .f32), (5052, .floatData .f32),
    (5051, .floatData .f32), (5050, .floatData .f32), (5049, .floatData .f32),
    (5048, .floatData .f32), (8594, .floatDataPair), (8593, .floatDataPair),
    (8592, .floatDataPair), (8591, .floatDataPair), (8590, .floatDataPair),
    (8589, .floatDataPair), (8588, .floatDataPair), (8587, .floatDataPair),
    (8586, .floatDataPair), (8585, .floatDataPair), (8584, .floatDataPair),
    (8583, .floatDataPair), (8582, .floatDataPair), (8581, .floatDataPair),
    (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair),
    (8577, .floatDataPair), (8576, .floatDataPair), (8575, .floatDataPair),
    (8574, .floatDataPair), (8573, .floatDataPair), (8572, .floatDataPair),
    (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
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
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637,
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_162 : SX :=
  ([
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), (1457, .floatOrNegInf), (1458, .floatOrNegInf),
    (1455, .floatOrNegInf), (1456, .floatOrNegInf), (1453, .floatOrNegInf),
    (1454, .floatOrNegInf), (1451, .floatOrNegInf), (1452, .floatOrNegInf),
    (1449, .floatOrNegInf), (1450, .floatOrNegInf), (1447, .floatOrNegInf),
    (1448, .floatOrNegInf), (1445, .floatOrNegInf), (1446, .floatOrNegInf),
    (1443, .floatOrNegInf), (1444, .floatOrNegInf), (1441, .floatOrNegInf),
    (1442, .floatOrNegInf), (1439, .floatOrNegInf), (1440, .floatOrNegInf),
    (1437, .floatOrNegInf), (1438, .floatOrNegInf), (1435, .floatOrNegInf),
    (1436, .floatOrNegInf), (1433, .floatOrNegInf), (1434, .floatOrNegInf),
    (1431, .floatOrNegInf), (1432, .floatOrNegInf), (1429, .floatOrNegInf),
    (1430, .floatOrNegInf), (1427, .floatOrNegInf), (1428, .floatOrNegInf),
    (1425, .floatOrNegInf), (1426, .floatOrNegInf), (1423, .floatOrNegInf),
    (1424, .floatOrNegInf), (1421, .floatOrNegInf), (1422, .floatOrNegInf),
    (1419, .floatOrNegInf), (1420, .floatOrNegInf), prdS 637, (7256, .floatOrNegInf),
    (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (9557, .pni), (9558, .pni), (9559, .pni), (9560, .pni), (9561, .pni), (9562, .pni),
    (9563, .pni), (9564, .pni), (9565, .pni), (9566, .pni), (9567, .pni), (9568, .pni),
    (9569, .pni), (9570, .pni), (9571, .pni), (9572, .pni), (1362, .f1), (7896, .k 3), (7132,
      .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_163 : SX :=
  ([
    (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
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
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637,
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (9556, .pfn), (9557, .pni), (9558, .pni), (9559, .pni), (9560, .pni), (9561, .pni),
    (9562, .pni), (9563, .pni), (9564, .pni), (9565, .pni), (9566, .pni), (9567, .pni),
    (9568, .pni), (9569, .pni), (9570, .pni), (9571, .pni), (9572, .pni), (1362, .f1),
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_164 : SX :=
  ([
    (4927, .floatPair .bf16), (4924, .floatPair .bf16), (8581, .floatDataPair),
    (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair),
    (8577, .floatDataPair), (8576, .floatDataPair), (8575, .floatDataPair),
    (8574, .floatDataPair), (8573, .floatDataPair), (8572, .floatDataPair),
    (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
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
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637,
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_165 : SX :=
  ([
    (5047, .floatPair .bf16), (5044, .floatPair .bf16), (8601, .floatDataPair),
    (8600, .floatDataPair), (8599, .floatDataPair), (8598, .floatDataPair),
    (8597, .floatDataPair), (8596, .floatDataPair), (8595, .floatDataPair),
    (8594, .floatDataPair), (8593, .floatDataPair), (8592, .floatDataPair),
    (8591, .floatDataPair), (8590, .floatDataPair), (8589, .floatDataPair),
    (8588, .floatDataPair), (8587, .floatDataPair), (8586, .floatDataPair),
    (8585, .floatDataPair), (8584, .floatDataPair), (8583, .floatDataPair),
    (8582, .floatDataPair), (8581, .floatDataPair), (8580, .floatDataPair),
    (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair),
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
/-- An anchored state of the crossing after site 5683. -/
@[expose] def aS5683_166 : SX :=
  ([
    (5063, .floatData .f32), (5062, .floatData .f32), (5061, .floatData .f32),
    (5060, .floatData .f32), (5059, .floatData .f32), (5058, .floatData .f32),
    (5057, .floatData .f32), (5056, .floatData .f32), (5055, .floatData .f32),
    (5054, .floatData .f32), (5053, .floatData .f32), (5052, .floatData .f32),
    (5051, .floatData .f32), (5050, .floatData .f32), (5049, .floatData .f32),
    (5048, .floatData .f32), (8594, .floatDataPair), (8593, .floatDataPair),
    (8592, .floatDataPair), (8591, .floatDataPair), (8590, .floatDataPair),
    (8589, .floatDataPair), (8588, .floatDataPair), (8587, .floatDataPair),
    (8586, .floatDataPair), (8585, .floatDataPair), (8584, .floatDataPair),
    (8583, .floatDataPair), (8582, .floatDataPair), (8581, .floatDataPair),
    (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair),
    (8577, .floatDataPair), (8576, .floatDataPair), (8575, .floatDataPair),
    (8574, .floatDataPair), (8573, .floatDataPair), (8572, .floatDataPair),
    (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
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
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637,
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (1362, .f1), (7896, .k 3), (7132, .k 0)])
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
theorem caS5112_121 : chkA 5113 5129 (inS 5112) aS5112_121 = true := by
  decide +kernel
theorem caS5129_122 : chkA 5130 5146 (inS 5129) aS5129_122 = true := by
  decide +kernel
theorem caS5146_123 : chkA 5147 5163 (inS 5146) aS5146_123 = true := by
  decide +kernel
theorem caS5163_124 : chkA 5164 5181 (inS 5163) aS5163_124 = true := by
  decide +kernel
theorem caS5181_125 : chkA 5184 5189 (inS 5181) aS5181_125 = true := by
  decide +kernel
theorem caS5189_126 : chkA 5190 5194 (inS 5189) aS5189_126 = true := by
  decide +kernel
theorem caS5194_127 : chkA 5195 5199 (inS 5194) aS5194_127 = true := by
  decide +kernel
theorem caS5199_128 : chkA 5200 5204 (inS 5199) aS5199_128 = true := by
  decide +kernel
theorem caS5204_129 : chkA 5205 5209 (inS 5204) aS5204_129 = true := by
  decide +kernel
theorem caS5209_130 : chkA 5210 5214 (inS 5209) aS5209_130 = true := by
  decide +kernel
theorem caS5214_131 : chkA 5215 5219 (inS 5214) aS5214_131 = true := by
  decide +kernel
theorem caS5219_132 : chkA 5220 5224 (inS 5219) aS5219_132 = true := by
  decide +kernel
theorem caS5224_133 : chkA 5225 5229 (inS 5224) aS5224_133 = true := by
  decide +kernel
theorem caS5229_134 : chkA 5230 5234 (inS 5229) aS5229_134 = true := by
  decide +kernel
theorem caS5234_135 : chkA 5235 5239 (inS 5234) aS5234_135 = true := by
  decide +kernel
theorem caS5239_136 : chkA 5240 5244 (inS 5239) aS5239_136 = true := by
  decide +kernel
theorem caS5244_137 : chkA 5245 5249 (inS 5244) aS5244_137 = true := by
  decide +kernel
theorem caS5249_138 : chkA 5250 5254 (inS 5249) aS5249_138 = true := by
  decide +kernel
theorem caS5254_139 : chkA 5255 5259 (inS 5254) aS5254_139 = true := by
  decide +kernel
theorem caS5259_140 : chkA 5260 5264 (inS 5259) aS5259_140 = true := by
  decide +kernel
theorem caS5264_141 : chkA 5265 5269 (inS 5264) aS5264_141 = true := by
  decide +kernel
theorem caS5269_142 : chkA 5270 5271 (inS 5269) aS5269_142 = true := by
  decide +kernel
theorem caS5271_143 : chkA 5279 5379 (inS 5271) aS5271_143 = true := by
  decide +kernel
theorem caS5271_144 : chkA 5379 5479 (aS5271_143) aS5271_144 = true := by
  decide +kernel
theorem caS5271_145 : chkA 5479 5579 (aS5271_144) aS5271_145 = true := by
  decide +kernel
theorem caS5271_146 : chkA 5579 5679 (aS5271_145) aS5271_146 = true := by
  decide +kernel
theorem caS5271_147 : chkA 5679 5682 (aS5271_146) aS5271_147 = true := by
  decide +kernel
theorem caS5271_148 : chkA 5273 5278 (inS 5271) aS5271_148 = true := by
  decide +kernel
theorem caS5278_149 : chkA 5279 5379 (inS 5278) aS5278_149 = true := by
  decide +kernel
theorem caS5278_150 : chkA 5379 5479 (aS5278_149) aS5278_150 = true := by
  decide +kernel
theorem caS5278_151 : chkA 5479 5579 (aS5278_150) aS5278_151 = true := by
  decide +kernel
theorem caS5278_152 : chkA 5579 5679 (aS5278_151) aS5278_152 = true := by
  decide +kernel
theorem caS5278_153 : chkA 5679 5682 (aS5278_152) aS5278_153 = true := by
  decide +kernel
theorem caS5683_154 : chkA 5684 5784 (inS 5683) aS5683_154 = true := by
  decide +kernel
theorem caS5683_155 : chkA 5784 5815 (aS5683_154) aS5683_155 = true := by
  decide +kernel
theorem caS5683_156 : chkA 5977 6090 (aS5683_155) aS5683_156 = true := by
  decide +kernel
theorem caS5683_157 : chkA 6090 6190 (aS5683_156) aS5683_157 = true := by
  decide +kernel
theorem caS5683_158 : chkA 6190 6298 (aS5683_157) aS5683_158 = true := by
  decide +kernel
theorem caS5683_159 : chkA 6298 6398 (aS5683_158) aS5683_159 = true := by
  decide +kernel
theorem caS5683_160 : chkA 6398 6498 (aS5683_159) aS5683_160 = true := by
  decide +kernel
theorem caS5683_161 : chkA 6498 6508 (aS5683_160) aS5683_161 = true := by
  decide +kernel
theorem caS5683_162 : chkA 5816 5916 (aS5683_155) aS5683_162 = true := by
  decide +kernel
theorem caS5683_163 : chkA 5916 5976 (aS5683_162) aS5683_163 = true := by
  decide +kernel
theorem caS5683_164 : chkA 6299 6399 (aS5683_163) aS5683_164 = true := by
  decide +kernel
theorem caS5683_165 : chkA 6399 6499 (aS5683_164) aS5683_165 = true := by
  decide +kernel
theorem caS5683_166 : chkA 6499 6508 (aS5683_165) aS5683_166 = true := by
  decide +kernel
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem landN5109 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5110) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5109).1 u) (hX : XTyped p (inS 5109).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 5110) (pr := 9754) (tgt := 5112) (neg := false) (uni := true)
    (env := (inS 5109).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandX.stop (pc := 5112) (by decide +kernel) (env := (inS 5109).1)
      (xs := (inS 5109).2) (by decide +kernel) (by decide +kernel) p0 f0 (envTyped_regs' r0 ht)
        (xTyped_regs r0 hX))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 5111) (tgt := 5109) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 5109) (by decide +kernel) (env := (inS 5109).1)
      (xs := (inS 5109).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN5112 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5113) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5112).1 u) (hX : XTyped p (inS 5112).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5113) (hi := 5129) (st := inS 5112) aS5112_121 caS5112_121
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5129) (by decide +kernel) (env := (aS5112_121).1)
    (xs := (aS5112_121).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5129 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5130) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5129).1 u) (hX : XTyped p (inS 5129).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5130) (hi := 5146) (st := inS 5129) aS5129_122 caS5129_122
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5146) (by decide +kernel) (env := (aS5129_122).1)
    (xs := (aS5129_122).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5146 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5147) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5146).1 u) (hX : XTyped p (inS 5146).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5147) (hi := 5163) (st := inS 5146) aS5146_123 caS5146_123
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5163) (by decide +kernel) (env := (aS5146_123).1)
    (xs := (aS5146_123).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5163 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5164) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5163).1 u) (hX : XTyped p (inS 5163).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5164) (hi := 5181) (st := inS 5163) aS5163_124 caS5163_124
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5181) (by decide +kernel) (env := (aS5163_124).1)
    (xs := (aS5163_124).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5181 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5182) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5181).1 u) (hX : XTyped p (inS 5181).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 5182) (pr := 9755) (tgt := 5184) (neg := false) (uni := true)
    (env := (inS 5181).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 5184) (hi := 5189) (st := inS 5181) aS5181_125 caS5181_125
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandX.stop (pc := 5189) (by decide +kernel) (env := (aS5181_125).1)
      (xs := (aS5181_125).2) (by decide +kernel) (by decide +kernel) p1 f1 e1 x1)
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 5183) (tgt := 5181) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 5181) (by decide +kernel) (env := (inS 5181).1)
      (xs := (inS 5181).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN5189 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5190) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5189).1 u) (hX : XTyped p (inS 5189).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5190) (hi := 5194) (st := inS 5189) aS5189_126 caS5189_126
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5194) (by decide +kernel) (env := (aS5189_126).1)
    (xs := (aS5189_126).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5194 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5195) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5194).1 u) (hX : XTyped p (inS 5194).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5195) (hi := 5199) (st := inS 5194) aS5194_127 caS5194_127
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5199) (by decide +kernel) (env := (aS5194_127).1)
    (xs := (aS5194_127).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5199 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5200) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5199).1 u) (hX : XTyped p (inS 5199).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5200) (hi := 5204) (st := inS 5199) aS5199_128 caS5199_128
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5204) (by decide +kernel) (env := (aS5199_128).1)
    (xs := (aS5199_128).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5204 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5205) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5204).1 u) (hX : XTyped p (inS 5204).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5205) (hi := 5209) (st := inS 5204) aS5204_129 caS5204_129
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5209) (by decide +kernel) (env := (aS5204_129).1)
    (xs := (aS5204_129).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5209 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5210) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5209).1 u) (hX : XTyped p (inS 5209).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5210) (hi := 5214) (st := inS 5209) aS5209_130 caS5209_130
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5214) (by decide +kernel) (env := (aS5209_130).1)
    (xs := (aS5209_130).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5214 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5215) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5214).1 u) (hX : XTyped p (inS 5214).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5215) (hi := 5219) (st := inS 5214) aS5214_131 caS5214_131
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5219) (by decide +kernel) (env := (aS5214_131).1)
    (xs := (aS5214_131).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5219 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5220) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5219).1 u) (hX : XTyped p (inS 5219).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5220) (hi := 5224) (st := inS 5219) aS5219_132 caS5219_132
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5224) (by decide +kernel) (env := (aS5219_132).1)
    (xs := (aS5219_132).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5224 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5225) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5224).1 u) (hX : XTyped p (inS 5224).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5225) (hi := 5229) (st := inS 5224) aS5224_133 caS5224_133
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5229) (by decide +kernel) (env := (aS5224_133).1)
    (xs := (aS5224_133).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5229 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5230) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5229).1 u) (hX : XTyped p (inS 5229).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5230) (hi := 5234) (st := inS 5229) aS5229_134 caS5229_134
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5234) (by decide +kernel) (env := (aS5229_134).1)
    (xs := (aS5229_134).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5234 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5235) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5234).1 u) (hX : XTyped p (inS 5234).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5235) (hi := 5239) (st := inS 5234) aS5234_135 caS5234_135
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5239) (by decide +kernel) (env := (aS5234_135).1)
    (xs := (aS5234_135).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5239 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5240) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5239).1 u) (hX : XTyped p (inS 5239).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5240) (hi := 5244) (st := inS 5239) aS5239_136 caS5239_136
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5244) (by decide +kernel) (env := (aS5239_136).1)
    (xs := (aS5239_136).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5244 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5245) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5244).1 u) (hX : XTyped p (inS 5244).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5245) (hi := 5249) (st := inS 5244) aS5244_137 caS5244_137
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5249) (by decide +kernel) (env := (aS5244_137).1)
    (xs := (aS5244_137).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5249 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5250) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5249).1 u) (hX : XTyped p (inS 5249).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5250) (hi := 5254) (st := inS 5249) aS5249_138 caS5249_138
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5254) (by decide +kernel) (env := (aS5249_138).1)
    (xs := (aS5249_138).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5254 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5255) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5254).1 u) (hX : XTyped p (inS 5254).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5255) (hi := 5259) (st := inS 5254) aS5254_139 caS5254_139
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5259) (by decide +kernel) (env := (aS5254_139).1)
    (xs := (aS5254_139).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5259 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5260) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5259).1 u) (hX : XTyped p (inS 5259).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5260) (hi := 5264) (st := inS 5259) aS5259_140 caS5259_140
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5264) (by decide +kernel) (env := (aS5259_140).1)
    (xs := (aS5259_140).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5264 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5265) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5264).1 u) (hX : XTyped p (inS 5264).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5265) (hi := 5269) (st := inS 5264) aS5264_141 caS5264_141
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5269) (by decide +kernel) (env := (aS5264_141).1)
    (xs := (aS5264_141).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5269 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5270) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5269).1 u) (hX : XTyped p (inS 5269).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5270) (hi := 5271) (st := inS 5269) aS5269_142 caS5269_142
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 5271) (by decide +kernel) (env := (aS5269_142).1)
    (xs := (aS5269_142).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN5271 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5272) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5271).1 u) (hX : XTyped p (inS 5271).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 5272) (pr := 632) (tgt := 5279) (neg := false) (uni := false)
    (env := (inS 5271).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 5279) (hi := 5379) (st := inS 5271) aS5271_143 caS5271_143
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandS.runA hp (lo := 5379) (hi := 5479) (st := aS5271_143) aS5271_144 caS5271_144
      p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
    LandS.runA hp (lo := 5479) (hi := 5579) (st := aS5271_144) aS5271_145 caS5271_145
      p2 f2 s2 a2 e2 x2 fun _ p3 f3 s3 a3 e3 x3 =>
    LandS.runA hp (lo := 5579) (hi := 5679) (st := aS5271_145) aS5271_146 caS5271_146
      p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
    LandS.runA hp (lo := 5679) (hi := 5682) (st := aS5271_146) aS5271_147 caS5271_147
      p4 f4 s4 a4 e4 x4 fun _ p5 f5 s5 a5 e5 x5 =>
    LandX.stop (pc := 5682) (by decide +kernel) (env := (aS5271_147).1)
      (xs := (aS5271_147).2) (by decide +kernel) (by decide +kernel) p5 f5 e5 x5)
    (fun _ q0 g0 w0 t0 b0 =>
    LandS.runA hp (lo := 5273) (hi := 5278) (st := inS 5271) aS5271_148 caS5271_148
      q0 g0 t0 b0 (envTyped_regs' w0 ht) (xTyped_regs w0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandX.stop (pc := 5278) (by decide +kernel) (env := (aS5271_148).1)
      (xs := (aS5271_148).2) (by decide +kernel) (by decide +kernel) p1 f1 e1 x1)

theorem landN5278 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5279) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5278).1 u) (hX : XTyped p (inS 5278).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5279) (hi := 5379) (st := inS 5278) aS5278_149 caS5278_149
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandS.runA hp (lo := 5379) (hi := 5479) (st := aS5278_149) aS5278_150 caS5278_150
    p0 f0 s0 a0 e0 x0 fun _ p1 f1 s1 a1 e1 x1 =>
  LandS.runA hp (lo := 5479) (hi := 5579) (st := aS5278_150) aS5278_151 caS5278_151
    p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
  LandS.runA hp (lo := 5579) (hi := 5679) (st := aS5278_151) aS5278_152 caS5278_152
    p2 f2 s2 a2 e2 x2 fun _ p3 f3 s3 a3 e3 x3 =>
  LandS.runA hp (lo := 5679) (hi := 5682) (st := aS5278_152) aS5278_153 caS5278_153
    p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
  LandX.stop (pc := 5682) (by decide +kernel) (env := (aS5278_153).1)
    (xs := (aS5278_153).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4

theorem landN5682 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5683) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 5682).1 u) (hX : XTyped p (inS 5682).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 5683) (by decide +kernel) (env := (inS 5682).1)
    (xs := (inS 5682).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN5683 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 5684) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 5683).1 u) (hX : XTyped p (inS 5683).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 5684) (hi := 5784) (st := inS 5683) aS5683_154 caS5683_154
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandS.runA hp (lo := 5784) (hi := 5815) (st := aS5683_154) aS5683_155 caS5683_155
    p0 f0 s0 a0 e0 x0 fun _ p1 f1 s1 a1 e1 x1 =>
  LandX.gbra (pc := 5815) (pr := 634) (tgt := 5977) (neg := false) (uni := false)
    (env := (aS5683_155).1) (by decide +kernel) (by decide +kernel) p1 f1 e1 s1 a1
    (fun _ p2 f2 r2 s2 a2 =>
    LandS.runA hp (lo := 5977) (hi := 6090) (st := aS5683_155) aS5683_156 caS5683_156
      p2 f2 s2 a2 (envTyped_regs' r2 e1) (xTyped_regs r2 x1) fun _ p3 f3 s3 a3 e3 x3 =>
    LandS.runA hp (lo := 6090) (hi := 6190) (st := aS5683_156) aS5683_157 caS5683_157
      p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
    LandS.runA hp (lo := 6190) (hi := 6298) (st := aS5683_157) aS5683_158 caS5683_158
      p4 f4 s4 a4 e4 x4 fun _ p5 f5 s5 a5 e5 x5 =>
    LandS.runA hp (lo := 6298) (hi := 6398) (st := aS5683_158) aS5683_159 caS5683_159
      p5 f5 s5 a5 e5 x5 fun _ p6 f6 s6 a6 e6 x6 =>
    LandS.runA hp (lo := 6398) (hi := 6498) (st := aS5683_159) aS5683_160 caS5683_160
      p6 f6 s6 a6 e6 x6 fun _ p7 f7 s7 a7 e7 x7 =>
    LandS.runA hp (lo := 6498) (hi := 6508) (st := aS5683_160) aS5683_161 caS5683_161
      p7 f7 s7 a7 e7 x7 fun _ p8 f8 s8 a8 e8 x8 =>
    LandX.stop (pc := 6508) (by decide +kernel) (env := (aS5683_161).1)
      (xs := (aS5683_161).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8)
    (fun _ q2 g2 w2 t2 b2 =>
    LandS.runA hp (lo := 5816) (hi := 5916) (st := aS5683_155) aS5683_162 caS5683_162
      q2 g2 t2 b2 (envTyped_regs' w2 e1) (xTyped_regs w2 x1) fun _ p3 f3 s3 a3 e3 x3 =>
    LandS.runA hp (lo := 5916) (hi := 5976) (st := aS5683_162) aS5683_163 caS5683_163
      p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
    LandX.bra (pc := 5976) (tgt := 6299) (uni := true) (by decide +kernel)
      p4 f4 s4 a4 fun _ p5 f5 r5 s5 a5 =>
    LandS.runA hp (lo := 6299) (hi := 6399) (st := aS5683_163) aS5683_164 caS5683_164
      p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ p6 f6 s6 a6 e6 x6 =>
    LandS.runA hp (lo := 6399) (hi := 6499) (st := aS5683_164) aS5683_165 caS5683_165
      p6 f6 s6 a6 e6 x6 fun _ p7 f7 s7 a7 e7 x7 =>
    LandS.runA hp (lo := 6499) (hi := 6508) (st := aS5683_165) aS5683_166 caS5683_166
      p7 f7 s7 a7 e7 x7 fun _ p8 f8 s8 a8 e8 x8 =>
    LandX.stop (pc := 6508) (by decide +kernel) (env := (aS5683_166).1)
      (xs := (aS5683_166).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8)
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

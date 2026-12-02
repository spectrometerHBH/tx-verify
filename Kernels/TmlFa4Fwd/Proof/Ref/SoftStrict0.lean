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
/-- An anchored state of the crossing after site 3103. -/
@[expose] def aS3103_0 : SX :=
  ([
    (7237, .bits 32), prdS 438, (1215, .bits 32), (7247, .bits 32), (7506, .bits 64)],
  [])
/-- An anchored state of the crossing after site 3103. -/
@[expose] def aS3103_1 : SX :=
  ([
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3111. -/
@[expose] def aS3111_2 : SX :=
  ([
    prdS 441, (7240, .bits 32), (1216, .bits 32), (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3111. -/
@[expose] def aS3111_3 : SX :=
  ([
    (7140, .bits 32), prdS 441, (7240, .bits 32), (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3111. -/
@[expose] def aS3111_4 : SX :=
  ([
    (7140, .bits 32), (7240, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3130. -/
@[expose] def aS3130_5 : SX :=
  ([
    (2692, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3134. -/
@[expose] def aS3134_6 : SX :=
  ([
    (2695, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3138. -/
@[expose] def aS3138_7 : SX :=
  ([
    (2698, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3142. -/
@[expose] def aS3142_8 : SX :=
  ([
    (2701, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3146. -/
@[expose] def aS3146_9 : SX :=
  ([
    (7241, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_10 : SX :=
  ([
    (7243, .bits 32), prdS 450, (7244, .bits 32), (7242, .bits 32), (1062, .bits 32),
    (1072, .bits 32), (2535, .bits 32), (7502, .bits 64), (7506, .bits 64), (7241, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_11 : SX :=
  ([
    (7246, .bits 32), prdS 783, prdS 465, (7243, .bits 32), (7244, .bits 32), (7242, .bits 32),
    (1062, .bits 32), (1072, .bits 32), (2535, .bits 32), (7502, .bits 64), (7241, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_12 : SX :=
  ([
    prdS 480, (7246, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_13 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_14 : SX :=
  ([
    (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_15 : SX :=
  ([
    (1221, .bits 32), (7243, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_16 : SX :=
  ([
    (7244, .bits 32), (7243, .bits 32), prdS 451, (1218, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7242, .bits 32), (1062, .bits 32), (1072, .bits 32), (2535, .bits 32),
    (7502, .bits 64), (7506, .bits 64), (7241, .bits 32), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_17 : SX :=
  ([
    (7238, .bits 32), (7238, .bits 32), prdS 464, (7244, .bits 32), (7243, .bits 32),
    (1217, .bits 32), (7242, .bits 32), (1062, .bits 32), (1072, .bits 32), (2535, .bits 32),
    (7502, .bits 64), (7506, .bits 64), (7241, .bits 32), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_18 : SX :=
  ([
    (7244, .bits 32), (7243, .bits 32), prdS 451, (1218, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7242, .bits 32), (1062, .bits 32), (1072, .bits 32),
    (2535, .bits 32), (7502, .bits 64), (7506, .bits 64), (7241, .bits 32), (7140, .bits 32),
    prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_19 : SX :=
  ([
    (7239, .bits 32), prdS 452, (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7506, .bits 64), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_20 : SX :=
  ([
    prdS 453, (7239, .bits 32), (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_21 : SX :=
  ([
    (1219, .bits 32), (7243, .bits 32), (7238, .bits 32), (7238, .bits 32), (1217, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_22 : SX :=
  ([
    (7246, .bits 32), prdS 783, prdS 465, (7244, .bits 32), (7243, .bits 32), (7242, .bits 32),
    (1062, .bits 32), (1072, .bits 32), (2535, .bits 32), (7502, .bits 64), (7241, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_23 : SX :=
  ([
    prdS 480, (7246, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_24 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_25 : SX :=
  ([
    (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_26 : SX :=
  ([
    (1221, .bits 32), (7243, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_27 : SX :=
  ([
    (7239, .bits 32), prdS 452, (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7506, .bits 64), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_28 : SX :=
  ([
    prdS 453, (7239, .bits 32), (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3150. -/
@[expose] def aS3150_29 : SX :=
  ([
    (1219, .bits 32), (7243, .bits 32), (7238, .bits 32), (1217, .bits 32), (7140, .bits 32),
    prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3169. -/
@[expose] def aS3169_30 : SX :=
  ([
    prdS 453, (7239, .bits 32), (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3171. -/
@[expose] def aS3171_31 : SX :=
  ([
    prdS 455, (7240, .bits 32), (1220, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3171. -/
@[expose] def aS3171_32 : SX :=
  ([
    prdS 463, prdS 462, prdS 461, prdS 460, prdS 459, (7240, .bits 32), (7243, .bits 32),
    (7238, .bits 32), (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3171. -/
@[expose] def aS3171_33 : SX :=
  ([
    prdS 463, prdS 462, prdS 461, prdS 460, prdS 459, (7240, .bits 32), (7243, .bits 32),
    (7238, .bits 32), (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3192. -/
@[expose] def aS3192_34 : SX :=
  ([
    (2713, .bits 32), prdS 462, prdS 461, prdS 460, prdS 459, (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3195. -/
@[expose] def aS3195_35 : SX :=
  ([
    (2716, .bits 32), prdS 461, prdS 460, prdS 459, (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3198. -/
@[expose] def aS3198_36 : SX :=
  ([
    (2719, .bits 32), prdS 460, prdS 459, (7243, .bits 32), (7238, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3201. -/
@[expose] def aS3201_37 : SX :=
  ([
    (2722, .bits 32), prdS 459, (7243, .bits 32), (7238, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3204. -/
@[expose] def aS3204_38 : SX :=
  ([
    (7241, .bits 32), (7243, .bits 32), (7238, .bits 32), (7238, .bits 32), (1217, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_39 : SX :=
  ([
    (7238, .bits 32), (7238, .bits 32), (7238, .bits 32), prdS 464, (7244, .bits 32),
    (7242, .bits 32), (1062, .bits 32), (1072, .bits 32), (2535, .bits 32), (7502, .bits 64),
    (7506, .bits 64), (7241, .bits 32), (7243, .bits 32), (1217, .bits 32), (7140, .bits 32),
    prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_40 : SX :=
  ([
    (7244, .bits 32), (7243, .bits 32), prdS 451, (1218, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (7238, .bits 32), (7242, .bits 32), (1062, .bits 32), (1072, .bits 32),
    (2535, .bits 32), (7502, .bits 64), (7506, .bits 64), (7241, .bits 32), (1217, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_41 : SX :=
  ([
    (7238, .bits 32), (7238, .bits 32), (7238, .bits 32), (7238, .bits 32), prdS 464,
    (7244, .bits 32), (7243, .bits 32), (7242, .bits 32), (1062, .bits 32), (1072, .bits 32),
    (2535, .bits 32), (7502, .bits 64), (7506, .bits 64), (7241, .bits 32), (1217, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_42 : SX :=
  ([
    (7246, .bits 32), prdS 783, prdS 465, (7244, .bits 32), (7243, .bits 32), (7242, .bits 32),
    (1062, .bits 32), (1072, .bits 32), (2535, .bits 32), (7502, .bits 64), (7241, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_43 : SX :=
  ([
    prdS 480, (7246, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_44 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_45 : SX :=
  ([
    (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_46 : SX :=
  ([
    (1221, .bits 32), (7243, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_47 : SX :=
  ([
    (7239, .bits 32), prdS 452, (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (7238, .bits 32), (7506, .bits 64), (1217, .bits 32), (7140, .bits 32),
    prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_48 : SX :=
  ([
    prdS 453, (7239, .bits 32), (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_49 : SX :=
  ([
    (1219, .bits 32), (7243, .bits 32), (7238, .bits 32), (7238, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_50 : SX :=
  ([
    (7246, .bits 32), prdS 783, prdS 465, (7244, .bits 32), (7242, .bits 32), (1062, .bits 32),
    (1072, .bits 32), (2535, .bits 32), (7502, .bits 64), (7241, .bits 32), (7243, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_51 : SX :=
  ([
    prdS 480, (7246, .bits 32), (1062, .bits 32), (2535, .bits 32), (7502, .bits 64), prdS 441,
    (1215, .bits 32), (7247, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_52 : SX :=
  ([],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_53 : SX :=
  ([
    (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3207. -/
@[expose] def aS3207_54 : SX :=
  ([
    (1221, .bits 32), (7243, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3220. -/
@[expose] def aS3220_55 : SX :=
  ([
    (7245, .bits 32), prdS 467, (7247, .bits 32), (1222, .bits 32), (1221, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3220. -/
@[expose] def aS3220_56 : SX :=
  ([
    (7150, .bits 32), (7157, .bits 32), (7245, .bits 32), (7247, .bits 32), (1221, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3220. -/
@[expose] def aS3220_57 : SX :=
  ([
    (7247, .bits 32), (1221, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3227. -/
@[expose] def aS3227_58 : SX :=
  ([
    (7150, .bits 32), (7157, .bits 32), (7245, .bits 32), (7247, .bits 32), (1221, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3370. -/
@[expose] def aS3370_59 : SX :=
  ([
    (1223, .bits 32), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3373. -/
@[expose] def aS3373_60 : SX :=
  ([
    (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32),
    (1223, .bits 32), prdS 482, (2788, .bits 32), prdS 481, prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3420. -/
@[expose] def aS3420_61 : SX :=
  ([
    (1229, .bits 32), (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32),
    (1224, .bits 32), (1223, .bits 32), prdS 482, (2788, .bits 32), prdS 481, prdS 441,
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3428. -/
@[expose] def aS3428_62 : SX :=
  ([
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482,
    (2788, .bits 32), prdS 481, prdS 441, (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 3446. -/
@[expose] def aS3446_63 : SX :=
  ([
    (7319, .floatPair .f32), (7320, .floatPair .f32), (7321, .floatPair .f32),
    (7322, .floatPair .f32), (7323, .floatPair .f32), (7324, .floatPair .f32),
    (7325, .floatPair .f32), (7326, .floatPair .f32), (7327, .floatPair .f32),
    (7328, .floatPair .f32), (7329, .floatPair .f32), (7330, .floatPair .f32),
    (7331, .floatPair .f32), (7332, .floatPair .f32), (7333, .floatPair .f32),
    (7334, .floatPair .f32), (7303, .floatPair .f32), (7304, .floatPair .f32),
    (7305, .floatPair .f32), (7306, .floatPair .f32), (7307, .floatPair .f32),
    (7308, .floatPair .f32), (7309, .floatPair .f32), (7310, .floatPair .f32),
    (7311, .floatPair .f32), (7312, .floatPair .f32), (7313, .floatPair .f32),
    (7314, .floatPair .f32), (7315, .floatPair .f32), (7316, .floatPair .f32),
    (7317, .floatPair .f32), (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32),
    (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32),
    prdS 482, (2788, .bits 32), prdS 481, prdS 441, (1215, .bits 32)],
  [])
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
theorem caS3103_0 : chkA 3104 3107 (inS 3103) aS3103_0 = true := by
  decide +kernel
theorem caS3103_1 : chkA 3108 3110 (aS3103_0) aS3103_1 = true := by
  decide +kernel
theorem caS3111_2 : chkA 3112 3118 (inS 3111) aS3111_2 = true := by
  decide +kernel
theorem caS3111_3 : chkA 3129 3130 (aS3111_2) aS3111_3 = true := by
  decide +kernel
theorem caS3111_4 : chkA 3119 3130 (aS3111_2) aS3111_4 = true := by
  decide +kernel
theorem caS3130_5 : chkA 3131 3134 (inS 3130) aS3130_5 = true := by
  decide +kernel
theorem caS3134_6 : chkA 3135 3138 (inS 3134) aS3134_6 = true := by
  decide +kernel
theorem caS3138_7 : chkA 3139 3142 (inS 3138) aS3138_7 = true := by
  decide +kernel
theorem caS3142_8 : chkA 3143 3146 (inS 3142) aS3142_8 = true := by
  decide +kernel
theorem caS3146_9 : chkA 3147 3150 (inS 3146) aS3146_9 = true := by
  decide +kernel
theorem caS3150_10 : chkA 3151 3154 (inS 3150) aS3150_10 = true := by
  decide +kernel
theorem caS3150_11 : chkA 3212 3215 (aS3150_10) aS3150_11 = true := by
  decide +kernel
theorem caS3150_12 : chkA 3274 3285 (aS3150_11) aS3150_12 = true := by
  decide +kernel
theorem caS3150_13 : chkA 7733 7738 (aS3150_12) aS3150_13 = true := by
  decide +kernel
theorem caS3150_14 : chkA 3286 3369 (aS3150_12) aS3150_14 = true := by
  decide +kernel
theorem caS3150_15 : chkA 3216 3220 (aS3150_11) aS3150_15 = true := by
  decide +kernel
theorem caS3150_16 : chkA 3155 3162 (aS3150_10) aS3150_16 = true := by
  decide +kernel
theorem caS3150_17 : chkA 3209 3211 (aS3150_16) aS3150_17 = true := by
  decide +kernel
theorem caS3150_18 : chkA 3158 3162 (aS3150_17) aS3150_18 = true := by
  decide +kernel
theorem caS3150_19 : chkA 3163 3166 (aS3150_18) aS3150_19 = true := by
  decide +kernel
theorem caS3150_20 : chkA 3170 3171 (aS3150_19) aS3150_20 = true := by
  decide +kernel
theorem caS3150_21 : chkA 3167 3169 (aS3150_19) aS3150_21 = true := by
  decide +kernel
theorem caS3150_22 : chkA 3212 3215 (aS3150_17) aS3150_22 = true := by
  decide +kernel
theorem caS3150_23 : chkA 3274 3285 (aS3150_22) aS3150_23 = true := by
  decide +kernel
theorem caS3150_24 : chkA 7733 7738 (aS3150_23) aS3150_24 = true := by
  decide +kernel
theorem caS3150_25 : chkA 3286 3369 (aS3150_23) aS3150_25 = true := by
  decide +kernel
theorem caS3150_26 : chkA 3216 3220 (aS3150_22) aS3150_26 = true := by
  decide +kernel
theorem caS3150_27 : chkA 3163 3166 (aS3150_16) aS3150_27 = true := by
  decide +kernel
theorem caS3150_28 : chkA 3170 3171 (aS3150_27) aS3150_28 = true := by
  decide +kernel
theorem caS3150_29 : chkA 3167 3169 (aS3150_27) aS3150_29 = true := by
  decide +kernel
theorem caS3169_30 : chkA 3170 3171 (inS 3169) aS3169_30 = true := by
  decide +kernel
theorem caS3171_31 : chkA 3172 3176 (inS 3171) aS3171_31 = true := by
  decide +kernel
theorem caS3171_32 : chkA 3187 3192 (aS3171_31) aS3171_32 = true := by
  decide +kernel
theorem caS3171_33 : chkA 3177 3192 (aS3171_31) aS3171_33 = true := by
  decide +kernel
theorem caS3192_34 : chkA 3193 3195 (inS 3192) aS3192_34 = true := by
  decide +kernel
theorem caS3195_35 : chkA 3196 3198 (inS 3195) aS3195_35 = true := by
  decide +kernel
theorem caS3198_36 : chkA 3199 3201 (inS 3198) aS3198_36 = true := by
  decide +kernel
theorem caS3201_37 : chkA 3202 3204 (inS 3201) aS3201_37 = true := by
  decide +kernel
theorem caS3204_38 : chkA 3205 3207 (inS 3204) aS3204_38 = true := by
  decide +kernel
theorem caS3207_39 : chkA 3208 3211 (inS 3207) aS3207_39 = true := by
  decide +kernel
theorem caS3207_40 : chkA 3158 3162 (aS3207_39) aS3207_40 = true := by
  decide +kernel
theorem caS3207_41 : chkA 3209 3211 (aS3207_40) aS3207_41 = true := by
  decide +kernel
theorem caS3207_42 : chkA 3212 3215 (aS3207_41) aS3207_42 = true := by
  decide +kernel
theorem caS3207_43 : chkA 3274 3285 (aS3207_42) aS3207_43 = true := by
  decide +kernel
theorem caS3207_44 : chkA 7733 7738 (aS3207_43) aS3207_44 = true := by
  decide +kernel
theorem caS3207_45 : chkA 3286 3369 (aS3207_43) aS3207_45 = true := by
  decide +kernel
theorem caS3207_46 : chkA 3216 3220 (aS3207_42) aS3207_46 = true := by
  decide +kernel
theorem caS3207_47 : chkA 3163 3166 (aS3207_40) aS3207_47 = true := by
  decide +kernel
theorem caS3207_48 : chkA 3170 3171 (aS3207_47) aS3207_48 = true := by
  decide +kernel
theorem caS3207_49 : chkA 3167 3169 (aS3207_47) aS3207_49 = true := by
  decide +kernel
theorem caS3207_50 : chkA 3212 3215 (aS3207_39) aS3207_50 = true := by
  decide +kernel
theorem caS3207_51 : chkA 3274 3285 (aS3207_50) aS3207_51 = true := by
  decide +kernel
theorem caS3207_52 : chkA 7733 7738 (aS3207_51) aS3207_52 = true := by
  decide +kernel
theorem caS3207_53 : chkA 3286 3369 (aS3207_51) aS3207_53 = true := by
  decide +kernel
theorem caS3207_54 : chkA 3216 3220 (aS3207_50) aS3207_54 = true := by
  decide +kernel
theorem caS3220_55 : chkA 3221 3225 (inS 3220) aS3220_55 = true := by
  decide +kernel
theorem caS3220_56 : chkA 3229 3231 (aS3220_55) aS3220_56 = true := by
  decide +kernel
theorem caS3220_57 : chkA 3226 3227 (aS3220_55) aS3220_57 = true := by
  decide +kernel
theorem caS3227_58 : chkA 3228 3231 (inS 3227) aS3227_58 = true := by
  decide +kernel
theorem caS3370_59 : chkA 3371 3373 (inS 3370) aS3370_59 = true := by
  decide +kernel
theorem caS3373_60 : chkA 3374 3420 (inS 3373) aS3373_60 = true := by
  decide +kernel
theorem caS3420_61 : chkA 3423 3425 (inS 3420) aS3420_61 = true := by
  decide +kernel
theorem caS3428_62 : chkA 3429 3446 (inS 3428) aS3428_62 = true := by
  decide +kernel
theorem caS3446_63 : chkA 3447 3463 (inS 3446) aS3446_63 = true := by
  decide +kernel
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

theorem loopN3150 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∀ w : TState, (w.pc = 3209 ∧ w.fault = none ∧ w.sub = 0 ∧ w.acc = [] ∧
      EnvTyped (aS3150_16).1 w ∧ XTyped p (aS3150_16).2 w) → Term L g w → LandS p L g w :=
  landS_loop fun _ ⟨hp0, hf0, hs0, ha0, he0, hx0⟩ IH =>
  LandS.runAR hp (lo := 3209) (hi := 3211) (st := aS3150_16) aS3150_17 caS3150_17
        hp0 hf0 hs0 ha0 he0 hx0  fun _ Ra4 p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 3211) (pr := 464) (tgt := 3158) (neg := false) (uni := false)
        (env := (aS3150_17).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ Rb5 p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 3158) (hi := 3162) (st := aS3150_17) aS3150_18 caS3150_18
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ Ra6 p6 f6 s6 a6 e6 x6 =>
        LandX.gbraR (pc := 3162) (pr := 451) (tgt := 3209) (neg := false) (uni := false)
          (env := (aS3150_18).1) (by decide +kernel) (by decide +kernel) p6 f6 e6 s6 a6
          (fun _ Rb7 p7 f7 r7 s7 a7 =>
          IH _ (Relation.TransGen.tail' ((Ra4.tail Rb5).trans Ra6) Rb7)
          ⟨p7, f7, s7, a7, envTyped_regs' r7 (envEntails_sound (by decide +kernel) e6),
          xTyped_regs r7 (xEntails_sound (by decide +kernel) x6)⟩)
          (fun _ _ q7 g7 w7 t7 b7 =>
          LandS.runAR hp (lo := 3163) (hi := 3166) (st := aS3150_18) aS3150_19 caS3150_19
            q7 g7 t7 b7 (envTyped_regs' w7 e6) (xTyped_regs w7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.gbraR (pc := 3166) (pr := 452) (tgt := 3170) (neg := false) (uni := false)
            (env := (aS3150_19).1) (by decide +kernel) (by decide +kernel) p8 f8 e8 s8 a8
            (fun _ _ p9 f9 r9 s9 a9 =>
            LandS.runAR hp (lo := 3170) (hi := 3171) (st := aS3150_19) aS3150_20 caS3150_20
              p9 f9 s9 a9 (envTyped_regs' r9 e8) (xTyped_regs r9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 3171) (by decide +kernel) (env := (aS3150_20).1)
              (xs := (aS3150_20).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10)
            (fun _ _ q9 g9 w9 t9 b9 =>
            LandS.runAR hp (lo := 3167) (hi := 3169) (st := aS3150_19) aS3150_21 caS3150_21
              q9 g9 t9 b9 (envTyped_regs' w9 e8) (xTyped_regs w9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 3169) (by decide +kernel) (env := (aS3150_21).1)
              (xs := (aS3150_21).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10)))
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 3212) (hi := 3215) (st := aS3150_17) aS3150_22 caS3150_22
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ Ra6 p6 f6 s6 a6 e6 x6 =>
        LandX.gbraR (pc := 3215) (pr := 465) (tgt := 3274) (neg := false) (uni := false)
          (env := (aS3150_22).1) (by decide +kernel) (by decide +kernel) p6 f6 e6 s6 a6
          (fun _ Rb7 p7 f7 r7 s7 a7 =>
          LandS.runAR hp (lo := 3274) (hi := 3285) (st := aS3150_22) aS3150_23 caS3150_23
            p7 f7 s7 a7 (envTyped_regs' r7 e6) (xTyped_regs r7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.gbraR (pc := 3285) (pr := 480) (tgt := 7733) (neg := false) (uni := false)
            (env := (aS3150_23).1) (by decide +kernel) (by decide +kernel) p8 f8 e8 s8 a8
            (fun _ _ p9 f9 r9 s9 a9 =>
            LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS3150_23) aS3150_24 caS3150_24
              p9 f9 s9 a9 (envTyped_regs' r9 e8) (xTyped_regs r9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 7738) (by decide +kernel) (env := (aS3150_24).1)
              (xs := (aS3150_24).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10)
            (fun _ _ q9 g9 w9 t9 b9 =>
            LandS.runAR hp (lo := 3286) (hi := 3369) (st := aS3150_23) aS3150_25 caS3150_25
              q9 g9 t9 b9 (envTyped_regs' w9 e8) (xTyped_regs w9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 3369) (by decide +kernel) (env := (aS3150_25).1)
              (xs := (aS3150_25).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10))
          (fun _ _ q7 g7 w7 t7 b7 =>
          LandS.runAR hp (lo := 3216) (hi := 3220) (st := aS3150_22) aS3150_26 caS3150_26
            q7 g7 t7 b7 (envTyped_regs' w7 e6) (xTyped_regs w7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.stop (pc := 3220) (by decide +kernel) (env := (aS3150_26).1)
            (xs := (aS3150_26).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8))

theorem landN3150 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3151) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3150).1 u) (hX : XTyped p (inS 3150).2 u)
    (hT : Term L g u) :
    LandS p L g u :=
  LandS.runAR hp (lo := 3151) (hi := 3154) (st := inS 3150) aS3150_10 caS3150_10
    hpc hf hsub hac ht hX fun _ Ra0 p0 f0 s0 a0 e0 x0 =>
  LandX.gbraR (pc := 3154) (pr := 450) (tgt := 3212) (neg := false) (uni := false)
    (env := (aS3150_10).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ _ p1 f1 r1 s1 a1 =>
    LandS.runAR hp (lo := 3212) (hi := 3215) (st := aS3150_10) aS3150_11 caS3150_11
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ Ra2 p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 3215) (pr := 465) (tgt := 3274) (neg := false) (uni := false)
      (env := (aS3150_11).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ Rb3 p3 f3 r3 s3 a3 =>
      LandS.runAR hp (lo := 3274) (hi := 3285) (st := aS3150_11) aS3150_12 caS3150_12
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 3285) (pr := 480) (tgt := 7733) (neg := false) (uni := false)
        (env := (aS3150_12).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ _ p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS3150_12) aS3150_13 caS3150_13
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7738) (by decide +kernel) (env := (aS3150_13).1)
          (xs := (aS3150_13).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 3286) (hi := 3369) (st := aS3150_12) aS3150_14 caS3150_14
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 3369) (by decide +kernel) (env := (aS3150_14).1)
          (xs := (aS3150_14).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6))
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 3216) (hi := 3220) (st := aS3150_11) aS3150_15 caS3150_15
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 3220) (by decide +kernel) (env := (aS3150_15).1)
        (xs := (aS3150_15).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4))
    (fun _ Rc1 q1 g1 w1 t1 b1 =>
    LandS.runAR hp (lo := 3155) (hi := 3162) (st := aS3150_10) aS3150_16 caS3150_16
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ Ra2 p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 3162) (pr := 451) (tgt := 3209) (neg := false) (uni := false)
      (env := (aS3150_16).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ Rb3 p3 f3 r3 s3 a3 =>
      loopN3150 hp _ ⟨p3, f3, s3, a3, envTyped_regs' r3 e2, xTyped_regs r3 x2⟩
      (hT.of_rtg (((Ra0.tail Rc1).trans Ra2).tail Rb3)))
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 3163) (hi := 3166) (st := aS3150_16) aS3150_27 caS3150_27
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 3166) (pr := 452) (tgt := 3170) (neg := false) (uni := false)
        (env := (aS3150_27).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ _ p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 3170) (hi := 3171) (st := aS3150_27) aS3150_28 caS3150_28
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 3171) (by decide +kernel) (env := (aS3150_28).1)
          (xs := (aS3150_28).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 3167) (hi := 3169) (st := aS3150_27) aS3150_29 caS3150_29
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 3169) (by decide +kernel) (env := (aS3150_29).1)
          (xs := (aS3150_29).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)))


theorem loopN3207 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m) :
    ∀ w : TState, (w.pc = 3158 ∧ w.fault = none ∧ w.sub = 0 ∧ w.acc = [] ∧
      EnvTyped (aS3207_39).1 w ∧ XTyped p (aS3207_39).2 w) → Term L g w → LandS p L g w :=
  landS_loop fun _ ⟨hp0, hf0, hs0, ha0, he0, hx0⟩ IH =>
  LandS.runAR hp (lo := 3158) (hi := 3162) (st := aS3207_39) aS3207_40 caS3207_40
      hp0 hf0 hs0 ha0 he0 hx0  fun _ Ra2 p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 3162) (pr := 451) (tgt := 3209) (neg := false) (uni := false)
      (env := (aS3207_40).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ Rb3 p3 f3 r3 s3 a3 =>
      LandS.runAR hp (lo := 3209) (hi := 3211) (st := aS3207_40) aS3207_41 caS3207_41
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ Ra4 p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 3211) (pr := 464) (tgt := 3158) (neg := false) (uni := false)
        (env := (aS3207_41).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ Rb5 p5 f5 r5 s5 a5 =>
        IH _ (Relation.TransGen.tail' ((Ra2.tail Rb3).trans Ra4) Rb5)
          ⟨p5, f5, s5, a5, envTyped_regs' r5 (envEntails_sound (by decide +kernel) e4),
          xTyped_regs r5 (xEntails_sound (by decide +kernel) x4)⟩)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 3212) (hi := 3215) (st := aS3207_41) aS3207_42 caS3207_42
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.gbraR (pc := 3215) (pr := 465) (tgt := 3274) (neg := false) (uni := false)
          (env := (aS3207_42).1) (by decide +kernel) (by decide +kernel) p6 f6 e6 s6 a6
          (fun _ _ p7 f7 r7 s7 a7 =>
          LandS.runAR hp (lo := 3274) (hi := 3285) (st := aS3207_42) aS3207_43 caS3207_43
            p7 f7 s7 a7 (envTyped_regs' r7 e6) (xTyped_regs r7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.gbraR (pc := 3285) (pr := 480) (tgt := 7733) (neg := false) (uni := false)
            (env := (aS3207_43).1) (by decide +kernel) (by decide +kernel) p8 f8 e8 s8 a8
            (fun _ _ p9 f9 r9 s9 a9 =>
            LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS3207_43) aS3207_44 caS3207_44
              p9 f9 s9 a9 (envTyped_regs' r9 e8) (xTyped_regs r9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 7738) (by decide +kernel) (env := (aS3207_44).1)
              (xs := (aS3207_44).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10)
            (fun _ _ q9 g9 w9 t9 b9 =>
            LandS.runAR hp (lo := 3286) (hi := 3369) (st := aS3207_43) aS3207_45 caS3207_45
              q9 g9 t9 b9 (envTyped_regs' w9 e8) (xTyped_regs w9 x8)
                fun _ _ p10 f10 s10 a10 e10 x10 =>
            LandX.stop (pc := 3369) (by decide +kernel) (env := (aS3207_45).1)
              (xs := (aS3207_45).2) (by decide +kernel) (by decide +kernel) p10 f10 e10 x10))
          (fun _ _ q7 g7 w7 t7 b7 =>
          LandS.runAR hp (lo := 3216) (hi := 3220) (st := aS3207_42) aS3207_46 caS3207_46
            q7 g7 t7 b7 (envTyped_regs' w7 e6) (xTyped_regs w7 x6) fun _ _ p8 f8 s8 a8 e8 x8 =>
          LandX.stop (pc := 3220) (by decide +kernel) (env := (aS3207_46).1)
            (xs := (aS3207_46).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8)))
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 3163) (hi := 3166) (st := aS3207_40) aS3207_47 caS3207_47
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ Ra4 p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 3166) (pr := 452) (tgt := 3170) (neg := false) (uni := false)
        (env := (aS3207_47).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ Rb5 p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 3170) (hi := 3171) (st := aS3207_47) aS3207_48 caS3207_48
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 3171) (by decide +kernel) (env := (aS3207_48).1)
          (xs := (aS3207_48).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 3167) (hi := 3169) (st := aS3207_47) aS3207_49 caS3207_49
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 3169) (by decide +kernel) (env := (aS3207_49).1)
          (xs := (aS3207_49).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6))

theorem landN3207 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3208) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3207).1 u) (hX : XTyped p (inS 3207).2 u)
    (hT : Term L g u) :
    LandS p L g u :=
  LandS.runAR hp (lo := 3208) (hi := 3211) (st := inS 3207) aS3207_39 caS3207_39
    hpc hf hsub hac ht hX fun _ Ra0 p0 f0 s0 a0 e0 x0 =>
  LandX.gbraR (pc := 3211) (pr := 464) (tgt := 3158) (neg := false) (uni := false)
    (env := (aS3207_39).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ Rb1 p1 f1 r1 s1 a1 =>
    loopN3207 hp _ ⟨p1, f1, s1, a1, envTyped_regs' r1 e0, xTyped_regs r1 x0⟩
      (hT.of_rtg (Ra0.tail Rb1)))
    (fun _ _ q1 g1 w1 t1 b1 =>
    LandS.runAR hp (lo := 3212) (hi := 3215) (st := aS3207_39) aS3207_50 caS3207_50
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ _ p2 f2 s2 a2 e2 x2 =>
    LandX.gbraR (pc := 3215) (pr := 465) (tgt := 3274) (neg := false) (uni := false)
      (env := (aS3207_50).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ _ p3 f3 r3 s3 a3 =>
      LandS.runAR hp (lo := 3274) (hi := 3285) (st := aS3207_50) aS3207_51 caS3207_51
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.gbraR (pc := 3285) (pr := 480) (tgt := 7733) (neg := false) (uni := false)
        (env := (aS3207_51).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ _ p5 f5 r5 s5 a5 =>
        LandS.runAR hp (lo := 7733) (hi := 7738) (st := aS3207_51) aS3207_52 caS3207_52
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7738) (by decide +kernel) (env := (aS3207_52).1)
          (xs := (aS3207_52).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ _ q5 g5 w5 t5 b5 =>
        LandS.runAR hp (lo := 3286) (hi := 3369) (st := aS3207_51) aS3207_53 caS3207_53
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 3369) (by decide +kernel) (env := (aS3207_53).1)
          (xs := (aS3207_53).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6))
      (fun _ _ q3 g3 w3 t3 b3 =>
      LandS.runAR hp (lo := 3216) (hi := 3220) (st := aS3207_50) aS3207_54 caS3207_54
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 3220) (by decide +kernel) (env := (aS3207_54).1)
        (xs := (aS3207_54).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4))


end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

theorem landN3102 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3103) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 3102).1 u) (hX : XTyped p (inS 3102).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 3103) (by decide +kernel) (env := (inS 3102).1)
    (xs := (inS 3102).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN3103 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3104) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3103).1 u) (hX : XTyped p (inS 3103).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3104) (hi := 3107) (st := inS 3103) aS3103_0 caS3103_0
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 3107) (pr := 438) (tgt := 3111) (neg := false) (uni := false)
    (env := (aS3103_0).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 3111) (by decide +kernel) (env := (aS3103_0).1)
      (xs := (aS3103_0).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1 e0)
        (xTyped_regs r1 x0))
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 3108) (hi := 3110) (st := aS3103_0) aS3103_1 caS3103_1
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3110) (by decide +kernel) (env := (aS3103_1).1)
      (xs := (aS3103_1).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN3110 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3111) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 3110).1 u) (hX : XTyped p (inS 3110).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 3111) (by decide +kernel) (env := (inS 3110).1)
    (xs := (inS 3110).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN3111 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3112) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3111).1 u) (hX : XTyped p (inS 3111).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3112) (hi := 3118) (st := inS 3111) aS3111_2 caS3111_2
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 3118) (pr := 441) (tgt := 3129) (neg := false) (uni := false)
    (env := (aS3111_2).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 3129) (hi := 3130) (st := aS3111_2) aS3111_3 caS3111_3
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3130) (by decide +kernel) (env := (aS3111_3).1)
      (xs := (aS3111_3).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 3119) (hi := 3130) (st := aS3111_2) aS3111_4 caS3111_4
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3130) (by decide +kernel) (env := (aS3111_4).1)
      (xs := (aS3111_4).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN3130 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3131) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3130).1 u) (hX : XTyped p (inS 3130).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3131) (hi := 3134) (st := inS 3130) aS3130_5 caS3130_5
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3134) (by decide +kernel) (env := (aS3130_5).1)
    (xs := (aS3130_5).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3134 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3135) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3134).1 u) (hX : XTyped p (inS 3134).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3135) (hi := 3138) (st := inS 3134) aS3134_6 caS3134_6
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3138) (by decide +kernel) (env := (aS3134_6).1)
    (xs := (aS3134_6).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3138 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3139) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3138).1 u) (hX : XTyped p (inS 3138).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3139) (hi := 3142) (st := inS 3138) aS3138_7 caS3138_7
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3142) (by decide +kernel) (env := (aS3138_7).1)
    (xs := (aS3138_7).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3142 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3143) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3142).1 u) (hX : XTyped p (inS 3142).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3143) (hi := 3146) (st := inS 3142) aS3142_8 caS3142_8
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3146) (by decide +kernel) (env := (aS3142_8).1)
    (xs := (aS3142_8).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3146 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3147) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3146).1 u) (hX : XTyped p (inS 3146).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3147) (hi := 3150) (st := inS 3146) aS3146_9 caS3146_9
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3150) (by decide +kernel) (env := (aS3146_9).1)
    (xs := (aS3146_9).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3169 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3170) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3169).1 u) (hX : XTyped p (inS 3169).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3170) (hi := 3171) (st := inS 3169) aS3169_30 caS3169_30
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3171) (by decide +kernel) (env := (aS3169_30).1)
    (xs := (aS3169_30).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3171 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3172) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3171).1 u) (hX : XTyped p (inS 3171).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3172) (hi := 3176) (st := inS 3171) aS3171_31 caS3171_31
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 3176) (pr := 455) (tgt := 3187) (neg := false) (uni := false)
    (env := (aS3171_31).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 3187) (hi := 3192) (st := aS3171_31) aS3171_32 caS3171_32
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3192) (by decide +kernel) (env := (aS3171_32).1)
      (xs := (aS3171_32).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 3177) (hi := 3192) (st := aS3171_31) aS3171_33 caS3171_33
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3192) (by decide +kernel) (env := (aS3171_33).1)
      (xs := (aS3171_33).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN3192 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3193) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3192).1 u) (hX : XTyped p (inS 3192).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3193) (hi := 3195) (st := inS 3192) aS3192_34 caS3192_34
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3195) (by decide +kernel) (env := (aS3192_34).1)
    (xs := (aS3192_34).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3195 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3196) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3195).1 u) (hX : XTyped p (inS 3195).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3196) (hi := 3198) (st := inS 3195) aS3195_35 caS3195_35
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3198) (by decide +kernel) (env := (aS3195_35).1)
    (xs := (aS3195_35).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3198 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3199) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3198).1 u) (hX : XTyped p (inS 3198).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3199) (hi := 3201) (st := inS 3198) aS3198_36 caS3198_36
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3201) (by decide +kernel) (env := (aS3198_36).1)
    (xs := (aS3198_36).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3201 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3202) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3201).1 u) (hX : XTyped p (inS 3201).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3202) (hi := 3204) (st := inS 3201) aS3201_37 caS3201_37
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3204) (by decide +kernel) (env := (aS3201_37).1)
    (xs := (aS3201_37).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3204 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3205) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3204).1 u) (hX : XTyped p (inS 3204).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3205) (hi := 3207) (st := inS 3204) aS3204_38 caS3204_38
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3207) (by decide +kernel) (env := (aS3204_38).1)
    (xs := (aS3204_38).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3220 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3221) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3220).1 u) (hX : XTyped p (inS 3220).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3221) (hi := 3225) (st := inS 3220) aS3220_55 caS3220_55
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 3225) (pr := 467) (tgt := 3229) (neg := false) (uni := false)
    (env := (aS3220_55).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 3229) (hi := 3231) (st := aS3220_55) aS3220_56 caS3220_56
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3231) (by decide +kernel) (env := (aS3220_56).1)
      (xs := (aS3220_56).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 3226) (hi := 3227) (st := aS3220_55) aS3220_57 caS3220_57
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 3227) (by decide +kernel) (env := (aS3220_57).1)
      (xs := (aS3220_57).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN3227 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3228) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3227).1 u) (hX : XTyped p (inS 3227).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3228) (hi := 3231) (st := inS 3227) aS3227_58 caS3227_58
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3231) (by decide +kernel) (env := (aS3227_58).1)
    (xs := (aS3227_58).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3369 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3370) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 3369).1 u) (hX : XTyped p (inS 3369).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 3370) (by decide +kernel) (env := (inS 3369).1)
    (xs := (inS 3369).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN3370 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3371) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3370).1 u) (hX : XTyped p (inS 3370).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3371) (hi := 3373) (st := inS 3370) aS3370_59 caS3370_59
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3373) (by decide +kernel) (env := (aS3370_59).1)
    (xs := (aS3370_59).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3373 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3374) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3373).1 u) (hX : XTyped p (inS 3373).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3374) (hi := 3420) (st := inS 3373) aS3373_60 caS3373_60
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3420) (by decide +kernel) (env := (aS3373_60).1)
    (xs := (aS3373_60).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3420 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3421) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3420).1 u) (hX : XTyped p (inS 3420).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 3421) (pr := 9750) (tgt := 3423) (neg := false) (uni := true)
    (env := (inS 3420).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 3423) (hi := 3425) (st := inS 3420) aS3420_61 caS3420_61
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandX.stop (pc := 3425) (by decide +kernel) (env := (aS3420_61).1)
      (xs := (aS3420_61).2) (by decide +kernel) (by decide +kernel) p1 f1 e1 x1)
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 3422) (tgt := 3420) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 3420) (by decide +kernel) (env := (inS 3420).1)
      (xs := (inS 3420).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN3425 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3426) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3425).1 u) (hX : XTyped p (inS 3425).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 3426) (pr := 9751) (tgt := 3428) (neg := false) (uni := true)
    (env := (inS 3425).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandX.stop (pc := 3428) (by decide +kernel) (env := (inS 3425).1)
      (xs := (inS 3425).2) (by decide +kernel) (by decide +kernel) p0 f0 (envTyped_regs' r0 ht)
        (xTyped_regs r0 hX))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 3427) (tgt := 3425) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 3425) (by decide +kernel) (env := (inS 3425).1)
      (xs := (inS 3425).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))

theorem landN3428 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3429) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3428).1 u) (hX : XTyped p (inS 3428).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3429) (hi := 3446) (st := inS 3428) aS3428_62 caS3428_62
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3446) (by decide +kernel) (env := (aS3428_62).1)
    (xs := (aS3428_62).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN3446 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3447) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3446).1 u) (hX : XTyped p (inS 3446).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3447) (hi := 3463) (st := inS 3446) aS3446_63 caS3446_63
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 3463) (by decide +kernel) (env := (aS3446_63).1)
    (xs := (aS3446_63).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_93 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_94 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_95 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_96 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_97 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_98 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_99 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_100 : SX :=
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
/-- An anchored state of the crossing after site 3590. -/
@[expose] def aS3590_101 : SX :=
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
/-- An anchored state of the crossing after site 4397. -/
@[expose] def aS4397_102 : SX :=
  ([
    (3749, .floatOrNegInf), (3750, .floatOrNegInf), (3747, .floatOrNegInf),
    (3748, .floatOrNegInf), (3745, .floatOrNegInf), (3746, .floatOrNegInf),
    (3743, .floatOrNegInf), (3744, .floatOrNegInf), (3741, .floatOrNegInf),
    (3742, .floatOrNegInf), (3739, .floatOrNegInf), (3740, .floatOrNegInf),
    (3737, .floatOrNegInf), (3738, .floatOrNegInf), (3735, .floatOrNegInf),
    (3736, .floatOrNegInf), (3733, .floatOrNegInf), (3734, .floatOrNegInf),
    (3731, .floatOrNegInf), (3732, .floatOrNegInf), (3729, .floatOrNegInf),
    (3730, .floatOrNegInf), (3727, .floatOrNegInf), (3728, .floatOrNegInf),
    (3725, .floatOrNegInf), (3726, .floatOrNegInf), (3723, .floatOrNegInf),
    (3724, .floatOrNegInf), (3721, .floatOrNegInf), (3722, .floatOrNegInf),
    (3719, .floatOrNegInf), (3720, .floatOrNegInf), (3717, .floatOrNegInf),
    (3718, .floatOrNegInf), (3715, .floatOrNegInf), (3716, .floatOrNegInf),
    (3713, .floatOrNegInf), (3714, .floatOrNegInf), (3711, .floatOrNegInf),
    (3712, .floatOrNegInf), (3709, .floatOrNegInf), (3710, .floatOrNegInf),
    (3707, .floatOrNegInf), (3708, .floatOrNegInf), (3705, .floatOrNegInf),
    (3706, .floatOrNegInf), (3703, .floatOrNegInf), (3704, .floatOrNegInf),
    (3701, .floatOrNegInf), (3702, .floatOrNegInf), (3699, .floatOrNegInf),
    (3700, .floatOrNegInf), (3697, .floatOrNegInf), (3698, .floatOrNegInf),
    (3695, .floatOrNegInf), (3696, .floatOrNegInf), (3693, .floatOrNegInf),
    (3694, .floatOrNegInf), (3691, .floatOrNegInf), (3692, .floatOrNegInf),
    (3689, .floatOrNegInf), (3690, .floatOrNegInf), (3687, .floatOrNegInf),
    (3688, .floatOrNegInf), (8024, .floatPair .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (3619, .floatOrNegInf), (3618, .floatOrNegInf), (3614, .floatOrNegInf),
    (3612, .floatOrNegInf), (3608, .floatOrNegInf), (3606, .floatOrNegInf),
    (3602, .floatOrNegInf), (3600, .floatOrNegInf), (3596, .floatOrNegInf),
    (3594, .floatOrNegInf), (3590, .floatOrNegInf), (3588, .floatOrNegInf),
    (3584, .floatOrNegInf), (3582, .floatOrNegInf), (3578, .floatOrNegInf),
    (3576, .floatOrNegInf), (3572, .floatOrNegInf), (3570, .floatOrNegInf),
    (3566, .floatOrNegInf), (3564, .floatOrNegInf), (3560, .floatOrNegInf),
    (3558, .floatOrNegInf), (3554, .floatOrNegInf), (3552, .floatOrNegInf),
    (3548, .floatOrNegInf), (3546, .floatOrNegInf), (3542, .floatOrNegInf),
    (3540, .floatOrNegInf), (3536, .floatOrNegInf), (3534, .floatOrNegInf),
    (3530, .floatOrNegInf), (3528, .floatOrNegInf), (3523, .floatOrNegInf),
    (3522, .floatOrNegInf), (3518, .floatOrNegInf), (3516, .floatOrNegInf),
    (3512, .floatOrNegInf), (3510, .floatOrNegInf), (3506, .floatOrNegInf),
    (3504, .floatOrNegInf), (3500, .floatOrNegInf), (3498, .floatOrNegInf),
    (3494, .floatOrNegInf), (3492, .floatOrNegInf), (3488, .floatOrNegInf),
    (3486, .floatOrNegInf), (3482, .floatOrNegInf), (3480, .floatOrNegInf),
    (3476, .floatOrNegInf), (3474, .floatOrNegInf), (3470, .floatOrNegInf),
    (3468, .floatOrNegInf), (3464, .floatOrNegInf), (3462, .floatOrNegInf),
    (3458, .floatOrNegInf), (3456, .floatOrNegInf), (3452, .floatOrNegInf),
    (3450, .floatOrNegInf), (3446, .floatOrNegInf), (3444, .floatOrNegInf),
    (3440, .floatOrNegInf), (3438, .floatOrNegInf), (3434, .floatOrNegInf),
    (3432, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32),
    (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (8026, .k 1), (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4397. -/
@[expose] def aS4397_103 : SX :=
  ([
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (3813, .floatOrNegInf), (3814, .floatOrNegInf), (3811, .floatOrNegInf),
    (3812, .floatOrNegInf), (3809, .floatOrNegInf), (3810, .floatOrNegInf),
    (3807, .floatOrNegInf), (3808, .floatOrNegInf), (3805, .floatOrNegInf),
    (3806, .floatOrNegInf), (3803, .floatOrNegInf), (3804, .floatOrNegInf),
    (3801, .floatOrNegInf), (3802, .floatOrNegInf), (3799, .floatOrNegInf),
    (3800, .floatOrNegInf), (3797, .floatOrNegInf), (3798, .floatOrNegInf),
    (3795, .floatOrNegInf), (3796, .floatOrNegInf), (3793, .floatOrNegInf),
    (3794, .floatOrNegInf), (3791, .floatOrNegInf), (3792, .floatOrNegInf),
    (3789, .floatOrNegInf), (3790, .floatOrNegInf), (3787, .floatOrNegInf),
    (3788, .floatOrNegInf), (3785, .floatOrNegInf), (3786, .floatOrNegInf),
    (3783, .floatOrNegInf), (3784, .floatOrNegInf), (3781, .floatOrNegInf),
    (3782, .floatOrNegInf), (3779, .floatOrNegInf), (3780, .floatOrNegInf),
    (3777, .floatOrNegInf), (3778, .floatOrNegInf), (3775, .floatOrNegInf),
    (3776, .floatOrNegInf), (3773, .floatOrNegInf), (3774, .floatOrNegInf),
    (3771, .floatOrNegInf), (3772, .floatOrNegInf), (3769, .floatOrNegInf),
    (3770, .floatOrNegInf), (3767, .floatOrNegInf), (3768, .floatOrNegInf),
    (3765, .floatOrNegInf), (3766, .floatOrNegInf), (3763, .floatOrNegInf),
    (3764, .floatOrNegInf), (3761, .floatOrNegInf), (3762, .floatOrNegInf),
    (3759, .floatOrNegInf), (3760, .floatOrNegInf), (3757, .floatOrNegInf),
    (3758, .floatOrNegInf), (3755, .floatOrNegInf), (3756, .floatOrNegInf),
    (3753, .floatOrNegInf), (3754, .floatOrNegInf), (3751, .floatOrNegInf),
    (3752, .floatOrNegInf), (3749, .floatOrNegInf), (3750, .floatOrNegInf),
    (3747, .floatOrNegInf), (3748, .floatOrNegInf), (3745, .floatOrNegInf),
    (3746, .floatOrNegInf), (3743, .floatOrNegInf), (3744, .floatOrNegInf),
    (3741, .floatOrNegInf), (3742, .floatOrNegInf), (3739, .floatOrNegInf),
    (3740, .floatOrNegInf), (3737, .floatOrNegInf), (3738, .floatOrNegInf),
    (3735, .floatOrNegInf), (3736, .floatOrNegInf), (3733, .floatOrNegInf),
    (3734, .floatOrNegInf), (3731, .floatOrNegInf), (3732, .floatOrNegInf),
    (3729, .floatOrNegInf), (3730, .floatOrNegInf), (3727, .floatOrNegInf),
    (3728, .floatOrNegInf), (3725, .floatOrNegInf), (3726, .floatOrNegInf),
    (3723, .floatOrNegInf), (3724, .floatOrNegInf), (3721, .floatOrNegInf),
    (3722, .floatOrNegInf), (3719, .floatOrNegInf), (3720, .floatOrNegInf),
    (3717, .floatOrNegInf), (3718, .floatOrNegInf), (3715, .floatOrNegInf),
    (3716, .floatOrNegInf), (3713, .floatOrNegInf), (3714, .floatOrNegInf),
    (3711, .floatOrNegInf), (3712, .floatOrNegInf), (3709, .floatOrNegInf),
    (3710, .floatOrNegInf), (3707, .floatOrNegInf), (3708, .floatOrNegInf),
    (3705, .floatOrNegInf), (3706, .floatOrNegInf), (3703, .floatOrNegInf),
    (3704, .floatOrNegInf), (3701, .floatOrNegInf), (3702, .floatOrNegInf),
    (3699, .floatOrNegInf), (3700, .floatOrNegInf), (3697, .floatOrNegInf),
    (3698, .floatOrNegInf), (3695, .floatOrNegInf), (3696, .floatOrNegInf),
    (3693, .floatOrNegInf), (3694, .floatOrNegInf), (3691, .floatOrNegInf),
    (3692, .floatOrNegInf), (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4397. -/
@[expose] def aS4397_104 : SX :=
  ([
    (3841, .floatPair .bf16), (8166, .floatDataPair), (8165, .floatDataPair),
    (8164, .floatDataPair), (8163, .floatDataPair), (8162, .floatDataPair), (1294, .float .f32),
    (1293, .float .f32), (1292, .float .f32), (1291, .float .f32), (1290, .float .f32),
    (1289, .float .f32), (1288, .float .f32), (1287, .float .f32), (1286, .float .f32),
    (1285, .float .f32), (1284, .float .f32), (1283, .float .f32), (1282, .float .f32),
    (1281, .float .f32), (1280, .float .f32), (1279, .float .f32), (1278, .float .f32),
    (1277, .float .f32), (1276, .float .f32), (1275, .float .f32), (1274, .float .f32),
    (1273, .float .f32), (1272, .float .f32), (1271, .float .f32), (1270, .float .f32),
    (1269, .float .f32), (1268, .float .f32), (1267, .float .f32), (1266, .float .f32),
    (1265, .float .f32), (1264, .float .f32), (1263, .float .f32), (8161, .floatDataPair),
    (8160, .floatDataPair), (8159, .floatDataPair), (8158, .floatDataPair),
    (8157, .floatDataPair), (8156, .floatDataPair), (8155, .floatDataPair),
    (8154, .floatDataPair), (1262, .float .f32), (1261, .float .f32), (1260, .float .f32),
    (1259, .float .f32), (1258, .float .f32), (1257, .float .f32), (1256, .float .f32),
    (1255, .float .f32), (1254, .float .f32), (1253, .float .f32), (1252, .float .f32),
    (1251, .float .f32), (1250, .float .f32), (1249, .float .f32), (1248, .float .f32),
    (1247, .float .f32), (1246, .float .f32), (1245, .float .f32), (1244, .float .f32),
    (1243, .float .f32), (1242, .float .f32), (1241, .float .f32), (1240, .float .f32),
    (1239, .float .f32), (1238, .float .f32), (1237, .float .f32), (1236, .float .f32),
    (1235, .float .f32), (1234, .float .f32), (1233, .float .f32), (1232, .float .f32),
    (1231, .float .f32), (3813, .floatOrNegInf), (3814, .floatOrNegInf), (3811, .floatOrNegInf),
    (3812, .floatOrNegInf), (3809, .floatOrNegInf), (3810, .floatOrNegInf),
    (3807, .floatOrNegInf), (3808, .floatOrNegInf), (3805, .floatOrNegInf),
    (3806, .floatOrNegInf), (3803, .floatOrNegInf), (3804, .floatOrNegInf),
    (3801, .floatOrNegInf), (3802, .floatOrNegInf), (3799, .floatOrNegInf),
    (3800, .floatOrNegInf), (3797, .floatOrNegInf), (3798, .floatOrNegInf),
    (3795, .floatOrNegInf), (3796, .floatOrNegInf), (3793, .floatOrNegInf),
    (3794, .floatOrNegInf), (3791, .floatOrNegInf), (3792, .floatOrNegInf),
    (3789, .floatOrNegInf), (3790, .floatOrNegInf), (3787, .floatOrNegInf),
    (3788, .floatOrNegInf), (3785, .floatOrNegInf), (3786, .floatOrNegInf),
    (3783, .floatOrNegInf), (3784, .floatOrNegInf), (3781, .floatOrNegInf),
    (3782, .floatOrNegInf), (3779, .floatOrNegInf), (3780, .floatOrNegInf),
    (3777, .floatOrNegInf), (3778, .floatOrNegInf), (3775, .floatOrNegInf),
    (3776, .floatOrNegInf), (3773, .floatOrNegInf), (3774, .floatOrNegInf),
    (3771, .floatOrNegInf), (3772, .floatOrNegInf), (3769, .floatOrNegInf),
    (3770, .floatOrNegInf), (3767, .floatOrNegInf), (3768, .floatOrNegInf),
    (3765, .floatOrNegInf), (3766, .floatOrNegInf), (3763, .floatOrNegInf),
    (3764, .floatOrNegInf), (3761, .floatOrNegInf), (3762, .floatOrNegInf),
    (3759, .floatOrNegInf), (3760, .floatOrNegInf), (3757, .floatOrNegInf),
    (3758, .floatOrNegInf), (3755, .floatOrNegInf), (3756, .floatOrNegInf),
    (3753, .floatOrNegInf), (3754, .floatOrNegInf), (3751, .floatOrNegInf),
    (3752, .floatOrNegInf), (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4397. -/
@[expose] def aS4397_105 : SX :=
  ([
    (3865, .floatPair .bf16), (8178, .floatDataPair), (1358, .float .f32), (1357, .float .f32),
    (1356, .float .f32), (1355, .float .f32), (1354, .float .f32), (1353, .float .f32),
    (1352, .float .f32), (1351, .float .f32), (1350, .float .f32), (1349, .float .f32),
    (1348, .float .f32), (1347, .float .f32), (1346, .float .f32), (1345, .float .f32),
    (1344, .float .f32), (1343, .float .f32), (1342, .float .f32), (1341, .float .f32),
    (1340, .float .f32), (1339, .float .f32), (1338, .float .f32), (1337, .float .f32),
    (1336, .float .f32), (1335, .float .f32), (1334, .float .f32), (1333, .float .f32),
    (1332, .float .f32), (1331, .float .f32), (1330, .float .f32), (1329, .float .f32),
    (1328, .float .f32), (1327, .float .f32), (8177, .floatDataPair), (8176, .floatDataPair),
    (8175, .floatDataPair), (8174, .floatDataPair), (8173, .floatDataPair),
    (8172, .floatDataPair), (8171, .floatDataPair), (8170, .floatDataPair), (1326, .float .f32),
    (1325, .float .f32), (1324, .float .f32), (1323, .float .f32), (1322, .float .f32),
    (1321, .float .f32), (1320, .float .f32), (1319, .float .f32), (1318, .float .f32),
    (1317, .float .f32), (1316, .float .f32), (1315, .float .f32), (1314, .float .f32),
    (1313, .float .f32), (1312, .float .f32), (1311, .float .f32), (1310, .float .f32),
    (1309, .float .f32), (1308, .float .f32), (1307, .float .f32), (1306, .float .f32),
    (1305, .float .f32), (1304, .float .f32), (1303, .float .f32), (1302, .float .f32),
    (1301, .float .f32), (1300, .float .f32), (1299, .float .f32), (1298, .float .f32),
    (1297, .float .f32), (1296, .float .f32), (1295, .float .f32), (8169, .floatDataPair),
    (8168, .floatDataPair), (8167, .floatDataPair), (8166, .floatDataPair),
    (8165, .floatDataPair), (8164, .floatDataPair), (8163, .floatDataPair),
    (8162, .floatDataPair), (1294, .float .f32), (1293, .float .f32), (1292, .float .f32),
    (1291, .float .f32), (1290, .float .f32), (1289, .float .f32), (1288, .float .f32),
    (1287, .float .f32), (1286, .float .f32), (1285, .float .f32), (1284, .float .f32),
    (1283, .float .f32), (1282, .float .f32), (1281, .float .f32), (1280, .float .f32),
    (1279, .float .f32), (1278, .float .f32), (1277, .float .f32), (1276, .float .f32),
    (1275, .float .f32), (1274, .float .f32), (1273, .float .f32), (1272, .float .f32),
    (1271, .float .f32), (1270, .float .f32), (1269, .float .f32), (1268, .float .f32),
    (1267, .float .f32), (1266, .float .f32), (1265, .float .f32), (1264, .float .f32),
    (1263, .float .f32), (8161, .floatDataPair), (8160, .floatDataPair), (8159, .floatDataPair),
    (8158, .floatDataPair), (8157, .floatDataPair), (8156, .floatDataPair),
    (8155, .floatDataPair), (8154, .floatDataPair), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4397. -/
@[expose] def aS4397_106 : SX :=
  ([
    (3894, .floatData .f32), (3893, .floatData .f32), (3892, .floatData .f32),
    (3891, .floatData .f32), (3890, .floatData .f32), (3889, .floatData .f32),
    (3888, .floatData .f32), (3887, .floatData .f32), (3886, .floatData .f32),
    (3885, .floatData .f32), (3884, .floatData .f32), (3883, .floatData .f32),
    (3882, .floatData .f32), (3881, .floatData .f32), (3880, .floatData .f32),
    (3879, .floatData .f32), (8185, .floatDataPair), (8184, .floatDataPair),
    (8183, .floatDataPair), (8182, .floatDataPair), (8181, .floatDataPair),
    (8180, .floatDataPair), (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1334, .float .f32),
    (1333, .float .f32), (1332, .float .f32), (1331, .float .f32), (1330, .float .f32),
    (1329, .float .f32), (1328, .float .f32), (1327, .float .f32), (8177, .floatDataPair),
    (8176, .floatDataPair), (8175, .floatDataPair), (8174, .floatDataPair),
    (8173, .floatDataPair), (8172, .floatDataPair), (8171, .floatDataPair),
    (8170, .floatDataPair), (1326, .float .f32), (1325, .float .f32), (1324, .float .f32),
    (1323, .float .f32), (1322, .float .f32), (1321, .float .f32), (1320, .float .f32),
    (1319, .float .f32), (1318, .float .f32), (1317, .float .f32), (1316, .float .f32),
    (1315, .float .f32), (1314, .float .f32), (1313, .float .f32), (1312, .float .f32),
    (1311, .float .f32), (1310, .float .f32), (1309, .float .f32), (1308, .float .f32),
    (1307, .float .f32), (1306, .float .f32), (1305, .float .f32), (1304, .float .f32),
    (1303, .float .f32), (1302, .float .f32), (1301, .float .f32), (1300, .float .f32),
    (1299, .float .f32), (1298, .float .f32), (1297, .float .f32), (1296, .float .f32),
    (1295, .float .f32), (8169, .floatDataPair), (8168, .floatDataPair), (8167, .floatDataPair),
    (8166, .floatDataPair), (8165, .floatDataPair), (8164, .floatDataPair),
    (8163, .floatDataPair), (8162, .floatDataPair), (1294, .float .f32), (1293, .float .f32),
    (1292, .float .f32), (1291, .float .f32), (1290, .float .f32), (1289, .float .f32),
    (1288, .float .f32), (1287, .float .f32), (1286, .float .f32), (1285, .float .f32),
    (1284, .float .f32), (1283, .float .f32), (1282, .float .f32), (1281, .float .f32),
    (1280, .float .f32), (1279, .float .f32), (1278, .float .f32), (1277, .float .f32),
    (1276, .float .f32), (1275, .float .f32), (1274, .float .f32), (1273, .float .f32),
    (1272, .float .f32), (1271, .float .f32), (1270, .float .f32), (1269, .float .f32),
    (1268, .float .f32), (1267, .float .f32), (1266, .float .f32), (1265, .float .f32),
    (1264, .float .f32), (1263, .float .f32), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4826. -/
@[expose] def aS4826_107 : SX :=
  ([
    (3910, .floatData .f32), (3909, .floatData .f32), (3908, .floatData .f32),
    (3907, .floatData .f32), (3906, .floatData .f32), (3905, .floatData .f32),
    (3904, .floatData .f32), (3903, .floatData .f32), (3902, .floatData .f32),
    (3901, .floatData .f32), (3900, .floatData .f32), (3899, .floatData .f32),
    (3898, .floatData .f32), (3897, .floatData .f32), (3896, .floatData .f32),
    (3895, .floatData .f32), (8185, .floatDataPair), (8184, .floatDataPair),
    (8183, .floatDataPair), (8182, .floatDataPair), (8181, .floatDataPair),
    (8180, .floatDataPair), (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1334, .float .f32),
    (1333, .float .f32), (1332, .float .f32), (1331, .float .f32), (1330, .float .f32),
    (1329, .float .f32), (1328, .float .f32), (1327, .float .f32), (8177, .floatDataPair),
    (8176, .floatDataPair), (8175, .floatDataPair), (8174, .floatDataPair),
    (8173, .floatDataPair), (8172, .floatDataPair), (8171, .floatDataPair),
    (8170, .floatDataPair), (1326, .float .f32), (1325, .float .f32), (1324, .float .f32),
    (1323, .float .f32), (1322, .float .f32), (1321, .float .f32), (1320, .float .f32),
    (1319, .float .f32), (1318, .float .f32), (1317, .float .f32), (1316, .float .f32),
    (1315, .float .f32), (1314, .float .f32), (1313, .float .f32), (1312, .float .f32),
    (1311, .float .f32), (1310, .float .f32), (1309, .float .f32), (1308, .float .f32),
    (1307, .float .f32), (1306, .float .f32), (1305, .float .f32), (1304, .float .f32),
    (1303, .float .f32), (1302, .float .f32), (1301, .float .f32), (1300, .float .f32),
    (1299, .float .f32), (1298, .float .f32), (1297, .float .f32), (1296, .float .f32),
    (1295, .float .f32), (1294, .float .f32), (1293, .float .f32), (1292, .float .f32),
    (1291, .float .f32), (1290, .float .f32), (1289, .float .f32), (1288, .float .f32),
    (1287, .float .f32), (1286, .float .f32), (1285, .float .f32), (1284, .float .f32),
    (1283, .float .f32), (1282, .float .f32), (1281, .float .f32), (1280, .float .f32),
    (1279, .float .f32), (1278, .float .f32), (1277, .float .f32), (1276, .float .f32),
    (1275, .float .f32), (1274, .float .f32), (1273, .float .f32), (1272, .float .f32),
    (1271, .float .f32), (1270, .float .f32), (1269, .float .f32), (1268, .float .f32),
    (1267, .float .f32), (1266, .float .f32), (1265, .float .f32), (1264, .float .f32),
    (1263, .float .f32), (1262, .float .f32), (1261, .float .f32), (1260, .float .f32),
    (1259, .float .f32), (1258, .float .f32), (1257, .float .f32), (1256, .float .f32),
    (1255, .float .f32), (1254, .float .f32), (1253, .float .f32), (1252, .float .f32),
    (1251, .float .f32), (1250, .float .f32), (1249, .float .f32), (1248, .float .f32),
    (1247, .float .f32), (1246, .float .f32), (1245, .float .f32), (1244, .float .f32),
    (1243, .float .f32), (1242, .float .f32), (1241, .float .f32), (1240, .float .f32),
    (1239, .float .f32), (1238, .float .f32), (1237, .float .f32), (1236, .float .f32),
    (1235, .float .f32), (1234, .float .f32), (1233, .float .f32), (1232, .float .f32),
    (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4835. -/
@[expose] def aS4835_108 : SX :=
  ([
    (3926, .floatData .f32), (3925, .floatData .f32), (3924, .floatData .f32),
    (3923, .floatData .f32), (3922, .floatData .f32), (3921, .floatData .f32),
    (3920, .floatData .f32), (3919, .floatData .f32), (3918, .floatData .f32),
    (3917, .floatData .f32), (3916, .floatData .f32), (3915, .floatData .f32),
    (3914, .floatData .f32), (3913, .floatData .f32), (3912, .floatData .f32),
    (3911, .floatData .f32), (8185, .floatDataPair), (8184, .floatDataPair),
    (8183, .floatDataPair), (8182, .floatDataPair), (8181, .floatDataPair),
    (8180, .floatDataPair), (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1334, .float .f32),
    (1333, .float .f32), (1332, .float .f32), (1331, .float .f32), (1330, .float .f32),
    (1329, .float .f32), (1328, .float .f32), (1327, .float .f32), (1326, .float .f32),
    (1325, .float .f32), (1324, .float .f32), (1323, .float .f32), (1322, .float .f32),
    (1321, .float .f32), (1320, .float .f32), (1319, .float .f32), (1318, .float .f32),
    (1317, .float .f32), (1316, .float .f32), (1315, .float .f32), (1314, .float .f32),
    (1313, .float .f32), (1312, .float .f32), (1311, .float .f32), (1310, .float .f32),
    (1309, .float .f32), (1308, .float .f32), (1307, .float .f32), (1306, .float .f32),
    (1305, .float .f32), (1304, .float .f32), (1303, .float .f32), (1302, .float .f32),
    (1301, .float .f32), (1300, .float .f32), (1299, .float .f32), (1298, .float .f32),
    (1297, .float .f32), (1296, .float .f32), (1295, .float .f32), (1294, .float .f32),
    (1293, .float .f32), (1292, .float .f32), (1291, .float .f32), (1290, .float .f32),
    (1289, .float .f32), (1288, .float .f32), (1287, .float .f32), (1286, .float .f32),
    (1285, .float .f32), (1284, .float .f32), (1283, .float .f32), (1282, .float .f32),
    (1281, .float .f32), (1280, .float .f32), (1279, .float .f32), (1278, .float .f32),
    (1277, .float .f32), (1276, .float .f32), (1275, .float .f32), (1274, .float .f32),
    (1273, .float .f32), (1272, .float .f32), (1271, .float .f32), (1270, .float .f32),
    (1269, .float .f32), (1268, .float .f32), (1267, .float .f32), (1266, .float .f32),
    (1265, .float .f32), (1264, .float .f32), (1263, .float .f32), (1262, .float .f32),
    (1261, .float .f32), (1260, .float .f32), (1259, .float .f32), (1258, .float .f32),
    (1257, .float .f32), (1256, .float .f32), (1255, .float .f32), (1254, .float .f32),
    (1253, .float .f32), (1252, .float .f32), (1251, .float .f32), (1250, .float .f32),
    (1249, .float .f32), (1248, .float .f32), (1247, .float .f32), (1246, .float .f32),
    (1245, .float .f32), (1244, .float .f32), (1243, .float .f32), (1242, .float .f32),
    (1241, .float .f32), (1240, .float .f32), (1239, .float .f32), (1238, .float .f32),
    (1237, .float .f32), (1236, .float .f32), (1235, .float .f32), (1234, .float .f32),
    (1233, .float .f32), (1232, .float .f32), (1231, .float .f32), (1230, .float .f32),
    (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32),
    (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4845. -/
@[expose] def aS4845_109 : SX :=
  ([
    (8185, .floatDataPair), (8184, .floatDataPair), (8183, .floatDataPair),
    (8182, .floatDataPair), (8181, .floatDataPair), (8180, .floatDataPair),
    (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32), (1357, .float .f32),
    (1356, .float .f32), (1355, .float .f32), (1354, .float .f32), (1353, .float .f32),
    (1352, .float .f32), (1351, .float .f32), (1350, .float .f32), (1349, .float .f32),
    (1348, .float .f32), (1347, .float .f32), (1346, .float .f32), (1345, .float .f32),
    (1344, .float .f32), (1343, .float .f32), (1342, .float .f32), (1341, .float .f32),
    (1340, .float .f32), (1339, .float .f32), (1338, .float .f32), (1337, .float .f32),
    (1336, .float .f32), (1335, .float .f32), (1334, .float .f32), (1333, .float .f32),
    (1332, .float .f32), (1331, .float .f32), (1330, .float .f32), (1329, .float .f32),
    (1328, .float .f32), (1327, .float .f32), (1326, .float .f32), (1325, .float .f32),
    (1324, .float .f32), (1323, .float .f32), (1322, .float .f32), (1321, .float .f32),
    (1320, .float .f32), (1319, .float .f32), (1318, .float .f32), (1317, .float .f32),
    (1316, .float .f32), (1315, .float .f32), (1314, .float .f32), (1313, .float .f32),
    (1312, .float .f32), (1311, .float .f32), (1310, .float .f32), (1309, .float .f32),
    (1308, .float .f32), (1307, .float .f32), (1306, .float .f32), (1305, .float .f32),
    (1304, .float .f32), (1303, .float .f32), (1302, .float .f32), (1301, .float .f32),
    (1300, .float .f32), (1299, .float .f32), (1298, .float .f32), (1297, .float .f32),
    (1296, .float .f32), (1295, .float .f32), (1294, .float .f32), (1293, .float .f32),
    (1292, .float .f32), (1291, .float .f32), (1290, .float .f32), (1289, .float .f32),
    (1288, .float .f32), (1287, .float .f32), (1286, .float .f32), (1285, .float .f32),
    (1284, .float .f32), (1283, .float .f32), (1282, .float .f32), (1281, .float .f32),
    (1280, .float .f32), (1279, .float .f32), (1278, .float .f32), (1277, .float .f32),
    (1276, .float .f32), (1275, .float .f32), (1274, .float .f32), (1273, .float .f32),
    (1272, .float .f32), (1271, .float .f32), (1270, .float .f32), (1269, .float .f32),
    (1268, .float .f32), (1267, .float .f32), (1266, .float .f32), (1265, .float .f32),
    (1264, .float .f32), (1263, .float .f32), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4847. -/
@[expose] def aS4847_110 : SX :=
  ([
    (3943, .floatData .f32), (3942, .floatData .f32), (3941, .floatData .f32),
    (3940, .floatData .f32), (3939, .floatData .f32), (3938, .floatData .f32),
    (3937, .floatData .f32), (3936, .floatData .f32), (3935, .floatData .f32),
    (3934, .floatData .f32), (3933, .floatData .f32), (3932, .floatData .f32),
    (3931, .floatData .f32), (3930, .floatData .f32), (3929, .floatData .f32),
    (3928, .floatData .f32), (1358, .float .f32), (1357, .float .f32), (1356, .float .f32),
    (1355, .float .f32), (1354, .float .f32), (1353, .float .f32), (1352, .float .f32),
    (1351, .float .f32), (1350, .float .f32), (1349, .float .f32), (1348, .float .f32),
    (1347, .float .f32), (1346, .float .f32), (1345, .float .f32), (1344, .float .f32),
    (1343, .float .f32), (1342, .float .f32), (1341, .float .f32), (1340, .float .f32),
    (1339, .float .f32), (1338, .float .f32), (1337, .float .f32), (1336, .float .f32),
    (1335, .float .f32), (1334, .float .f32), (1333, .float .f32), (1332, .float .f32),
    (1331, .float .f32), (1330, .float .f32), (1329, .float .f32), (1328, .float .f32),
    (1327, .float .f32), (1326, .float .f32), (1325, .float .f32), (1324, .float .f32),
    (1323, .float .f32), (1322, .float .f32), (1321, .float .f32), (1320, .float .f32),
    (1319, .float .f32), (1318, .float .f32), (1317, .float .f32), (1316, .float .f32),
    (1315, .float .f32), (1314, .float .f32), (1313, .float .f32), (1312, .float .f32),
    (1311, .float .f32), (1310, .float .f32), (1309, .float .f32), (1308, .float .f32),
    (1307, .float .f32), (1306, .float .f32), (1305, .float .f32), (1304, .float .f32),
    (1303, .float .f32), (1302, .float .f32), (1301, .float .f32), (1300, .float .f32),
    (1299, .float .f32), (1298, .float .f32), (1297, .float .f32), (1296, .float .f32),
    (1295, .float .f32), (1294, .float .f32), (1293, .float .f32), (1292, .float .f32),
    (1291, .float .f32), (1290, .float .f32), (1289, .float .f32), (1288, .float .f32),
    (1287, .float .f32), (1286, .float .f32), (1285, .float .f32), (1284, .float .f32),
    (1283, .float .f32), (1282, .float .f32), (1281, .float .f32), (1280, .float .f32),
    (1279, .float .f32), (1278, .float .f32), (1277, .float .f32), (1276, .float .f32),
    (1275, .float .f32), (1274, .float .f32), (1273, .float .f32), (1272, .float .f32),
    (1271, .float .f32), (1270, .float .f32), (1269, .float .f32), (1268, .float .f32),
    (1267, .float .f32), (1266, .float .f32), (1265, .float .f32), (1264, .float .f32),
    (1263, .float .f32), (1262, .float .f32), (1261, .float .f32), (1260, .float .f32),
    (1259, .float .f32), (1258, .float .f32), (1257, .float .f32), (1256, .float .f32),
    (1255, .float .f32), (1254, .float .f32), (1253, .float .f32), (1252, .float .f32),
    (1251, .float .f32), (1250, .float .f32), (1249, .float .f32), (1248, .float .f32),
    (1247, .float .f32), (1246, .float .f32), (1245, .float .f32), (1244, .float .f32),
    (1243, .float .f32), (1242, .float .f32), (1241, .float .f32), (1240, .float .f32),
    (1239, .float .f32), (1238, .float .f32), (1237, .float .f32), (1236, .float .f32),
    (1235, .float .f32), (1234, .float .f32), (1233, .float .f32), (1232, .float .f32),
    (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4859. -/
@[expose] def aS4859_111 : SX :=
  ([
    prdS 624, (1062, .bits 32), (2535, .bits 32), (1358, .float .f32), (1357, .float .f32),
    (1356, .float .f32), (1355, .float .f32), (1354, .float .f32), (1353, .float .f32),
    (1352, .float .f32), (1351, .float .f32), (1350, .float .f32), (1349, .float .f32),
    (1348, .float .f32), (1347, .float .f32), (1346, .float .f32), (1345, .float .f32),
    (1344, .float .f32), (1343, .float .f32), (1342, .float .f32), (1341, .float .f32),
    (1340, .float .f32), (1339, .float .f32), (1338, .float .f32), (1337, .float .f32),
    (1336, .float .f32), (1335, .float .f32), (1334, .float .f32), (1333, .float .f32),
    (1332, .float .f32), (1331, .float .f32), (1330, .float .f32), (1329, .float .f32),
    (1328, .float .f32), (1327, .float .f32), (1326, .float .f32), (1325, .float .f32),
    (1324, .float .f32), (1323, .float .f32), (1322, .float .f32), (1321, .float .f32),
    (1320, .float .f32), (1319, .float .f32), (1318, .float .f32), (1317, .float .f32),
    (1316, .float .f32), (1315, .float .f32), (1314, .float .f32), (1313, .float .f32),
    (1312, .float .f32), (1311, .float .f32), (1310, .float .f32), (1309, .float .f32),
    (1308, .float .f32), (1307, .float .f32), (1306, .float .f32), (1305, .float .f32),
    (1304, .float .f32), (1303, .float .f32), (1302, .float .f32), (1301, .float .f32),
    (1300, .float .f32), (1299, .float .f32), (1298, .float .f32), (1297, .float .f32),
    (1296, .float .f32), (1295, .float .f32), (1294, .float .f32), (1293, .float .f32),
    (1292, .float .f32), (1291, .float .f32), (1290, .float .f32), (1289, .float .f32),
    (1288, .float .f32), (1287, .float .f32), (1286, .float .f32), (1285, .float .f32),
    (1284, .float .f32), (1283, .float .f32), (1282, .float .f32), (1281, .float .f32),
    (1280, .float .f32), (1279, .float .f32), (1278, .float .f32), (1277, .float .f32),
    (1276, .float .f32), (1275, .float .f32), (1274, .float .f32), (1273, .float .f32),
    (1272, .float .f32), (1271, .float .f32), (1270, .float .f32), (1269, .float .f32),
    (1268, .float .f32), (1267, .float .f32), (1266, .float .f32), (1265, .float .f32),
    (1264, .float .f32), (1263, .float .f32), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4859. -/
@[expose] def aS4859_112 : SX :=
  ([
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4859. -/
@[expose] def aS4859_113 : SX :=
  ([
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4867. -/
@[expose] def aS4867_114 : SX :=
  ([
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4874. -/
@[expose] def aS4874_115 : SX :=
  ([
    (8287, .floatPair .f32), (8285, .floatPair .f32), (8283, .floatPair .f32),
    (8281, .floatPair .f32), (1062, .bits 32), (2535, .bits 32), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1230, .float .f32),
    (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32),
    (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4874. -/
@[expose] def aS4874_116 : SX :=
  ([
    (7253, .bits 32), (7258, .bits 32), prdS 630, (1360, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1062, .bits 32), (2535, .bits 32), (1230, .float .f32),
    (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32), (1226, .bits 32), prdS 441,
    (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
/-- An anchored state of the crossing after site 4874. -/
@[expose] def aS4874_117 : SX :=
  ([
    prdS 643, (1491, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1062, .bits 32), (2535, .bits 32), (1230, .float .f32), (7256, .floatOrNegInf), prdS 441,
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 4874. -/
@[expose] def aS4874_118 : SX :=
  ([
    prdS 652, (7151, .bits 32), (7257, .float .f32), (7256, .floatOrNegInf), prdS 441,
    (1215, .bits 32)],
  [])
/-- An anchored state of the crossing after site 4874. -/
@[expose] def aS4874_119 : SX :=
  ([
    (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)],
  [
    (8692, .k 1), (7133, .k 0)])
/-- An anchored state of the crossing after site 4874. -/
@[expose] def aS4874_120 : SX :=
  ([
    (4037, .bits 32), (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32),
    (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)],
  [
    (7896, .k 3), (7132, .k 0)])
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
theorem caS3590_93 : chkA 3591 3691 (inS 3590) aS3590_93 = true := by
  decide +kernel
theorem caS3590_94 : chkA 3691 3791 (aS3590_93) aS3590_94 = true := by
  decide +kernel
theorem caS3590_95 : chkA 3791 3891 (aS3590_94) aS3590_95 = true := by
  decide +kernel
theorem caS3590_96 : chkA 3891 3991 (aS3590_95) aS3590_96 = true := by
  decide +kernel
theorem caS3590_97 : chkA 3991 4091 (aS3590_96) aS3590_97 = true := by
  decide +kernel
theorem caS3590_98 : chkA 4091 4191 (aS3590_97) aS3590_98 = true := by
  decide +kernel
theorem caS3590_99 : chkA 4191 4291 (aS3590_98) aS3590_99 = true := by
  decide +kernel
theorem caS3590_100 : chkA 4291 4391 (aS3590_99) aS3590_100 = true := by
  decide +kernel
theorem caS3590_101 : chkA 4391 4397 (aS3590_100) aS3590_101 = true := by
  decide +kernel
theorem caS4397_102 : chkA 4398 4498 (inS 4397) aS4397_102 = true := by
  decide +kernel
theorem caS4397_103 : chkA 4498 4598 (aS4397_102) aS4397_103 = true := by
  decide +kernel
theorem caS4397_104 : chkA 4598 4698 (aS4397_103) aS4397_104 = true := by
  decide +kernel
theorem caS4397_105 : chkA 4698 4798 (aS4397_104) aS4397_105 = true := by
  decide +kernel
theorem caS4397_106 : chkA 4798 4826 (aS4397_105) aS4397_106 = true := by
  decide +kernel
theorem caS4826_107 : chkA 4827 4835 (inS 4826) aS4826_107 = true := by
  decide +kernel
theorem caS4835_108 : chkA 4836 4844 (inS 4835) aS4835_108 = true := by
  decide +kernel
theorem caS4845_109 : chkA 4846 4847 (inS 4845) aS4845_109 = true := by
  decide +kernel
theorem caS4847_110 : chkA 4848 4856 (inS 4847) aS4847_110 = true := by
  decide +kernel
theorem caS4859_111 : chkA 4860 4861 (inS 4859) aS4859_111 = true := by
  decide +kernel
theorem caS4859_112 : chkA 4868 4874 (aS4859_111) aS4859_112 = true := by
  decide +kernel
theorem caS4859_113 : chkA 4862 4867 (aS4859_111) aS4859_113 = true := by
  decide +kernel
theorem caS4867_114 : chkA 4868 4874 (inS 4867) aS4867_114 = true := by
  decide +kernel
theorem caS4874_115 : chkA 4877 4977 (inS 4874) aS4874_115 = true := by
  decide +kernel
theorem caS4874_116 : chkA 4977 5024 (aS4874_115) aS4874_116 = true := by
  decide +kernel
theorem caS4874_117 : chkA 6654 6656 (aS4874_116) aS4874_117 = true := by
  decide +kernel
theorem caS4874_118 : chkA 7605 7614 (aS4874_117) aS4874_118 = true := by
  decide +kernel
theorem caS4874_119 : chkA 6657 6676 (aS4874_117) aS4874_119 = true := by
  decide +kernel
theorem caS4874_120 : chkA 5025 5109 (aS4874_116) aS4874_120 = true := by
  decide +kernel
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section

theorem landN3590 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 3591) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 3590).1 u) (hX : XTyped p (inS 3590).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 3591) (hi := 3691) (st := inS 3590) aS3590_93 caS3590_93
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandS.runA hp (lo := 3691) (hi := 3791) (st := aS3590_93) aS3590_94 caS3590_94
    p0 f0 s0 a0 e0 x0 fun _ p1 f1 s1 a1 e1 x1 =>
  LandS.runA hp (lo := 3791) (hi := 3891) (st := aS3590_94) aS3590_95 caS3590_95
    p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
  LandS.runA hp (lo := 3891) (hi := 3991) (st := aS3590_95) aS3590_96 caS3590_96
    p2 f2 s2 a2 e2 x2 fun _ p3 f3 s3 a3 e3 x3 =>
  LandS.runA hp (lo := 3991) (hi := 4091) (st := aS3590_96) aS3590_97 caS3590_97
    p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
  LandS.runA hp (lo := 4091) (hi := 4191) (st := aS3590_97) aS3590_98 caS3590_98
    p4 f4 s4 a4 e4 x4 fun _ p5 f5 s5 a5 e5 x5 =>
  LandS.runA hp (lo := 4191) (hi := 4291) (st := aS3590_98) aS3590_99 caS3590_99
    p5 f5 s5 a5 e5 x5 fun _ p6 f6 s6 a6 e6 x6 =>
  LandS.runA hp (lo := 4291) (hi := 4391) (st := aS3590_99) aS3590_100 caS3590_100
    p6 f6 s6 a6 e6 x6 fun _ p7 f7 s7 a7 e7 x7 =>
  LandS.runA hp (lo := 4391) (hi := 4397) (st := aS3590_100) aS3590_101 caS3590_101
    p7 f7 s7 a7 e7 x7 fun _ p8 f8 s8 a8 e8 x8 =>
  LandX.stop (pc := 4397) (by decide +kernel) (env := (aS3590_101).1)
    (xs := (aS3590_101).2) (by decide +kernel) (by decide +kernel) p8 f8 e8 x8

theorem landN4397 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4398) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4397).1 u) (hX : XTyped p (inS 4397).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4398) (hi := 4498) (st := inS 4397) aS4397_102 caS4397_102
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandS.runA hp (lo := 4498) (hi := 4598) (st := aS4397_102) aS4397_103 caS4397_103
    p0 f0 s0 a0 e0 x0 fun _ p1 f1 s1 a1 e1 x1 =>
  LandS.runA hp (lo := 4598) (hi := 4698) (st := aS4397_103) aS4397_104 caS4397_104
    p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
  LandS.runA hp (lo := 4698) (hi := 4798) (st := aS4397_104) aS4397_105 caS4397_105
    p2 f2 s2 a2 e2 x2 fun _ p3 f3 s3 a3 e3 x3 =>
  LandS.runA hp (lo := 4798) (hi := 4826) (st := aS4397_105) aS4397_106 caS4397_106
    p3 f3 s3 a3 e3 x3 fun _ p4 f4 s4 a4 e4 x4 =>
  LandX.stop (pc := 4826) (by decide +kernel) (env := (aS4397_106).1)
    (xs := (aS4397_106).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4

theorem landN4826 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4827) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4826).1 u) (hX : XTyped p (inS 4826).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4827) (hi := 4835) (st := inS 4826) aS4826_107 caS4826_107
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 4835) (by decide +kernel) (env := (aS4826_107).1)
    (xs := (aS4826_107).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN4835 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4836) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4835).1 u) (hX : XTyped p (inS 4835).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4836) (hi := 4844) (st := inS 4835) aS4835_108 caS4835_108
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 4844) (by decide +kernel) (env := (aS4835_108).1)
    (xs := (aS4835_108).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN4844 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4845) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 4844).1 u) (hX : XTyped p (inS 4844).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 4845) (by decide +kernel) (env := (inS 4844).1)
    (xs := (inS 4844).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN4845 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4846) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4845).1 u) (hX : XTyped p (inS 4845).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4846) (hi := 4847) (st := inS 4845) aS4845_109 caS4845_109
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 4847) (by decide +kernel) (env := (aS4845_109).1)
    (xs := (aS4845_109).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN4847 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4848) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4847).1 u) (hX : XTyped p (inS 4847).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4848) (hi := 4856) (st := inS 4847) aS4847_110 caS4847_110
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 4856) (by decide +kernel) (env := (aS4847_110).1)
    (xs := (aS4847_110).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN4856 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4857) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 4856).1 u) (hX : XTyped p (inS 4856).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 4857) (by decide +kernel) (env := (inS 4856).1)
    (xs := (inS 4856).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN4857 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4858) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 4857).1 u) (hX : XTyped p (inS 4857).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 4858) (by decide +kernel) (env := (inS 4857).1)
    (xs := (inS 4857).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN4858 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (_hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4859) (hf : u.fault = none) (_hsub : u.sub = 0)
    (_hac : u.acc = []) (ht : EnvTyped (inS 4858).1 u) (hX : XTyped p (inS 4858).2 u) :
    LandS p L g u :=
  LandX.stop (pc := 4859) (by decide +kernel) (env := (inS 4858).1)
    (xs := (inS 4858).2) (by decide +kernel) (by decide +kernel) hpc hf ht hX

theorem landN4859 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4860) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4859).1 u) (hX : XTyped p (inS 4859).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4860) (hi := 4861) (st := inS 4859) aS4859_111 caS4859_111
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.gbra (pc := 4861) (pr := 624) (tgt := 4868) (neg := false) (uni := false)
    (env := (aS4859_111).1) (by decide +kernel) (by decide +kernel) p0 f0 e0 s0 a0
    (fun _ p1 f1 r1 s1 a1 =>
    LandS.runA hp (lo := 4868) (hi := 4874) (st := aS4859_111) aS4859_112 caS4859_112
      p1 f1 s1 a1 (envTyped_regs' r1 e0) (xTyped_regs r1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 4874) (by decide +kernel) (env := (aS4859_112).1)
      (xs := (aS4859_112).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)
    (fun _ q1 g1 w1 t1 b1 =>
    LandS.runA hp (lo := 4862) (hi := 4867) (st := aS4859_111) aS4859_113 caS4859_113
      q1 g1 t1 b1 (envTyped_regs' w1 e0) (xTyped_regs w1 x0) fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.stop (pc := 4867) (by decide +kernel) (env := (aS4859_113).1)
      (xs := (aS4859_113).2) (by decide +kernel) (by decide +kernel) p2 f2 e2 x2)

theorem landN4867 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4868) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4867).1 u) (hX : XTyped p (inS 4867).2 u) :
    LandS p L g u :=
  LandS.runA hp (lo := 4868) (hi := 4874) (st := inS 4867) aS4867_114 caS4867_114
    hpc hf hsub hac ht hX fun _ p0 f0 s0 a0 e0 x0 =>
  LandX.stop (pc := 4874) (by decide +kernel) (env := (aS4867_114).1)
    (xs := (aS4867_114).2) (by decide +kernel) (by decide +kernel) p0 f0 e0 x0

theorem landN4874 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4875) (hf : u.fault = none) (hsub : u.sub = 0)
    (hac : u.acc = []) (ht : EnvTyped (inS 4874).1 u) (hX : XTyped p (inS 4874).2 u) :
    LandS p L g u :=
  LandX.gbra (pc := 4875) (pr := 9753) (tgt := 4877) (neg := false) (uni := true)
    (env := (inS 4874).1) (by decide +kernel) (by decide +kernel) hpc hf ht hsub hac
    (fun _ p0 f0 r0 s0 a0 =>
    LandS.runA hp (lo := 4877) (hi := 4977) (st := inS 4874) aS4874_115 caS4874_115
      p0 f0 s0 a0 (envTyped_regs' r0 ht) (xTyped_regs r0 hX) fun _ p1 f1 s1 a1 e1 x1 =>
    LandS.runA hp (lo := 4977) (hi := 5024) (st := aS4874_115) aS4874_116 caS4874_116
      p1 f1 s1 a1 e1 x1 fun _ p2 f2 s2 a2 e2 x2 =>
    LandX.gbra (pc := 5024) (pr := 630) (tgt := 6654) (neg := false) (uni := false)
      (env := (aS4874_116).1) (by decide +kernel) (by decide +kernel) p2 f2 e2 s2 a2
      (fun _ p3 f3 r3 s3 a3 =>
      LandS.runA hp (lo := 6654) (hi := 6656) (st := aS4874_116) aS4874_117 caS4874_117
        p3 f3 s3 a3 (envTyped_regs' r3 e2) (xTyped_regs r3 x2) fun _ p4 f4 s4 a4 e4 x4 =>
      LandX.gbra (pc := 6656) (pr := 643) (tgt := 7605) (neg := false) (uni := false)
        (env := (aS4874_117).1) (by decide +kernel) (by decide +kernel) p4 f4 e4 s4 a4
        (fun _ p5 f5 r5 s5 a5 =>
        LandS.runA hp (lo := 7605) (hi := 7614) (st := aS4874_117) aS4874_118 caS4874_118
          p5 f5 s5 a5 (envTyped_regs' r5 e4) (xTyped_regs r5 x4) fun _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 7614) (by decide +kernel) (env := (aS4874_118).1)
          (xs := (aS4874_118).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6)
        (fun _ q5 g5 w5 t5 b5 =>
        LandS.runA hp (lo := 6657) (hi := 6676) (st := aS4874_117) aS4874_119 caS4874_119
          q5 g5 t5 b5 (envTyped_regs' w5 e4) (xTyped_regs w5 x4) fun _ p6 f6 s6 a6 e6 x6 =>
        LandX.stop (pc := 6676) (by decide +kernel) (env := (aS4874_119).1)
          (xs := (aS4874_119).2) (by decide +kernel) (by decide +kernel) p6 f6 e6 x6))
      (fun _ q3 g3 w3 t3 b3 =>
      LandS.runA hp (lo := 5025) (hi := 5109) (st := aS4874_116) aS4874_120 caS4874_120
        q3 g3 t3 b3 (envTyped_regs' w3 e2) (xTyped_regs w3 x2) fun _ p4 f4 s4 a4 e4 x4 =>
      LandX.stop (pc := 5109) (by decide +kernel) (env := (aS4874_120).1)
        (xs := (aS4874_120).2) (by decide +kernel) (by decide +kernel) p4 f4 e4 x4))
    (fun _ q0 g0 w0 t0 b0 =>
    LandX.bra (pc := 4876) (tgt := 4874) (uni := true) (by decide +kernel)
      q0 g0 t0 b0 fun _ p1 f1 r1 s1 a1 =>
    LandX.stop (pc := 4874) (by decide +kernel) (env := (inS 4874).1)
      (xs := (inS 4874).2) (by decide +kernel) (by decide +kernel) p1 f1 (envTyped_regs' r1
        (envTyped_regs' w0 ht)) (xTyped_regs r1 (xTyped_regs w0 hX)))
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

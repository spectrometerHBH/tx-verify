-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
import Kernels.Fp16Gemm8192.Proof.Cert.Exhaustive

public section

/-! # Concrete site PCs anchored to `Proof/Cert/` -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Ref
open PTX PTX.Proof PTX.Flow

private def certPcs : SitePcs where
  proPc
    | .shfl => Flow.shfl_0 | .elect => Flow.elect_0
    | .init i => Flow.mbarInit.getD i.val 0
    | .alloc => Flow.tmemAlloc_0 | .allocWrite => Flow.tmemAlloc_0 | .warpBar => Flow.warpBar_0
    | .fence => Flow.fenceProxy_0 | .fenceInit => Flow.fenceMbarInit_0
    | .arrive => Flow.clusterArrive_0 | .wait => Flow.clusterWait_0
    | .setMaxReg => Flow.setMaxReg_0 | .roleElect => Flow.elect_1
  loaderPc
    | .wait b => Flow.mbarWait.getD b.val 0
    | .load b j => Flow.tensorCopy.getD (3 * b.val + j.val) 0
    | .arrive b => Flow.mbarArrive.getD b.val 0
    | .clcWait => Flow.mbarWait_8 | .clcLoad => Flow.loadAcquire_0 | .clcStatus => Flow.clcQuery_0
    | .clcFirst => Flow.clcQuery_1 | .clcFence => Flow.fenceProxy_1 | .ack => Flow.mbarArrive_8
    | .drain i => Flow.mbarWait.getD (9 + i.val) 0
    | .exitArrive => Flow.clusterArrive_1 | .exitWait => Flow.clusterWait_1 | .exit => Flow.exit_0
  mmaPc
    | .elect => Flow.elect_3
    | .clcWait => Flow.mbarWait_15 | .clcLoad => Flow.loadAcquire_2 | .clcStatus => Flow.clcQuery_4
    | .clcFirst => Flow.clcQuery_5 | .clcFence => Flow.fenceProxy_3 | .ack => Flow.mbarArrive_11
    | .accWait => Flow.mbarWait_16
    | .full s => Flow.mbarWait.getD (17 + s.val) 0
    | .mma s j => Flow.mma.getD (4 * s.val + j.val) 0
    | .commit s => Flow.tcCommit.getD s.val 0
    | .accCommit => Flow.tcCommit_4
    | .exitArrive => Flow.clusterArrive_1 | .exitWait => Flow.clusterWait_1 | .exit => Flow.exit_0
  schedPc
    | .elect => Flow.elect_2
    | .ackWait => Flow.mbarWait_13 | .tryCancel => Flow.clcIssue_0
    | .arriveTx => Flow.mbarArrive_9 | .clcWait => Flow.mbarWait_14
    | .clcLoad => Flow.loadAcquire_1 | .clcStatus => Flow.clcQuery_2 | .clcFirst => Flow.clcQuery_3
    | .clcFence => Flow.fenceProxy_2 | .ack => Flow.mbarArrive_10
    | .exitArrive => Flow.clusterArrive_1 | .exitWait => Flow.clusterWait_1 | .exit => Flow.exit_0
  consPc
    | .setMaxReg => Flow.setMaxReg_1
    | .clcWait => Flow.mbarWait_21 | .clcLoad => Flow.loadAcquire_3 | .clcStatus => Flow.clcQuery_6
    | .clcFirst => Flow.clcQuery_7 | .clcFence => Flow.fenceProxy_4 | .clcBar => Flow.bar_0
    | .ack => Flow.mbarArrive_12
    | .accWait => Flow.mbarWait_22
    | .load j => Flow.tmemLoad.getD j.val 0 | .loadWait j => Flow.tmemWait.getD j.val 0
    | .accArrive => Flow.mbarArrive_13
    | .drain k => Flow.bulkWait.getD k.val 0
    | .barA k => Flow.bar.getD (1 + 2 * k.val) 0 | .barB k => Flow.bar.getD (2 + 2 * k.val) 0
    | .store k i _ => Flow.store.getD (4 * k.val + i.val) 0
    | .fence k => Flow.fenceProxy.getD (5 + k.val) 0
    | .tma k => Flow.tensorCopy.getD (24 + k.val) 0
    | .commit k => Flow.bulkCommit.getD k.val 0
    | .finalDrain => Flow.bulkWait_8 | .exitArrive => Flow.clusterArrive_1
    | .exitWait => Flow.clusterWait_1 | .relinquish => Flow.tmemRelinquish_0
    | .ldBase => Flow.load_0 | .dealloc => Flow.tmemDealloc_0 | .exit => Flow.exit_0

@[expose] def refPcs : SitePcs where
  proPc
    | .shfl => 5 | .elect => 10
    | .init i => (
          #[32, 34, 36, 38, 41, 43, 45, 47, 49, 51, 54, 56, 58, 60, 62, 65, 67, 69]).getD i.val 0
    | .alloc => 80 | .allocWrite => 80
    | .warpBar => 81 | .fence => 82
    | .fenceInit => 83 | .arrive => 84
    | .wait => 85 | .setMaxReg => 89
    | .roleElect => 96
  loaderPc
    | .wait b => (
          #[119, 149, 178, 207, 236, 264, 292, 320, 350, 389, 393, 397, 401, 419, 431, 494, 513,
          520, 541, 563, 585, 707, 746]).getD b.val 0
    | .load b j => (
          #[128, 133, 139, 158, 163, 168, 187, 192, 197, 216, 221, 226, 244, 249, 254, 272, 277,
          282, 300, 305, 310, 328, 333, 338, 931, 952, 973, 994, 1015, 1036, 1057,
          1078]).getD (3 * b.val + j.val) 0
    | .arrive b => (
          #[144, 173, 202, 231, 259, 287, 315, 343, 368, 429, 450, 512, 728, 913]).getD b.val 0
    | .clcWait => 350 | .clcLoad => 354
    | .clcStatus => 357 | .clcFirst => 361
    | .clcFence => 362 | .ack => 368
    | .drain i => (
          #[119, 149, 178, 207, 236, 264, 292, 320, 350, 389, 393, 397, 401, 419, 431, 494, 513,
          520, 541, 563, 585, 707, 746]).getD (9 + i.val) 0
    | .exitArrive => 1088 | .exitWait => 1089
    | .exit => 1096
  mmaPc
    | .elect => 459
    | .clcWait => 494 | .clcLoad => 498
    | .clcStatus => 501 | .clcFirst => 505
    | .clcFence => 506 | .ack => 512
    | .accWait => 513
    | .full s => (
          #[119, 149, 178, 207, 236, 264, 292, 320, 350, 389, 393, 397, 401, 419, 431, 494, 513,
          520, 541, 563, 585, 707, 746]).getD (17 + s.val) 0
    | .mma s j => (
          #[526, 529, 532, 536, 547, 551, 555, 559, 569, 573, 577, 581, 591, 595, 599,
          603]).getD (4 * s.val + j.val) 0
    | .commit s => (#[539, 561, 583, 605, 611]).getD s.val 0
    | .accCommit => 611
    | .exitArrive => 1088 | .exitWait => 1089
    | .exit => 1096
  schedPc
    | .elect => 407
    | .ackWait => 419 | .tryCancel => 425
    | .arriveTx => 429 | .clcWait => 431
    | .clcLoad => 436 | .clcStatus => 439
    | .clcFirst => 443 | .clcFence => 444
    | .ack => 450
    | .exitArrive => 1088 | .exitWait => 1089
    | .exit => 1096
  consPc
    | .setMaxReg => 619
    | .clcWait => 707 | .clcLoad => 711
    | .clcStatus => 714 | .clcFirst => 718
    | .clcFence => 719 | .clcBar => 720
    | .ack => 728 | .accWait => 746
    | .load j => (
          #[749, 759, 769, 779, 789, 799, 809, 819, 829, 839, 849, 859, 869, 879, 889,
          899]).getD j.val 0
    | .loadWait j => (
          #[750, 760, 770, 780, 790, 800, 810, 820, 830, 840, 850, 860, 870, 880, 890,
          900]).getD j.val 0
    | .accArrive => 913
    | .drain k => (#[914, 934, 955, 976, 997, 1018, 1039, 1060, 1086]).getD k.val 0
    | .barA k => (
          #[720, 915, 920, 935, 940, 956, 961, 977, 982, 998, 1003, 1019, 1024, 1040, 1045, 1061,
          1066]).getD (1 + 2 * k.val) 0
    | .barB k => (
          #[720, 915, 920, 935, 940, 956, 961, 977, 982, 998, 1003, 1019, 1024, 1040, 1045, 1061,
          1066]).getD (2 + 2 * k.val) 0
    | .store k i _ => (
          #[916, 917, 918, 919, 936, 937, 938, 939, 957, 958, 959, 960, 978, 979, 980, 981, 999,
          1000, 1001, 1002, 1020, 1021, 1022, 1023, 1041, 1042, 1043, 1044, 1062, 1063, 1064,
          1065]).getD (4 * k.val + i.val) 0
    | .fence k => (
          #[82, 362, 444, 506, 719, 922, 942, 963, 984, 1005, 1026, 1047,
          1068]).getD (5 + k.val) 0
    | .tma k => (
          #[128, 133, 139, 158, 163, 168, 187, 192, 197, 216, 221, 226, 244, 249, 254, 272, 277,
          282, 300, 305, 310, 328, 333, 338, 931, 952, 973, 994, 1015, 1036, 1057,
          1078]).getD (24 + k.val) 0
    | .commit k => (#[933, 954, 975, 996, 1017, 1038, 1059, 1080]).getD k.val 0
    | .finalDrain => 1086 | .exitArrive => 1088
    | .exitWait => 1089 | .relinquish => 1091
    | .ldBase => 1093 | .dealloc => 1095
    | .exit => 1096

private theorem refPcs_eq_cert : refPcs = certPcs := rfl

abbrev bra_415 : Nat := 415
abbrev bra_721 : Nat := 721
abbrev bra_1085 : Nat := 1085
private theorem bra_415_eq : bra_415 = Flow.bra_415 := rfl
private theorem bra_721_eq : bra_721 = Flow.bra_721 := rfl
private theorem bra_1085_eq : bra_1085 = Flow.bra_1085 := rfl

@[expose]
def refBarPcs : List Nat :=
  [720, 915, 920, 935, 940, 956, 961, 977, 982, 998, 1003, 1019, 1024, 1040, 1045, 1061, 1066]
private theorem refBarPcs_eq : refBarPcs = Flow.bar.toList := rfl

@[expose]
def refLoadPcs : List Nat :=
  [128, 133, 139, 158, 163, 168, 187, 192, 197, 216, 221, 226,
   244, 249, 254, 272, 277, 282, 300, 305, 310, 328, 333, 338]
private theorem refLoadPcs_eq :
    refLoadPcs = (Flow.tensorCopy.toList.take 24) := rfl

@[expose]
def refMmaPcs : List Nat :=
  [526, 529, 532, 536, 547, 551, 555, 559, 569, 573, 577, 581, 591, 595, 599, 603]
private theorem refMmaPcs_eq : refMmaPcs = Flow.mma.toList := rfl

@[expose]
def refBulkCommitPcs : List Nat :=
  [933, 954, 975, 996, 1017, 1038, 1059, 1080]
private theorem refBulkCommitPcs_eq : refBulkCommitPcs = Flow.bulkCommit.toList := rfl

private theorem siteExhaustive_ref :
    PTX.V5.Cert.checkSiteExhaustiveLinear Decoded.kernel Exhaustive.sitePcs = true :=
  Exhaustive.siteExhaustive_ok

@[expose] def refCvtRuns : List (Nat × List (Nat × Nat × Nat)) :=
  [(751, [(436, 160, 161), (437, 162, 163), (438, 164, 165), (439, 166, 167), (440, 168, 169), (441,
            170, 171), (442, 172, 173), (443, 174, 175)]), (761, [(444, 177, 178), (445, 179, 180),
          (446, 181, 182), (447, 183, 184), (448, 185, 186), (449, 187, 188), (450, 189, 190), (451,
            191, 192)]), (771, [(458, 194, 195), (459, 196, 197), (460, 198, 199), (461, 200, 201),
          (462, 202, 203), (463, 204, 205), (464, 206, 207), (465, 208, 209)]), (781, [(466, 211,
            212), (467, 213, 214), (468, 215, 216), (469, 217, 218), (470, 219, 220), (471, 221,
            222), (472, 223, 224), (473, 225, 226)]), (791, [(481, 228, 229), (482, 230, 231), (483,
            232, 233), (484, 234, 235), (485, 236, 237), (486, 238, 239), (487, 240, 241), (488,
            242, 243)]), (801, [(489, 245, 246), (490, 247, 248), (491, 249, 250), (492, 251, 252),
          (493, 253, 254), (494, 255, 256), (495, 257, 258), (496, 259, 260)]), (811, [(504, 262,
            263), (505, 264, 265), (506, 266, 267), (507, 268, 269), (508, 270, 271), (509, 272,
            273), (510, 274, 275), (511, 276, 277)]), (821, [(512, 279, 280), (513, 281, 282), (514,
            283, 284), (515, 285, 286), (516, 287, 288), (517, 289, 290), (518, 291, 292), (519,
            293, 294)]), (831, [(527, 296, 297), (528, 298, 299), (529, 300, 301), (530, 302, 303),
          (531, 304, 305), (532, 306, 307), (533, 308, 309), (534, 310, 311)]), (841, [(535, 313,
            314), (536, 315, 316), (537, 317, 318), (538, 319, 320), (539, 321, 322), (540, 323,
            324), (541, 325, 326), (542, 327, 328)]), (851, [(550, 330, 331), (551, 332, 333), (552,
            334, 335), (553, 336, 337), (554, 338, 339), (555, 340, 341), (556, 342, 343), (557,
            344, 345)]), (861, [(558, 347, 348), (559, 349, 350), (560, 351, 352), (561, 353, 354),
          (562, 355, 356), (563, 357, 358), (564, 359, 360), (565, 361, 362)]), (871, [(574, 364,
            365), (575, 366, 367), (576, 368, 369), (577, 370, 371), (579, 372, 373), (580, 374,
            375), (581, 376, 377), (582, 378, 379)]), (881, [(584, 381, 382), (585, 383, 384), (586,
            385, 386), (587, 387, 388), (589, 389, 390), (590, 391, 392), (591, 393, 394), (592,
            395, 396)]), (891, [(602, 398, 399), (603, 400, 401), (604, 402, 403), (605, 404, 405),
          (607, 406, 407), (608, 408, 409), (609, 410, 411), (610, 412, 413)]), (901, [(612, 415,
            416), (613, 417, 418), (614, 419, 420), (615, 421, 422), (617, 423, 424), (618, 425,
            426), (619, 427, 428), (620, 429, 430)])]


@[expose]
def refStorePcs : List Nat :=
  [931, 952, 973, 994, 1015, 1036, 1057, 1078]
private theorem refStorePcs_eq : refStorePcs = Flow.tensorCopy.toList.drop 24 := rfl

@[expose]
def refTcDataPcs : List Nat :=
  [749, 759, 769, 779, 789, 799, 809, 819, 829, 839, 849, 859, 869, 879, 889, 899] ++
  [750, 760, 770, 780, 790, 800, 810, 820, 830, 840, 850, 860, 870, 880, 890, 900]
private theorem refTcDataPcs_eq :
    refTcDataPcs = Flow.tmemLoad.toList ++ Flow.tmemWait.toList := rfl

@[expose]
def refMbarWaitPcs : List Nat :=
  [119, 149, 178, 207, 236, 264, 292, 320, 350, 389, 393, 397, 401, 419, 431, 494, 513, 520,
   541, 563, 585, 707, 746]
private theorem refMbarWaitPcs_eq : refMbarWaitPcs = Flow.mbarWait.toList := rfl

end PTX.Kernels.Fp16Gemm8192.Proof.Ref

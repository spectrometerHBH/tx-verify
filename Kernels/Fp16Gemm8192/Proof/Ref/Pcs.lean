-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Exhaustive

public section

/-! # Concrete site PCs privately anchored to `Proof/Cert/Shard*` (Pure-PCC v5.3) -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Ref
open PTX PTX.Proof

private def certPcs : SitePcs where
  proPc
    | .shfl => Cert.Shard0.pc_shfl_0 | .elect => Cert.Shard0.pc_elect_0
    | .init i => ([Cert.Shard0.pc_mbarInit_0, Cert.Shard0.pc_mbarInit_1,
      Cert.Shard0.pc_mbarInit_2,
  Cert.Shard0.pc_mbarInit_3, Cert.Shard0.pc_mbarInit_4, Cert.Shard0.pc_mbarInit_5,
  Cert.Shard0.pc_mbarInit_6, Cert.Shard0.pc_mbarInit_7, Cert.Shard0.pc_mbarInit_8,
  Cert.Shard0.pc_mbarInit_9, Cert.Shard0.pc_mbarInit_10, Cert.Shard0.pc_mbarInit_11,
  Cert.Shard0.pc_mbarInit_12, Cert.Shard0.pc_mbarInit_13, Cert.Shard0.pc_mbarInit_14,
  Cert.Shard0.pc_mbarInit_15, Cert.Shard0.pc_mbarInit_16,
    Cert.Shard0.pc_mbarInit_17]).getD i.val 0
    | .alloc => Cert.Shard0.pc_tc_0 | .allocWrite => Cert.Shard0.pc_tc_0
      | .warpBar => Cert.Shard0.pc_bar_0
    | .fence => Cert.Shard0.pc_fence_0 | .fenceInit => Cert.Shard0.pc_fence_1
      | .arrive => Cert.Shard0.pc_bar_1
    | .wait => Cert.Shard0.pc_bar_2 | .setMaxReg => Cert.Shard0.pc_setMaxReg_0
      | .roleElect => Cert.Shard0.pc_elect_1
  loaderPc
    | .wait b => ([Cert.Shard1.pc_mbarWait_0, Cert.Shard1.pc_mbarWait_1,
      Cert.Shard1.pc_mbarWait_2,
  Cert.Shard1.pc_mbarWait_3, Cert.Shard1.pc_mbarWait_4, Cert.Shard1.pc_mbarWait_5,
  Cert.Shard1.pc_mbarWait_6, Cert.Shard1.pc_mbarWait_7]).getD b.val 0
    | .load b j => ([Cert.Shard1.pc_bulkCopy_0, Cert.Shard1.pc_bulkCopy_1,
      Cert.Shard1.pc_bulkCopy_2,
  Cert.Shard1.pc_bulkCopy_3, Cert.Shard1.pc_bulkCopy_4, Cert.Shard1.pc_bulkCopy_5,
  Cert.Shard1.pc_bulkCopy_6, Cert.Shard1.pc_bulkCopy_7, Cert.Shard1.pc_bulkCopy_8,
  Cert.Shard1.pc_bulkCopy_9, Cert.Shard1.pc_bulkCopy_10, Cert.Shard1.pc_bulkCopy_11,
  Cert.Shard1.pc_bulkCopy_12, Cert.Shard1.pc_bulkCopy_13, Cert.Shard1.pc_bulkCopy_14,
  Cert.Shard1.pc_bulkCopy_15, Cert.Shard1.pc_bulkCopy_16, Cert.Shard1.pc_bulkCopy_17,
  Cert.Shard1.pc_bulkCopy_18, Cert.Shard1.pc_bulkCopy_19, Cert.Shard1.pc_bulkCopy_20,
  Cert.Shard1.pc_bulkCopy_21, Cert.Shard1.pc_bulkCopy_22,
    Cert.Shard1.pc_bulkCopy_23]).getD (3 * b.val + j.val) 0
    | .arrive b => ([Cert.Shard1.pc_mbarArrive_0, Cert.Shard1.pc_mbarArrive_1,
      Cert.Shard1.pc_mbarArrive_2,
  Cert.Shard1.pc_mbarArrive_3, Cert.Shard1.pc_mbarArrive_4, Cert.Shard1.pc_mbarArrive_5,
  Cert.Shard1.pc_mbarArrive_6, Cert.Shard1.pc_mbarArrive_7]).getD b.val 0
    | .clcWait => Cert.Shard1.pc_mbarWait_8 | .clcLoad => Cert.Shard1.pc_load_0
      | .clcStatus => Cert.Shard1.pc_clc_0
    | .clcFirst => Cert.Shard1.pc_clc_1 | .clcFence => Cert.Shard1.pc_fence_2
      | .ack => Cert.Shard1.pc_mbarArrive_8
    | .drain i => ([Cert.Shard1.pc_mbarWait_9, Cert.Shard1.pc_mbarWait_10,
      Cert.Shard1.pc_mbarWait_11,
  Cert.Shard1.pc_mbarWait_12]).getD i.val 0
    | .exitArrive => Cert.Shard4.pc_bar_20 | .exitWait => Cert.Shard4.pc_bar_21
      | .exit => Cert.Shard4.pc_exit_0
  mmaPc
    | .elect => Cert.Shard3.pc_elect_3 | .clcWait => Cert.Shard3.pc_mbarWait_15
      | .clcLoad => Cert.Shard3.pc_load_2
    | .clcStatus => Cert.Shard3.pc_clc_5 | .clcFirst => Cert.Shard3.pc_clc_6
      | .clcFence => Cert.Shard3.pc_fence_4
    | .ack => Cert.Shard3.pc_mbarArrive_11 | .accWait => Cert.Shard3.pc_mbarWait_16
    | .full s => ([Cert.Shard3.pc_mbarWait_17, Cert.Shard3.pc_mbarWait_18,
      Cert.Shard3.pc_mbarWait_19,
  Cert.Shard3.pc_mbarWait_20]).getD s.val 0
    | .mma s j => ([Cert.Shard3.pc_mma_0, Cert.Shard3.pc_mma_1, Cert.Shard3.pc_mma_2,
      Cert.Shard3.pc_mma_3,
  Cert.Shard3.pc_mma_4, Cert.Shard3.pc_mma_5, Cert.Shard3.pc_mma_6, Cert.Shard3.pc_mma_7,
  Cert.Shard3.pc_mma_8, Cert.Shard3.pc_mma_9, Cert.Shard3.pc_mma_10, Cert.Shard3.pc_mma_11,
  Cert.Shard3.pc_mma_12, Cert.Shard3.pc_mma_13, Cert.Shard3.pc_mma_14,
    Cert.Shard3.pc_mma_15]).getD (4 * s.val + j.val) 0
    | .commit s => ([Cert.Shard3.pc_tc_1, Cert.Shard3.pc_tc_2, Cert.Shard3.pc_tc_3,
      Cert.Shard3.pc_tc_4]).getD s.val 0
    | .accCommit => Cert.Shard3.pc_tc_5
    | .exitArrive => Cert.Shard4.pc_bar_20 | .exitWait => Cert.Shard4.pc_bar_21
      | .exit => Cert.Shard4.pc_exit_0
  schedPc
    | .elect => Cert.Shard2.pc_elect_2 | .ackWait => Cert.Shard2.pc_mbarWait_13
      | .tryCancel => Cert.Shard2.pc_clc_2
    | .arriveTx => Cert.Shard2.pc_mbarArrive_9 | .clcWait => Cert.Shard2.pc_mbarWait_14
      | .clcLoad => Cert.Shard2.pc_load_1
    | .clcStatus => Cert.Shard2.pc_clc_3 | .clcFirst => Cert.Shard2.pc_clc_4
      | .clcFence => Cert.Shard2.pc_fence_3
    | .ack => Cert.Shard2.pc_mbarArrive_10
    | .exitArrive => Cert.Shard4.pc_bar_20 | .exitWait => Cert.Shard4.pc_bar_21
      | .exit => Cert.Shard4.pc_exit_0
  consPc
    | .setMaxReg => Cert.Shard4.pc_setMaxReg_1 | .clcWait => Cert.Shard4.pc_mbarWait_21
      | .clcLoad => Cert.Shard4.pc_load_3
    | .clcStatus => Cert.Shard4.pc_clc_7 | .clcFirst => Cert.Shard4.pc_clc_8
      | .clcFence => Cert.Shard4.pc_fence_5
    | .clcBar => Cert.Shard4.pc_bar_3 | .ack => Cert.Shard4.pc_mbarArrive_12
      | .accWait => Cert.Shard4.pc_mbarWait_22
    | .load j => ([Cert.Shard4.pc_tc_6, Cert.Shard4.pc_tc_8, Cert.Shard4.pc_tc_10,
      Cert.Shard4.pc_tc_12,
  Cert.Shard4.pc_tc_14, Cert.Shard4.pc_tc_16, Cert.Shard4.pc_tc_18, Cert.Shard4.pc_tc_20,
  Cert.Shard4.pc_tc_22, Cert.Shard4.pc_tc_24, Cert.Shard4.pc_tc_26, Cert.Shard4.pc_tc_28,
  Cert.Shard4.pc_tc_30, Cert.Shard4.pc_tc_32, Cert.Shard4.pc_tc_34,
    Cert.Shard4.pc_tc_36]).getD j.val 0
    | .loadWait j => ([Cert.Shard4.pc_tc_7, Cert.Shard4.pc_tc_9, Cert.Shard4.pc_tc_11,
      Cert.Shard4.pc_tc_13,
  Cert.Shard4.pc_tc_15, Cert.Shard4.pc_tc_17, Cert.Shard4.pc_tc_19, Cert.Shard4.pc_tc_21,
  Cert.Shard4.pc_tc_23, Cert.Shard4.pc_tc_25, Cert.Shard4.pc_tc_27, Cert.Shard4.pc_tc_29,
  Cert.Shard4.pc_tc_31, Cert.Shard4.pc_tc_33, Cert.Shard4.pc_tc_35,
    Cert.Shard4.pc_tc_37]).getD j.val 0
    | .accArrive => Cert.Shard4.pc_mbarArrive_13
    | .drain k => ([Cert.Shard4.pc_bulkCopy_24, Cert.Shard4.pc_bulkCopy_27,
      Cert.Shard4.pc_bulkCopy_30,
  Cert.Shard4.pc_bulkCopy_33, Cert.Shard4.pc_bulkCopy_36, Cert.Shard4.pc_bulkCopy_39,
  Cert.Shard4.pc_bulkCopy_42, Cert.Shard4.pc_bulkCopy_45]).getD k.val 0
    | .barA k => ([Cert.Shard4.pc_bar_4, Cert.Shard4.pc_bar_6, Cert.Shard4.pc_bar_8,
      Cert.Shard4.pc_bar_10,
  Cert.Shard4.pc_bar_12, Cert.Shard4.pc_bar_14, Cert.Shard4.pc_bar_16,
    Cert.Shard4.pc_bar_18]).getD k.val 0
    | .barB k => ([Cert.Shard4.pc_bar_5, Cert.Shard4.pc_bar_7, Cert.Shard4.pc_bar_9,
      Cert.Shard4.pc_bar_11,
  Cert.Shard4.pc_bar_13, Cert.Shard4.pc_bar_15, Cert.Shard4.pc_bar_17,
    Cert.Shard4.pc_bar_19]).getD k.val 0
    | .store k i _ => ([Cert.Shard4.pc_store_0, Cert.Shard4.pc_store_1, Cert.Shard4.pc_store_2,
  Cert.Shard4.pc_store_3, Cert.Shard4.pc_store_4, Cert.Shard4.pc_store_5,
  Cert.Shard4.pc_store_6, Cert.Shard4.pc_store_7, Cert.Shard4.pc_store_8,
  Cert.Shard4.pc_store_9, Cert.Shard4.pc_store_10, Cert.Shard4.pc_store_11,
  Cert.Shard4.pc_store_12, Cert.Shard4.pc_store_13, Cert.Shard4.pc_store_14,
  Cert.Shard4.pc_store_15, Cert.Shard4.pc_store_16, Cert.Shard4.pc_store_17,
  Cert.Shard4.pc_store_18, Cert.Shard4.pc_store_19, Cert.Shard4.pc_store_20,
  Cert.Shard4.pc_store_21, Cert.Shard4.pc_store_22, Cert.Shard4.pc_store_23,
  Cert.Shard4.pc_store_24, Cert.Shard4.pc_store_25, Cert.Shard4.pc_store_26,
  Cert.Shard4.pc_store_27, Cert.Shard4.pc_store_28, Cert.Shard4.pc_store_29,
  Cert.Shard4.pc_store_30, Cert.Shard4.pc_store_31]).getD (4 * k.val + i.val) 0
    | .fence k => ([Cert.Shard4.pc_fence_6, Cert.Shard4.pc_fence_7, Cert.Shard4.pc_fence_8,
  Cert.Shard4.pc_fence_9, Cert.Shard4.pc_fence_10, Cert.Shard4.pc_fence_11,
  Cert.Shard4.pc_fence_12, Cert.Shard4.pc_fence_13]).getD k.val 0
    | .tma k => ([Cert.Shard4.pc_bulkCopy_25, Cert.Shard4.pc_bulkCopy_28,
      Cert.Shard4.pc_bulkCopy_31,
  Cert.Shard4.pc_bulkCopy_34, Cert.Shard4.pc_bulkCopy_37, Cert.Shard4.pc_bulkCopy_40,
  Cert.Shard4.pc_bulkCopy_43, Cert.Shard4.pc_bulkCopy_46]).getD k.val 0
    | .commit k => ([Cert.Shard4.pc_bulkCopy_26, Cert.Shard4.pc_bulkCopy_29,
      Cert.Shard4.pc_bulkCopy_32,
  Cert.Shard4.pc_bulkCopy_35, Cert.Shard4.pc_bulkCopy_38, Cert.Shard4.pc_bulkCopy_41,
  Cert.Shard4.pc_bulkCopy_44, Cert.Shard4.pc_bulkCopy_47]).getD k.val 0
    | .finalDrain => Cert.Shard4.pc_bulkCopy_48 | .exitArrive => Cert.Shard4.pc_bar_20
      | .exitWait => Cert.Shard4.pc_bar_21
    | .relinquish => Cert.Shard4.pc_tc_38 | .ldBase => Cert.Shard4.pc_load_4
      | .dealloc => Cert.Shard4.pc_tc_39
    | .exit => Cert.Shard4.pc_exit_0

@[expose] def refPcs : SitePcs where
  proPc
    | .shfl => 5 | .elect => 10
    | .init i => match i.val with
      | 0 => 32 | 1 => 34 | 2 => 36 | 3 => 38 | 4 => 41 | 5 => 43 | 6 => 45 | 7 => 47 | 8 => 49
      | 9 => 51 | 10 => 54 | 11 => 56 | 12 => 58 | 13 => 60 | 14 => 62 | 15 => 65 | 16 => 67
      | 17 => 69
      | _ => 0
    | .alloc => 80 | .allocWrite => 80 | .warpBar => 81
    | .fence => 82 | .fenceInit => 83 | .arrive => 84
    | .wait => 85 | .setMaxReg => 89 | .roleElect => 96
  loaderPc
    | .wait b => match b.val with
      | 0 => 119 | 1 => 149 | 2 => 178 | 3 => 207 | 4 => 236 | 5 => 264 | 6 => 292 | 7 => 320
      | _ => 0
    | .load b j => match 3 * b.val + j.val with
      | 0 => 128 | 1 => 133 | 2 => 139 | 3 => 158 | 4 => 163 | 5 => 168 | 6 => 187 | 7 => 192
      | 8 => 197 | 9 => 216 | 10 => 221 | 11 => 226 | 12 => 244 | 13 => 249 | 14 => 254
      | 15 => 272 | 16 => 277 | 17 => 282 | 18 => 300 | 19 => 305 | 20 => 310 | 21 => 328
      | 22 => 333 | 23 => 338
      | _ => 0
    | .arrive b => match b.val with
      | 0 => 144 | 1 => 173 | 2 => 202 | 3 => 231 | 4 => 259 | 5 => 287 | 6 => 315 | 7 => 343
      | _ => 0
    | .clcWait => 350 | .clcLoad => 354 | .clcStatus => 357
    | .clcFirst => 361 | .clcFence => 362 | .ack => 368
    | .drain i => match i.val with
      | 0 => 389 | 1 => 393 | 2 => 397 | 3 => 401
      | _ => 0
    | .exitArrive => 1088 | .exitWait => 1089 | .exit => 1096
  mmaPc
    | .elect => 459 | .clcWait => 494 | .clcLoad => 498
    | .clcStatus => 501 | .clcFirst => 505 | .clcFence => 506
    | .ack => 512 | .accWait => 513
    | .full s => match s.val with
      | 0 => 520 | 1 => 541 | 2 => 563 | 3 => 585
      | _ => 0
    | .mma s j => match 4 * s.val + j.val with
      | 0 => 526 | 1 => 529 | 2 => 532 | 3 => 536 | 4 => 547 | 5 => 551 | 6 => 555 | 7 => 559
      | 8 => 569 | 9 => 573 | 10 => 577 | 11 => 581 | 12 => 591 | 13 => 595 | 14 => 599
      | 15 => 603
      | _ => 0
    | .commit s => match s.val with
      | 0 => 539 | 1 => 561 | 2 => 583 | 3 => 605
      | _ => 0
    | .accCommit => 611
    | .exitArrive => 1088 | .exitWait => 1089 | .exit => 1096
  schedPc
    | .elect => 407 | .ackWait => 419 | .tryCancel => 425
    | .arriveTx => 429 | .clcWait => 431 | .clcLoad => 436
    | .clcStatus => 439 | .clcFirst => 443 | .clcFence => 444
    | .ack => 450
    | .exitArrive => 1088 | .exitWait => 1089 | .exit => 1096
  consPc
    | .setMaxReg => 619 | .clcWait => 707 | .clcLoad => 711
    | .clcStatus => 714 | .clcFirst => 718 | .clcFence => 719
    | .clcBar => 720 | .ack => 728 | .accWait => 746
    | .load j => match j.val with
      | 0 => 749 | 1 => 759 | 2 => 769 | 3 => 779 | 4 => 789 | 5 => 799 | 6 => 809 | 7 => 819
      | 8 => 829 | 9 => 839 | 10 => 849 | 11 => 859 | 12 => 869 | 13 => 879 | 14 => 889
      | 15 => 899
      | _ => 0
    | .loadWait j => match j.val with
      | 0 => 750 | 1 => 760 | 2 => 770 | 3 => 780 | 4 => 790 | 5 => 800 | 6 => 810 | 7 => 820
      | 8 => 830 | 9 => 840 | 10 => 850 | 11 => 860 | 12 => 870 | 13 => 880 | 14 => 890
      | 15 => 900
      | _ => 0
    | .accArrive => 913
    | .drain k => match k.val with
      | 0 => 914 | 1 => 934 | 2 => 955 | 3 => 976 | 4 => 997 | 5 => 1018 | 6 => 1039
      | 7 => 1060
      | _ => 0
    | .barA k => match k.val with
      | 0 => 915 | 1 => 935 | 2 => 956 | 3 => 977 | 4 => 998 | 5 => 1019 | 6 => 1040
      | 7 => 1061
      | _ => 0
    | .barB k => match k.val with
      | 0 => 920 | 1 => 940 | 2 => 961 | 3 => 982 | 4 => 1003 | 5 => 1024 | 6 => 1045
      | 7 => 1066
      | _ => 0
    | .store k i _ => match 4 * k.val + i.val with
      | 0 => 916 | 1 => 917 | 2 => 918 | 3 => 919 | 4 => 936 | 5 => 937 | 6 => 938 | 7 => 939
      | 8 => 957 | 9 => 958 | 10 => 959 | 11 => 960 | 12 => 978 | 13 => 979 | 14 => 980
      | 15 => 981 | 16 => 999 | 17 => 1000 | 18 => 1001 | 19 => 1002 | 20 => 1020 | 21 => 1021
      | 22 => 1022 | 23 => 1023 | 24 => 1041 | 25 => 1042 | 26 => 1043 | 27 => 1044
      | 28 => 1062 | 29 => 1063 | 30 => 1064 | 31 => 1065
      | _ => 0
    | .fence k => match k.val with
      | 0 => 922 | 1 => 942 | 2 => 963 | 3 => 984 | 4 => 1005 | 5 => 1026 | 6 => 1047
      | 7 => 1068
      | _ => 0
    | .tma k => match k.val with
      | 0 => 931 | 1 => 952 | 2 => 973 | 3 => 994 | 4 => 1015 | 5 => 1036 | 6 => 1057
      | 7 => 1078
      | _ => 0
    | .commit k => match k.val with
      | 0 => 933 | 1 => 954 | 2 => 975 | 3 => 996 | 4 => 1017 | 5 => 1038 | 6 => 1059
      | 7 => 1080
      | _ => 0
    | .finalDrain => 1086 | .exitArrive => 1088 | .exitWait => 1089
    | .relinquish => 1091 | .ldBase => 1093 | .dealloc => 1095
    | .exit => 1096

private theorem refPcs_proPc : ∀ s, refPcs.proPc s = certPcs.proPc s := by
  intro s; cases s with | init i => fin_cases i <;> rfl | _ => rfl
private theorem refPcs_loaderPc : ∀ s, refPcs.loaderPc s = certPcs.loaderPc s := by
  intro s; cases s with
  | wait b => fin_cases b <;> rfl
  | load b j => fin_cases b <;> fin_cases j <;> rfl
  | arrive b => fin_cases b <;> rfl
  | drain i => fin_cases i <;> rfl
  | _ => rfl
private theorem refPcs_mmaPc : ∀ s, refPcs.mmaPc s = certPcs.mmaPc s := by
  intro s; cases s with
  | full i => fin_cases i <;> rfl
  | mma i j => fin_cases i <;> fin_cases j <;> rfl
  | commit i => fin_cases i <;> rfl
  | _ => rfl
private theorem refPcs_schedPc : ∀ s, refPcs.schedPc s = certPcs.schedPc s := by
  intro s; cases s <;> rfl
private theorem refPcs_consPc : ∀ s, refPcs.consPc s = certPcs.consPc s := by
  intro s; cases s with
  | load j | loadWait j => fin_cases j <;> rfl
  | drain k | barA k | barB k | fence k | tma k | commit k => fin_cases k <;> rfl
  | store k i _ => fin_cases k <;> fin_cases i <;> rfl
  | _ => rfl

private theorem siteExhaustive_ref :
    PTX.V5.Cert.checkSiteExhaustiveLinear Decoded.kernel Cert.Exhaustive.sitePcs = true :=
  Cert.Exhaustive.siteExhaustive_ok

@[expose] def refBarPcs : List Nat := [720, 915, 920, 935, 940, 956, 961, 977, 982, 998, 1003,
  1019, 1024, 1040, 1045, 1061, 1066]
private theorem refBarPcs_eq : refBarPcs = [Cert.Shard4.pc_bar_3, Cert.Shard4.pc_bar_4,
  Cert.Shard4.pc_bar_5, Cert.Shard4.pc_bar_6,
  Cert.Shard4.pc_bar_7, Cert.Shard4.pc_bar_8, Cert.Shard4.pc_bar_9, Cert.Shard4.pc_bar_10,
  Cert.Shard4.pc_bar_11, Cert.Shard4.pc_bar_12, Cert.Shard4.pc_bar_13, Cert.Shard4.pc_bar_14,
  Cert.Shard4.pc_bar_15, Cert.Shard4.pc_bar_16, Cert.Shard4.pc_bar_17, Cert.Shard4.pc_bar_18,
  Cert.Shard4.pc_bar_19] := rfl

@[expose] def refLoadPcs : List Nat := [128, 133, 139, 158, 163, 168, 187, 192, 197, 216, 221,
  226, 244, 249, 254, 272, 277, 282, 300, 305, 310, 328, 333, 338]
private theorem refLoadPcs_eq : refLoadPcs = [Cert.Shard1.pc_bulkCopy_0, Cert.Shard1.pc_bulkCopy_1,
  Cert.Shard1.pc_bulkCopy_2,
  Cert.Shard1.pc_bulkCopy_3, Cert.Shard1.pc_bulkCopy_4, Cert.Shard1.pc_bulkCopy_5,
  Cert.Shard1.pc_bulkCopy_6, Cert.Shard1.pc_bulkCopy_7, Cert.Shard1.pc_bulkCopy_8,
  Cert.Shard1.pc_bulkCopy_9, Cert.Shard1.pc_bulkCopy_10, Cert.Shard1.pc_bulkCopy_11,
  Cert.Shard1.pc_bulkCopy_12, Cert.Shard1.pc_bulkCopy_13, Cert.Shard1.pc_bulkCopy_14,
  Cert.Shard1.pc_bulkCopy_15, Cert.Shard1.pc_bulkCopy_16, Cert.Shard1.pc_bulkCopy_17,
  Cert.Shard1.pc_bulkCopy_18, Cert.Shard1.pc_bulkCopy_19, Cert.Shard1.pc_bulkCopy_20,
  Cert.Shard1.pc_bulkCopy_21, Cert.Shard1.pc_bulkCopy_22, Cert.Shard1.pc_bulkCopy_23] := rfl

@[expose] def refMmaPcs : List Nat := [526, 529, 532, 536, 547, 551, 555, 559, 569, 573, 577,
  581, 591, 595, 599, 603]
private theorem refMmaPcs_eq : refMmaPcs = [Cert.Shard3.pc_mma_0, Cert.Shard3.pc_mma_1,
  Cert.Shard3.pc_mma_2, Cert.Shard3.pc_mma_3,
  Cert.Shard3.pc_mma_4, Cert.Shard3.pc_mma_5, Cert.Shard3.pc_mma_6, Cert.Shard3.pc_mma_7,
  Cert.Shard3.pc_mma_8, Cert.Shard3.pc_mma_9, Cert.Shard3.pc_mma_10, Cert.Shard3.pc_mma_11,
  Cert.Shard3.pc_mma_12, Cert.Shard3.pc_mma_13, Cert.Shard3.pc_mma_14,
    Cert.Shard3.pc_mma_15] := rfl

@[expose] def refBulkCommitPcs : List Nat := [933, 954, 975, 996, 1017, 1038, 1059, 1080]
private theorem refBulkCommitPcs_eq :
    refBulkCommitPcs = [Cert.Shard4.pc_bulkCopy_26, Cert.Shard4.pc_bulkCopy_29,
      Cert.Shard4.pc_bulkCopy_32,
  Cert.Shard4.pc_bulkCopy_35, Cert.Shard4.pc_bulkCopy_38, Cert.Shard4.pc_bulkCopy_41,
  Cert.Shard4.pc_bulkCopy_44, Cert.Shard4.pc_bulkCopy_47] := rfl

@[expose] def refStorePcs : List Nat := [931, 952, 973, 994, 1015, 1036, 1057, 1078]
private theorem refStorePcs_eq : refStorePcs = [Cert.Shard4.pc_bulkCopy_25,
  Cert.Shard4.pc_bulkCopy_28, Cert.Shard4.pc_bulkCopy_31,
  Cert.Shard4.pc_bulkCopy_34, Cert.Shard4.pc_bulkCopy_37, Cert.Shard4.pc_bulkCopy_40,
  Cert.Shard4.pc_bulkCopy_43, Cert.Shard4.pc_bulkCopy_46] := rfl

@[expose] def refTcDataPcs : List Nat := [749, 759, 769, 779, 789, 799, 809, 819, 829, 839,
  849, 859, 869, 879, 889, 899, 750, 760, 770, 780, 790, 800, 810, 820, 830, 840, 850, 860,
  870, 880, 890, 900]
private theorem refTcDataPcs_eq :
    refTcDataPcs = [Cert.Shard4.pc_tc_6, Cert.Shard4.pc_tc_8, Cert.Shard4.pc_tc_10,
      Cert.Shard4.pc_tc_12,
  Cert.Shard4.pc_tc_14, Cert.Shard4.pc_tc_16, Cert.Shard4.pc_tc_18, Cert.Shard4.pc_tc_20,
  Cert.Shard4.pc_tc_22, Cert.Shard4.pc_tc_24, Cert.Shard4.pc_tc_26, Cert.Shard4.pc_tc_28,
  Cert.Shard4.pc_tc_30, Cert.Shard4.pc_tc_32, Cert.Shard4.pc_tc_34, Cert.Shard4.pc_tc_36,
  Cert.Shard4.pc_tc_7, Cert.Shard4.pc_tc_9, Cert.Shard4.pc_tc_11, Cert.Shard4.pc_tc_13,
  Cert.Shard4.pc_tc_15, Cert.Shard4.pc_tc_17, Cert.Shard4.pc_tc_19, Cert.Shard4.pc_tc_21,
  Cert.Shard4.pc_tc_23, Cert.Shard4.pc_tc_25, Cert.Shard4.pc_tc_27, Cert.Shard4.pc_tc_29,
  Cert.Shard4.pc_tc_31, Cert.Shard4.pc_tc_33, Cert.Shard4.pc_tc_35, Cert.Shard4.pc_tc_37] := rfl

@[expose] def refMbarWaitPcs : List Nat := [119, 149, 178, 207, 236, 264, 292, 320, 350, 389,
  393, 397, 401, 419, 431, 494, 513, 520, 541, 563, 585, 707, 746]
private theorem refMbarWaitPcs_eq :
    refMbarWaitPcs = [Cert.Shard1.pc_mbarWait_0, Cert.Shard1.pc_mbarWait_1,
      Cert.Shard1.pc_mbarWait_2,
  Cert.Shard1.pc_mbarWait_3, Cert.Shard1.pc_mbarWait_4, Cert.Shard1.pc_mbarWait_5,
  Cert.Shard1.pc_mbarWait_6, Cert.Shard1.pc_mbarWait_7, Cert.Shard1.pc_mbarWait_8,
  Cert.Shard1.pc_mbarWait_9, Cert.Shard1.pc_mbarWait_10, Cert.Shard1.pc_mbarWait_11,
  Cert.Shard1.pc_mbarWait_12, Cert.Shard2.pc_mbarWait_13, Cert.Shard2.pc_mbarWait_14,
  Cert.Shard3.pc_mbarWait_15, Cert.Shard3.pc_mbarWait_16, Cert.Shard3.pc_mbarWait_17,
  Cert.Shard3.pc_mbarWait_18, Cert.Shard3.pc_mbarWait_19, Cert.Shard3.pc_mbarWait_20,
  Cert.Shard4.pc_mbarWait_21, Cert.Shard4.pc_mbarWait_22] := rfl

end PTX.Kernels.Fp16Gemm8192.Proof.Ref

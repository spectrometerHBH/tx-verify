-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Exhaustive
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9

public section

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Ref.Sites

abbrev barArrive_0 : Nat := 1862
abbrev barArrive_1 : Nat := 2940
abbrev barArrive_2 : Nat := 3737
abbrev barArrive_3 : Nat := 3749
abbrev barArrive_4 : Nat := 4895
abbrev bar_0 : Nat := 544
abbrev bar_1 : Nat := 1117
abbrev bar_2 : Nat := 1207
abbrev bar_3 : Nat := 3755
abbrev bar_4 : Nat := 3846
abbrev bar_5 : Nat := 3849
abbrev bar_6 : Nat := 3852
abbrev bar_7 : Nat := 4071
abbrev bar_8 : Nat := 4295
abbrev bar_9 : Nat := 4591
abbrev bra_106 : Nat := 106
abbrev bra_1115 : Nat := 1115
abbrev bra_122 : Nat := 122
abbrev bra_131 : Nat := 131
abbrev bra_145 : Nat := 145
abbrev bra_161 : Nat := 161
abbrev bra_176 : Nat := 176
abbrev bra_24 : Nat := 24
abbrev bra_37 : Nat := 37
abbrev bra_3784 : Nat := 3784
abbrev bra_3850 : Nat := 3850
abbrev bra_3857 : Nat := 3857
abbrev bra_4076 : Nat := 4076
abbrev bra_4292 : Nat := 4292
abbrev bra_4891 : Nat := 4891
abbrev bra_54 : Nat := 54
abbrev bra_569 : Nat := 569
abbrev bra_594 : Nat := 594
abbrev bra_74 : Nat := 74
abbrev bra_745 : Nat := 745
abbrev bra_87 : Nat := 87
abbrev bra_991 : Nat := 991
abbrev bulkCommit_0 : Nat := 1172
abbrev bulkCommit_1 : Nat := 1179
abbrev bulkWait_0 : Nat := 1180
abbrev bulkWait_1 : Nat := 1183
abbrev clusterArrive_0 : Nat := 184
abbrev clusterWait_0 : Nat := 185
abbrev elect_0 : Nat := 38
abbrev elect_1 : Nat := 46
abbrev elect_10 : Nat := 146
abbrev elect_11 : Nat := 152
abbrev elect_12 : Nat := 162
abbrev elect_13 : Nat := 168
abbrev elect_14 : Nat := 177
abbrev elect_15 : Nat := 265
abbrev elect_16 : Nat := 274
abbrev elect_17 : Nat := 283
abbrev elect_18 : Nat := 295
abbrev elect_19 : Nat := 300
abbrev elect_2 : Nat := 55
abbrev elect_20 : Nat := 308
abbrev elect_21 : Nat := 325
abbrev elect_22 : Nat := 331
abbrev elect_23 : Nat := 339
abbrev elect_24 : Nat := 355
abbrev elect_25 : Nat := 360
abbrev elect_26 : Nat := 386
abbrev elect_27 : Nat := 397
abbrev elect_28 : Nat := 406
abbrev elect_29 : Nat := 426
abbrev elect_3 : Nat := 75
abbrev elect_30 : Nat := 431
abbrev elect_31 : Nat := 533
abbrev elect_32 : Nat := 613
abbrev elect_33 : Nat := 665
abbrev elect_34 : Nat := 676
abbrev elect_35 : Nat := 728
abbrev elect_36 : Nat := 733
abbrev elect_37 : Nat := 767
abbrev elect_38 : Nat := 819
abbrev elect_39 : Nat := 871
abbrev elect_4 : Nat := 88
abbrev elect_40 : Nat := 883
abbrev elect_41 : Nat := 916
abbrev elect_42 : Nat := 921
abbrev elect_43 : Nat := 973
abbrev elect_44 : Nat := 978
abbrev elect_45 : Nat := 992
abbrev elect_46 : Nat := 996
abbrev elect_47 : Nat := 1019
abbrev elect_48 : Nat := 1052
abbrev elect_49 : Nat := 1064
abbrev elect_5 : Nat := 98
abbrev elect_50 : Nat := 1097
abbrev elect_51 : Nat := 1102
abbrev elect_52 : Nat := 2562
abbrev elect_53 : Nat := 3577
abbrev elect_6 : Nat := 107
abbrev elect_7 : Nat := 123
abbrev elect_8 : Nat := 132
abbrev elect_9 : Nat := 138
abbrev exit_0 : Nat := 4896
abbrev fenceMbarInit_0 : Nat := 44
abbrev fenceMbarInit_1 : Nat := 183
abbrev fenceProxy_0 : Nat := 4588
abbrev fenceProxy_1 : Nat := 4884
abbrev load_0 : Nat := 545
abbrev load_1 : Nat := 3853
abbrev load_2 : Nat := 4072
abbrev load_3 : Nat := 4296
abbrev load_4 : Nat := 4592
abbrev mbarArrive_0 : Nat := 269
abbrev mbarArrive_1 : Nat := 299
abbrev mbarArrive_10 : Nat := 2550
abbrev mbarArrive_11 : Nat := 2566
abbrev mbarArrive_12 : Nat := 3565
abbrev mbarArrive_13 : Nat := 3581
abbrev mbarArrive_14 : Nat := 3762
abbrev mbarArrive_15 : Nat := 3765
abbrev mbarArrive_16 : Nat := 3848
abbrev mbarArrive_17 : Nat := 4069
abbrev mbarArrive_18 : Nat := 4070
abbrev mbarArrive_19 : Nat := 4288
abbrev mbarArrive_2 : Nat := 329
abbrev mbarArrive_20 : Nat := 4289
abbrev mbarArrive_21 : Nat := 4294
abbrev mbarArrive_22 : Nat := 4297
abbrev mbarArrive_23 : Nat := 4589
abbrev mbarArrive_24 : Nat := 4590
abbrev mbarArrive_25 : Nat := 4593
abbrev mbarArrive_26 : Nat := 4885
abbrev mbarArrive_27 : Nat := 4886
abbrev mbarArrive_3 : Nat := 359
abbrev mbarArrive_4 : Nat := 390
abbrev mbarArrive_5 : Nat := 430
abbrev mbarArrive_6 : Nat := 537
abbrev mbarArrive_7 : Nat := 1121
abbrev mbarArrive_8 : Nat := 1182
abbrev mbarArrive_9 : Nat := 1184
abbrev mbarInit_0 : Nat := 42
abbrev mbarInit_1 : Nat := 50
abbrev mbarInit_10 : Nat := 84
abbrev mbarInit_11 : Nat := 92
abbrev mbarInit_12 : Nat := 93
abbrev mbarInit_13 : Nat := 94
abbrev mbarInit_14 : Nat := 95
abbrev mbarInit_15 : Nat := 96
abbrev mbarInit_16 : Nat := 97
abbrev mbarInit_17 : Nat := 102
abbrev mbarInit_18 : Nat := 103
abbrev mbarInit_19 : Nat := 111
abbrev mbarInit_2 : Nat := 51
abbrev mbarInit_20 : Nat := 112
abbrev mbarInit_21 : Nat := 127
abbrev mbarInit_22 : Nat := 128
abbrev mbarInit_23 : Nat := 136
abbrev mbarInit_24 : Nat := 137
abbrev mbarInit_25 : Nat := 142
abbrev mbarInit_26 : Nat := 143
abbrev mbarInit_27 : Nat := 150
abbrev mbarInit_28 : Nat := 151
abbrev mbarInit_29 : Nat := 156
abbrev mbarInit_3 : Nat := 59
abbrev mbarInit_30 : Nat := 157
abbrev mbarInit_31 : Nat := 166
abbrev mbarInit_32 : Nat := 167
abbrev mbarInit_33 : Nat := 172
abbrev mbarInit_34 : Nat := 173
abbrev mbarInit_35 : Nat := 181
abbrev mbarInit_36 : Nat := 182
abbrev mbarInit_4 : Nat := 60
abbrev mbarInit_5 : Nat := 79
abbrev mbarInit_6 : Nat := 80
abbrev mbarInit_7 : Nat := 81
abbrev mbarInit_8 : Nat := 82
abbrev mbarInit_9 : Nat := 83
abbrev mbarWait_0 : Nat := 261
abbrev mbarWait_1 : Nat := 291
abbrev mbarWait_10 : Nat := 515
abbrev mbarWait_11 : Nat := 526
abbrev mbarWait_12 : Nat := 529
abbrev mbarWait_13 : Nat := 595
abbrev mbarWait_14 : Nat := 601
abbrev mbarWait_15 : Nat := 670
abbrev mbarWait_16 : Nat := 751
abbrev mbarWait_17 : Nat := 754
abbrev mbarWait_18 : Nat := 791
abbrev mbarWait_19 : Nat := 808
abbrev mbarWait_2 : Nat := 321
abbrev mbarWait_20 : Nat := 876
abbrev mbarWait_21 : Nat := 907
abbrev mbarWait_22 : Nat := 1003
abbrev mbarWait_23 : Nat := 1006
abbrev mbarWait_24 : Nat := 1043
abbrev mbarWait_25 : Nat := 1057
abbrev mbarWait_26 : Nat := 1088
abbrev mbarWait_27 : Nat := 1122
abbrev mbarWait_28 : Nat := 1163
abbrev mbarWait_29 : Nat := 1173
abbrev mbarWait_3 : Nat := 351
abbrev mbarWait_30 : Nat := 1259
abbrev mbarWait_31 : Nat := 1263
abbrev mbarWait_32 : Nat := 2574
abbrev mbarWait_33 : Nat := 2725
abbrev mbarWait_34 : Nat := 3587
abbrev mbarWait_35 : Nat := 3746
abbrev mbarWait_36 : Nat := 4301
abbrev mbarWait_37 : Nat := 4304
abbrev mbarWait_38 : Nat := 4597
abbrev mbarWait_39 : Nat := 4600
abbrev mbarWait_4 : Nat := 382
abbrev mbarWait_40 : Nat := 4892
abbrev mbarWait_5 : Nat := 422
abbrev mbarWait_6 : Nat := 471
abbrev mbarWait_7 : Nat := 482
abbrev mbarWait_8 : Nat := 493
abbrev mbarWait_9 : Nat := 504
abbrev mma_0 : Nat := 657
abbrev mma_1 : Nat := 658
abbrev mma_10 : Nat := 722
abbrev mma_11 : Nat := 723
abbrev mma_12 : Nat := 724
abbrev mma_13 : Nat := 725
abbrev mma_14 : Nat := 726
abbrev mma_15 : Nat := 727
abbrev mma_16 : Nat := 775
abbrev mma_17 : Nat := 778
abbrev mma_18 : Nat := 781
abbrev mma_19 : Nat := 784
abbrev mma_2 : Nat := 659
abbrev mma_20 : Nat := 787
abbrev mma_21 : Nat := 790
abbrev mma_22 : Nat := 796
abbrev mma_23 : Nat := 799
abbrev mma_24 : Nat := 863
abbrev mma_25 : Nat := 864
abbrev mma_26 : Nat := 865
abbrev mma_27 : Nat := 866
abbrev mma_28 : Nat := 867
abbrev mma_29 : Nat := 868
abbrev mma_3 : Nat := 660
abbrev mma_30 : Nat := 869
abbrev mma_31 : Nat := 870
abbrev mma_32 : Nat := 891
abbrev mma_33 : Nat := 894
abbrev mma_34 : Nat := 897
abbrev mma_35 : Nat := 900
abbrev mma_36 : Nat := 903
abbrev mma_37 : Nat := 906
abbrev mma_38 : Nat := 912
abbrev mma_39 : Nat := 915
abbrev mma_4 : Nat := 661
abbrev mma_40 : Nat := 965
abbrev mma_41 : Nat := 966
abbrev mma_42 : Nat := 967
abbrev mma_43 : Nat := 968
abbrev mma_44 : Nat := 969
abbrev mma_45 : Nat := 970
abbrev mma_46 : Nat := 971
abbrev mma_47 : Nat := 972
abbrev mma_48 : Nat := 1027
abbrev mma_49 : Nat := 1030
abbrev mma_5 : Nat := 662
abbrev mma_50 : Nat := 1033
abbrev mma_51 : Nat := 1036
abbrev mma_52 : Nat := 1039
abbrev mma_53 : Nat := 1042
abbrev mma_54 : Nat := 1048
abbrev mma_55 : Nat := 1051
abbrev mma_56 : Nat := 1072
abbrev mma_57 : Nat := 1075
abbrev mma_58 : Nat := 1078
abbrev mma_59 : Nat := 1081
abbrev mma_6 : Nat := 663
abbrev mma_60 : Nat := 1084
abbrev mma_61 : Nat := 1087
abbrev mma_62 : Nat := 1093
abbrev mma_63 : Nat := 1096
abbrev mma_7 : Nat := 664
abbrev mma_8 : Nat := 720
abbrev mma_9 : Nat := 721
abbrev setMaxReg_0 : Nat := 191
abbrev setMaxReg_1 : Nat := 194
abbrev setMaxReg_2 : Nat := 541
abbrev setMaxReg_3 : Nat := 1130
abbrev setMaxReg_4 : Nat := 1206
abbrev setMaxReg_5 : Nat := 3754
abbrev shfl_0 : Nat := 12
abbrev shfl_1 : Nat := 21
abbrev shfl_10 : Nat := 764
abbrev shfl_11 : Nat := 766
abbrev shfl_12 : Nat := 817
abbrev shfl_13 : Nat := 880
abbrev shfl_14 : Nat := 882
abbrev shfl_15 : Nat := 1015
abbrev shfl_16 : Nat := 1016
abbrev shfl_17 : Nat := 1018
abbrev shfl_18 : Nat := 1061
abbrev shfl_19 : Nat := 1063
abbrev shfl_2 : Nat := 22
abbrev shfl_3 : Nat := 63
abbrev shfl_4 : Nat := 249
abbrev shfl_5 : Nat := 550
abbrev shfl_6 : Nat := 610
abbrev shfl_7 : Nat := 612
abbrev shfl_8 : Nat := 674
abbrev shfl_9 : Nat := 763
abbrev store_0 : Nat := 2939
abbrev store_1 : Nat := 3736
abbrev store_10 : Nat := 4481
abbrev store_11 : Nat := 4482
abbrev store_12 : Nat := 4516
abbrev store_13 : Nat := 4517
abbrev store_14 : Nat := 4551
abbrev store_15 : Nat := 4552
abbrev store_16 : Nat := 4586
abbrev store_17 : Nat := 4587
abbrev store_18 : Nat := 4637
abbrev store_19 : Nat := 4638
abbrev store_2 : Nat := 4341
abbrev store_20 : Nat := 4672
abbrev store_21 : Nat := 4673
abbrev store_22 : Nat := 4707
abbrev store_23 : Nat := 4708
abbrev store_24 : Nat := 4742
abbrev store_25 : Nat := 4743
abbrev store_26 : Nat := 4777
abbrev store_27 : Nat := 4778
abbrev store_28 : Nat := 4812
abbrev store_29 : Nat := 4813
abbrev store_3 : Nat := 4342
abbrev store_30 : Nat := 4847
abbrev store_31 : Nat := 4848
abbrev store_32 : Nat := 4882
abbrev store_33 : Nat := 4883
abbrev store_4 : Nat := 4376
abbrev store_5 : Nat := 4377
abbrev store_6 : Nat := 4411
abbrev store_7 : Nat := 4412
abbrev store_8 : Nat := 4446
abbrev store_9 : Nat := 4447
abbrev tcCommit_0 : Nat := 669
abbrev tcCommit_1 : Nat := 732
abbrev tcCommit_10 : Nat := 1101
abbrev tcCommit_11 : Nat := 1105
abbrev tcCommit_2 : Nat := 736
abbrev tcCommit_3 : Nat := 875
abbrev tcCommit_4 : Nat := 919
abbrev tcCommit_5 : Nat := 977
abbrev tcCommit_6 : Nat := 981
abbrev tcCommit_7 : Nat := 995
abbrev tcCommit_8 : Nat := 999
abbrev tcCommit_9 : Nat := 1056
abbrev tensorCopy_0 : Nat := 282
abbrev tensorCopy_1 : Nat := 290
abbrev tensorCopy_10 : Nat := 1169
abbrev tensorCopy_11 : Nat := 1171
abbrev tensorCopy_12 : Nat := 1177
abbrev tensorCopy_13 : Nat := 1178
abbrev tensorCopy_2 : Nat := 307
abbrev tensorCopy_3 : Nat := 315
abbrev tensorCopy_4 : Nat := 338
abbrev tensorCopy_5 : Nat := 346
abbrev tensorCopy_6 : Nat := 370
abbrev tensorCopy_7 : Nat := 405
abbrev tensorCopy_8 : Nat := 413
abbrev tensorCopy_9 : Nat := 441
abbrev tmemAlloc_0 : Nat := 543
abbrev tmemDealloc_0 : Nat := 1126
abbrev tmemLoad_0 : Nat := 1266
abbrev tmemLoad_1 : Nat := 1283
abbrev tmemLoad_10 : Nat := 3911
abbrev tmemLoad_11 : Nat := 3937
abbrev tmemLoad_12 : Nat := 3963
abbrev tmemLoad_13 : Nat := 3989
abbrev tmemLoad_14 : Nat := 4015
abbrev tmemLoad_15 : Nat := 4041
abbrev tmemLoad_16 : Nat := 4077
abbrev tmemLoad_17 : Nat := 4104
abbrev tmemLoad_18 : Nat := 4130
abbrev tmemLoad_19 : Nat := 4156
abbrev tmemLoad_2 : Nat := 1300
abbrev tmemLoad_20 : Nat := 4182
abbrev tmemLoad_21 : Nat := 4208
abbrev tmemLoad_22 : Nat := 4234
abbrev tmemLoad_23 : Nat := 4260
abbrev tmemLoad_24 : Nat := 4308
abbrev tmemLoad_25 : Nat := 4343
abbrev tmemLoad_26 : Nat := 4378
abbrev tmemLoad_27 : Nat := 4413
abbrev tmemLoad_28 : Nat := 4448
abbrev tmemLoad_29 : Nat := 4483
abbrev tmemLoad_3 : Nat := 1317
abbrev tmemLoad_30 : Nat := 4518
abbrev tmemLoad_31 : Nat := 4553
abbrev tmemLoad_32 : Nat := 4604
abbrev tmemLoad_33 : Nat := 4639
abbrev tmemLoad_34 : Nat := 4674
abbrev tmemLoad_35 : Nat := 4709
abbrev tmemLoad_36 : Nat := 4744
abbrev tmemLoad_37 : Nat := 4779
abbrev tmemLoad_38 : Nat := 4814
abbrev tmemLoad_39 : Nat := 4849
abbrev tmemLoad_4 : Nat := 2728
abbrev tmemLoad_5 : Nat := 2745
abbrev tmemLoad_6 : Nat := 2762
abbrev tmemLoad_7 : Nat := 2779
abbrev tmemLoad_8 : Nat := 3858
abbrev tmemLoad_9 : Nat := 3885
abbrev tmemRelinquish_0 : Nat := 1116
abbrev tmemStore_0 : Nat := 2529
abbrev tmemStore_1 : Nat := 2538
abbrev tmemStore_10 : Nat := 3936
abbrev tmemStore_11 : Nat := 3962
abbrev tmemStore_12 : Nat := 3988
abbrev tmemStore_13 : Nat := 4014
abbrev tmemStore_14 : Nat := 4040
abbrev tmemStore_15 : Nat := 4066
abbrev tmemStore_16 : Nat := 4103
abbrev tmemStore_17 : Nat := 4129
abbrev tmemStore_18 : Nat := 4155
abbrev tmemStore_19 : Nat := 4181
abbrev tmemStore_2 : Nat := 2547
abbrev tmemStore_20 : Nat := 4207
abbrev tmemStore_21 : Nat := 4233
abbrev tmemStore_22 : Nat := 4259
abbrev tmemStore_23 : Nat := 4285
abbrev tmemStore_3 : Nat := 2559
abbrev tmemStore_4 : Nat := 3544
abbrev tmemStore_5 : Nat := 3553
abbrev tmemStore_6 : Nat := 3562
abbrev tmemStore_7 : Nat := 3574
abbrev tmemStore_8 : Nat := 3884
abbrev tmemStore_9 : Nat := 3910
abbrev tmemWait_0 : Nat := 2548
abbrev tmemWait_1 : Nat := 2560
abbrev tmemWait_2 : Nat := 3563
abbrev tmemWait_3 : Nat := 3575
abbrev tmemWait_4 : Nat := 4067
abbrev tmemWait_5 : Nat := 4286
abbrev vote_0 : Nat := 3855
abbrev vote_1 : Nat := 4074
abbrev warpBar_0 : Nat := 2561
abbrev warpBar_1 : Nat := 3576

private theorem cert_barArrive_0 : barArrive_0 = Cert.Shard3.pc_bar_5 := rfl
private theorem cert_barArrive_1 : barArrive_1 = Cert.Shard5.pc_bar_7 := rfl
private theorem cert_barArrive_2 : barArrive_2 = Cert.Shard7.pc_bar_9 := rfl
private theorem cert_barArrive_3 : barArrive_3 = Cert.Shard7.pc_bar_10 := rfl
private theorem cert_barArrive_4 : barArrive_4 = Cert.Shard9.pc_bar_18 := rfl
private theorem cert_bar_0 : bar_0 = Cert.Shard1.pc_bar_2 := rfl
private theorem cert_bar_1 : bar_1 = Cert.Shard2.pc_bar_3 := rfl
private theorem cert_bar_2 : bar_2 = Cert.Shard2.pc_bar_4 := rfl
private theorem cert_bar_3 : bar_3 = Cert.Shard7.pc_bar_11 := rfl
private theorem cert_bar_4 : bar_4 = Cert.Shard7.pc_bar_12 := rfl
private theorem cert_bar_5 : bar_5 = Cert.Shard7.pc_bar_13 := rfl
private theorem cert_bar_6 : bar_6 = Cert.Shard7.pc_bar_14 := rfl
private theorem cert_bar_7 : bar_7 = Cert.Shard7.pc_bar_15 := rfl
private theorem cert_bar_8 : bar_8 = Cert.Shard8.pc_bar_16 := rfl
private theorem cert_bar_9 : bar_9 = Cert.Shard8.pc_bar_17 := rfl
private theorem cert_bulkCommit_0 : bulkCommit_0 = Cert.Shard2.pc_bulkCopy_12 := rfl
private theorem cert_bulkCommit_1 : bulkCommit_1 = Cert.Shard2.pc_bulkCopy_15 := rfl
private theorem cert_bulkWait_0 : bulkWait_0 = Cert.Shard2.pc_bulkCopy_16 := rfl
private theorem cert_bulkWait_1 : bulkWait_1 = Cert.Shard2.pc_bulkCopy_17 := rfl
private theorem cert_clusterArrive_0 : clusterArrive_0 = Cert.Shard0.pc_bar_0 := rfl
private theorem cert_clusterWait_0 : clusterWait_0 = Cert.Shard0.pc_bar_1 := rfl
private theorem cert_elect_0 : elect_0 = Cert.Shard0.pc_elect_0 := rfl
private theorem cert_elect_1 : elect_1 = Cert.Shard0.pc_elect_1 := rfl
private theorem cert_elect_10 : elect_10 = Cert.Shard0.pc_elect_10 := rfl
private theorem cert_elect_11 : elect_11 = Cert.Shard0.pc_elect_11 := rfl
private theorem cert_elect_12 : elect_12 = Cert.Shard0.pc_elect_12 := rfl
private theorem cert_elect_13 : elect_13 = Cert.Shard0.pc_elect_13 := rfl
private theorem cert_elect_14 : elect_14 = Cert.Shard0.pc_elect_14 := rfl
private theorem cert_elect_15 : elect_15 = Cert.Shard0.pc_elect_15 := rfl
private theorem cert_elect_16 : elect_16 = Cert.Shard0.pc_elect_16 := rfl
private theorem cert_elect_17 : elect_17 = Cert.Shard0.pc_elect_17 := rfl
private theorem cert_elect_18 : elect_18 = Cert.Shard0.pc_elect_18 := rfl
private theorem cert_elect_19 : elect_19 = Cert.Shard0.pc_elect_19 := rfl
private theorem cert_elect_2 : elect_2 = Cert.Shard0.pc_elect_2 := rfl
private theorem cert_elect_20 : elect_20 = Cert.Shard0.pc_elect_20 := rfl
private theorem cert_elect_21 : elect_21 = Cert.Shard0.pc_elect_21 := rfl
private theorem cert_elect_22 : elect_22 = Cert.Shard0.pc_elect_22 := rfl
private theorem cert_elect_23 : elect_23 = Cert.Shard0.pc_elect_23 := rfl
private theorem cert_elect_24 : elect_24 = Cert.Shard0.pc_elect_24 := rfl
private theorem cert_elect_25 : elect_25 = Cert.Shard0.pc_elect_25 := rfl
private theorem cert_elect_26 : elect_26 = Cert.Shard0.pc_elect_26 := rfl
private theorem cert_elect_27 : elect_27 = Cert.Shard0.pc_elect_27 := rfl
private theorem cert_elect_28 : elect_28 = Cert.Shard0.pc_elect_28 := rfl
private theorem cert_elect_29 : elect_29 = Cert.Shard0.pc_elect_29 := rfl
private theorem cert_elect_3 : elect_3 = Cert.Shard0.pc_elect_3 := rfl
private theorem cert_elect_30 : elect_30 = Cert.Shard0.pc_elect_30 := rfl
private theorem cert_elect_31 : elect_31 = Cert.Shard1.pc_elect_31 := rfl
private theorem cert_elect_32 : elect_32 = Cert.Shard1.pc_elect_32 := rfl
private theorem cert_elect_33 : elect_33 = Cert.Shard1.pc_elect_33 := rfl
private theorem cert_elect_34 : elect_34 = Cert.Shard1.pc_elect_34 := rfl
private theorem cert_elect_35 : elect_35 = Cert.Shard1.pc_elect_35 := rfl
private theorem cert_elect_36 : elect_36 = Cert.Shard1.pc_elect_36 := rfl
private theorem cert_elect_37 : elect_37 = Cert.Shard1.pc_elect_37 := rfl
private theorem cert_elect_38 : elect_38 = Cert.Shard1.pc_elect_38 := rfl
private theorem cert_elect_39 : elect_39 = Cert.Shard1.pc_elect_39 := rfl
private theorem cert_elect_4 : elect_4 = Cert.Shard0.pc_elect_4 := rfl
private theorem cert_elect_40 : elect_40 = Cert.Shard1.pc_elect_40 := rfl
private theorem cert_elect_41 : elect_41 = Cert.Shard1.pc_elect_41 := rfl
private theorem cert_elect_42 : elect_42 = Cert.Shard1.pc_elect_42 := rfl
private theorem cert_elect_43 : elect_43 = Cert.Shard1.pc_elect_43 := rfl
private theorem cert_elect_44 : elect_44 = Cert.Shard1.pc_elect_44 := rfl
private theorem cert_elect_45 : elect_45 = Cert.Shard1.pc_elect_45 := rfl
private theorem cert_elect_46 : elect_46 = Cert.Shard1.pc_elect_46 := rfl
private theorem cert_elect_47 : elect_47 = Cert.Shard1.pc_elect_47 := rfl
private theorem cert_elect_48 : elect_48 = Cert.Shard2.pc_elect_48 := rfl
private theorem cert_elect_49 : elect_49 = Cert.Shard2.pc_elect_49 := rfl
private theorem cert_elect_5 : elect_5 = Cert.Shard0.pc_elect_5 := rfl
private theorem cert_elect_50 : elect_50 = Cert.Shard2.pc_elect_50 := rfl
private theorem cert_elect_51 : elect_51 = Cert.Shard2.pc_elect_51 := rfl
private theorem cert_elect_52 : elect_52 = Cert.Shard5.pc_elect_52 := rfl
private theorem cert_elect_53 : elect_53 = Cert.Shard6.pc_elect_53 := rfl
private theorem cert_elect_6 : elect_6 = Cert.Shard0.pc_elect_6 := rfl
private theorem cert_elect_7 : elect_7 = Cert.Shard0.pc_elect_7 := rfl
private theorem cert_elect_8 : elect_8 = Cert.Shard0.pc_elect_8 := rfl
private theorem cert_elect_9 : elect_9 = Cert.Shard0.pc_elect_9 := rfl
private theorem cert_exit_0 : exit_0 = Cert.Shard9.pc_exit_0 := rfl
private theorem cert_fenceMbarInit_0 : fenceMbarInit_0 = Cert.Shard0.pc_fence_0 := rfl
private theorem cert_fenceMbarInit_1 : fenceMbarInit_1 = Cert.Shard0.pc_fence_1 := rfl
private theorem cert_fenceProxy_0 : fenceProxy_0 = Cert.Shard8.pc_fence_2 := rfl
private theorem cert_fenceProxy_1 : fenceProxy_1 = Cert.Shard9.pc_fence_3 := rfl
private theorem cert_load_0 : load_0 = Cert.Shard1.pc_load_0 := rfl
private theorem cert_load_1 : load_1 = Cert.Shard7.pc_load_1 := rfl
private theorem cert_load_2 : load_2 = Cert.Shard7.pc_load_2 := rfl
private theorem cert_load_3 : load_3 = Cert.Shard8.pc_load_3 := rfl
private theorem cert_load_4 : load_4 = Cert.Shard8.pc_load_4 := rfl
private theorem cert_mbarArrive_0 : mbarArrive_0 = Cert.Shard0.pc_mbarArrive_0 := rfl
private theorem cert_mbarArrive_1 : mbarArrive_1 = Cert.Shard0.pc_mbarArrive_1 := rfl
private theorem cert_mbarArrive_10 : mbarArrive_10 = Cert.Shard4.pc_mbarArrive_10 := rfl
private theorem cert_mbarArrive_11 : mbarArrive_11 = Cert.Shard5.pc_mbarArrive_11 := rfl
private theorem cert_mbarArrive_12 : mbarArrive_12 = Cert.Shard6.pc_mbarArrive_12 := rfl
private theorem cert_mbarArrive_13 : mbarArrive_13 = Cert.Shard6.pc_mbarArrive_13 := rfl
private theorem cert_mbarArrive_14 : mbarArrive_14 = Cert.Shard7.pc_mbarArrive_14 := rfl
private theorem cert_mbarArrive_15 : mbarArrive_15 = Cert.Shard7.pc_mbarArrive_15 := rfl
private theorem cert_mbarArrive_16 : mbarArrive_16 = Cert.Shard7.pc_mbarArrive_16 := rfl
private theorem cert_mbarArrive_17 : mbarArrive_17 = Cert.Shard7.pc_mbarArrive_17 := rfl
private theorem cert_mbarArrive_18 : mbarArrive_18 = Cert.Shard7.pc_mbarArrive_18 := rfl
private theorem cert_mbarArrive_19 : mbarArrive_19 = Cert.Shard8.pc_mbarArrive_19 := rfl
private theorem cert_mbarArrive_2 : mbarArrive_2 = Cert.Shard0.pc_mbarArrive_2 := rfl
private theorem cert_mbarArrive_20 : mbarArrive_20 = Cert.Shard8.pc_mbarArrive_20 := rfl
private theorem cert_mbarArrive_21 : mbarArrive_21 = Cert.Shard8.pc_mbarArrive_21 := rfl
private theorem cert_mbarArrive_22 : mbarArrive_22 = Cert.Shard8.pc_mbarArrive_22 := rfl
private theorem cert_mbarArrive_23 : mbarArrive_23 = Cert.Shard8.pc_mbarArrive_23 := rfl
private theorem cert_mbarArrive_24 : mbarArrive_24 = Cert.Shard8.pc_mbarArrive_24 := rfl
private theorem cert_mbarArrive_25 : mbarArrive_25 = Cert.Shard8.pc_mbarArrive_25 := rfl
private theorem cert_mbarArrive_26 : mbarArrive_26 = Cert.Shard9.pc_mbarArrive_26 := rfl
private theorem cert_mbarArrive_27 : mbarArrive_27 = Cert.Shard9.pc_mbarArrive_27 := rfl
private theorem cert_mbarArrive_3 : mbarArrive_3 = Cert.Shard0.pc_mbarArrive_3 := rfl
private theorem cert_mbarArrive_4 : mbarArrive_4 = Cert.Shard0.pc_mbarArrive_4 := rfl
private theorem cert_mbarArrive_5 : mbarArrive_5 = Cert.Shard0.pc_mbarArrive_5 := rfl
private theorem cert_mbarArrive_6 : mbarArrive_6 = Cert.Shard1.pc_mbarArrive_6 := rfl
private theorem cert_mbarArrive_7 : mbarArrive_7 = Cert.Shard2.pc_mbarArrive_7 := rfl
private theorem cert_mbarArrive_8 : mbarArrive_8 = Cert.Shard2.pc_mbarArrive_8 := rfl
private theorem cert_mbarArrive_9 : mbarArrive_9 = Cert.Shard2.pc_mbarArrive_9 := rfl
private theorem cert_mbarInit_0 : mbarInit_0 = Cert.Shard0.pc_mbarInit_0 := rfl
private theorem cert_mbarInit_1 : mbarInit_1 = Cert.Shard0.pc_mbarInit_1 := rfl
private theorem cert_mbarInit_10 : mbarInit_10 = Cert.Shard0.pc_mbarInit_10 := rfl
private theorem cert_mbarInit_11 : mbarInit_11 = Cert.Shard0.pc_mbarInit_11 := rfl
private theorem cert_mbarInit_12 : mbarInit_12 = Cert.Shard0.pc_mbarInit_12 := rfl
private theorem cert_mbarInit_13 : mbarInit_13 = Cert.Shard0.pc_mbarInit_13 := rfl
private theorem cert_mbarInit_14 : mbarInit_14 = Cert.Shard0.pc_mbarInit_14 := rfl
private theorem cert_mbarInit_15 : mbarInit_15 = Cert.Shard0.pc_mbarInit_15 := rfl
private theorem cert_mbarInit_16 : mbarInit_16 = Cert.Shard0.pc_mbarInit_16 := rfl
private theorem cert_mbarInit_17 : mbarInit_17 = Cert.Shard0.pc_mbarInit_17 := rfl
private theorem cert_mbarInit_18 : mbarInit_18 = Cert.Shard0.pc_mbarInit_18 := rfl
private theorem cert_mbarInit_19 : mbarInit_19 = Cert.Shard0.pc_mbarInit_19 := rfl
private theorem cert_mbarInit_2 : mbarInit_2 = Cert.Shard0.pc_mbarInit_2 := rfl
private theorem cert_mbarInit_20 : mbarInit_20 = Cert.Shard0.pc_mbarInit_20 := rfl
private theorem cert_mbarInit_21 : mbarInit_21 = Cert.Shard0.pc_mbarInit_21 := rfl
private theorem cert_mbarInit_22 : mbarInit_22 = Cert.Shard0.pc_mbarInit_22 := rfl
private theorem cert_mbarInit_23 : mbarInit_23 = Cert.Shard0.pc_mbarInit_23 := rfl
private theorem cert_mbarInit_24 : mbarInit_24 = Cert.Shard0.pc_mbarInit_24 := rfl
private theorem cert_mbarInit_25 : mbarInit_25 = Cert.Shard0.pc_mbarInit_25 := rfl
private theorem cert_mbarInit_26 : mbarInit_26 = Cert.Shard0.pc_mbarInit_26 := rfl
private theorem cert_mbarInit_27 : mbarInit_27 = Cert.Shard0.pc_mbarInit_27 := rfl
private theorem cert_mbarInit_28 : mbarInit_28 = Cert.Shard0.pc_mbarInit_28 := rfl
private theorem cert_mbarInit_29 : mbarInit_29 = Cert.Shard0.pc_mbarInit_29 := rfl
private theorem cert_mbarInit_3 : mbarInit_3 = Cert.Shard0.pc_mbarInit_3 := rfl
private theorem cert_mbarInit_30 : mbarInit_30 = Cert.Shard0.pc_mbarInit_30 := rfl
private theorem cert_mbarInit_31 : mbarInit_31 = Cert.Shard0.pc_mbarInit_31 := rfl
private theorem cert_mbarInit_32 : mbarInit_32 = Cert.Shard0.pc_mbarInit_32 := rfl
private theorem cert_mbarInit_33 : mbarInit_33 = Cert.Shard0.pc_mbarInit_33 := rfl
private theorem cert_mbarInit_34 : mbarInit_34 = Cert.Shard0.pc_mbarInit_34 := rfl
private theorem cert_mbarInit_35 : mbarInit_35 = Cert.Shard0.pc_mbarInit_35 := rfl
private theorem cert_mbarInit_36 : mbarInit_36 = Cert.Shard0.pc_mbarInit_36 := rfl
private theorem cert_mbarInit_4 : mbarInit_4 = Cert.Shard0.pc_mbarInit_4 := rfl
private theorem cert_mbarInit_5 : mbarInit_5 = Cert.Shard0.pc_mbarInit_5 := rfl
private theorem cert_mbarInit_6 : mbarInit_6 = Cert.Shard0.pc_mbarInit_6 := rfl
private theorem cert_mbarInit_7 : mbarInit_7 = Cert.Shard0.pc_mbarInit_7 := rfl
private theorem cert_mbarInit_8 : mbarInit_8 = Cert.Shard0.pc_mbarInit_8 := rfl
private theorem cert_mbarInit_9 : mbarInit_9 = Cert.Shard0.pc_mbarInit_9 := rfl
private theorem cert_mbarWait_0 : mbarWait_0 = Cert.Shard0.pc_mbarWait_0 := rfl
private theorem cert_mbarWait_1 : mbarWait_1 = Cert.Shard0.pc_mbarWait_1 := rfl
private theorem cert_mbarWait_10 : mbarWait_10 = Cert.Shard1.pc_mbarWait_10 := rfl
private theorem cert_mbarWait_11 : mbarWait_11 = Cert.Shard1.pc_mbarWait_11 := rfl
private theorem cert_mbarWait_12 : mbarWait_12 = Cert.Shard1.pc_mbarWait_12 := rfl
private theorem cert_mbarWait_13 : mbarWait_13 = Cert.Shard1.pc_mbarWait_13 := rfl
private theorem cert_mbarWait_14 : mbarWait_14 = Cert.Shard1.pc_mbarWait_14 := rfl
private theorem cert_mbarWait_15 : mbarWait_15 = Cert.Shard1.pc_mbarWait_15 := rfl
private theorem cert_mbarWait_16 : mbarWait_16 = Cert.Shard1.pc_mbarWait_16 := rfl
private theorem cert_mbarWait_17 : mbarWait_17 = Cert.Shard1.pc_mbarWait_17 := rfl
private theorem cert_mbarWait_18 : mbarWait_18 = Cert.Shard1.pc_mbarWait_18 := rfl
private theorem cert_mbarWait_19 : mbarWait_19 = Cert.Shard1.pc_mbarWait_19 := rfl
private theorem cert_mbarWait_2 : mbarWait_2 = Cert.Shard0.pc_mbarWait_2 := rfl
private theorem cert_mbarWait_20 : mbarWait_20 = Cert.Shard1.pc_mbarWait_20 := rfl
private theorem cert_mbarWait_21 : mbarWait_21 = Cert.Shard1.pc_mbarWait_21 := rfl
private theorem cert_mbarWait_22 : mbarWait_22 = Cert.Shard1.pc_mbarWait_22 := rfl
private theorem cert_mbarWait_23 : mbarWait_23 = Cert.Shard1.pc_mbarWait_23 := rfl
private theorem cert_mbarWait_24 : mbarWait_24 = Cert.Shard2.pc_mbarWait_24 := rfl
private theorem cert_mbarWait_25 : mbarWait_25 = Cert.Shard2.pc_mbarWait_25 := rfl
private theorem cert_mbarWait_26 : mbarWait_26 = Cert.Shard2.pc_mbarWait_26 := rfl
private theorem cert_mbarWait_27 : mbarWait_27 = Cert.Shard2.pc_mbarWait_27 := rfl
private theorem cert_mbarWait_28 : mbarWait_28 = Cert.Shard2.pc_mbarWait_28 := rfl
private theorem cert_mbarWait_29 : mbarWait_29 = Cert.Shard2.pc_mbarWait_29 := rfl
private theorem cert_mbarWait_3 : mbarWait_3 = Cert.Shard0.pc_mbarWait_3 := rfl
private theorem cert_mbarWait_30 : mbarWait_30 = Cert.Shard2.pc_mbarWait_30 := rfl
private theorem cert_mbarWait_31 : mbarWait_31 = Cert.Shard2.pc_mbarWait_31 := rfl
private theorem cert_mbarWait_32 : mbarWait_32 = Cert.Shard5.pc_mbarWait_32 := rfl
private theorem cert_mbarWait_33 : mbarWait_33 = Cert.Shard5.pc_mbarWait_33 := rfl
private theorem cert_mbarWait_34 : mbarWait_34 = Cert.Shard7.pc_mbarWait_34 := rfl
private theorem cert_mbarWait_35 : mbarWait_35 = Cert.Shard7.pc_mbarWait_35 := rfl
private theorem cert_mbarWait_36 : mbarWait_36 = Cert.Shard8.pc_mbarWait_36 := rfl
private theorem cert_mbarWait_37 : mbarWait_37 = Cert.Shard8.pc_mbarWait_37 := rfl
private theorem cert_mbarWait_38 : mbarWait_38 = Cert.Shard8.pc_mbarWait_38 := rfl
private theorem cert_mbarWait_39 : mbarWait_39 = Cert.Shard8.pc_mbarWait_39 := rfl
private theorem cert_mbarWait_4 : mbarWait_4 = Cert.Shard0.pc_mbarWait_4 := rfl
private theorem cert_mbarWait_40 : mbarWait_40 = Cert.Shard9.pc_mbarWait_40 := rfl
private theorem cert_mbarWait_5 : mbarWait_5 = Cert.Shard0.pc_mbarWait_5 := rfl
private theorem cert_mbarWait_6 : mbarWait_6 = Cert.Shard0.pc_mbarWait_6 := rfl
private theorem cert_mbarWait_7 : mbarWait_7 = Cert.Shard0.pc_mbarWait_7 := rfl
private theorem cert_mbarWait_8 : mbarWait_8 = Cert.Shard0.pc_mbarWait_8 := rfl
private theorem cert_mbarWait_9 : mbarWait_9 = Cert.Shard0.pc_mbarWait_9 := rfl
private theorem cert_mma_0 : mma_0 = Cert.Shard1.pc_mma_0 := rfl
private theorem cert_mma_1 : mma_1 = Cert.Shard1.pc_mma_1 := rfl
private theorem cert_mma_10 : mma_10 = Cert.Shard1.pc_mma_10 := rfl
private theorem cert_mma_11 : mma_11 = Cert.Shard1.pc_mma_11 := rfl
private theorem cert_mma_12 : mma_12 = Cert.Shard1.pc_mma_12 := rfl
private theorem cert_mma_13 : mma_13 = Cert.Shard1.pc_mma_13 := rfl
private theorem cert_mma_14 : mma_14 = Cert.Shard1.pc_mma_14 := rfl
private theorem cert_mma_15 : mma_15 = Cert.Shard1.pc_mma_15 := rfl
private theorem cert_mma_16 : mma_16 = Cert.Shard1.pc_mma_16 := rfl
private theorem cert_mma_17 : mma_17 = Cert.Shard1.pc_mma_17 := rfl
private theorem cert_mma_18 : mma_18 = Cert.Shard1.pc_mma_18 := rfl
private theorem cert_mma_19 : mma_19 = Cert.Shard1.pc_mma_19 := rfl
private theorem cert_mma_2 : mma_2 = Cert.Shard1.pc_mma_2 := rfl
private theorem cert_mma_20 : mma_20 = Cert.Shard1.pc_mma_20 := rfl
private theorem cert_mma_21 : mma_21 = Cert.Shard1.pc_mma_21 := rfl
private theorem cert_mma_22 : mma_22 = Cert.Shard1.pc_mma_22 := rfl
private theorem cert_mma_23 : mma_23 = Cert.Shard1.pc_mma_23 := rfl
private theorem cert_mma_24 : mma_24 = Cert.Shard1.pc_mma_24 := rfl
private theorem cert_mma_25 : mma_25 = Cert.Shard1.pc_mma_25 := rfl
private theorem cert_mma_26 : mma_26 = Cert.Shard1.pc_mma_26 := rfl
private theorem cert_mma_27 : mma_27 = Cert.Shard1.pc_mma_27 := rfl
private theorem cert_mma_28 : mma_28 = Cert.Shard1.pc_mma_28 := rfl
private theorem cert_mma_29 : mma_29 = Cert.Shard1.pc_mma_29 := rfl
private theorem cert_mma_3 : mma_3 = Cert.Shard1.pc_mma_3 := rfl
private theorem cert_mma_30 : mma_30 = Cert.Shard1.pc_mma_30 := rfl
private theorem cert_mma_31 : mma_31 = Cert.Shard1.pc_mma_31 := rfl
private theorem cert_mma_32 : mma_32 = Cert.Shard1.pc_mma_32 := rfl
private theorem cert_mma_33 : mma_33 = Cert.Shard1.pc_mma_33 := rfl
private theorem cert_mma_34 : mma_34 = Cert.Shard1.pc_mma_34 := rfl
private theorem cert_mma_35 : mma_35 = Cert.Shard1.pc_mma_35 := rfl
private theorem cert_mma_36 : mma_36 = Cert.Shard1.pc_mma_36 := rfl
private theorem cert_mma_37 : mma_37 = Cert.Shard1.pc_mma_37 := rfl
private theorem cert_mma_38 : mma_38 = Cert.Shard1.pc_mma_38 := rfl
private theorem cert_mma_39 : mma_39 = Cert.Shard1.pc_mma_39 := rfl
private theorem cert_mma_4 : mma_4 = Cert.Shard1.pc_mma_4 := rfl
private theorem cert_mma_40 : mma_40 = Cert.Shard1.pc_mma_40 := rfl
private theorem cert_mma_41 : mma_41 = Cert.Shard1.pc_mma_41 := rfl
private theorem cert_mma_42 : mma_42 = Cert.Shard1.pc_mma_42 := rfl
private theorem cert_mma_43 : mma_43 = Cert.Shard1.pc_mma_43 := rfl
private theorem cert_mma_44 : mma_44 = Cert.Shard1.pc_mma_44 := rfl
private theorem cert_mma_45 : mma_45 = Cert.Shard1.pc_mma_45 := rfl
private theorem cert_mma_46 : mma_46 = Cert.Shard1.pc_mma_46 := rfl
private theorem cert_mma_47 : mma_47 = Cert.Shard1.pc_mma_47 := rfl
private theorem cert_mma_48 : mma_48 = Cert.Shard2.pc_mma_48 := rfl
private theorem cert_mma_49 : mma_49 = Cert.Shard2.pc_mma_49 := rfl
private theorem cert_mma_5 : mma_5 = Cert.Shard1.pc_mma_5 := rfl
private theorem cert_mma_50 : mma_50 = Cert.Shard2.pc_mma_50 := rfl
private theorem cert_mma_51 : mma_51 = Cert.Shard2.pc_mma_51 := rfl
private theorem cert_mma_52 : mma_52 = Cert.Shard2.pc_mma_52 := rfl
private theorem cert_mma_53 : mma_53 = Cert.Shard2.pc_mma_53 := rfl
private theorem cert_mma_54 : mma_54 = Cert.Shard2.pc_mma_54 := rfl
private theorem cert_mma_55 : mma_55 = Cert.Shard2.pc_mma_55 := rfl
private theorem cert_mma_56 : mma_56 = Cert.Shard2.pc_mma_56 := rfl
private theorem cert_mma_57 : mma_57 = Cert.Shard2.pc_mma_57 := rfl
private theorem cert_mma_58 : mma_58 = Cert.Shard2.pc_mma_58 := rfl
private theorem cert_mma_59 : mma_59 = Cert.Shard2.pc_mma_59 := rfl
private theorem cert_mma_6 : mma_6 = Cert.Shard1.pc_mma_6 := rfl
private theorem cert_mma_60 : mma_60 = Cert.Shard2.pc_mma_60 := rfl
private theorem cert_mma_61 : mma_61 = Cert.Shard2.pc_mma_61 := rfl
private theorem cert_mma_62 : mma_62 = Cert.Shard2.pc_mma_62 := rfl
private theorem cert_mma_63 : mma_63 = Cert.Shard2.pc_mma_63 := rfl
private theorem cert_mma_7 : mma_7 = Cert.Shard1.pc_mma_7 := rfl
private theorem cert_mma_8 : mma_8 = Cert.Shard1.pc_mma_8 := rfl
private theorem cert_mma_9 : mma_9 = Cert.Shard1.pc_mma_9 := rfl
private theorem cert_setMaxReg_0 : setMaxReg_0 = Cert.Shard0.pc_setMaxReg_0 := rfl
private theorem cert_setMaxReg_1 : setMaxReg_1 = Cert.Shard0.pc_setMaxReg_1 := rfl
private theorem cert_setMaxReg_2 : setMaxReg_2 = Cert.Shard1.pc_setMaxReg_2 := rfl
private theorem cert_setMaxReg_3 : setMaxReg_3 = Cert.Shard2.pc_setMaxReg_3 := rfl
private theorem cert_setMaxReg_4 : setMaxReg_4 = Cert.Shard2.pc_setMaxReg_4 := rfl
private theorem cert_setMaxReg_5 : setMaxReg_5 = Cert.Shard7.pc_setMaxReg_5 := rfl
private theorem cert_shfl_0 : shfl_0 = Cert.Shard0.pc_shfl_0 := rfl
private theorem cert_shfl_1 : shfl_1 = Cert.Shard0.pc_shfl_1 := rfl
private theorem cert_shfl_10 : shfl_10 = Cert.Shard1.pc_shfl_10 := rfl
private theorem cert_shfl_11 : shfl_11 = Cert.Shard1.pc_shfl_11 := rfl
private theorem cert_shfl_12 : shfl_12 = Cert.Shard1.pc_shfl_12 := rfl
private theorem cert_shfl_13 : shfl_13 = Cert.Shard1.pc_shfl_13 := rfl
private theorem cert_shfl_14 : shfl_14 = Cert.Shard1.pc_shfl_14 := rfl
private theorem cert_shfl_15 : shfl_15 = Cert.Shard1.pc_shfl_15 := rfl
private theorem cert_shfl_16 : shfl_16 = Cert.Shard1.pc_shfl_16 := rfl
private theorem cert_shfl_17 : shfl_17 = Cert.Shard1.pc_shfl_17 := rfl
private theorem cert_shfl_18 : shfl_18 = Cert.Shard2.pc_shfl_18 := rfl
private theorem cert_shfl_19 : shfl_19 = Cert.Shard2.pc_shfl_19 := rfl
private theorem cert_shfl_2 : shfl_2 = Cert.Shard0.pc_shfl_2 := rfl
private theorem cert_shfl_3 : shfl_3 = Cert.Shard0.pc_shfl_3 := rfl
private theorem cert_shfl_4 : shfl_4 = Cert.Shard0.pc_shfl_4 := rfl
private theorem cert_shfl_5 : shfl_5 = Cert.Shard1.pc_shfl_5 := rfl
private theorem cert_shfl_6 : shfl_6 = Cert.Shard1.pc_shfl_6 := rfl
private theorem cert_shfl_7 : shfl_7 = Cert.Shard1.pc_shfl_7 := rfl
private theorem cert_shfl_8 : shfl_8 = Cert.Shard1.pc_shfl_8 := rfl
private theorem cert_shfl_9 : shfl_9 = Cert.Shard1.pc_shfl_9 := rfl
private theorem cert_store_0 : store_0 = Cert.Shard5.pc_store_0 := rfl
private theorem cert_store_1 : store_1 = Cert.Shard7.pc_store_1 := rfl
private theorem cert_store_10 : store_10 = Cert.Shard8.pc_store_10 := rfl
private theorem cert_store_11 : store_11 = Cert.Shard8.pc_store_11 := rfl
private theorem cert_store_12 : store_12 = Cert.Shard8.pc_store_12 := rfl
private theorem cert_store_13 : store_13 = Cert.Shard8.pc_store_13 := rfl
private theorem cert_store_14 : store_14 = Cert.Shard8.pc_store_14 := rfl
private theorem cert_store_15 : store_15 = Cert.Shard8.pc_store_15 := rfl
private theorem cert_store_16 : store_16 = Cert.Shard8.pc_store_16 := rfl
private theorem cert_store_17 : store_17 = Cert.Shard8.pc_store_17 := rfl
private theorem cert_store_18 : store_18 = Cert.Shard9.pc_store_18 := rfl
private theorem cert_store_19 : store_19 = Cert.Shard9.pc_store_19 := rfl
private theorem cert_store_2 : store_2 = Cert.Shard8.pc_store_2 := rfl
private theorem cert_store_20 : store_20 = Cert.Shard9.pc_store_20 := rfl
private theorem cert_store_21 : store_21 = Cert.Shard9.pc_store_21 := rfl
private theorem cert_store_22 : store_22 = Cert.Shard9.pc_store_22 := rfl
private theorem cert_store_23 : store_23 = Cert.Shard9.pc_store_23 := rfl
private theorem cert_store_24 : store_24 = Cert.Shard9.pc_store_24 := rfl
private theorem cert_store_25 : store_25 = Cert.Shard9.pc_store_25 := rfl
private theorem cert_store_26 : store_26 = Cert.Shard9.pc_store_26 := rfl
private theorem cert_store_27 : store_27 = Cert.Shard9.pc_store_27 := rfl
private theorem cert_store_28 : store_28 = Cert.Shard9.pc_store_28 := rfl
private theorem cert_store_29 : store_29 = Cert.Shard9.pc_store_29 := rfl
private theorem cert_store_3 : store_3 = Cert.Shard8.pc_store_3 := rfl
private theorem cert_store_30 : store_30 = Cert.Shard9.pc_store_30 := rfl
private theorem cert_store_31 : store_31 = Cert.Shard9.pc_store_31 := rfl
private theorem cert_store_32 : store_32 = Cert.Shard9.pc_store_32 := rfl
private theorem cert_store_33 : store_33 = Cert.Shard9.pc_store_33 := rfl
private theorem cert_store_4 : store_4 = Cert.Shard8.pc_store_4 := rfl
private theorem cert_store_5 : store_5 = Cert.Shard8.pc_store_5 := rfl
private theorem cert_store_6 : store_6 = Cert.Shard8.pc_store_6 := rfl
private theorem cert_store_7 : store_7 = Cert.Shard8.pc_store_7 := rfl
private theorem cert_store_8 : store_8 = Cert.Shard8.pc_store_8 := rfl
private theorem cert_store_9 : store_9 = Cert.Shard8.pc_store_9 := rfl
private theorem cert_tcCommit_0 : tcCommit_0 = Cert.Shard1.pc_tc_1 := rfl
private theorem cert_tcCommit_1 : tcCommit_1 = Cert.Shard1.pc_tc_2 := rfl
private theorem cert_tcCommit_10 : tcCommit_10 = Cert.Shard2.pc_tc_11 := rfl
private theorem cert_tcCommit_11 : tcCommit_11 = Cert.Shard2.pc_tc_12 := rfl
private theorem cert_tcCommit_2 : tcCommit_2 = Cert.Shard1.pc_tc_3 := rfl
private theorem cert_tcCommit_3 : tcCommit_3 = Cert.Shard1.pc_tc_4 := rfl
private theorem cert_tcCommit_4 : tcCommit_4 = Cert.Shard1.pc_tc_5 := rfl
private theorem cert_tcCommit_5 : tcCommit_5 = Cert.Shard1.pc_tc_6 := rfl
private theorem cert_tcCommit_6 : tcCommit_6 = Cert.Shard1.pc_tc_7 := rfl
private theorem cert_tcCommit_7 : tcCommit_7 = Cert.Shard1.pc_tc_8 := rfl
private theorem cert_tcCommit_8 : tcCommit_8 = Cert.Shard1.pc_tc_9 := rfl
private theorem cert_tcCommit_9 : tcCommit_9 = Cert.Shard2.pc_tc_10 := rfl
private theorem cert_tensorCopy_0 : tensorCopy_0 = Cert.Shard0.pc_bulkCopy_0 := rfl
private theorem cert_tensorCopy_1 : tensorCopy_1 = Cert.Shard0.pc_bulkCopy_1 := rfl
private theorem cert_tensorCopy_10 : tensorCopy_10 = Cert.Shard2.pc_bulkCopy_10 := rfl
private theorem cert_tensorCopy_11 : tensorCopy_11 = Cert.Shard2.pc_bulkCopy_11 := rfl
private theorem cert_tensorCopy_12 : tensorCopy_12 = Cert.Shard2.pc_bulkCopy_13 := rfl
private theorem cert_tensorCopy_13 : tensorCopy_13 = Cert.Shard2.pc_bulkCopy_14 := rfl
private theorem cert_tensorCopy_2 : tensorCopy_2 = Cert.Shard0.pc_bulkCopy_2 := rfl
private theorem cert_tensorCopy_3 : tensorCopy_3 = Cert.Shard0.pc_bulkCopy_3 := rfl
private theorem cert_tensorCopy_4 : tensorCopy_4 = Cert.Shard0.pc_bulkCopy_4 := rfl
private theorem cert_tensorCopy_5 : tensorCopy_5 = Cert.Shard0.pc_bulkCopy_5 := rfl
private theorem cert_tensorCopy_6 : tensorCopy_6 = Cert.Shard0.pc_bulkCopy_6 := rfl
private theorem cert_tensorCopy_7 : tensorCopy_7 = Cert.Shard0.pc_bulkCopy_7 := rfl
private theorem cert_tensorCopy_8 : tensorCopy_8 = Cert.Shard0.pc_bulkCopy_8 := rfl
private theorem cert_tensorCopy_9 : tensorCopy_9 = Cert.Shard0.pc_bulkCopy_9 := rfl
private theorem cert_tmemAlloc_0 : tmemAlloc_0 = Cert.Shard1.pc_tc_0 := rfl
private theorem cert_tmemDealloc_0 : tmemDealloc_0 = Cert.Shard2.pc_tc_14 := rfl
private theorem cert_tmemLoad_0 : tmemLoad_0 = Cert.Shard2.pc_tc_15 := rfl
private theorem cert_tmemLoad_1 : tmemLoad_1 = Cert.Shard2.pc_tc_16 := rfl
private theorem cert_tmemLoad_10 : tmemLoad_10 = Cert.Shard7.pc_tc_39 := rfl
private theorem cert_tmemLoad_11 : tmemLoad_11 = Cert.Shard7.pc_tc_41 := rfl
private theorem cert_tmemLoad_12 : tmemLoad_12 = Cert.Shard7.pc_tc_43 := rfl
private theorem cert_tmemLoad_13 : tmemLoad_13 = Cert.Shard7.pc_tc_45 := rfl
private theorem cert_tmemLoad_14 : tmemLoad_14 = Cert.Shard7.pc_tc_47 := rfl
private theorem cert_tmemLoad_15 : tmemLoad_15 = Cert.Shard7.pc_tc_49 := rfl
private theorem cert_tmemLoad_16 : tmemLoad_16 = Cert.Shard7.pc_tc_52 := rfl
private theorem cert_tmemLoad_17 : tmemLoad_17 = Cert.Shard8.pc_tc_54 := rfl
private theorem cert_tmemLoad_18 : tmemLoad_18 = Cert.Shard8.pc_tc_56 := rfl
private theorem cert_tmemLoad_19 : tmemLoad_19 = Cert.Shard8.pc_tc_58 := rfl
private theorem cert_tmemLoad_2 : tmemLoad_2 = Cert.Shard2.pc_tc_17 := rfl
private theorem cert_tmemLoad_20 : tmemLoad_20 = Cert.Shard8.pc_tc_60 := rfl
private theorem cert_tmemLoad_21 : tmemLoad_21 = Cert.Shard8.pc_tc_62 := rfl
private theorem cert_tmemLoad_22 : tmemLoad_22 = Cert.Shard8.pc_tc_64 := rfl
private theorem cert_tmemLoad_23 : tmemLoad_23 = Cert.Shard8.pc_tc_66 := rfl
private theorem cert_tmemLoad_24 : tmemLoad_24 = Cert.Shard8.pc_tc_69 := rfl
private theorem cert_tmemLoad_25 : tmemLoad_25 = Cert.Shard8.pc_tc_70 := rfl
private theorem cert_tmemLoad_26 : tmemLoad_26 = Cert.Shard8.pc_tc_71 := rfl
private theorem cert_tmemLoad_27 : tmemLoad_27 = Cert.Shard8.pc_tc_72 := rfl
private theorem cert_tmemLoad_28 : tmemLoad_28 = Cert.Shard8.pc_tc_73 := rfl
private theorem cert_tmemLoad_29 : tmemLoad_29 = Cert.Shard8.pc_tc_74 := rfl
private theorem cert_tmemLoad_3 : tmemLoad_3 = Cert.Shard2.pc_tc_18 := rfl
private theorem cert_tmemLoad_30 : tmemLoad_30 = Cert.Shard8.pc_tc_75 := rfl
private theorem cert_tmemLoad_31 : tmemLoad_31 = Cert.Shard8.pc_tc_76 := rfl
private theorem cert_tmemLoad_32 : tmemLoad_32 = Cert.Shard8.pc_tc_77 := rfl
private theorem cert_tmemLoad_33 : tmemLoad_33 = Cert.Shard9.pc_tc_78 := rfl
private theorem cert_tmemLoad_34 : tmemLoad_34 = Cert.Shard9.pc_tc_79 := rfl
private theorem cert_tmemLoad_35 : tmemLoad_35 = Cert.Shard9.pc_tc_80 := rfl
private theorem cert_tmemLoad_36 : tmemLoad_36 = Cert.Shard9.pc_tc_81 := rfl
private theorem cert_tmemLoad_37 : tmemLoad_37 = Cert.Shard9.pc_tc_82 := rfl
private theorem cert_tmemLoad_38 : tmemLoad_38 = Cert.Shard9.pc_tc_83 := rfl
private theorem cert_tmemLoad_39 : tmemLoad_39 = Cert.Shard9.pc_tc_84 := rfl
private theorem cert_tmemLoad_4 : tmemLoad_4 = Cert.Shard5.pc_tc_25 := rfl
private theorem cert_tmemLoad_5 : tmemLoad_5 = Cert.Shard5.pc_tc_26 := rfl
private theorem cert_tmemLoad_6 : tmemLoad_6 = Cert.Shard5.pc_tc_27 := rfl
private theorem cert_tmemLoad_7 : tmemLoad_7 = Cert.Shard5.pc_tc_28 := rfl
private theorem cert_tmemLoad_8 : tmemLoad_8 = Cert.Shard7.pc_tc_35 := rfl
private theorem cert_tmemLoad_9 : tmemLoad_9 = Cert.Shard7.pc_tc_37 := rfl
private theorem cert_tmemRelinquish_0 : tmemRelinquish_0 = Cert.Shard2.pc_tc_13 := rfl
private theorem cert_tmemStore_0 : tmemStore_0 = Cert.Shard4.pc_tc_19 := rfl
private theorem cert_tmemStore_1 : tmemStore_1 = Cert.Shard4.pc_tc_20 := rfl
private theorem cert_tmemStore_10 : tmemStore_10 = Cert.Shard7.pc_tc_40 := rfl
private theorem cert_tmemStore_11 : tmemStore_11 = Cert.Shard7.pc_tc_42 := rfl
private theorem cert_tmemStore_12 : tmemStore_12 = Cert.Shard7.pc_tc_44 := rfl
private theorem cert_tmemStore_13 : tmemStore_13 = Cert.Shard7.pc_tc_46 := rfl
private theorem cert_tmemStore_14 : tmemStore_14 = Cert.Shard7.pc_tc_48 := rfl
private theorem cert_tmemStore_15 : tmemStore_15 = Cert.Shard7.pc_tc_50 := rfl
private theorem cert_tmemStore_16 : tmemStore_16 = Cert.Shard8.pc_tc_53 := rfl
private theorem cert_tmemStore_17 : tmemStore_17 = Cert.Shard8.pc_tc_55 := rfl
private theorem cert_tmemStore_18 : tmemStore_18 = Cert.Shard8.pc_tc_57 := rfl
private theorem cert_tmemStore_19 : tmemStore_19 = Cert.Shard8.pc_tc_59 := rfl
private theorem cert_tmemStore_2 : tmemStore_2 = Cert.Shard4.pc_tc_21 := rfl
private theorem cert_tmemStore_20 : tmemStore_20 = Cert.Shard8.pc_tc_61 := rfl
private theorem cert_tmemStore_21 : tmemStore_21 = Cert.Shard8.pc_tc_63 := rfl
private theorem cert_tmemStore_22 : tmemStore_22 = Cert.Shard8.pc_tc_65 := rfl
private theorem cert_tmemStore_23 : tmemStore_23 = Cert.Shard8.pc_tc_67 := rfl
private theorem cert_tmemStore_3 : tmemStore_3 = Cert.Shard4.pc_tc_23 := rfl
private theorem cert_tmemStore_4 : tmemStore_4 = Cert.Shard6.pc_tc_29 := rfl
private theorem cert_tmemStore_5 : tmemStore_5 = Cert.Shard6.pc_tc_30 := rfl
private theorem cert_tmemStore_6 : tmemStore_6 = Cert.Shard6.pc_tc_31 := rfl
private theorem cert_tmemStore_7 : tmemStore_7 = Cert.Shard6.pc_tc_33 := rfl
private theorem cert_tmemStore_8 : tmemStore_8 = Cert.Shard7.pc_tc_36 := rfl
private theorem cert_tmemStore_9 : tmemStore_9 = Cert.Shard7.pc_tc_38 := rfl
private theorem cert_tmemWait_0 : tmemWait_0 = Cert.Shard4.pc_tc_22 := rfl
private theorem cert_tmemWait_1 : tmemWait_1 = Cert.Shard5.pc_tc_24 := rfl
private theorem cert_tmemWait_2 : tmemWait_2 = Cert.Shard6.pc_tc_32 := rfl
private theorem cert_tmemWait_3 : tmemWait_3 = Cert.Shard6.pc_tc_34 := rfl
private theorem cert_tmemWait_4 : tmemWait_4 = Cert.Shard7.pc_tc_51 := rfl
private theorem cert_tmemWait_5 : tmemWait_5 = Cert.Shard8.pc_tc_68 := rfl
private theorem cert_vote_0 : vote_0 = Cert.Shard7.pc_vote_0 := rfl
private theorem cert_vote_1 : vote_1 = Cert.Shard7.pc_vote_1 := rfl
private theorem cert_warpBar_0 : warpBar_0 = Cert.Shard5.pc_bar_6 := rfl
private theorem cert_warpBar_1 : warpBar_1 = Cert.Shard6.pc_bar_8 := rfl

@[expose] def bar : Array Nat := #[bar_0, bar_1, bar_2, bar_3, bar_4, bar_5, bar_6, bar_7, bar_8,
    bar_9]
@[expose] def barArrive : Array Nat := #[barArrive_0, barArrive_1, barArrive_2, barArrive_3,
    barArrive_4]
@[expose] def elect : Array Nat := #[elect_0, elect_1, elect_2, elect_3, elect_4, elect_5,
    elect_6, elect_7, elect_8, elect_9, elect_10, elect_11, elect_12, elect_13, elect_14,
    elect_15, elect_16, elect_17, elect_18, elect_19, elect_20, elect_21, elect_22, elect_23,
    elect_24, elect_25, elect_26, elect_27, elect_28, elect_29, elect_30, elect_31, elect_32,
    elect_33, elect_34, elect_35, elect_36, elect_37, elect_38, elect_39, elect_40, elect_41,
    elect_42, elect_43, elect_44, elect_45, elect_46, elect_47, elect_48, elect_49, elect_50,
    elect_51, elect_52, elect_53]
@[expose] def load : Array Nat := #[load_0, load_1, load_2, load_3, load_4]
@[expose] def mbarArrive : Array Nat := #[mbarArrive_0, mbarArrive_1, mbarArrive_2, mbarArrive_3,
    mbarArrive_4, mbarArrive_5, mbarArrive_6, mbarArrive_7, mbarArrive_8, mbarArrive_9,
    mbarArrive_10, mbarArrive_11, mbarArrive_12, mbarArrive_13, mbarArrive_14, mbarArrive_15,
    mbarArrive_16, mbarArrive_17, mbarArrive_18, mbarArrive_19, mbarArrive_20, mbarArrive_21,
    mbarArrive_22, mbarArrive_23, mbarArrive_24, mbarArrive_25, mbarArrive_26, mbarArrive_27]
@[expose] def mbarInit : Array Nat := #[mbarInit_0, mbarInit_1, mbarInit_2, mbarInit_3,
    mbarInit_4, mbarInit_5, mbarInit_6, mbarInit_7, mbarInit_8, mbarInit_9, mbarInit_10,
    mbarInit_11, mbarInit_12, mbarInit_13, mbarInit_14, mbarInit_15, mbarInit_16, mbarInit_17,
    mbarInit_18, mbarInit_19, mbarInit_20, mbarInit_21, mbarInit_22, mbarInit_23, mbarInit_24,
    mbarInit_25, mbarInit_26, mbarInit_27, mbarInit_28, mbarInit_29, mbarInit_30, mbarInit_31,
    mbarInit_32, mbarInit_33, mbarInit_34, mbarInit_35, mbarInit_36]
@[expose] def mbarWait : Array Nat := #[mbarWait_0, mbarWait_1, mbarWait_2, mbarWait_3,
    mbarWait_4, mbarWait_5, mbarWait_6, mbarWait_7, mbarWait_8, mbarWait_9, mbarWait_10,
    mbarWait_11, mbarWait_12, mbarWait_13, mbarWait_14, mbarWait_15, mbarWait_16, mbarWait_17,
    mbarWait_18, mbarWait_19, mbarWait_20, mbarWait_21, mbarWait_22, mbarWait_23, mbarWait_24,
    mbarWait_25, mbarWait_26, mbarWait_27, mbarWait_28, mbarWait_29, mbarWait_30, mbarWait_31,
    mbarWait_32, mbarWait_33, mbarWait_34, mbarWait_35, mbarWait_36, mbarWait_37, mbarWait_38,
    mbarWait_39, mbarWait_40]
@[expose] def mma : Array Nat := #[mma_0, mma_1, mma_2, mma_3, mma_4, mma_5, mma_6, mma_7, mma_8,
    mma_9, mma_10, mma_11, mma_12, mma_13, mma_14, mma_15, mma_16, mma_17, mma_18, mma_19,
    mma_20, mma_21, mma_22, mma_23, mma_24, mma_25, mma_26, mma_27, mma_28, mma_29, mma_30,
    mma_31, mma_32, mma_33, mma_34, mma_35, mma_36, mma_37, mma_38, mma_39, mma_40, mma_41,
    mma_42, mma_43, mma_44, mma_45, mma_46, mma_47, mma_48, mma_49, mma_50, mma_51, mma_52,
    mma_53, mma_54, mma_55, mma_56, mma_57, mma_58, mma_59, mma_60, mma_61, mma_62, mma_63]
@[expose] def shfl : Array Nat := #[shfl_0, shfl_1, shfl_2, shfl_3, shfl_4, shfl_5, shfl_6,
    shfl_7, shfl_8, shfl_9, shfl_10, shfl_11, shfl_12, shfl_13, shfl_14, shfl_15, shfl_16,
    shfl_17, shfl_18, shfl_19]
@[expose] def store : Array Nat := #[store_0, store_1, store_2, store_3, store_4, store_5,
    store_6, store_7, store_8, store_9, store_10, store_11, store_12, store_13, store_14,
    store_15, store_16, store_17, store_18, store_19, store_20, store_21, store_22, store_23,
    store_24, store_25, store_26, store_27, store_28, store_29, store_30, store_31, store_32,
    store_33]
@[expose] def tcCommit : Array Nat := #[tcCommit_0, tcCommit_1, tcCommit_2, tcCommit_3,
    tcCommit_4, tcCommit_5, tcCommit_6, tcCommit_7, tcCommit_8, tcCommit_9, tcCommit_10,
    tcCommit_11]
@[expose] def tmemAlloc : Array Nat := #[tmemAlloc_0]
@[expose] def tmemDealloc : Array Nat := #[tmemDealloc_0]
@[expose] def tmemLoad : Array Nat := #[tmemLoad_0, tmemLoad_1, tmemLoad_2, tmemLoad_3,
    tmemLoad_4, tmemLoad_5, tmemLoad_6, tmemLoad_7, tmemLoad_8, tmemLoad_9, tmemLoad_10,
    tmemLoad_11, tmemLoad_12, tmemLoad_13, tmemLoad_14, tmemLoad_15, tmemLoad_16, tmemLoad_17,
    tmemLoad_18, tmemLoad_19, tmemLoad_20, tmemLoad_21, tmemLoad_22, tmemLoad_23, tmemLoad_24,
    tmemLoad_25, tmemLoad_26, tmemLoad_27, tmemLoad_28, tmemLoad_29, tmemLoad_30, tmemLoad_31,
    tmemLoad_32, tmemLoad_33, tmemLoad_34, tmemLoad_35, tmemLoad_36, tmemLoad_37, tmemLoad_38,
    tmemLoad_39]
@[expose] def tmemRelinquish : Array Nat := #[tmemRelinquish_0]
@[expose] def tmemStore : Array Nat := #[tmemStore_0, tmemStore_1, tmemStore_2, tmemStore_3,
    tmemStore_4, tmemStore_5, tmemStore_6, tmemStore_7, tmemStore_8, tmemStore_9, tmemStore_10,
    tmemStore_11, tmemStore_12, tmemStore_13, tmemStore_14, tmemStore_15, tmemStore_16,
    tmemStore_17, tmemStore_18, tmemStore_19, tmemStore_20, tmemStore_21, tmemStore_22,
    tmemStore_23]
@[expose] def tmemWait : Array Nat := #[tmemWait_0, tmemWait_1, tmemWait_2, tmemWait_3,
    tmemWait_4, tmemWait_5]

private theorem exhaustive_cert :
    Cert.Exhaustive.siteExhaustive_ok = Cert.Exhaustive.siteExhaustive_ok := rfl

end PTX.Kernels.FlashAttn4Fwd.Proof.Ref.Sites

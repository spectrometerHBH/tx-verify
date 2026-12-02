-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.Fp16Gemm8192.Proof.Contracts
import Mathlib.Tactic.DeriveFintype
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Exhaustive

public section

/-! # Concrete site PCs privately anchored to `Proof/Cert/Shard*` (Pure-PCC v5.3) -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

deriving instance Fintype for Prologue.Site
deriving instance Fintype for Loader.Site
deriving instance Fintype for Mma.Site
deriving instance Fintype for Consumer.Site

namespace Ref
open PTX PTX.Proof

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

/-- The reference role sites, with shared PCs counted once and sorted in program order. -/
private def refSitePcs : List Nat :=
  let pro : List Prologue.Site := [.shfl, .elect, .alloc, .allocWrite, .warpBar, .fence,
    .fenceInit, .arrive, .wait, .setMaxReg, .roleElect] ++ (List.finRange 18).map .init
  let loader : List Loader.Site := [.clcWait, .clcLoad, .clcStatus, .clcFirst, .clcFence, .ack,
    .exitArrive, .exitWait, .exit] ++ (List.finRange 4).map .drain ++
    (List.finRange 8).flatMap (fun b => [.wait b, .arrive b] ++
      (List.finRange 3).map (.load b))
  let mma : List Mma.Site := [.elect, .clcWait, .clcLoad, .clcStatus, .clcFirst,
    .clcFence, .ack, .accWait, .accCommit, .exitArrive, .exitWait, .exit] ++
    (List.finRange 4).flatMap (fun s => [.full s, .commit s] ++
      (List.finRange 4).map (.mma s))
  let sched : List Scheduler.Site := [.elect, .ackWait, .tryCancel, .arriveTx, .clcWait,
    .clcLoad, .clcStatus, .clcFirst, .clcFence, .ack, .exitArrive, .exitWait, .exit]
  let cons : List Consumer.Site := [.setMaxReg, .clcWait, .clcLoad, .clcStatus, .clcFirst,
    .clcFence, .clcBar, .ack, .accWait, .accArrive, .finalDrain, .exitArrive, .exitWait,
    .relinquish, .ldBase, .dealloc, .exit] ++
    (List.finRange 16).flatMap (fun j => [.load j, .loadWait j]) ++
    (List.finRange 8).flatMap (fun k => [.drain k, .barA k, .barB k, .fence k, .tma k, .commit k] ++
      (List.finRange 4).map (fun i => .store k i 0))
  (pro.map refPcs.proPc ++ loader.map refPcs.loaderPc ++ mma.map refPcs.mmaPc ++
    sched.map refPcs.schedPc ++ cons.map refPcs.consPc).foldr insertPc []
where
  insertPc (pc : Nat) : List Nat → List Nat
    | [] => [pc]
    | q :: qs => if pc < q then pc :: q :: qs else if pc = q then q :: qs else q :: insertPc pc qs

private def shardSitePcs : List Nat :=
  (Cert.Shard0.siteTable ++ Cert.Shard1.siteTable ++ Cert.Shard2.siteTable ++
    Cert.Shard3.siteTable ++ Cert.Shard4.siteTable).map (·.1)

set_option maxRecDepth 4096 in
private theorem siteExhaustive_ref :
    PTX.V5.Cert.checkSiteExhaustiveLinear Decoded.kernel refSitePcs = true := by
  rw [show refSitePcs = shardSitePcs by kernel_rfl,
    show shardSitePcs = Cert.Exhaustive.sitePcs by kernel_rfl]
  exact Cert.Exhaustive.siteExhaustive_ok

@[expose] def refBarPcs : List Nat := [720, 915, 920, 935, 940, 956, 961, 977, 982, 998, 1003,
  1019, 1024, 1040, 1045, 1061, 1066]

@[expose] def refLoadPcs : List Nat := [128, 133, 139, 158, 163, 168, 187, 192, 197, 216, 221,
  226, 244, 249, 254, 272, 277, 282, 300, 305, 310, 328, 333, 338]
@[expose] def refMmaPcs : List Nat := [526, 529, 532, 536, 547, 551, 555, 559, 569, 573, 577,
  581, 591, 595, 599, 603]
@[expose] def refBulkCommitPcs : List Nat := [933, 954, 975, 996, 1017, 1038, 1059, 1080]
@[expose] def refStorePcs : List Nat := [931, 952, 973, 994, 1015, 1036, 1057, 1078]
@[expose] def refTcDataPcs : List Nat := [749, 759, 769, 779, 789, 799, 809, 819, 829, 839,
  849, 859, 869, 879, 889, 899, 750, 760, 770, 780, 790, 800, 810, 820, 830, 840, 850, 860,
  870, 880, 890, 900]
@[expose] def refMbarWaitPcs : List Nat := [119, 149, 178, 207, 236, 264, 292, 320, 350, 389,
  393, 397, 401, 419, 431, 494, 513, 520, 541, 563, 585, 707, 746]
end Ref
end PTX.Kernels.Fp16Gemm8192.Proof

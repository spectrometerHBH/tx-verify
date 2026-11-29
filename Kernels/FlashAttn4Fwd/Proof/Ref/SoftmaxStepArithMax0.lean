-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepArithBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepWaitLd

public section

/-! # First tile row-maximum arithmetic step (`ldW3_gen0`) -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

set_option maxRecDepth 100000

/-- The values at `1334` that are not the table's. -/
def exMax0_1334 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(3989, joinValue (d.w 96) (d.w 97)), (3990, joinValue (d.w 98) (d.w 99)),
   (3991, joinValue (d.w 100) (d.w 101)), (3992, joinValue (d.w 102) (d.w 103)),
   (3993, joinValue (d.w 104) (d.w 105)), (3994, joinValue (d.w 106) (d.w 107)),
   (3995, joinValue (d.w 108) (d.w 109)), (3996, joinValue (d.w 110) (d.w 111)),
   (3997, joinValue (d.w 112) (d.w 113)), (3998, joinValue (d.w 114) (d.w 115)),
   (3999, joinValue (d.w 116) (d.w 117)), (4000, joinValue (d.w 118) (d.w 119)),
   (4001, joinValue (d.w 120) (d.w 121)), (4002, joinValue (d.w 122) (d.w 123)),
   (4003, joinValue (d.w 124) (d.w 125)), (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1337` that are not the table's. -/
def exMax0_1337 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1232, b32 128), (3989, joinValue (d.w 96) (d.w 97)), (3990, joinValue (d.w 98) (d.w 99)),
   (3991, joinValue (d.w 100) (d.w 101)), (3992, joinValue (d.w 102) (d.w 103)),
   (3993, joinValue (d.w 104) (d.w 105)), (3994, joinValue (d.w 106) (d.w 107)),
   (3995, joinValue (d.w 108) (d.w 109)), (3996, joinValue (d.w 110) (d.w 111)),
   (3997, joinValue (d.w 112) (d.w 113)), (3998, joinValue (d.w 114) (d.w 115)),
   (3999, joinValue (d.w 116) (d.w 117)), (4000, joinValue (d.w 118) (d.w 119)),
   (4001, joinValue (d.w 120) (d.w 121)), (4002, joinValue (d.w 122) (d.w 123)),
   (4003, joinValue (d.w 124) (d.w 125)), (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1452` that are not the table's. -/
def exMax0_1452 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1009, b32 4294967295), (1232, b32 128), (1237, half d.w 0), (1239, half d.w 1),
   (1243, half d.w 2), (1245, half d.w 3), (1249, half d.w 4), (1251, half d.w 5),
   (1255, half d.w 6), (1257, half d.w 7), (1261, half d.w 8), (1263, half d.w 9),
   (1267, half d.w 10), (1269, half d.w 11), (1273, half d.w 12), (1275, half d.w 13),
   (1279, half d.w 14), (1281, half d.w 15), (1285, half d.w 16), (1287, half d.w 17),
   (1291, half d.w 18), (1293, half d.w 19), (1297, half d.w 20), (1299, half d.w 21),
   (1303, half d.w 22), (1305, half d.w 23), (1309, half d.w 24), (1311, half d.w 25),
   (1315, half d.w 26), (1317, half d.w 27), (1321, half d.w 28), (1323, half d.w 29),
   (1327, half d.w 30), (1328, half d.w 31), (3989, joinValue (d.w 96) (d.w 97)),
   (3990, joinValue (d.w 98) (d.w 99)), (3991, joinValue (d.w 100) (d.w 101)),
   (3992, joinValue (d.w 102) (d.w 103)), (3993, joinValue (d.w 104) (d.w 105)),
   (3994, joinValue (d.w 106) (d.w 107)), (3995, joinValue (d.w 108) (d.w 109)),
   (3996, joinValue (d.w 110) (d.w 111)), (3997, joinValue (d.w 112) (d.w 113)),
   (3998, joinValue (d.w 114) (d.w 115)), (3999, joinValue (d.w 116) (d.w 117)),
   (4000, joinValue (d.w 118) (d.w 119)), (4001, joinValue (d.w 120) (d.w 121)),
   (4002, joinValue (d.w 122) (d.w 123)), (4003, joinValue (d.w 124) (d.w 125)),
   (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1566` that are not the table's. -/
def exMax0_1566 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1009, b32 4294967295), (1232, b32 128), (1237, half d.w 0), (1239, half d.w 1),
   (1243, half d.w 2), (1245, half d.w 3), (1249, half d.w 4), (1251, half d.w 5),
   (1255, half d.w 6), (1257, half d.w 7), (1261, half d.w 8), (1263, half d.w 9),
   (1267, half d.w 10), (1269, half d.w 11), (1273, half d.w 12), (1275, half d.w 13),
   (1279, half d.w 14), (1281, half d.w 15), (1285, half d.w 16), (1287, half d.w 17),
   (1291, half d.w 18), (1293, half d.w 19), (1297, half d.w 20), (1299, half d.w 21),
   (1303, half d.w 22), (1305, half d.w 23), (1309, half d.w 24), (1311, half d.w 25),
   (1315, half d.w 26), (1317, half d.w 27), (1321, half d.w 28), (1323, half d.w 29),
   (1327, half d.w 30), (1328, half d.w 31), (1333, half d.w 32), (1335, half d.w 33),
   (1339, half d.w 34), (1341, half d.w 35), (1345, half d.w 36), (1347, half d.w 37),
   (1351, half d.w 38), (1353, half d.w 39), (1357, half d.w 40), (1359, half d.w 41),
   (1363, half d.w 42), (1365, half d.w 43), (1369, half d.w 44), (1371, half d.w 45),
   (1375, half d.w 46), (1377, half d.w 47), (1381, half d.w 48), (1383, half d.w 49),
   (1387, half d.w 50), (1389, half d.w 51), (1393, half d.w 52), (1395, half d.w 53),
   (1399, half d.w 54), (1401, half d.w 55), (1405, half d.w 56), (1407, half d.w 57),
   (1411, half d.w 58), (1413, half d.w 59), (1417, half d.w 60), (1419, half d.w 61),
   (1423, half d.w 62), (1424, half d.w 63), (3989, joinValue (d.w 96) (d.w 97)),
   (3990, joinValue (d.w 98) (d.w 99)), (3991, joinValue (d.w 100) (d.w 101)),
   (3992, joinValue (d.w 102) (d.w 103)), (3993, joinValue (d.w 104) (d.w 105)),
   (3994, joinValue (d.w 106) (d.w 107)), (3995, joinValue (d.w 108) (d.w 109)),
   (3996, joinValue (d.w 110) (d.w 111)), (3997, joinValue (d.w 112) (d.w 113)),
   (3998, joinValue (d.w 114) (d.w 115)), (3999, joinValue (d.w 116) (d.w 117)),
   (4000, joinValue (d.w 118) (d.w 119)), (4001, joinValue (d.w 120) (d.w 121)),
   (4002, joinValue (d.w 122) (d.w 123)), (4003, joinValue (d.w 124) (d.w 125)),
   (4004, joinValue (d.w 126) (d.w 127))]

/-- The values at `1680` that are not the table's. -/
def exMax0_1680 (_L : Launch) (d : D) : List (Nat × Value) :=
  [(1009, b32 4294967295), (1232, b32 128), (1237, half d.w 0), (1239, half d.w 1),
   (1243, half d.w 2), (1245, half d.w 3), (1249, half d.w 4), (1251, half d.w 5),
   (1255, half d.w 6), (1257, half d.w 7), (1261, half d.w 8), (1263, half d.w 9),
   (1267, half d.w 10), (1269, half d.w 11), (1273, half d.w 12), (1275, half d.w 13),
   (1279, half d.w 14), (1281, half d.w 15), (1285, half d.w 16), (1287, half d.w 17),
   (1291, half d.w 18), (1293, half d.w 19), (1297, half d.w 20), (1299, half d.w 21),
   (1303, half d.w 22), (1305, half d.w 23), (1309, half d.w 24), (1311, half d.w 25),
   (1315, half d.w 26), (1317, half d.w 27), (1321, half d.w 28), (1323, half d.w 29),
   (1327, half d.w 30), (1328, half d.w 31), (1333, half d.w 32), (1335, half d.w 33),
   (1339, half d.w 34), (1341, half d.w 35), (1345, half d.w 36), (1347, half d.w 37),
   (1351, half d.w 38), (1353, half d.w 39), (1357, half d.w 40), (1359, half d.w 41),
   (1363, half d.w 42), (1365, half d.w 43), (1369, half d.w 44), (1371, half d.w 45),
   (1375, half d.w 46), (1377, half d.w 47), (1381, half d.w 48), (1383, half d.w 49),
   (1387, half d.w 50), (1389, half d.w 51), (1393, half d.w 52), (1395, half d.w 53),
   (1399, half d.w 54), (1401, half d.w 55), (1405, half d.w 56), (1407, half d.w 57),
   (1411, half d.w 58), (1413, half d.w 59), (1417, half d.w 60), (1419, half d.w 61),
   (1423, half d.w 62), (1424, half d.w 63), (1429, half d.w 64), (1431, half d.w 65),
   (1435, half d.w 66), (1437, half d.w 67), (1441, half d.w 68), (1443, half d.w 69),
   (1447, half d.w 70), (1449, half d.w 71), (1453, half d.w 72), (1455, half d.w 73),
   (1459, half d.w 74), (1461, half d.w 75), (1465, half d.w 76), (1467, half d.w 77),
   (1471, half d.w 78), (1473, half d.w 79), (1477, half d.w 80), (1479, half d.w 81),
   (1483, half d.w 82), (1485, half d.w 83), (1489, half d.w 84), (1491, half d.w 85),
   (1495, half d.w 86), (1497, half d.w 87), (1501, half d.w 88), (1503, half d.w 89),
   (1507, half d.w 90), (1509, half d.w 91), (1513, half d.w 92), (1515, half d.w 93),
   (1519, half d.w 94), (1520, half d.w 95), (3989, joinValue (d.w 96) (d.w 97)),
   (3990, joinValue (d.w 98) (d.w 99)), (3991, joinValue (d.w 100) (d.w 101)),
   (3992, joinValue (d.w 102) (d.w 103)), (3993, joinValue (d.w 104) (d.w 105)),
   (3994, joinValue (d.w 106) (d.w 107)), (3995, joinValue (d.w 108) (d.w 109)),
   (3996, joinValue (d.w 110) (d.w 111)), (3997, joinValue (d.w 112) (d.w 113)),
   (3998, joinValue (d.w 114) (d.w 115)), (3999, joinValue (d.w 116) (d.w 117)),
   (4000, joinValue (d.w 118) (d.w 119)), (4001, joinValue (d.w 120) (d.w 121)),
   (4002, joinValue (d.w 122) (d.w 123)), (4003, joinValue (d.w 124) (d.w 125)),
   (4004, joinValue (d.w 126) (d.w 127))]

/-- The packs of the last load's words. -/
theorem segMax0_packs {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 16 1318
      (factsFrom (Ref.Live.live 1317 ++ ldRegs false 3)
        (valueEx (valueOf L g { d with site := .ldW false 3 }) [])) 1334
      (factsFrom (Ref.Live.live 1334)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1334 L d)))
      (packsOk (valueEx (valueOf L g { d with site := .ldW false 3 }) [])
        (ldPacks false 3) = true) := by
  have hpv : packVals (valueEx (valueOf L g { d with site := .ldW false 3 }) [])
      (ldPacks false 3) ++ [] = exMax0_1334 L d := by kernel_rfl
  refine (SegD.packs (liveT := Ref.Live.live 1334) noPack_asms (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (segFree_asms (by decide +kernel)) (by decide +kernel)).weaken_end
    fun R h => ?_
  rwa [hpv] at h

theorem segMax0_1334 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (d : D) :
    Seg kernel asms L g 3 1334
      (factsFrom (Ref.Live.live 1334)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1334 L d))) 1337
      (factsFrom (Ref.Live.live 1337)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1337 L d))) := by
  intro t h
  have hx : skOf L < 2 ^ 31 := skOf_eq hpre ▸ hpre.skRange
  have hy : skOf L = 128 * (trips L - 1 + 1) := by
    have := skOf_eq hpre; have := hpre.skDiv128; have := hpre.skPos
    simp only [trips, Work.n, Work.sk]; omega
  ar_seg h

theorem segMax0_1337 {L : Launch} {g : Nat} (d : D) :
    Seg kernel asms L g 4 1337
      (factsFrom (Ref.Live.live 1337)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1337 L d))) 1341
      (factsFrom (Ref.Live.live 1341)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1341 L d))) := by
  intro t h
  ar_seg h

theorem segMax0_1341 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 111 1341
      (factsFrom (Ref.Live.live 1341)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1341 L d))) 1452
      (factsFrom (Ref.Live.live 1452)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1452 L d ++ (exMax0_1341 L d))))
      (rCond (valueEx (valueOf L g { d with site := .ldW false 3 }) (exMax0_1341 L d))
        readsMax0_1341) := by
  refine SegD.reads (pc := 1341) (keys :=
      [1009, 1232, 1237, 1239, 1243, 1245, 1249, 1251, 1255, 1257, 1261, 1263, 1267, 1269, 1273,
       1275, 1279, 1281, 1285, 1287, 1291, 1293, 1297, 1299, 1303, 1305, 1309, 1311, 1315, 1317,
       1321, 1323, 1327, 1328, 3989, 3990, 3991, 3992, 3993, 3994, 3995, 3996, 3997, 3998, 3999,
       4000, 4001, 4002, 4003, 4004])
    (by decide +kernel) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (noItemRule_asms _) (segFree_asms (by decide +kernel))
    (ideal_max_range (by decide +kernel)) (decline_max_range (by decide +kernel)) (by kernel_rfl)
    rfl (by decide +kernel) (by decide +kernel)

theorem segMax0_1452 {L : Launch} {g : Nat} (d : D) :
    Seg kernel asms L g 3 1452
      (factsFrom (Ref.Live.live 1452)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1452 L d ++ exMax0_1341 L d))) 1455
      (factsFrom (Ref.Live.live 1455)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1455 L d))) := by
  intro t h
  ar_seg h

theorem segMax0_1455 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 111 1455
      (factsFrom (Ref.Live.live 1455)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1455 L d))) 1566
      (factsFrom (Ref.Live.live 1566)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1566 L d ++ (exMax0_1455 L d))))
      (rCond (valueEx (valueOf L g { d with site := .ldW false 3 }) (exMax0_1455 L d))
        readsMax0_1455) := by
  refine SegD.reads (pc := 1455) (keys :=
      [1009, 1232, 1237, 1239, 1243, 1245, 1249, 1251, 1255, 1257, 1261, 1263, 1267, 1269, 1273,
       1275, 1279, 1281, 1285, 1287, 1291, 1293, 1297, 1299, 1303, 1305, 1309, 1311, 1315, 1317,
       1321, 1323, 1327, 1328, 1333, 1335, 1339, 1341, 1345, 1347, 1351, 1353, 1357, 1359, 1363,
       1365, 1369, 1371, 1375, 1377, 1381, 1383, 1387, 1389, 1393, 1395, 1399, 1401, 1405, 1407,
       1411, 1413, 1417, 1419, 1423, 1424, 3989, 3990, 3991, 3992, 3993, 3994, 3995, 3996, 3997,
       3998, 3999, 4000, 4001, 4002, 4003, 4004])
    (by decide +kernel) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (noItemRule_asms _) (segFree_asms (by decide +kernel))
    (ideal_max_range (by decide +kernel)) (decline_max_range (by decide +kernel)) (by kernel_rfl)
    rfl (by decide +kernel) (by decide +kernel)

theorem segMax0_1566 {L : Launch} {g : Nat} (d : D) :
    Seg kernel asms L g 3 1566
      (factsFrom (Ref.Live.live 1566)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1566 L d ++ exMax0_1455 L d))) 1569
      (factsFrom (Ref.Live.live 1569)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1569 L d))) := by
  intro t h
  ar_seg h

theorem segMax0_1569 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 111 1569
      (factsFrom (Ref.Live.live 1569)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1569 L d))) 1680
      (factsFrom (Ref.Live.live 1680)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1680 L d ++ (exMax0_1569 L d))))
      (rCond (valueEx (valueOf L g { d with site := .ldW false 3 }) (exMax0_1569 L d))
        readsMax0_1569) := by
  refine SegD.reads (pc := 1569) (keys :=
      [1009, 1232, 1237, 1239, 1243, 1245, 1249, 1251, 1255, 1257, 1261, 1263, 1267, 1269, 1273,
       1275, 1279, 1281, 1285, 1287, 1291, 1293, 1297, 1299, 1303, 1305, 1309, 1311, 1315, 1317,
       1321, 1323, 1327, 1328, 1333, 1335, 1339, 1341, 1345, 1347, 1351, 1353, 1357, 1359, 1363,
       1365, 1369, 1371, 1375, 1377, 1381, 1383, 1387, 1389, 1393, 1395, 1399, 1401, 1405, 1407,
       1411, 1413, 1417, 1419, 1423, 1424, 1429, 1431, 1435, 1437, 1441, 1443, 1447, 1449, 1453,
       1455, 1459, 1461, 1465, 1467, 1471, 1473, 1477, 1479, 1483, 1485, 1489, 1491, 1495, 1497,
       1501, 1503, 1507, 1509, 1513, 1515, 1519, 1520, 3989, 3990, 3991, 3992, 3993, 3994, 3995,
       3996, 3997, 3998, 3999, 4000, 4001, 4002, 4003, 4004])
    (by decide +kernel) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (noItemRule_asms _) (segFree_asms (by decide +kernel))
    (ideal_max_range (by decide +kernel)) (decline_max_range (by decide +kernel)) (by kernel_rfl)
    rfl (by decide +kernel) (by decide +kernel)

theorem segMax0_1680 {L : Launch} {g : Nat} (d : D) :
    Seg kernel asms L g 3 1680
      (factsFrom (Ref.Live.live 1680)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1680 L d ++ exMax0_1569 L d))) 1683
      (factsFrom (Ref.Live.live 1683)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1683 L d))) := by
  intro t h
  ar_seg h

theorem segMax0_1683 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 177 1683
      (factsFrom (Ref.Live.live 1683)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1683 L d))) 1860
      (factsFrom (Ref.Live.live 1860)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1860 L d ++ (exMax0_1683 L d))))
      (rCond (valueEx (valueOf L g { d with site := .ldW false 3 }) (exMax0_1683 L d))
        readsMax0_1683) := by
  refine SegD.reads (pc := 1683) (keys :=
      [1237, 1239, 1243, 1245, 1249, 1251, 1255, 1257, 1261, 1263, 1267, 1269, 1273, 1275, 1279,
       1281, 1285, 1287, 1291, 1293, 1297, 1299, 1303, 1305, 1309, 1311, 1315, 1317, 1321, 1323,
       1327, 1328, 1333, 1335, 1339, 1341, 1345, 1347, 1351, 1353, 1357, 1359, 1363, 1365, 1369,
       1371, 1375, 1377, 1381, 1383, 1387, 1389, 1393, 1395, 1399, 1401, 1405, 1407, 1411, 1413,
       1417, 1419, 1423, 1424, 1429, 1431, 1435, 1437, 1441, 1443, 1447, 1449, 1453, 1455, 1459,
       1461, 1465, 1467, 1471, 1473, 1477, 1479, 1483, 1485, 1489, 1491, 1495, 1497, 1501, 1503,
       1507, 1509, 1513, 1515, 1519, 1520, 1525, 1527, 1531, 1533, 1537, 1539, 1543, 1545, 1549,
       1551, 1555, 1557, 1561, 1563, 1567, 1569, 1573, 1575, 1579, 1581, 1585, 1587, 1591, 1593,
       1597, 1599, 1603, 1605, 1609, 1611, 1615, 1616, 3932])
    (by decide +kernel) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) (noItemRule_asms _) (segFree_asms (by decide +kernel))
    (ideal_max_range (by decide +kernel)) (decline_max_range (by decide +kernel)) (by kernel_rfl)
    rfl (by decide +kernel) (by decide +kernel)

theorem segMax0_1860 {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 2 1860
      (factsFrom (Ref.Live.live 1860)
      (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1860 L d ++ exMax0_1683 L d))) 1862
      (factsAt L g 1862 ⟨.gen 0, d.i, d.t, half d.w, rmax0V d.w, d.l⟩)
      (oCond (valueEx (valueOf L g { d with site := .ldW false 3 })
        (exMax0_1860 L d ++ exMax0_1683 L d)) max0T) :=
  (SegD.outs (pc := 1860) (liveT := Ref.Live.live 1862) (by decide +kernel) (by decide +kernel)
    (by kernel_rfl) (by decide +kernel) (orules_asms _ _ (by decide +kernel))
    (by decide +kernel)).weaken_end fun _ h => holds_live_congr (by kernel_rfl) h

/-- **The first tile's last wait and row maximum**: the implicit wait of the last load, the
packs of its words, the column mask (all columns valid), the selected halves and the row
maximum `rmax0V` and its test against `-∞`, to the named barrier `gen 0`, when the words are
accepted (`Max0Ok`); otherwise the thread is dead. -/
theorem step_ldW3_gen0 : StepSpec (.ldW false 3) := by
  intro P L mem0 g d t u e ins hpre hs hi h hc hf
  obtain ⟨-, hu⟩ := ldW_at hs h hc hf
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs hu hi ⊢
  subst hs
  let d0 : D := ⟨.ldW false 3, i, tt, s, m, l⟩
  have hu' : At u 1318 (factsFrom (Ref.Live.live 1317 ++ ldRegs false 3)
      (valueEx (valueOf L g { d0 with site := .ldW false 3 }) [])) := hu
  have hseg := ((((((((((segMax0_packs (L := L) (g := g) d0).comp (SegD.of_seg ((segMax0_1334 (L :=
    L) (g := g) hpre d0).comp (segMax0_1337 (L := L) (g := g) d0)))).comp (segMax0_1341 (L := L) (g
    := g) d0)).comp (SegD.of_seg (segMax0_1452 (L := L) (g := g) d0))).comp (segMax0_1455 (L := L)
    (g := g) d0)).comp (SegD.of_seg (segMax0_1566 (L := L) (g := g) d0))).comp (segMax0_1569 (L :=
    L) (g := g) d0)).comp (SegD.of_seg (segMax0_1680 (L := L) (g := g) d0))).comp (segMax0_1683 (L
    := L) (g := g) d0)).comp (segMax0_1860 (L := L) (g := g) d0)).of_len (n := 544)
    rfl
  refine step_of_segD (d' := ⟨.gen 0, i, tt, half s, rmax0V s, l⟩) (C := Max0Ok L g d0)
    (fun hC => by
      have h' : WaitOk L g false 3 d0 := waitOk_max0.mpr hC
      simp only [next, d0, h', ite_true]; rfl)
    (fun hC => by
      have h' : ¬ WaitOk L g false 3 d0 := mt waitOk_max0.mp hC
      simp only [next, d0, h', ite_false])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
    (hseg.iff (by simp only [Max0Ok, and_true, and_assoc]; exact Iff.rfl)) hu'

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

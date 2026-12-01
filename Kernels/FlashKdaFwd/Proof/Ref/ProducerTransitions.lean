-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions

/-! # Producer register transitions -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `tensorCopy_35` (1527: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_35 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1528: add.s32 %r416, %r487, 37760
  let r722 : BitVec 64 := (addi (d.w 793) 37760)
  -- 1529: mov.b32 %r417, 24
  let r723 : BitVec 64 := (i32 24)
  ⟨.tensorCopy 36, setW [(722, r722), (723, r723)] d.w, d.p, d.x⟩

/-- After `tensorCopy_36` (1530: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_36 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1531: add.s32 %r418, %r487, 38016
  let r724 : BitVec 64 := (addi (d.w 793) 38016)
  -- 1532: mov.b32 %r419, 32
  let r725 : BitVec 64 := (i32 32)
  ⟨.tensorCopy 37, setW [(724, r724), (725, r725)] d.w, d.p, d.x⟩

/-- After `tensorCopy_37` (1533: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_37 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1534: add.s32 %r420, %r487, 38272
  let r726 : BitVec 64 := (addi (d.w 793) 38272)
  -- 1535: mov.b32 %r421, 40
  let r727 : BitVec 64 := (i32 40)
  ⟨.tensorCopy 38, setW [(726, r726), (727, r727)] d.w, d.p, d.x⟩

/-- After `tensorCopy_38` (1536: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_38 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1537: add.s32 %r422, %r487, 38528
  let r728 : BitVec 64 := (addi (d.w 793) 38528)
  -- 1538: mov.b32 %r423, 48
  let r729 : BitVec 64 := (i32 48)
  ⟨.tensorCopy 39, setW [(728, r728), (729, r729)] d.w, d.p, d.x⟩

/-- After `tensorCopy_39` (1539: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_39 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1540: add.s32 %r424, %r487, 38784
  let r730 : BitVec 64 := (addi (d.w 793) 38784)
  -- 1541: mov.b32 %r425, 56
  let r731 : BitVec 64 := (i32 56)
  ⟨.tensorCopy 40, setW [(730, r730), (731, r731)] d.w, d.p, d.x⟩

/-- After `tensorCopy_40` (1542: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_40 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1543: add.s32 %r426, %r487, 39040
  let r732 : BitVec 64 := (addi (d.w 793) 39040)
  -- 1544: mov.b32 %r427, 64
  let r733 : BitVec 64 := (i32 64)
  ⟨.tensorCopy 41, setW [(732, r732), (733, r733)] d.w, d.p, d.x⟩

/-- After `tensorCopy_41` (1545: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_41 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1546: add.s32 %r428, %r487, 39296
  let r734 : BitVec 64 := (addi (d.w 793) 39296)
  -- 1547: mov.b32 %r429, 72
  let r735 : BitVec 64 := (i32 72)
  ⟨.tensorCopy 42, setW [(734, r734), (735, r735)] d.w, d.p, d.x⟩

/-- After `tensorCopy_42` (1548: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_42 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1549: add.s32 %r430, %r487, 39552
  let r736 : BitVec 64 := (addi (d.w 793) 39552)
  -- 1550: mov.b32 %r431, 80
  let r737 : BitVec 64 := (i32 80)
  ⟨.tensorCopy 43, setW [(736, r736), (737, r737)] d.w, d.p, d.x⟩

/-- After `tensorCopy_43` (1551: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_43 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1552: add.s32 %r432, %r487, 39808
  let r738 : BitVec 64 := (addi (d.w 793) 39808)
  -- 1553: mov.b32 %r433, 88
  let r739 : BitVec 64 := (i32 88)
  ⟨.tensorCopy 44, setW [(738, r738), (739, r739)] d.w, d.p, d.x⟩

/-- After `tensorCopy_44` (1554: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_44 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1555: add.s32 %r434, %r487, 40064
  let r740 : BitVec 64 := (addi (d.w 793) 40064)
  -- 1556: mov.b32 %r435, 96
  let r741 : BitVec 64 := (i32 96)
  ⟨.tensorCopy 45, setW [(740, r740), (741, r741)] d.w, d.p, d.x⟩

/-- After `tensorCopy_45` (1557: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_45 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1558: add.s32 %r436, %r487, 40320
  let r742 : BitVec 64 := (addi (d.w 793) 40320)
  -- 1559: mov.b32 %r437, 104
  let r743 : BitVec 64 := (i32 104)
  ⟨.tensorCopy 46, setW [(742, r742), (743, r743)] d.w, d.p, d.x⟩

/-- After `tensorCopy_46` (1560: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_46 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1561: add.s32 %r438, %r487, 40576
  let r744 : BitVec 64 := (addi (d.w 793) 40576)
  -- 1562: mov.b32 %r439, 112
  let r745 : BitVec 64 := (i32 112)
  ⟨.tensorCopy 47, setW [(744, r744), (745, r745)] d.w, d.p, d.x⟩

/-- After `tensorCopy_47` (1563: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_47 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1564: add.s32 %r440, %r487, 40832
  let r746 : BitVec 64 := (addi (d.w 793) 40832)
  -- 1565: mov.b32 %r441, 120
  let r747 : BitVec 64 := (i32 120)
  ⟨.tensorCopy 48, setW [(746, r746), (747, r747)] d.w, d.p, d.x⟩

/-- After `tensorCopy_48` (1566: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_48 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1567: add.s32 %r442, %r487, 41088
  let r748 : BitVec 64 := (addi (d.w 793) 41088)
  ⟨.tensorCopy 49, setW [(748, r748)] d.w, d.p, d.x⟩

/-- After `tensorCopy_49` (1568: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_49 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1569: add.s32 %r443, %r487, 41344
  let r749 : BitVec 64 := (addi (d.w 793) 41344)
  ⟨.tensorCopy 50, setW [(749, r749)] d.w, d.p, d.x⟩

/-- After `tensorCopy_50` (1570: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_50 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1571: add.s32 %r444, %r487, 41600
  let r750 : BitVec 64 := (addi (d.w 793) 41600)
  ⟨.tensorCopy 51, setW [(750, r750)] d.w, d.p, d.x⟩

/-- After `tensorCopy_51` (1572: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_51 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1573: add.s32 %r445, %r487, 41856
  let r751 : BitVec 64 := (addi (d.w 793) 41856)
  ⟨.tensorCopy 52, setW [(751, r751)] d.w, d.p, d.x⟩

/-- After `tensorCopy_52` (1574: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_52 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1575: add.s32 %r446, %r487, 42112
  let r752 : BitVec 64 := (addi (d.w 793) 42112)
  ⟨.tensorCopy 53, setW [(752, r752)] d.w, d.p, d.x⟩

/-- After `tensorCopy_53` (1576: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_53 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1577: add.s32 %r447, %r487, 42368
  let r753 : BitVec 64 := (addi (d.w 793) 42368)
  ⟨.tensorCopy 54, setW [(753, r753)] d.w, d.p, d.x⟩

/-- After `tensorCopy_54` (1578: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_54 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1579: add.s32 %r448, %r487, 42624
  let r754 : BitVec 64 := (addi (d.w 793) 42624)
  ⟨.tensorCopy 55, setW [(754, r754)] d.w, d.p, d.x⟩

/-- After `tensorCopy_55` (1580: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_55 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1581: add.s32 %r449, %r487, 42880
  let r755 : BitVec 64 := (addi (d.w 793) 42880)
  ⟨.tensorCopy 56, setW [(755, r755)] d.w, d.p, d.x⟩

/-- After `tensorCopy_56` (1582: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_56 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1583: add.s32 %r450, %r487, 43136
  let r756 : BitVec 64 := (addi (d.w 793) 43136)
  ⟨.tensorCopy 57, setW [(756, r756)] d.w, d.p, d.x⟩

/-- After `tensorCopy_57` (1584: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_57 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1585: add.s32 %r451, %r487, 43392
  let r757 : BitVec 64 := (addi (d.w 793) 43392)
  ⟨.tensorCopy 58, setW [(757, r757)] d.w, d.p, d.x⟩

/-- After `tensorCopy_58` (1586: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_58 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1587: add.s32 %r452, %r487, 43648
  let r758 : BitVec 64 := (addi (d.w 793) 43648)
  ⟨.tensorCopy 59, setW [(758, r758)] d.w, d.p, d.x⟩

/-- After `tensorCopy_59` (1588: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_59 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1589: add.s32 %r453, %r487, 43904
  let r759 : BitVec 64 := (addi (d.w 793) 43904)
  ⟨.tensorCopy 60, setW [(759, r759)] d.w, d.p, d.x⟩

/-- After `tensorCopy_60` (1590: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_60 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1591: add.s32 %r454, %r487, 44160
  let r760 : BitVec 64 := (addi (d.w 793) 44160)
  ⟨.tensorCopy 61, setW [(760, r760)] d.w, d.p, d.x⟩

/-- After `tensorCopy_61` (1592: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_61 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1593: add.s32 %r455, %r487, 44416
  let r761 : BitVec 64 := (addi (d.w 793) 44416)
  ⟨.tensorCopy 62, setW [(761, r761)] d.w, d.p, d.x⟩

/-- After `tensorCopy_62` (1594: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_62 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1595: add.s32 %r456, %r487, 44672
  let r762 : BitVec 64 := (addi (d.w 793) 44672)
  ⟨.tensorCopy 63, setW [(762, r762)] d.w, d.p, d.x⟩

/-- After `tensorCopy_63` (1596: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_63 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1597: add.s32 %r457, %r487, 44928
  let r763 : BitVec 64 := (addi (d.w 793) 44928)
  ⟨.tensorCopy 64, setW [(763, r763)] d.w, d.p, d.x⟩

/-- After `tensorCopy_64` (1598: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_64 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1599: add.s32 %r458, %r487, 45184
  let r764 : BitVec 64 := (addi (d.w 793) 45184)
  ⟨.tensorCopy 65, setW [(764, r764)] d.w, d.p, d.x⟩

/-- After `tensorCopy_65` (1600: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_65 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1601: add.s32 %r459, %r487, 45440
  let r765 : BitVec 64 := (addi (d.w 793) 45440)
  ⟨.tensorCopy 66, setW [(765, r765)] d.w, d.p, d.x⟩

/-- After `tensorCopy_66` (1602: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_66 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1603: add.s32 %r460, %r487, 45696
  let r766 : BitVec 64 := (addi (d.w 793) 45696)
  ⟨.tensorCopy 67, setW [(766, r766)] d.w, d.p, d.x⟩

/-- After `tensorCopy_67` (1604: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_67 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1605: add.s32 %r461, %r487, 45952
  let r767 : BitVec 64 := (addi (d.w 793) 45952)
  ⟨.tensorCopy 68, setW [(767, r767)] d.w, d.p, d.x⟩

/-- After `tensorCopy_68` (1606: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_68 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1607: add.s32 %r462, %r487, 46208
  let r768 : BitVec 64 := (addi (d.w 793) 46208)
  ⟨.tensorCopy 69, setW [(768, r768)] d.w, d.p, d.x⟩

/-- After `tensorCopy_69` (1608: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_69 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1609: add.s32 %r463, %r487, 46464
  let r769 : BitVec 64 := (addi (d.w 793) 46464)
  ⟨.tensorCopy 70, setW [(769, r769)] d.w, d.p, d.x⟩

/-- After `tensorCopy_70` (1610: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_70 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1611: add.s32 %r464, %r487, 46720
  let r770 : BitVec 64 := (addi (d.w 793) 46720)
  ⟨.tensorCopy 71, setW [(770, r770)] d.w, d.p, d.x⟩

/-- After `tensorCopy_71` (1612: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_71 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1613: add.s32 %r465, %r487, 46976
  let r771 : BitVec 64 := (addi (d.w 793) 46976)
  ⟨.tensorCopy 72, setW [(771, r771)] d.w, d.p, d.x⟩

/-- After `tensorCopy_72` (1614: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_72 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1615: add.s32 %r466, %r487, 47232
  let r772 : BitVec 64 := (addi (d.w 793) 47232)
  ⟨.tensorCopy 73, setW [(772, r772)] d.w, d.p, d.x⟩

/-- After `tensorCopy_73` (1616: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_73 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1617: add.s32 %r467, %r487, 47488
  let r773 : BitVec 64 := (addi (d.w 793) 47488)
  ⟨.tensorCopy 74, setW [(773, r773)] d.w, d.p, d.x⟩

/-- After `tensorCopy_74` (1618: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_74 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1619: add.s32 %r468, %r487, 47744
  let r774 : BitVec 64 := (addi (d.w 793) 47744)
  ⟨.tensorCopy 75, setW [(774, r774)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `tensorCopy_75` (1620: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_75 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1621: add.s32 %r469, %r487, 48000
  let r775 : BitVec 64 := (addi (d.w 793) 48000)
  ⟨.tensorCopy 76, setW [(775, r775)] d.w, d.p, d.x⟩

/-- After `tensorCopy_76` (1622: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_76 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1623: add.s32 %r470, %r487, 48256
  let r776 : BitVec 64 := (addi (d.w 793) 48256)
  ⟨.tensorCopy 77, setW [(776, r776)] d.w, d.p, d.x⟩

/-- After `tensorCopy_77` (1624: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_77 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1625: add.s32 %r471, %r487, 48512
  let r777 : BitVec 64 := (addi (d.w 793) 48512)
  ⟨.tensorCopy 78, setW [(777, r777)] d.w, d.p, d.x⟩

/-- After `tensorCopy_78` (1626: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_78 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1627: add.s32 %r472, %r487, 48768
  let r778 : BitVec 64 := (addi (d.w 793) 48768)
  ⟨.tensorCopy 79, setW [(778, r778)] d.w, d.p, d.x⟩

/-- After `tensorCopy_79` (1628: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_79 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1629: add.s32 %r473, %r487, 49024
  let r779 : BitVec 64 := (addi (d.w 793) 49024)
  ⟨.tensorCopy 80, setW [(779, r779)] d.w, d.p, d.x⟩

/-- After `tensorCopy_80` (1630: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_80 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1631: add.s32 %r474, %r487, 49280
  let r780 : BitVec 64 := (addi (d.w 793) 49280)
  ⟨.tensorCopy 81, setW [(780, r780)] d.w, d.p, d.x⟩

/-- After `tensorCopy_81` (1632: `cp.async.bulk.tensor.2d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_81 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1633: add.s32 %r475, %r487, 49792
  let r781 : BitVec 64 := (addi (d.w 793) 49792)
  ⟨.tensorCopy 82, setW [(781, r781)] d.w, d.p, d.x⟩

/-- After `tensorCopy_82` (1634: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_82 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1635: add.s32 %r476, %r487, 50048
  let r782 : BitVec 64 := (addi (d.w 793) 50048)
  ⟨.tensorCopy 83, setW [(782, r782)] d.w, d.p, d.x⟩

/-- After `tensorCopy_83` (1636: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_83 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1637: add.s32 %r477, %r487, 50304
  let r783 : BitVec 64 := (addi (d.w 793) 50304)
  ⟨.tensorCopy 84, setW [(783, r783)] d.w, d.p, d.x⟩

/-- After `tensorCopy_84` (1638: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_84 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1639: add.s32 %r478, %r487, 50560
  let r784 : BitVec 64 := (addi (d.w 793) 50560)
  ⟨.tensorCopy 85, setW [(784, r784)] d.w, d.p, d.x⟩

/-- After `tensorCopy_85` (1640: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_85 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1641: add.s32 %r489, %r1799, 1
  let r795 : BitVec 64 := (addi (d.w 2105) 1)
  -- 1642: setp.eq.b32 %p38, %r489, 3
  let p38 : Bool := (scmpi .eq .b r795 3)
  -- 1643: selp.b32 %r17, 0, %r489, %p38
  let r323 : BitVec 64 := (sel p38 (i32 0) r795)
  -- 1644: selp.b32 %r490, 1, 0, %p38
  let r796 : BitVec 64 := (sel p38 (i32 1) (i32 0))
  -- 1645: xor.b32 %r480, %r1798, %r490
  let r786 : BitVec 64 := (xor32 (d.w 2104) r796)
  -- 1646: shl.b32 %r491, %r17, 3
  let r797 : BitVec 64 := (shl r323 3)
  -- 1647: add.s32 %r492, %r485, %r491
  let r798 : BitVec 64 := (add32 (d.w 791) r797)
  -- 1648: add.s32 %r479, %r492, 98328
  let r785 : BitVec 64 := (addi r798 98328)
  -- 1649: mov.b32 %r481, 10000000
  let r787 : BitVec 64 := (i32 10000000)
  ⟨.mbarWait 2, setW [(323, r323), (786, r786), (797, r797), (785, r785), (787, r787)] d.w, d.p,
      d.x⟩

/-- After `mbarWait_2` (1650: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r4…`). -/
@[expose]
def after_mbarWait_2 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    if (d.p 88) then
      if (d.p 37) then
        if (d.p 2) then
          -- 1663: add.s32 %r603, %r16, %r1797
          let r909 : BitVec 64 := (add32 (d.w 322) (d.w 2103))
          -- 1664: add.s32 %r535, %r603, 1
          let r841 : BitVec 64 := (addi r909 1)
          -- 1665: shl.b32 %r604, %r1797, 4
          let r910 : BitVec 64 := (shl (d.w 2103) 4)
          -- 1666: cvt.u32.u64 %r605, %rd2
          let r911 : BitVec 64 := (low32 (d.w 2248))
          -- 1667: add.s32 %r606, %r604, %r605
          let r912 : BitVec 64 := (add32 r910 r911)
          -- 1668: add.s32 %r500, %r606, 16
          let r806 : BitVec 64 := (addi r912 16)
          -- 1669: shl.b32 %r607, %r17, 3
          let r913 : BitVec 64 := (shl (d.w 323) 3)
          -- 1670: mov.b32 %r608, shared_mem
          let r914 : BitVec 64 := (sreg L.sharedBase)
          -- 1671: add.s32 %r609, %r608, %r607
          let r915 : BitVec 64 := (add32 r914 r913)
          -- 1672: mad.lo.s32 %r610, %r17, 18040, %r609
          let r916 : BitVec 64 := (mad32 (d.w 323) (i32 18040) r915)
          -- 1673: add.s32 %r497, %r610, 32768
          let r803 : BitVec 64 := (addi r916 32768)
          -- 1674: add.s32 %r498, %r609, 98304
          let r804 : BitVec 64 := (addi r915 98304)
          -- 1675: mov.u32 %r503, %ctaid.y
          let r809 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
          -- 1676: mov.b32 %r499, 0
          let r805 : BitVec 64 := (i32 0)
          -- 1677: mov.b64 %rd626, 1152921504606846976
          let r2872 : BitVec 64 := (i64 1152921504606846976)
          ⟨.tensorCopy 86, setW [(841, r841), (806, r806), (916, r916), (803, r803), (804, r804),
                (809, r809), (805, r805), (2872, r2872)] d.w, d.p, d.x⟩
        else
          ⟨.trap 3, d.w, d.p, d.x⟩
      else
        ⟨.trap 2, d.w, d.p, d.x⟩
    else
      -- 1654: mov.b32 %r495, shared_mem
      let r801 : BitVec 64 := (sreg L.sharedBase)
      -- 1655: add.s32 %r496, %r495, %r491
      let r802 : BitVec 64 := (add32 r801 (d.w 797))
      -- 1656: add.s32 %r494, %r496, 98304
      let r800 : BitVec 64 := (addi r802 98304)
      -- 1657: mov.b32 %r493, 17984
      let r799 : BitVec 64 := (i32 17984)
      ⟨.mbarArrive 2, setW [(800, r800), (799, r799)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 2, d.w, d.p, d.x⟩

/-- After `mbarArrive_2` (1658: `mbarrier.arrive.expect_tx.shared::cta.b64 _, [%r4…`). -/
@[expose]
def after_mbarArrive_2 (L : Launch) (g : Nat) (d : D) : D :=
  if (d.p 37) then
    if (d.p 2) then
      -- 1663: add.s32 %r603, %r16, %r1797
      let r909 : BitVec 64 := (add32 (d.w 322) (d.w 2103))
      -- 1664: add.s32 %r535, %r603, 1
      let r841 : BitVec 64 := (addi r909 1)
      -- 1665: shl.b32 %r604, %r1797, 4
      let r910 : BitVec 64 := (shl (d.w 2103) 4)
      -- 1666: cvt.u32.u64 %r605, %rd2
      let r911 : BitVec 64 := (low32 (d.w 2248))
      -- 1667: add.s32 %r606, %r604, %r605
      let r912 : BitVec 64 := (add32 r910 r911)
      -- 1668: add.s32 %r500, %r606, 16
      let r806 : BitVec 64 := (addi r912 16)
      -- 1669: shl.b32 %r607, %r17, 3
      let r913 : BitVec 64 := (shl (d.w 323) 3)
      -- 1670: mov.b32 %r608, shared_mem
      let r914 : BitVec 64 := (sreg L.sharedBase)
      -- 1671: add.s32 %r609, %r608, %r607
      let r915 : BitVec 64 := (add32 r914 r913)
      -- 1672: mad.lo.s32 %r610, %r17, 18040, %r609
      let r916 : BitVec 64 := (mad32 (d.w 323) (i32 18040) r915)
      -- 1673: add.s32 %r497, %r610, 32768
      let r803 : BitVec 64 := (addi r916 32768)
      -- 1674: add.s32 %r498, %r609, 98304
      let r804 : BitVec 64 := (addi r915 98304)
      -- 1675: mov.u32 %r503, %ctaid.y
      let r809 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
      -- 1676: mov.b32 %r499, 0
      let r805 : BitVec 64 := (i32 0)
      -- 1677: mov.b64 %rd626, 1152921504606846976
      let r2872 : BitVec 64 := (i64 1152921504606846976)
      ⟨.tensorCopy 86, setW [(841, r841), (806, r806), (916, r916), (803, r803), (804, r804), (809,
              r809), (805, r805), (2872, r2872)] d.w, d.p, d.x⟩
    else
      ⟨.trap 3, d.w, d.p, d.x⟩
  else
    ⟨.trap 2, d.w, d.p, d.x⟩

/-- After `tensorCopy_86` (1678: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_86 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1679: add.s32 %r501, %r610, 33024
  let r807 : BitVec 64 := (addi (d.w 916) 33024)
  -- 1680: shl.b32 %r502, %r15, 3
  let r808 : BitVec 64 := (shl (d.w 321) 3)
  ⟨.tensorCopy 87, setW [(807, r807), (808, r808)] d.w, d.p, d.x⟩

/-- After `tensorCopy_87` (1681: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_87 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1682: add.s32 %r504, %r610, 33280
  let r810 : BitVec 64 := (addi (d.w 916) 33280)
  -- 1683: shl.b32 %r505, %r15, 4
  let r811 : BitVec 64 := (shl (d.w 321) 4)
  ⟨.tensorCopy 88, setW [(810, r810), (811, r811)] d.w, d.p, d.x⟩

/-- After `tensorCopy_88` (1684: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_88 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1685: add.s32 %r506, %r610, 33536
  let r812 : BitVec 64 := (addi (d.w 916) 33536)
  -- 1686: mul.lo.s32 %r507, %r15, 24
  let r813 : BitVec 64 := (mul32 (d.w 321) (i32 24))
  ⟨.tensorCopy 89, setW [(812, r812), (813, r813)] d.w, d.p, d.x⟩

/-- After `tensorCopy_89` (1687: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_89 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1688: add.s32 %r508, %r610, 33792
  let r814 : BitVec 64 := (addi (d.w 916) 33792)
  -- 1689: shl.b32 %r509, %r15, 5
  let r815 : BitVec 64 := (shl (d.w 321) 5)
  ⟨.tensorCopy 90, setW [(814, r814), (815, r815)] d.w, d.p, d.x⟩

/-- After `tensorCopy_90` (1690: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_90 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1691: add.s32 %r510, %r610, 34048
  let r816 : BitVec 64 := (addi (d.w 916) 34048)
  -- 1692: mul.lo.s32 %r511, %r15, 40
  let r817 : BitVec 64 := (mul32 (d.w 321) (i32 40))
  ⟨.tensorCopy 91, setW [(816, r816), (817, r817)] d.w, d.p, d.x⟩

/-- After `tensorCopy_91` (1693: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_91 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1694: add.s32 %r512, %r610, 34304
  let r818 : BitVec 64 := (addi (d.w 916) 34304)
  -- 1695: mul.lo.s32 %r513, %r15, 48
  let r819 : BitVec 64 := (mul32 (d.w 321) (i32 48))
  ⟨.tensorCopy 92, setW [(818, r818), (819, r819)] d.w, d.p, d.x⟩

/-- After `tensorCopy_92` (1696: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_92 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1697: add.s32 %r514, %r610, 34560
  let r820 : BitVec 64 := (addi (d.w 916) 34560)
  -- 1698: mul.lo.s32 %r515, %r15, 56
  let r821 : BitVec 64 := (mul32 (d.w 321) (i32 56))
  ⟨.tensorCopy 93, setW [(820, r820), (821, r821)] d.w, d.p, d.x⟩

/-- After `tensorCopy_93` (1699: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_93 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1700: add.s32 %r516, %r610, 34816
  let r822 : BitVec 64 := (addi (d.w 916) 34816)
  -- 1701: shl.b32 %r517, %r15, 6
  let r823 : BitVec 64 := (shl (d.w 321) 6)
  ⟨.tensorCopy 94, setW [(822, r822), (823, r823)] d.w, d.p, d.x⟩

/-- After `tensorCopy_94` (1702: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_94 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1703: add.s32 %r518, %r610, 35072
  let r824 : BitVec 64 := (addi (d.w 916) 35072)
  -- 1704: mul.lo.s32 %r519, %r15, 72
  let r825 : BitVec 64 := (mul32 (d.w 321) (i32 72))
  ⟨.tensorCopy 95, setW [(824, r824), (825, r825)] d.w, d.p, d.x⟩

/-- After `tensorCopy_95` (1705: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_95 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1706: add.s32 %r520, %r610, 35328
  let r826 : BitVec 64 := (addi (d.w 916) 35328)
  -- 1707: mul.lo.s32 %r521, %r15, 80
  let r827 : BitVec 64 := (mul32 (d.w 321) (i32 80))
  ⟨.tensorCopy 96, setW [(826, r826), (827, r827)] d.w, d.p, d.x⟩

/-- After `tensorCopy_96` (1708: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_96 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1709: add.s32 %r522, %r610, 35584
  let r828 : BitVec 64 := (addi (d.w 916) 35584)
  -- 1710: mul.lo.s32 %r523, %r15, 88
  let r829 : BitVec 64 := (mul32 (d.w 321) (i32 88))
  ⟨.tensorCopy 97, setW [(828, r828), (829, r829)] d.w, d.p, d.x⟩

/-- After `tensorCopy_97` (1711: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_97 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1712: add.s32 %r524, %r610, 35840
  let r830 : BitVec 64 := (addi (d.w 916) 35840)
  -- 1713: mul.lo.s32 %r525, %r15, 96
  let r831 : BitVec 64 := (mul32 (d.w 321) (i32 96))
  ⟨.tensorCopy 98, setW [(830, r830), (831, r831)] d.w, d.p, d.x⟩

/-- After `tensorCopy_98` (1714: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_98 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1715: add.s32 %r526, %r610, 36096
  let r832 : BitVec 64 := (addi (d.w 916) 36096)
  -- 1716: mul.lo.s32 %r527, %r15, 104
  let r833 : BitVec 64 := (mul32 (d.w 321) (i32 104))
  ⟨.tensorCopy 99, setW [(832, r832), (833, r833)] d.w, d.p, d.x⟩

/-- After `tensorCopy_99` (1717: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_99 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1718: add.s32 %r528, %r610, 36352
  let r834 : BitVec 64 := (addi (d.w 916) 36352)
  -- 1719: mul.lo.s32 %r529, %r15, 112
  let r835 : BitVec 64 := (mul32 (d.w 321) (i32 112))
  ⟨.tensorCopy 100, setW [(834, r834), (835, r835)] d.w, d.p, d.x⟩

/-- After `tensorCopy_100` (1720: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_100 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1721: add.s32 %r530, %r610, 36608
  let r836 : BitVec 64 := (addi (d.w 916) 36608)
  -- 1722: mul.lo.s32 %r531, %r15, 120
  let r837 : BitVec 64 := (mul32 (d.w 321) (i32 120))
  ⟨.tensorCopy 101, setW [(836, r836), (837, r837)] d.w, d.p, d.x⟩

/-- After `tensorCopy_101` (1723: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_101 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1724: mad.lo.s32 %r611, %r1784, %r503, %r500
  let r917 : BitVec 64 := (mad32 (d.w 2090) (d.w 809) (d.w 806))
  -- 1725: and.b32 %r533, %r611, -8
  let r839 : BitVec 64 := (andi r917 (-8))
  -- 1726: add.s32 %r532, %r610, 36864
  let r838 : BitVec 64 := (addi (d.w 916) 36864)
  ⟨.tensorCopy 102, setW [(839, r839), (838, r838)] d.w, d.p, d.x⟩

/-- After `tensorCopy_102` (1727: `cp.async.bulk.tensor.1d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_102 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1728: add.s32 %r534, %r610, 36992
  let r840 : BitVec 64 := (addi (d.w 916) 36992)
  ⟨.tensorCopy 103, setW [(840, r840)] d.w, d.p, d.x⟩

/-- After `tensorCopy_103` (1729: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_103 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1730: add.s32 %r536, %r610, 37248
  let r842 : BitVec 64 := (addi (d.w 916) 37248)
  -- 1731: mov.b32 %r537, 8
  let r843 : BitVec 64 := (i32 8)
  ⟨.tensorCopy 104, setW [(842, r842), (843, r843)] d.w, d.p, d.x⟩

/-- After `tensorCopy_104` (1732: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_104 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1733: add.s32 %r538, %r610, 37504
  let r844 : BitVec 64 := (addi (d.w 916) 37504)
  -- 1734: mov.b32 %r539, 16
  let r845 : BitVec 64 := (i32 16)
  ⟨.tensorCopy 105, setW [(844, r844), (845, r845)] d.w, d.p, d.x⟩

/-- After `tensorCopy_105` (1735: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_105 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1736: add.s32 %r540, %r610, 37760
  let r846 : BitVec 64 := (addi (d.w 916) 37760)
  -- 1737: mov.b32 %r541, 24
  let r847 : BitVec 64 := (i32 24)
  ⟨.tensorCopy 106, setW [(846, r846), (847, r847)] d.w, d.p, d.x⟩

/-- After `tensorCopy_106` (1738: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_106 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1739: add.s32 %r542, %r610, 38016
  let r848 : BitVec 64 := (addi (d.w 916) 38016)
  -- 1740: mov.b32 %r543, 32
  let r849 : BitVec 64 := (i32 32)
  ⟨.tensorCopy 107, setW [(848, r848), (849, r849)] d.w, d.p, d.x⟩

/-- After `tensorCopy_107` (1741: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_107 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1742: add.s32 %r544, %r610, 38272
  let r850 : BitVec 64 := (addi (d.w 916) 38272)
  -- 1743: mov.b32 %r545, 40
  let r851 : BitVec 64 := (i32 40)
  ⟨.tensorCopy 108, setW [(850, r850), (851, r851)] d.w, d.p, d.x⟩

/-- After `tensorCopy_108` (1744: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_108 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1745: add.s32 %r546, %r610, 38528
  let r852 : BitVec 64 := (addi (d.w 916) 38528)
  -- 1746: mov.b32 %r547, 48
  let r853 : BitVec 64 := (i32 48)
  ⟨.tensorCopy 109, setW [(852, r852), (853, r853)] d.w, d.p, d.x⟩

/-- After `tensorCopy_109` (1747: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_109 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1748: add.s32 %r548, %r610, 38784
  let r854 : BitVec 64 := (addi (d.w 916) 38784)
  -- 1749: mov.b32 %r549, 56
  let r855 : BitVec 64 := (i32 56)
  ⟨.tensorCopy 110, setW [(854, r854), (855, r855)] d.w, d.p, d.x⟩

/-- After `tensorCopy_110` (1750: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_110 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1751: add.s32 %r550, %r610, 39040
  let r856 : BitVec 64 := (addi (d.w 916) 39040)
  -- 1752: mov.b32 %r551, 64
  let r857 : BitVec 64 := (i32 64)
  ⟨.tensorCopy 111, setW [(856, r856), (857, r857)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `tensorCopy_111` (1753: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_111 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1754: add.s32 %r552, %r610, 39296
  let r858 : BitVec 64 := (addi (d.w 916) 39296)
  -- 1755: mov.b32 %r553, 72
  let r859 : BitVec 64 := (i32 72)
  ⟨.tensorCopy 112, setW [(858, r858), (859, r859)] d.w, d.p, d.x⟩

/-- After `tensorCopy_112` (1756: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_112 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1757: add.s32 %r554, %r610, 39552
  let r860 : BitVec 64 := (addi (d.w 916) 39552)
  -- 1758: mov.b32 %r555, 80
  let r861 : BitVec 64 := (i32 80)
  ⟨.tensorCopy 113, setW [(860, r860), (861, r861)] d.w, d.p, d.x⟩

/-- After `tensorCopy_113` (1759: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_113 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1760: add.s32 %r556, %r610, 39808
  let r862 : BitVec 64 := (addi (d.w 916) 39808)
  -- 1761: mov.b32 %r557, 88
  let r863 : BitVec 64 := (i32 88)
  ⟨.tensorCopy 114, setW [(862, r862), (863, r863)] d.w, d.p, d.x⟩

/-- After `tensorCopy_114` (1762: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_114 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1763: add.s32 %r558, %r610, 40064
  let r864 : BitVec 64 := (addi (d.w 916) 40064)
  -- 1764: mov.b32 %r559, 96
  let r865 : BitVec 64 := (i32 96)
  ⟨.tensorCopy 115, setW [(864, r864), (865, r865)] d.w, d.p, d.x⟩

/-- After `tensorCopy_115` (1765: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_115 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1766: add.s32 %r560, %r610, 40320
  let r866 : BitVec 64 := (addi (d.w 916) 40320)
  -- 1767: mov.b32 %r561, 104
  let r867 : BitVec 64 := (i32 104)
  ⟨.tensorCopy 116, setW [(866, r866), (867, r867)] d.w, d.p, d.x⟩

/-- After `tensorCopy_116` (1768: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_116 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1769: add.s32 %r562, %r610, 40576
  let r868 : BitVec 64 := (addi (d.w 916) 40576)
  -- 1770: mov.b32 %r563, 112
  let r869 : BitVec 64 := (i32 112)
  ⟨.tensorCopy 117, setW [(868, r868), (869, r869)] d.w, d.p, d.x⟩

/-- After `tensorCopy_117` (1771: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_117 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1772: add.s32 %r564, %r610, 40832
  let r870 : BitVec 64 := (addi (d.w 916) 40832)
  -- 1773: mov.b32 %r565, 120
  let r871 : BitVec 64 := (i32 120)
  ⟨.tensorCopy 118, setW [(870, r870), (871, r871)] d.w, d.p, d.x⟩

/-- After `tensorCopy_118` (1774: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_118 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1775: add.s32 %r566, %r610, 41088
  let r872 : BitVec 64 := (addi (d.w 916) 41088)
  ⟨.tensorCopy 119, setW [(872, r872)] d.w, d.p, d.x⟩

/-- After `tensorCopy_119` (1776: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_119 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1777: add.s32 %r567, %r610, 41344
  let r873 : BitVec 64 := (addi (d.w 916) 41344)
  ⟨.tensorCopy 120, setW [(873, r873)] d.w, d.p, d.x⟩

/-- After `tensorCopy_120` (1778: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_120 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1779: add.s32 %r568, %r610, 41600
  let r874 : BitVec 64 := (addi (d.w 916) 41600)
  ⟨.tensorCopy 121, setW [(874, r874)] d.w, d.p, d.x⟩

/-- After `tensorCopy_121` (1780: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_121 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1781: add.s32 %r569, %r610, 41856
  let r875 : BitVec 64 := (addi (d.w 916) 41856)
  ⟨.tensorCopy 122, setW [(875, r875)] d.w, d.p, d.x⟩

/-- After `tensorCopy_122` (1782: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_122 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1783: add.s32 %r570, %r610, 42112
  let r876 : BitVec 64 := (addi (d.w 916) 42112)
  ⟨.tensorCopy 123, setW [(876, r876)] d.w, d.p, d.x⟩

/-- After `tensorCopy_123` (1784: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_123 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1785: add.s32 %r571, %r610, 42368
  let r877 : BitVec 64 := (addi (d.w 916) 42368)
  ⟨.tensorCopy 124, setW [(877, r877)] d.w, d.p, d.x⟩

/-- After `tensorCopy_124` (1786: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_124 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1787: add.s32 %r572, %r610, 42624
  let r878 : BitVec 64 := (addi (d.w 916) 42624)
  ⟨.tensorCopy 125, setW [(878, r878)] d.w, d.p, d.x⟩

/-- After `tensorCopy_125` (1788: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_125 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1789: add.s32 %r573, %r610, 42880
  let r879 : BitVec 64 := (addi (d.w 916) 42880)
  ⟨.tensorCopy 126, setW [(879, r879)] d.w, d.p, d.x⟩

/-- After `tensorCopy_126` (1790: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_126 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1791: add.s32 %r574, %r610, 43136
  let r880 : BitVec 64 := (addi (d.w 916) 43136)
  ⟨.tensorCopy 127, setW [(880, r880)] d.w, d.p, d.x⟩

/-- After `tensorCopy_127` (1792: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_127 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1793: add.s32 %r575, %r610, 43392
  let r881 : BitVec 64 := (addi (d.w 916) 43392)
  ⟨.tensorCopy 128, setW [(881, r881)] d.w, d.p, d.x⟩

/-- After `tensorCopy_128` (1794: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_128 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1795: add.s32 %r576, %r610, 43648
  let r882 : BitVec 64 := (addi (d.w 916) 43648)
  ⟨.tensorCopy 129, setW [(882, r882)] d.w, d.p, d.x⟩

/-- After `tensorCopy_129` (1796: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_129 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1797: add.s32 %r577, %r610, 43904
  let r883 : BitVec 64 := (addi (d.w 916) 43904)
  ⟨.tensorCopy 130, setW [(883, r883)] d.w, d.p, d.x⟩

/-- After `tensorCopy_130` (1798: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_130 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1799: add.s32 %r578, %r610, 44160
  let r884 : BitVec 64 := (addi (d.w 916) 44160)
  ⟨.tensorCopy 131, setW [(884, r884)] d.w, d.p, d.x⟩

/-- After `tensorCopy_131` (1800: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_131 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1801: add.s32 %r579, %r610, 44416
  let r885 : BitVec 64 := (addi (d.w 916) 44416)
  ⟨.tensorCopy 132, setW [(885, r885)] d.w, d.p, d.x⟩

/-- After `tensorCopy_132` (1802: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_132 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1803: add.s32 %r580, %r610, 44672
  let r886 : BitVec 64 := (addi (d.w 916) 44672)
  ⟨.tensorCopy 133, setW [(886, r886)] d.w, d.p, d.x⟩

/-- After `tensorCopy_133` (1804: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_133 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1805: add.s32 %r581, %r610, 44928
  let r887 : BitVec 64 := (addi (d.w 916) 44928)
  ⟨.tensorCopy 134, setW [(887, r887)] d.w, d.p, d.x⟩

/-- After `tensorCopy_134` (1806: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_134 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1807: add.s32 %r582, %r610, 45184
  let r888 : BitVec 64 := (addi (d.w 916) 45184)
  ⟨.tensorCopy 135, setW [(888, r888)] d.w, d.p, d.x⟩

/-- After `tensorCopy_135` (1808: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_135 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1809: add.s32 %r583, %r610, 45440
  let r889 : BitVec 64 := (addi (d.w 916) 45440)
  ⟨.tensorCopy 136, setW [(889, r889)] d.w, d.p, d.x⟩

/-- After `tensorCopy_136` (1810: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_136 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1811: add.s32 %r584, %r610, 45696
  let r890 : BitVec 64 := (addi (d.w 916) 45696)
  ⟨.tensorCopy 137, setW [(890, r890)] d.w, d.p, d.x⟩

/-- After `tensorCopy_137` (1812: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_137 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1813: add.s32 %r585, %r610, 45952
  let r891 : BitVec 64 := (addi (d.w 916) 45952)
  ⟨.tensorCopy 138, setW [(891, r891)] d.w, d.p, d.x⟩

/-- After `tensorCopy_138` (1814: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_138 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1815: add.s32 %r586, %r610, 46208
  let r892 : BitVec 64 := (addi (d.w 916) 46208)
  ⟨.tensorCopy 139, setW [(892, r892)] d.w, d.p, d.x⟩

/-- After `tensorCopy_139` (1816: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_139 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1817: add.s32 %r587, %r610, 46464
  let r893 : BitVec 64 := (addi (d.w 916) 46464)
  ⟨.tensorCopy 140, setW [(893, r893)] d.w, d.p, d.x⟩

/-- After `tensorCopy_140` (1818: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_140 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1819: add.s32 %r588, %r610, 46720
  let r894 : BitVec 64 := (addi (d.w 916) 46720)
  ⟨.tensorCopy 141, setW [(894, r894)] d.w, d.p, d.x⟩

/-- After `tensorCopy_141` (1820: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_141 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1821: add.s32 %r589, %r610, 46976
  let r895 : BitVec 64 := (addi (d.w 916) 46976)
  ⟨.tensorCopy 142, setW [(895, r895)] d.w, d.p, d.x⟩

/-- After `tensorCopy_142` (1822: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_142 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1823: add.s32 %r590, %r610, 47232
  let r896 : BitVec 64 := (addi (d.w 916) 47232)
  ⟨.tensorCopy 143, setW [(896, r896)] d.w, d.p, d.x⟩

/-- After `tensorCopy_143` (1824: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_143 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1825: add.s32 %r591, %r610, 47488
  let r897 : BitVec 64 := (addi (d.w 916) 47488)
  ⟨.tensorCopy 144, setW [(897, r897)] d.w, d.p, d.x⟩

/-- After `tensorCopy_144` (1826: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_144 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1827: add.s32 %r592, %r610, 47744
  let r898 : BitVec 64 := (addi (d.w 916) 47744)
  ⟨.tensorCopy 145, setW [(898, r898)] d.w, d.p, d.x⟩

/-- After `tensorCopy_145` (1828: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_145 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1829: add.s32 %r593, %r610, 48000
  let r899 : BitVec 64 := (addi (d.w 916) 48000)
  ⟨.tensorCopy 146, setW [(899, r899)] d.w, d.p, d.x⟩

/-- After `tensorCopy_146` (1830: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_146 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1831: add.s32 %r594, %r610, 48256
  let r900 : BitVec 64 := (addi (d.w 916) 48256)
  ⟨.tensorCopy 147, setW [(900, r900)] d.w, d.p, d.x⟩

/-- After `tensorCopy_147` (1832: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_147 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1833: add.s32 %r595, %r610, 48512
  let r901 : BitVec 64 := (addi (d.w 916) 48512)
  ⟨.tensorCopy 148, setW [(901, r901)] d.w, d.p, d.x⟩

/-- After `tensorCopy_148` (1834: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_148 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1835: add.s32 %r596, %r610, 48768
  let r902 : BitVec 64 := (addi (d.w 916) 48768)
  ⟨.tensorCopy 149, setW [(902, r902)] d.w, d.p, d.x⟩

/-- After `tensorCopy_149` (1836: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_149 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1837: add.s32 %r597, %r610, 49024
  let r903 : BitVec 64 := (addi (d.w 916) 49024)
  ⟨.tensorCopy 150, setW [(903, r903)] d.w, d.p, d.x⟩

/-- After `tensorCopy_150` (1838: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_150 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1839: add.s32 %r598, %r610, 49280
  let r904 : BitVec 64 := (addi (d.w 916) 49280)
  ⟨.tensorCopy 151, setW [(904, r904)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `tensorCopy_151` (1840: `cp.async.bulk.tensor.2d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_151 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1841: add.s32 %r599, %r610, 49792
  let r905 : BitVec 64 := (addi (d.w 916) 49792)
  ⟨.tensorCopy 152, setW [(905, r905)] d.w, d.p, d.x⟩

/-- After `tensorCopy_152` (1842: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_152 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1843: add.s32 %r600, %r610, 50048
  let r906 : BitVec 64 := (addi (d.w 916) 50048)
  ⟨.tensorCopy 153, setW [(906, r906)] d.w, d.p, d.x⟩

/-- After `tensorCopy_153` (1844: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_153 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1845: add.s32 %r601, %r610, 50304
  let r907 : BitVec 64 := (addi (d.w 916) 50304)
  ⟨.tensorCopy 154, setW [(907, r907)] d.w, d.p, d.x⟩

/-- After `tensorCopy_154` (1846: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_154 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1847: add.s32 %r602, %r610, 50560
  let r908 : BitVec 64 := (addi (d.w 916) 50560)
  ⟨.tensorCopy 155, setW [(908, r908)] d.w, d.p, d.x⟩

/-- After `tensorCopy_155` (1848: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_155 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1849: add.s32 %r612, %r17, 1
  let r918 : BitVec 64 := (addi (d.w 323) 1)
  -- 1850: setp.eq.b32 %p39, %r612, 3
  let p39 : Bool := (scmpi .eq .b r918 3)
  -- 1851: selp.b32 %r1799, 0, %r612, %p39
  let r2105 : BitVec 64 := (sel p39 (i32 0) r918)
  -- 1852: selp.b32 %r613, 1, 0, %p39
  let r919 : BitVec 64 := (sel p39 (i32 1) (i32 0))
  -- 1853: xor.b32 %r1798, %r480, %r613
  let r2104 : BitVec 64 := (xor32 (d.w 786) r919)
  -- 1854: add.s32 %r1797, %r1797, 2
  let r2103 : BitVec 64 := (addi (d.w 2103) 2)
  -- 1855: add.s32 %r1796, %r1796, 2
  let r2102 : BitVec 64 := (addi (d.w 2102) 2)
  -- 1856: max.s32 %r614, %r9, 1
  let r920 : BitVec 64 := (max32 (d.w 315) (i32 1))
  -- 1857: and.b32 %r615, %r614, 134217726
  let r921 : BitVec 64 := (andi r920 134217726)
  -- 1858: setp.ne.b32 %p40, %r1796, %r615
  let p40 : Bool := (scmp .ne .b r2102 r921)
  if p40 then
    -- 1438: shl.b32 %r366, %r1799, 3
    let r672 : BitVec 64 := (shl r2105 3)
    -- 1439: mov.b32 %r367, shared_mem
    let r673 : BitVec 64 := (sreg L.sharedBase)
    -- 1440: add.s32 %r368, %r367, %r366
    let r674 : BitVec 64 := (add32 r673 r672)
    -- 1441: add.s32 %r364, %r368, 98328
    let r670 : BitVec 64 := (addi r674 98328)
    -- 1442: mov.b32 %r365, 10000000
    let r671 : BitVec 64 := (i32 10000000)
    ⟨.mbarWait 1, setW [(2105, r2105), (2104, r2104), (2103, r2103), (2102, r2102), (672, r672), (
            670, r670), (671, r671)] d.w, d.p, d.x⟩
  else
    -- 1860: and.b32 %r616, %r614, 1
    let r922 : BitVec 64 := (andi r920 1)
    -- 1861: setp.ne.b32 %p41, %r616, 0
    let p41 : Bool := (scmpi .ne .b r922 0)
    -- 1862: not.pred %p42, %p41
    let p42 : Bool := (!p41)
    if p42 then
      -- 2073: not.pred %p45, %p87
      let p45 : Bool := (!(d.p 87))
      if p45 then
        -- 2076: shl.b32 %r747, %r1799, 3
        let r1053 : BitVec 64 := (shl r2105 3)
        -- 2077: mov.b32 %r748, shared_mem
        let r1054 : BitVec 64 := (sreg L.sharedBase)
        -- 2078: add.s32 %r749, %r748, %r747
        let r1055 : BitVec 64 := (add32 r1054 r1053)
        -- 2079: add.s32 %r741, %r749, 98328
        let r1047 : BitVec 64 := (addi r1055 98328)
        -- 2080: mov.b32 %r742, 10000000
        let r1048 : BitVec 64 := (i32 10000000)
        ⟨.mbarWait 4, setW [(2105, r2105), (2104, r2104), (1054, r1054), (1047, r1047), (1048,
                r1048)] d.w, d.p, d.x⟩
      else
        ⟨.trap 6, d.w, d.p, d.x⟩
    else
      -- 1864: shl.b32 %r619, %r1799, 3
      let r925 : BitVec 64 := (shl r2105 3)
      -- 1865: mov.b32 %r620, shared_mem
      let r926 : BitVec 64 := (sreg L.sharedBase)
      -- 1866: add.s32 %r621, %r620, %r619
      let r927 : BitVec 64 := (add32 r926 r925)
      -- 1867: add.s32 %r617, %r621, 98328
      let r923 : BitVec 64 := (addi r927 98328)
      -- 1868: mov.b32 %r618, 10000000
      let r924 : BitVec 64 := (i32 10000000)
      ⟨.mbarWait 3, setW [(2105, r2105), (2104, r2104), (2103, r2103), (925, r925), (923, r923), (
              924, r924)] d.w, d.p, d.x⟩

/-- After `mbarWait_3` (1869: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r6…`). -/
@[expose]
def after_mbarWait_3 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    if (d.p 88) then
      -- 1878: not.pred %p43, %p1
      let p43 : Bool := (!(d.p 1))
      if p43 then
        if (d.p 2) then
          tail_1883 L g ⟨d.site, d.w, d.p, d.x⟩
        else
          ⟨.trap 5, d.w, d.p, d.x⟩
      else
        ⟨.trap 4, d.w, d.p, d.x⟩
    else
      -- 1873: mov.b32 %r624, shared_mem
      let r930 : BitVec 64 := (sreg L.sharedBase)
      -- 1874: add.s32 %r625, %r624, %r619
      let r931 : BitVec 64 := (add32 r930 (d.w 925))
      -- 1875: add.s32 %r623, %r625, 98304
      let r929 : BitVec 64 := (addi r931 98304)
      -- 1876: mov.b32 %r622, 17984
      let r928 : BitVec 64 := (i32 17984)
      ⟨.mbarArrive 3, setW [(929, r929), (928, r928)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 3, d.w, d.p, d.x⟩

/-- After `mbarArrive_3` (1877: `mbarrier.arrive.expect_tx.shared::cta.b64 _, [%r6…`). -/
@[expose]
def after_mbarArrive_3 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1878: not.pred %p43, %p1
  let p43 : Bool := (!(d.p 1))
  if p43 then
    if (d.p 2) then
      tail_1883 L g ⟨d.site, d.w, d.p, d.x⟩
    else
      ⟨.trap 5, d.w, d.p, d.x⟩
  else
    ⟨.trap 4, d.w, d.p, d.x⟩

/-- After `tensorCopy_156` (1897: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_156 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1898: add.s32 %r630, %r737, 33024
  let r936 : BitVec 64 := (addi (d.w 1043) 33024)
  -- 1899: shl.b32 %r631, %r15, 3
  let r937 : BitVec 64 := (shl (d.w 321) 3)
  ⟨.tensorCopy 157, setW [(936, r936), (937, r937)] d.w, d.p, d.x⟩

/-- After `tensorCopy_157` (1900: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_157 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1901: shl.b32 %r634, %r15, 4
  let r940 : BitVec 64 := (shl (d.w 321) 4)
  -- 1902: add.s32 %r633, %r737, 33280
  let r939 : BitVec 64 := (addi (d.w 1043) 33280)
  ⟨.tensorCopy 158, setW [(940, r940), (939, r939)] d.w, d.p, d.x⟩

/-- After `tensorCopy_158` (1903: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_158 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1904: mul.lo.s32 %r636, %r15, 24
  let r942 : BitVec 64 := (mul32 (d.w 321) (i32 24))
  -- 1905: add.s32 %r635, %r737, 33536
  let r941 : BitVec 64 := (addi (d.w 1043) 33536)
  ⟨.tensorCopy 159, setW [(942, r942), (941, r941)] d.w, d.p, d.x⟩

/-- After `tensorCopy_159` (1906: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_159 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1907: shl.b32 %r638, %r15, 5
  let r944 : BitVec 64 := (shl (d.w 321) 5)
  -- 1908: add.s32 %r637, %r737, 33792
  let r943 : BitVec 64 := (addi (d.w 1043) 33792)
  ⟨.tensorCopy 160, setW [(944, r944), (943, r943)] d.w, d.p, d.x⟩

/-- After `tensorCopy_160` (1909: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_160 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1910: mul.lo.s32 %r640, %r15, 40
  let r946 : BitVec 64 := (mul32 (d.w 321) (i32 40))
  -- 1911: add.s32 %r639, %r737, 34048
  let r945 : BitVec 64 := (addi (d.w 1043) 34048)
  ⟨.tensorCopy 161, setW [(946, r946), (945, r945)] d.w, d.p, d.x⟩

/-- After `tensorCopy_161` (1912: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_161 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1913: mul.lo.s32 %r642, %r15, 48
  let r948 : BitVec 64 := (mul32 (d.w 321) (i32 48))
  -- 1914: add.s32 %r641, %r737, 34304
  let r947 : BitVec 64 := (addi (d.w 1043) 34304)
  ⟨.tensorCopy 162, setW [(948, r948), (947, r947)] d.w, d.p, d.x⟩

/-- After `tensorCopy_162` (1915: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_162 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1916: mul.lo.s32 %r644, %r15, 56
  let r950 : BitVec 64 := (mul32 (d.w 321) (i32 56))
  -- 1917: add.s32 %r643, %r737, 34560
  let r949 : BitVec 64 := (addi (d.w 1043) 34560)
  ⟨.tensorCopy 163, setW [(950, r950), (949, r949)] d.w, d.p, d.x⟩

/-- After `tensorCopy_163` (1918: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_163 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1919: shl.b32 %r646, %r15, 6
  let r952 : BitVec 64 := (shl (d.w 321) 6)
  -- 1920: add.s32 %r645, %r737, 34816
  let r951 : BitVec 64 := (addi (d.w 1043) 34816)
  ⟨.tensorCopy 164, setW [(952, r952), (951, r951)] d.w, d.p, d.x⟩

/-- After `tensorCopy_164` (1921: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_164 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1922: mul.lo.s32 %r648, %r15, 72
  let r954 : BitVec 64 := (mul32 (d.w 321) (i32 72))
  -- 1923: add.s32 %r647, %r737, 35072
  let r953 : BitVec 64 := (addi (d.w 1043) 35072)
  ⟨.tensorCopy 165, setW [(954, r954), (953, r953)] d.w, d.p, d.x⟩

/-- After `tensorCopy_165` (1924: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_165 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1925: mul.lo.s32 %r650, %r15, 80
  let r956 : BitVec 64 := (mul32 (d.w 321) (i32 80))
  -- 1926: add.s32 %r649, %r737, 35328
  let r955 : BitVec 64 := (addi (d.w 1043) 35328)
  ⟨.tensorCopy 166, setW [(956, r956), (955, r955)] d.w, d.p, d.x⟩

/-- After `tensorCopy_166` (1927: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_166 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1928: mul.lo.s32 %r652, %r15, 88
  let r958 : BitVec 64 := (mul32 (d.w 321) (i32 88))
  -- 1929: add.s32 %r651, %r737, 35584
  let r957 : BitVec 64 := (addi (d.w 1043) 35584)
  ⟨.tensorCopy 167, setW [(958, r958), (957, r957)] d.w, d.p, d.x⟩

/-- After `tensorCopy_167` (1930: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_167 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1931: mul.lo.s32 %r654, %r15, 96
  let r960 : BitVec 64 := (mul32 (d.w 321) (i32 96))
  -- 1932: add.s32 %r653, %r737, 35840
  let r959 : BitVec 64 := (addi (d.w 1043) 35840)
  ⟨.tensorCopy 168, setW [(960, r960), (959, r959)] d.w, d.p, d.x⟩

/-- After `tensorCopy_168` (1933: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_168 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1934: mul.lo.s32 %r656, %r15, 104
  let r962 : BitVec 64 := (mul32 (d.w 321) (i32 104))
  -- 1935: add.s32 %r655, %r737, 36096
  let r961 : BitVec 64 := (addi (d.w 1043) 36096)
  ⟨.tensorCopy 169, setW [(962, r962), (961, r961)] d.w, d.p, d.x⟩

/-- After `tensorCopy_169` (1936: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_169 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1937: mul.lo.s32 %r658, %r15, 112
  let r964 : BitVec 64 := (mul32 (d.w 321) (i32 112))
  -- 1938: add.s32 %r657, %r737, 36352
  let r963 : BitVec 64 := (addi (d.w 1043) 36352)
  ⟨.tensorCopy 170, setW [(964, r964), (963, r963)] d.w, d.p, d.x⟩

/-- After `tensorCopy_170` (1939: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_170 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1940: mul.lo.s32 %r660, %r15, 120
  let r966 : BitVec 64 := (mul32 (d.w 321) (i32 120))
  -- 1941: add.s32 %r659, %r737, 36608
  let r965 : BitVec 64 := (addi (d.w 1043) 36608)
  ⟨.tensorCopy 171, setW [(966, r966), (965, r965)] d.w, d.p, d.x⟩

/-- After `tensorCopy_171` (1942: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_171 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1943: mad.lo.s32 %r738, %r1785, %r632, %r629
  let r1044 : BitVec 64 := (mad32 (d.w 2091) (d.w 938) (d.w 935))
  -- 1944: and.b32 %r662, %r738, -8
  let r968 : BitVec 64 := (andi r1044 (-8))
  -- 1945: add.s32 %r661, %r737, 36864
  let r967 : BitVec 64 := (addi (d.w 1043) 36864)
  ⟨.tensorCopy 172, setW [(968, r968), (967, r967)] d.w, d.p, d.x⟩

/-- After `tensorCopy_172` (1946: `cp.async.bulk.tensor.1d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_172 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1947: add.s32 %r663, %r737, 36992
  let r969 : BitVec 64 := (addi (d.w 1043) 36992)
  ⟨.tensorCopy 173, setW [(969, r969)] d.w, d.p, d.x⟩

/-- After `tensorCopy_173` (1948: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_173 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1949: add.s32 %r665, %r737, 37248
  let r971 : BitVec 64 := (addi (d.w 1043) 37248)
  -- 1950: mov.b32 %r666, 8
  let r972 : BitVec 64 := (i32 8)
  ⟨.tensorCopy 174, setW [(971, r971), (972, r972)] d.w, d.p, d.x⟩

/-- After `tensorCopy_174` (1951: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_174 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1952: add.s32 %r667, %r737, 37504
  let r973 : BitVec 64 := (addi (d.w 1043) 37504)
  -- 1953: mov.b32 %r668, 16
  let r974 : BitVec 64 := (i32 16)
  ⟨.tensorCopy 175, setW [(973, r973), (974, r974)] d.w, d.p, d.x⟩

/-- After `tensorCopy_175` (1954: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_175 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1955: add.s32 %r669, %r737, 37760
  let r975 : BitVec 64 := (addi (d.w 1043) 37760)
  -- 1956: mov.b32 %r670, 24
  let r976 : BitVec 64 := (i32 24)
  ⟨.tensorCopy 176, setW [(975, r975), (976, r976)] d.w, d.p, d.x⟩

/-- After `tensorCopy_176` (1957: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_176 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1958: add.s32 %r671, %r737, 38016
  let r977 : BitVec 64 := (addi (d.w 1043) 38016)
  -- 1959: mov.b32 %r672, 32
  let r978 : BitVec 64 := (i32 32)
  ⟨.tensorCopy 177, setW [(977, r977), (978, r978)] d.w, d.p, d.x⟩

/-- After `tensorCopy_177` (1960: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_177 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1961: add.s32 %r673, %r737, 38272
  let r979 : BitVec 64 := (addi (d.w 1043) 38272)
  -- 1962: mov.b32 %r674, 40
  let r980 : BitVec 64 := (i32 40)
  ⟨.tensorCopy 178, setW [(979, r979), (980, r980)] d.w, d.p, d.x⟩

/-- After `tensorCopy_178` (1963: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_178 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1964: add.s32 %r675, %r737, 38528
  let r981 : BitVec 64 := (addi (d.w 1043) 38528)
  -- 1965: mov.b32 %r676, 48
  let r982 : BitVec 64 := (i32 48)
  ⟨.tensorCopy 179, setW [(981, r981), (982, r982)] d.w, d.p, d.x⟩

/-- After `tensorCopy_179` (1966: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_179 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1967: add.s32 %r677, %r737, 38784
  let r983 : BitVec 64 := (addi (d.w 1043) 38784)
  -- 1968: mov.b32 %r678, 56
  let r984 : BitVec 64 := (i32 56)
  ⟨.tensorCopy 180, setW [(983, r983), (984, r984)] d.w, d.p, d.x⟩

/-- After `tensorCopy_180` (1969: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_180 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1970: add.s32 %r679, %r737, 39040
  let r985 : BitVec 64 := (addi (d.w 1043) 39040)
  -- 1971: mov.b32 %r680, 64
  let r986 : BitVec 64 := (i32 64)
  ⟨.tensorCopy 181, setW [(985, r985), (986, r986)] d.w, d.p, d.x⟩

/-- After `tensorCopy_181` (1972: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_181 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1973: add.s32 %r681, %r737, 39296
  let r987 : BitVec 64 := (addi (d.w 1043) 39296)
  -- 1974: mov.b32 %r682, 72
  let r988 : BitVec 64 := (i32 72)
  ⟨.tensorCopy 182, setW [(987, r987), (988, r988)] d.w, d.p, d.x⟩

/-- After `tensorCopy_182` (1975: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_182 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1976: add.s32 %r683, %r737, 39552
  let r989 : BitVec 64 := (addi (d.w 1043) 39552)
  -- 1977: mov.b32 %r684, 80
  let r990 : BitVec 64 := (i32 80)
  ⟨.tensorCopy 183, setW [(989, r989), (990, r990)] d.w, d.p, d.x⟩

/-- After `tensorCopy_183` (1978: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_183 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1979: add.s32 %r685, %r737, 39808
  let r991 : BitVec 64 := (addi (d.w 1043) 39808)
  -- 1980: mov.b32 %r686, 88
  let r992 : BitVec 64 := (i32 88)
  ⟨.tensorCopy 184, setW [(991, r991), (992, r992)] d.w, d.p, d.x⟩

/-- After `tensorCopy_184` (1981: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_184 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1982: add.s32 %r687, %r737, 40064
  let r993 : BitVec 64 := (addi (d.w 1043) 40064)
  -- 1983: mov.b32 %r688, 96
  let r994 : BitVec 64 := (i32 96)
  ⟨.tensorCopy 185, setW [(993, r993), (994, r994)] d.w, d.p, d.x⟩

/-- After `tensorCopy_185` (1984: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_185 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1985: add.s32 %r689, %r737, 40320
  let r995 : BitVec 64 := (addi (d.w 1043) 40320)
  -- 1986: mov.b32 %r690, 104
  let r996 : BitVec 64 := (i32 104)
  ⟨.tensorCopy 186, setW [(995, r995), (996, r996)] d.w, d.p, d.x⟩

/-- After `tensorCopy_186` (1987: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_186 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1988: add.s32 %r691, %r737, 40576
  let r997 : BitVec 64 := (addi (d.w 1043) 40576)
  -- 1989: mov.b32 %r692, 112
  let r998 : BitVec 64 := (i32 112)
  ⟨.tensorCopy 187, setW [(997, r997), (998, r998)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `tensorCopy_187` (1990: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_187 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1991: add.s32 %r693, %r737, 40832
  let r999 : BitVec 64 := (addi (d.w 1043) 40832)
  -- 1992: mov.b32 %r694, 120
  let r1000 : BitVec 64 := (i32 120)
  ⟨.tensorCopy 188, setW [(999, r999), (1000, r1000)] d.w, d.p, d.x⟩

/-- After `tensorCopy_188` (1993: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_188 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1994: add.s32 %r695, %r737, 41088
  let r1001 : BitVec 64 := (addi (d.w 1043) 41088)
  ⟨.tensorCopy 189, setW [(1001, r1001)] d.w, d.p, d.x⟩

/-- After `tensorCopy_189` (1995: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_189 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1996: add.s32 %r696, %r737, 41344
  let r1002 : BitVec 64 := (addi (d.w 1043) 41344)
  ⟨.tensorCopy 190, setW [(1002, r1002)] d.w, d.p, d.x⟩

/-- After `tensorCopy_190` (1997: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_190 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1998: add.s32 %r697, %r737, 41600
  let r1003 : BitVec 64 := (addi (d.w 1043) 41600)
  ⟨.tensorCopy 191, setW [(1003, r1003)] d.w, d.p, d.x⟩

/-- After `tensorCopy_191` (1999: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_191 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2000: add.s32 %r698, %r737, 41856
  let r1004 : BitVec 64 := (addi (d.w 1043) 41856)
  ⟨.tensorCopy 192, setW [(1004, r1004)] d.w, d.p, d.x⟩

/-- After `tensorCopy_192` (2001: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_192 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2002: add.s32 %r699, %r737, 42112
  let r1005 : BitVec 64 := (addi (d.w 1043) 42112)
  ⟨.tensorCopy 193, setW [(1005, r1005)] d.w, d.p, d.x⟩

/-- After `tensorCopy_193` (2003: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_193 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2004: add.s32 %r700, %r737, 42368
  let r1006 : BitVec 64 := (addi (d.w 1043) 42368)
  ⟨.tensorCopy 194, setW [(1006, r1006)] d.w, d.p, d.x⟩

/-- After `tensorCopy_194` (2005: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_194 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2006: add.s32 %r701, %r737, 42624
  let r1007 : BitVec 64 := (addi (d.w 1043) 42624)
  ⟨.tensorCopy 195, setW [(1007, r1007)] d.w, d.p, d.x⟩

/-- After `tensorCopy_195` (2007: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_195 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2008: add.s32 %r702, %r737, 42880
  let r1008 : BitVec 64 := (addi (d.w 1043) 42880)
  ⟨.tensorCopy 196, setW [(1008, r1008)] d.w, d.p, d.x⟩

/-- After `tensorCopy_196` (2009: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_196 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2010: add.s32 %r703, %r737, 43136
  let r1009 : BitVec 64 := (addi (d.w 1043) 43136)
  ⟨.tensorCopy 197, setW [(1009, r1009)] d.w, d.p, d.x⟩

/-- After `tensorCopy_197` (2011: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_197 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2012: add.s32 %r704, %r737, 43392
  let r1010 : BitVec 64 := (addi (d.w 1043) 43392)
  ⟨.tensorCopy 198, setW [(1010, r1010)] d.w, d.p, d.x⟩

/-- After `tensorCopy_198` (2013: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_198 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2014: add.s32 %r705, %r737, 43648
  let r1011 : BitVec 64 := (addi (d.w 1043) 43648)
  ⟨.tensorCopy 199, setW [(1011, r1011)] d.w, d.p, d.x⟩

/-- After `tensorCopy_199` (2015: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_199 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2016: add.s32 %r706, %r737, 43904
  let r1012 : BitVec 64 := (addi (d.w 1043) 43904)
  ⟨.tensorCopy 200, setW [(1012, r1012)] d.w, d.p, d.x⟩

/-- After `tensorCopy_200` (2017: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_200 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2018: add.s32 %r707, %r737, 44160
  let r1013 : BitVec 64 := (addi (d.w 1043) 44160)
  ⟨.tensorCopy 201, setW [(1013, r1013)] d.w, d.p, d.x⟩

/-- After `tensorCopy_201` (2019: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_201 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2020: add.s32 %r708, %r737, 44416
  let r1014 : BitVec 64 := (addi (d.w 1043) 44416)
  ⟨.tensorCopy 202, setW [(1014, r1014)] d.w, d.p, d.x⟩

/-- After `tensorCopy_202` (2021: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_202 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2022: add.s32 %r709, %r737, 44672
  let r1015 : BitVec 64 := (addi (d.w 1043) 44672)
  ⟨.tensorCopy 203, setW [(1015, r1015)] d.w, d.p, d.x⟩

/-- After `tensorCopy_203` (2023: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_203 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2024: add.s32 %r710, %r737, 44928
  let r1016 : BitVec 64 := (addi (d.w 1043) 44928)
  ⟨.tensorCopy 204, setW [(1016, r1016)] d.w, d.p, d.x⟩

/-- After `tensorCopy_204` (2025: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_204 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2026: add.s32 %r711, %r737, 45184
  let r1017 : BitVec 64 := (addi (d.w 1043) 45184)
  ⟨.tensorCopy 205, setW [(1017, r1017)] d.w, d.p, d.x⟩

/-- After `tensorCopy_205` (2027: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_205 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2028: add.s32 %r712, %r737, 45440
  let r1018 : BitVec 64 := (addi (d.w 1043) 45440)
  ⟨.tensorCopy 206, setW [(1018, r1018)] d.w, d.p, d.x⟩

/-- After `tensorCopy_206` (2029: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_206 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2030: add.s32 %r713, %r737, 45696
  let r1019 : BitVec 64 := (addi (d.w 1043) 45696)
  ⟨.tensorCopy 207, setW [(1019, r1019)] d.w, d.p, d.x⟩

/-- After `tensorCopy_207` (2031: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_207 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2032: add.s32 %r714, %r737, 45952
  let r1020 : BitVec 64 := (addi (d.w 1043) 45952)
  ⟨.tensorCopy 208, setW [(1020, r1020)] d.w, d.p, d.x⟩

/-- After `tensorCopy_208` (2033: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_208 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2034: add.s32 %r715, %r737, 46208
  let r1021 : BitVec 64 := (addi (d.w 1043) 46208)
  ⟨.tensorCopy 209, setW [(1021, r1021)] d.w, d.p, d.x⟩

/-- After `tensorCopy_209` (2035: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_209 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2036: add.s32 %r716, %r737, 46464
  let r1022 : BitVec 64 := (addi (d.w 1043) 46464)
  ⟨.tensorCopy 210, setW [(1022, r1022)] d.w, d.p, d.x⟩

/-- After `tensorCopy_210` (2037: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_210 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2038: add.s32 %r717, %r737, 46720
  let r1023 : BitVec 64 := (addi (d.w 1043) 46720)
  ⟨.tensorCopy 211, setW [(1023, r1023)] d.w, d.p, d.x⟩

/-- After `tensorCopy_211` (2039: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_211 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2040: add.s32 %r718, %r737, 46976
  let r1024 : BitVec 64 := (addi (d.w 1043) 46976)
  ⟨.tensorCopy 212, setW [(1024, r1024)] d.w, d.p, d.x⟩

/-- After `tensorCopy_212` (2041: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_212 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2042: add.s32 %r719, %r737, 47232
  let r1025 : BitVec 64 := (addi (d.w 1043) 47232)
  ⟨.tensorCopy 213, setW [(1025, r1025)] d.w, d.p, d.x⟩

/-- After `tensorCopy_213` (2043: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_213 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2044: add.s32 %r720, %r737, 47488
  let r1026 : BitVec 64 := (addi (d.w 1043) 47488)
  ⟨.tensorCopy 214, setW [(1026, r1026)] d.w, d.p, d.x⟩

/-- After `tensorCopy_214` (2045: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_214 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2046: add.s32 %r721, %r737, 47744
  let r1027 : BitVec 64 := (addi (d.w 1043) 47744)
  ⟨.tensorCopy 215, setW [(1027, r1027)] d.w, d.p, d.x⟩

/-- After `tensorCopy_215` (2047: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_215 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2048: add.s32 %r722, %r737, 48000
  let r1028 : BitVec 64 := (addi (d.w 1043) 48000)
  ⟨.tensorCopy 216, setW [(1028, r1028)] d.w, d.p, d.x⟩

/-- After `tensorCopy_216` (2049: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_216 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2050: add.s32 %r723, %r737, 48256
  let r1029 : BitVec 64 := (addi (d.w 1043) 48256)
  ⟨.tensorCopy 217, setW [(1029, r1029)] d.w, d.p, d.x⟩

/-- After `tensorCopy_217` (2051: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_217 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2052: add.s32 %r724, %r737, 48512
  let r1030 : BitVec 64 := (addi (d.w 1043) 48512)
  ⟨.tensorCopy 218, setW [(1030, r1030)] d.w, d.p, d.x⟩

/-- After `tensorCopy_218` (2053: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_218 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2054: add.s32 %r725, %r737, 48768
  let r1031 : BitVec 64 := (addi (d.w 1043) 48768)
  ⟨.tensorCopy 219, setW [(1031, r1031)] d.w, d.p, d.x⟩

/-- After `tensorCopy_219` (2055: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_219 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2056: add.s32 %r726, %r737, 49024
  let r1032 : BitVec 64 := (addi (d.w 1043) 49024)
  ⟨.tensorCopy 220, setW [(1032, r1032)] d.w, d.p, d.x⟩

/-- After `tensorCopy_220` (2057: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_220 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2058: add.s32 %r727, %r737, 49280
  let r1033 : BitVec 64 := (addi (d.w 1043) 49280)
  ⟨.tensorCopy 221, setW [(1033, r1033)] d.w, d.p, d.x⟩

/-- After `tensorCopy_221` (2059: `cp.async.bulk.tensor.2d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_221 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2060: add.s32 %r728, %r737, 49792
  let r1034 : BitVec 64 := (addi (d.w 1043) 49792)
  ⟨.tensorCopy 222, setW [(1034, r1034)] d.w, d.p, d.x⟩

/-- After `tensorCopy_222` (2061: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_222 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2062: add.s32 %r729, %r737, 50048
  let r1035 : BitVec 64 := (addi (d.w 1043) 50048)
  ⟨.tensorCopy 223, setW [(1035, r1035)] d.w, d.p, d.x⟩

/-- After `tensorCopy_223` (2063: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_223 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2064: add.s32 %r730, %r737, 50304
  let r1036 : BitVec 64 := (addi (d.w 1043) 50304)
  ⟨.tensorCopy 224, setW [(1036, r1036)] d.w, d.p, d.x⟩

/-- After `tensorCopy_224` (2065: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_224 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2066: add.s32 %r731, %r737, 50560
  let r1037 : BitVec 64 := (addi (d.w 1043) 50560)
  ⟨.tensorCopy 225, setW [(1037, r1037)] d.w, d.p, d.x⟩

/-- After `tensorCopy_225` (2067: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_225 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2068: add.s32 %r739, %r1799, 1
  let r1045 : BitVec 64 := (addi (d.w 2105) 1)
  -- 2069: setp.eq.b32 %p44, %r739, 3
  let p44 : Bool := (scmpi .eq .b r1045 3)
  -- 2070: selp.b32 %r1799, 0, %r739, %p44
  let r2105 : BitVec 64 := (sel p44 (i32 0) r1045)
  -- 2071: selp.b32 %r740, 1, 0, %p44
  let r1046 : BitVec 64 := (sel p44 (i32 1) (i32 0))
  -- 2072: xor.b32 %r1798, %r1798, %r740
  let r2104 : BitVec 64 := (xor32 (d.w 2104) r1046)
  -- 2073: not.pred %p45, %p87
  let p45 : Bool := (!(d.p 87))
  if p45 then
    -- 2076: shl.b32 %r747, %r1799, 3
    let r1053 : BitVec 64 := (shl r2105 3)
    -- 2077: mov.b32 %r748, shared_mem
    let r1054 : BitVec 64 := (sreg L.sharedBase)
    -- 2078: add.s32 %r749, %r748, %r747
    let r1055 : BitVec 64 := (add32 r1054 r1053)
    -- 2079: add.s32 %r741, %r749, 98328
    let r1047 : BitVec 64 := (addi r1055 98328)
    -- 2080: mov.b32 %r742, 10000000
    let r1048 : BitVec 64 := (i32 10000000)
    ⟨.mbarWait 4, setW [(2105, r2105), (2104, r2104), (1054, r1054), (1047, r1047), (1048, r1048)]
        d.w, d.p, d.x⟩
  else
    ⟨.trap 6, d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

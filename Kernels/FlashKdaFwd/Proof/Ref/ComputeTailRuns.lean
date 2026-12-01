-- SPDX-License-Identifier: Apache-2.0
module

public import Tactics.KernelRfl
public import Kernels.FlashKdaFwd.Spec
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
import Kernels.FlashKdaFwd.Proof.Cert.Paths5

/-! # ComputeTail scalar run conditions and values -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

/-! ## `r2573`: pcs 2573–2592 -/

@[expose]
def r2573_v2573 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2197, V 2017, V 1712])
@[expose]
def r2573_v2574 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2573 V])
@[expose]
def r2573_v2575 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2196, V 2017, V 1713])
@[expose]
def r2573_v2576 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2575 V])
@[expose]
def r2573_v2577 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2573_v2574 V, r2573_v2576 V])
@[expose]
def r2573_v2578 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2195, V 2018, V 1714])
@[expose]
def r2573_v2579 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2578 V])
@[expose]
def r2573_v2580 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2194, V 2018, V 1715])
@[expose]
def r2573_v2581 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2580 V])
@[expose]
def r2573_v2582 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2573_v2579 V, r2573_v2581 V])
@[expose]
def r2573_v2583 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2193, V 2017, V 1720])
@[expose]
def r2573_v2584 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2583 V])
@[expose]
def r2573_v2585 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2192, V 2017, V 1721])
@[expose]
def r2573_v2586 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2585 V])
@[expose]
def r2573_v2587 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2573_v2584 V, r2573_v2586 V])
@[expose]
def r2573_v2588 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2191, V 2018, V 1722])
@[expose]
def r2573_v2589 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2588 V])
@[expose]
def r2573_v2590 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2190, V 2018, V 1723])
@[expose]
def r2573_v2591 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2573_v2590 V])
@[expose]
def r2573_v2592 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2573_v2589 V, r2573_v2591 V])

/-- The facts at pc 2573. -/
@[expose]
def r2573_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1712, V 1712),
  (1713, V 1713),
  (1714, V 1714),
  (1715, V 1715),
  (1720, V 1720),
  (1721, V 1721),
  (1722, V 1722),
  (1723, V 1723),
  (2017, V 2017),
  (2018, V 2018),
  (2190, V 2190),
  (2191, V 2191),
  (2192, V 2192),
  (2193, V 2193),
  (2194, V 2194),
  (2195, V 2195),
  (2196, V 2196),
  (2197, V 2197)
]

/-- The facts at pc 2589. -/
@[expose]
def r2573_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1723, V 1723),
  (1733, r2573_v2577 V),
  (1734, r2573_v2582 V),
  (1735, r2573_v2587 V),
  (2018, V 2018),
  (2190, V 2190),
  (2191, r2573_v2588 V),
  (2192, r2573_v2585 V),
  (2193, r2573_v2583 V),
  (2194, r2573_v2580 V),
  (2195, r2573_v2578 V),
  (2196, r2573_v2575 V),
  (2197, r2573_v2573 V)
]

/-- The facts at pc 2593. -/
@[expose]
def r2573_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1733, r2573_v2577 V),
  (1734, r2573_v2582 V),
  (1735, r2573_v2587 V),
  (1736, r2573_v2592 V),
  (2190, r2573_v2590 V),
  (2191, r2573_v2588 V),
  (2192, r2573_v2585 V),
  (2193, r2573_v2583 V),
  (2194, r2573_v2580 V),
  (2195, r2573_v2578 V),
  (2196, r2573_v2575 V),
  (2197, r2573_v2573 V)
]

@[expose]
def r2573_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2197 [2197, 2017, 1712]) 2197 [2197, 2017,
      1712] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 178 [2197]) 178
      [2197] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2196 [2196, 2017, 1713]) 2196 [2196, 2017,
      1713] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 179 [2196]) 179
      [2196] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1733 [178, 179]) 1733 [178,
      179] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2195 [2195, 2018, 1714]) 2195 [2195, 2018,
      1714] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 180 [2195]) 180
      [2195] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2194 [2194, 2018, 1715]) 2194 [2194, 2018,
      1715] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 181 [2194]) 181
      [2194] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1734 [180, 181]) 1734 [180,
      181] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2193 [2193, 2017, 1720]) 2193 [2193, 2017,
      1720] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 182 [2193]) 182
      [2193] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2192 [2192, 2017, 1721]) 2192 [2192, 2017,
      1721] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 183 [2192]) 183
      [2192] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1735 [182, 183]) 1735 [182,
      183] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2191 [2191, 2018, 1722]) 2191 [2191, 2018,
      1722] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2573_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 184 [2191]) 184
      [2191] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2190 [2190, 2018, 1723]) 2190 [2190, 2018,
      1723] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 185 [2190]) 185
      [2190] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1736 [184, 185]) 1736 [184,
      185] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2573`: each piece's outcomes are no fault. -/
@[expose]
def r2573_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2573_facts0 V)) r2573_items0)
      ∧ (scalarCondition (scalarLookup (r2573_facts1 V)) r2573_items1)

/-! ## `r2594`: pcs 2594–2613 -/

@[expose]
def r2594_v2594 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2189, V 2017, V 1724])
@[expose]
def r2594_v2595 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2594 V])
@[expose]
def r2594_v2596 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2188, V 2017, V 1725])
@[expose]
def r2594_v2597 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2596 V])
@[expose]
def r2594_v2598 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2594_v2595 V, r2594_v2597 V])
@[expose]
def r2594_v2599 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2187, V 2018, V 1726])
@[expose]
def r2594_v2600 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2599 V])
@[expose]
def r2594_v2601 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2186, V 2018, V 1727])
@[expose]
def r2594_v2602 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2601 V])
@[expose]
def r2594_v2603 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2594_v2600 V, r2594_v2602 V])
@[expose]
def r2594_v2604 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2185, V 2017, V 1728])
@[expose]
def r2594_v2605 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2604 V])
@[expose]
def r2594_v2606 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2184, V 2017, V 1729])
@[expose]
def r2594_v2607 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2606 V])
@[expose]
def r2594_v2608 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2594_v2605 V, r2594_v2607 V])
@[expose]
def r2594_v2609 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2183, V 2018, V 1730])
@[expose]
def r2594_v2610 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2609 V])
@[expose]
def r2594_v2611 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2182, V 2018, V 1731])
@[expose]
def r2594_v2612 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2594_v2611 V])
@[expose]
def r2594_v2613 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2594_v2610 V, r2594_v2612 V])

/-- The facts at pc 2594. -/
@[expose]
def r2594_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1724, V 1724),
  (1725, V 1725),
  (1726, V 1726),
  (1727, V 1727),
  (1728, V 1728),
  (1729, V 1729),
  (1730, V 1730),
  (1731, V 1731),
  (2017, V 2017),
  (2018, V 2018),
  (2182, V 2182),
  (2183, V 2183),
  (2184, V 2184),
  (2185, V 2185),
  (2186, V 2186),
  (2187, V 2187),
  (2188, V 2188),
  (2189, V 2189)
]

/-- The facts at pc 2610. -/
@[expose]
def r2594_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1731, V 1731),
  (1738, r2594_v2598 V),
  (1739, r2594_v2603 V),
  (1740, r2594_v2608 V),
  (2018, V 2018),
  (2182, V 2182),
  (2183, r2594_v2609 V),
  (2184, r2594_v2606 V),
  (2185, r2594_v2604 V),
  (2186, r2594_v2601 V),
  (2187, r2594_v2599 V),
  (2188, r2594_v2596 V),
  (2189, r2594_v2594 V)
]

/-- The facts at pc 2614. -/
@[expose]
def r2594_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1738, r2594_v2598 V),
  (1739, r2594_v2603 V),
  (1740, r2594_v2608 V),
  (1741, r2594_v2613 V),
  (2182, r2594_v2611 V),
  (2183, r2594_v2609 V),
  (2184, r2594_v2606 V),
  (2185, r2594_v2604 V),
  (2186, r2594_v2601 V),
  (2187, r2594_v2599 V),
  (2188, r2594_v2596 V),
  (2189, r2594_v2594 V)
]

@[expose]
def r2594_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2189 [2189, 2017, 1724]) 2189 [2189, 2017,
      1724] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 186 [2189]) 186
      [2189] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2188 [2188, 2017, 1725]) 2188 [2188, 2017,
      1725] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 187 [2188]) 187
      [2188] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1738 [186, 187]) 1738 [186,
      187] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2187 [2187, 2018, 1726]) 2187 [2187, 2018,
      1726] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 188 [2187]) 188
      [2187] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2186 [2186, 2018, 1727]) 2186 [2186, 2018,
      1727] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 189 [2186]) 189
      [2186] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1739 [188, 189]) 1739 [188,
      189] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2185 [2185, 2017, 1728]) 2185 [2185, 2017,
      1728] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 190 [2185]) 190
      [2185] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2184 [2184, 2017, 1729]) 2184 [2184, 2017,
      1729] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 191 [2184]) 191
      [2184] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1740 [190, 191]) 1740 [190,
      191] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2183 [2183, 2018, 1730]) 2183 [2183, 2018,
      1730] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2594_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 192 [2183]) 192
      [2183] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2182 [2182, 2018, 1731]) 2182 [2182, 2018,
      1731] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 193 [2182]) 193
      [2182] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1741 [192, 193]) 1741 [192,
      193] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2594`: each piece's outcomes are no fault. -/
@[expose]
def r2594_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2594_facts0 V)) r2594_items0)
      ∧ (scalarCondition (scalarLookup (r2594_facts1 V)) r2594_items1)

/-! ## `r2623`: pcs 2623–2642 -/

@[expose]
def r2623_v2623 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2181, V 2019, V 1742])
@[expose]
def r2623_v2624 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2623 V])
@[expose]
def r2623_v2625 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2180, V 2019, V 1743])
@[expose]
def r2623_v2626 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2625 V])
@[expose]
def r2623_v2627 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2623_v2624 V, r2623_v2626 V])
@[expose]
def r2623_v2628 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2179, V 2020, V 1744])
@[expose]
def r2623_v2629 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2628 V])
@[expose]
def r2623_v2630 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2178, V 2020, V 1745])
@[expose]
def r2623_v2631 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2630 V])
@[expose]
def r2623_v2632 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2623_v2629 V, r2623_v2631 V])
@[expose]
def r2623_v2633 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2177, V 2019, V 1750])
@[expose]
def r2623_v2634 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2633 V])
@[expose]
def r2623_v2635 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2176, V 2019, V 1751])
@[expose]
def r2623_v2636 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2635 V])
@[expose]
def r2623_v2637 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2623_v2634 V, r2623_v2636 V])
@[expose]
def r2623_v2638 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2175, V 2020, V 1752])
@[expose]
def r2623_v2639 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2638 V])
@[expose]
def r2623_v2640 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2174, V 2020, V 1753])
@[expose]
def r2623_v2641 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2623_v2640 V])
@[expose]
def r2623_v2642 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2623_v2639 V, r2623_v2641 V])

/-- The facts at pc 2623. -/
@[expose]
def r2623_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1742, V 1742),
  (1743, V 1743),
  (1744, V 1744),
  (1745, V 1745),
  (1750, V 1750),
  (1751, V 1751),
  (1752, V 1752),
  (1753, V 1753),
  (2019, V 2019),
  (2020, V 2020),
  (2174, V 2174),
  (2175, V 2175),
  (2176, V 2176),
  (2177, V 2177),
  (2178, V 2178),
  (2179, V 2179),
  (2180, V 2180),
  (2181, V 2181)
]

/-- The facts at pc 2639. -/
@[expose]
def r2623_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1753, V 1753),
  (1763, r2623_v2627 V),
  (1764, r2623_v2632 V),
  (1765, r2623_v2637 V),
  (2020, V 2020),
  (2174, V 2174),
  (2175, r2623_v2638 V),
  (2176, r2623_v2635 V),
  (2177, r2623_v2633 V),
  (2178, r2623_v2630 V),
  (2179, r2623_v2628 V),
  (2180, r2623_v2625 V),
  (2181, r2623_v2623 V)
]

/-- The facts at pc 2643. -/
@[expose]
def r2623_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1763, r2623_v2627 V),
  (1764, r2623_v2632 V),
  (1765, r2623_v2637 V),
  (1766, r2623_v2642 V),
  (2174, r2623_v2640 V),
  (2175, r2623_v2638 V),
  (2176, r2623_v2635 V),
  (2177, r2623_v2633 V),
  (2178, r2623_v2630 V),
  (2179, r2623_v2628 V),
  (2180, r2623_v2625 V),
  (2181, r2623_v2623 V)
]

@[expose]
def r2623_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2181 [2181, 2019, 1742]) 2181 [2181, 2019,
      1742] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 194 [2181]) 194
      [2181] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2180 [2180, 2019, 1743]) 2180 [2180, 2019,
      1743] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 195 [2180]) 195
      [2180] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1763 [194, 195]) 1763 [194,
      195] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2179 [2179, 2020, 1744]) 2179 [2179, 2020,
      1744] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 196 [2179]) 196
      [2179] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2178 [2178, 2020, 1745]) 2178 [2178, 2020,
      1745] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 197 [2178]) 197
      [2178] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1764 [196, 197]) 1764 [196,
      197] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2177 [2177, 2019, 1750]) 2177 [2177, 2019,
      1750] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 198 [2177]) 198
      [2177] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2176 [2176, 2019, 1751]) 2176 [2176, 2019,
      1751] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 199 [2176]) 199
      [2176] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1765 [198, 199]) 1765 [198,
      199] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2175 [2175, 2020, 1752]) 2175 [2175, 2020,
      1752] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2623_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 200 [2175]) 200
      [2175] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2174 [2174, 2020, 1753]) 2174 [2174, 2020,
      1753] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 201 [2174]) 201
      [2174] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1766 [200, 201]) 1766 [200,
      201] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2623`: each piece's outcomes are no fault. -/
@[expose]
def r2623_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2623_facts0 V)) r2623_items0)
      ∧ (scalarCondition (scalarLookup (r2623_facts1 V)) r2623_items1)

/-! ## `r2644`: pcs 2644–2663 -/

@[expose]
def r2644_v2644 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2173, V 2019, V 1754])
@[expose]
def r2644_v2645 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2644 V])
@[expose]
def r2644_v2646 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2172, V 2019, V 1755])
@[expose]
def r2644_v2647 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2646 V])
@[expose]
def r2644_v2648 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2644_v2645 V, r2644_v2647 V])
@[expose]
def r2644_v2649 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2171, V 2020, V 1756])
@[expose]
def r2644_v2650 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2649 V])
@[expose]
def r2644_v2651 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2170, V 2020, V 1757])
@[expose]
def r2644_v2652 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2651 V])
@[expose]
def r2644_v2653 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2644_v2650 V, r2644_v2652 V])
@[expose]
def r2644_v2654 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2169, V 2019, V 1758])
@[expose]
def r2644_v2655 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2654 V])
@[expose]
def r2644_v2656 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2168, V 2019, V 1759])
@[expose]
def r2644_v2657 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2656 V])
@[expose]
def r2644_v2658 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2644_v2655 V, r2644_v2657 V])
@[expose]
def r2644_v2659 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2167, V 2020, V 1760])
@[expose]
def r2644_v2660 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2659 V])
@[expose]
def r2644_v2661 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2166, V 2020, V 1761])
@[expose]
def r2644_v2662 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2644_v2661 V])
@[expose]
def r2644_v2663 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2644_v2660 V, r2644_v2662 V])

/-- The facts at pc 2644. -/
@[expose]
def r2644_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1754, V 1754),
  (1755, V 1755),
  (1756, V 1756),
  (1757, V 1757),
  (1758, V 1758),
  (1759, V 1759),
  (1760, V 1760),
  (1761, V 1761),
  (2019, V 2019),
  (2020, V 2020),
  (2166, V 2166),
  (2167, V 2167),
  (2168, V 2168),
  (2169, V 2169),
  (2170, V 2170),
  (2171, V 2171),
  (2172, V 2172),
  (2173, V 2173)
]

/-- The facts at pc 2660. -/
@[expose]
def r2644_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1761, V 1761),
  (1768, r2644_v2648 V),
  (1769, r2644_v2653 V),
  (1770, r2644_v2658 V),
  (2020, V 2020),
  (2166, V 2166),
  (2167, r2644_v2659 V),
  (2168, r2644_v2656 V),
  (2169, r2644_v2654 V),
  (2170, r2644_v2651 V),
  (2171, r2644_v2649 V),
  (2172, r2644_v2646 V),
  (2173, r2644_v2644 V)
]

/-- The facts at pc 2664. -/
@[expose]
def r2644_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1768, r2644_v2648 V),
  (1769, r2644_v2653 V),
  (1770, r2644_v2658 V),
  (1771, r2644_v2663 V),
  (2166, r2644_v2661 V),
  (2167, r2644_v2659 V),
  (2168, r2644_v2656 V),
  (2169, r2644_v2654 V),
  (2170, r2644_v2651 V),
  (2171, r2644_v2649 V),
  (2172, r2644_v2646 V),
  (2173, r2644_v2644 V)
]

@[expose]
def r2644_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2173 [2173, 2019, 1754]) 2173 [2173, 2019,
      1754] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 202 [2173]) 202
      [2173] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2172 [2172, 2019, 1755]) 2172 [2172, 2019,
      1755] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 203 [2172]) 203
      [2172] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1768 [202, 203]) 1768 [202,
      203] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2171 [2171, 2020, 1756]) 2171 [2171, 2020,
      1756] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 204 [2171]) 204
      [2171] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2170 [2170, 2020, 1757]) 2170 [2170, 2020,
      1757] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 205 [2170]) 205
      [2170] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1769 [204, 205]) 1769 [204,
      205] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2169 [2169, 2019, 1758]) 2169 [2169, 2019,
      1758] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 206 [2169]) 206
      [2169] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2168 [2168, 2019, 1759]) 2168 [2168, 2019,
      1759] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 207 [2168]) 207
      [2168] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1770 [206, 207]) 1770 [206,
      207] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2167 [2167, 2020, 1760]) 2167 [2167, 2020,
      1760] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2644_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 208 [2167]) 208
      [2167] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2166 [2166, 2020, 1761]) 2166 [2166, 2020,
      1761] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 209 [2166]) 209
      [2166] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1771 [208, 209]) 1771 [208,
      209] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2644`: each piece's outcomes are no fault. -/
@[expose]
def r2644_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2644_facts0 V)) r2644_items0)
      ∧ (scalarCondition (scalarLookup (r2644_facts1 V)) r2644_items1)

/-! ## `r2673`: pcs 2673–2692 -/

@[expose]
def r2673_v2673 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2165, V 2021, V 1772])
@[expose]
def r2673_v2674 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2673 V])
@[expose]
def r2673_v2675 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2164, V 2021, V 1773])
@[expose]
def r2673_v2676 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2675 V])
@[expose]
def r2673_v2677 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2673_v2674 V, r2673_v2676 V])
@[expose]
def r2673_v2678 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2163, V 2022, V 1774])
@[expose]
def r2673_v2679 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2678 V])
@[expose]
def r2673_v2680 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2162, V 2022, V 1775])
@[expose]
def r2673_v2681 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2680 V])
@[expose]
def r2673_v2682 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2673_v2679 V, r2673_v2681 V])
@[expose]
def r2673_v2683 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2161, V 2021, V 1780])
@[expose]
def r2673_v2684 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2683 V])
@[expose]
def r2673_v2685 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2160, V 2021, V 1781])
@[expose]
def r2673_v2686 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2685 V])
@[expose]
def r2673_v2687 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2673_v2684 V, r2673_v2686 V])
@[expose]
def r2673_v2688 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2159, V 2022, V 1782])
@[expose]
def r2673_v2689 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2688 V])
@[expose]
def r2673_v2690 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2158, V 2022, V 1783])
@[expose]
def r2673_v2691 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2673_v2690 V])
@[expose]
def r2673_v2692 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2673_v2689 V, r2673_v2691 V])

/-- The facts at pc 2673. -/
@[expose]
def r2673_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1772, V 1772),
  (1773, V 1773),
  (1774, V 1774),
  (1775, V 1775),
  (1780, V 1780),
  (1781, V 1781),
  (1782, V 1782),
  (1783, V 1783),
  (2021, V 2021),
  (2022, V 2022),
  (2158, V 2158),
  (2159, V 2159),
  (2160, V 2160),
  (2161, V 2161),
  (2162, V 2162),
  (2163, V 2163),
  (2164, V 2164),
  (2165, V 2165)
]

/-- The facts at pc 2689. -/
@[expose]
def r2673_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1783, V 1783),
  (1793, r2673_v2677 V),
  (1794, r2673_v2682 V),
  (1795, r2673_v2687 V),
  (2022, V 2022),
  (2158, V 2158),
  (2159, r2673_v2688 V),
  (2160, r2673_v2685 V),
  (2161, r2673_v2683 V),
  (2162, r2673_v2680 V),
  (2163, r2673_v2678 V),
  (2164, r2673_v2675 V),
  (2165, r2673_v2673 V)
]

/-- The facts at pc 2693. -/
@[expose]
def r2673_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1793, r2673_v2677 V),
  (1794, r2673_v2682 V),
  (1795, r2673_v2687 V),
  (1796, r2673_v2692 V),
  (2158, r2673_v2690 V),
  (2159, r2673_v2688 V),
  (2160, r2673_v2685 V),
  (2161, r2673_v2683 V),
  (2162, r2673_v2680 V),
  (2163, r2673_v2678 V),
  (2164, r2673_v2675 V),
  (2165, r2673_v2673 V)
]

@[expose]
def r2673_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2165 [2165, 2021, 1772]) 2165 [2165, 2021,
      1772] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 210 [2165]) 210
      [2165] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2164 [2164, 2021, 1773]) 2164 [2164, 2021,
      1773] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 211 [2164]) 211
      [2164] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1793 [210, 211]) 1793 [210,
      211] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2163 [2163, 2022, 1774]) 2163 [2163, 2022,
      1774] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 212 [2163]) 212
      [2163] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2162 [2162, 2022, 1775]) 2162 [2162, 2022,
      1775] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 213 [2162]) 213
      [2162] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1794 [212, 213]) 1794 [212,
      213] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2161 [2161, 2021, 1780]) 2161 [2161, 2021,
      1780] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 214 [2161]) 214
      [2161] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2160 [2160, 2021, 1781]) 2160 [2160, 2021,
      1781] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 215 [2160]) 215
      [2160] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1795 [214, 215]) 1795 [214,
      215] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2159 [2159, 2022, 1782]) 2159 [2159, 2022,
      1782] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2673_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 216 [2159]) 216
      [2159] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2158 [2158, 2022, 1783]) 2158 [2158, 2022,
      1783] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 217 [2158]) 217
      [2158] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1796 [216, 217]) 1796 [216,
      217] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2673`: each piece's outcomes are no fault. -/
@[expose]
def r2673_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2673_facts0 V)) r2673_items0)
      ∧ (scalarCondition (scalarLookup (r2673_facts1 V)) r2673_items1)

/-! ## `r2694`: pcs 2694–2713 -/

@[expose]
def r2694_v2694 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2157, V 2021, V 1784])
@[expose]
def r2694_v2695 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2694 V])
@[expose]
def r2694_v2696 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2156, V 2021, V 1785])
@[expose]
def r2694_v2697 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2696 V])
@[expose]
def r2694_v2698 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2694_v2695 V, r2694_v2697 V])
@[expose]
def r2694_v2699 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2155, V 2022, V 1786])
@[expose]
def r2694_v2700 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2699 V])
@[expose]
def r2694_v2701 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2154, V 2022, V 1787])
@[expose]
def r2694_v2702 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2701 V])
@[expose]
def r2694_v2703 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2694_v2700 V, r2694_v2702 V])
@[expose]
def r2694_v2704 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2153, V 2021, V 1788])
@[expose]
def r2694_v2705 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2704 V])
@[expose]
def r2694_v2706 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2152, V 2021, V 1789])
@[expose]
def r2694_v2707 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2706 V])
@[expose]
def r2694_v2708 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2694_v2705 V, r2694_v2707 V])
@[expose]
def r2694_v2709 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2151, V 2022, V 1790])
@[expose]
def r2694_v2710 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2709 V])
@[expose]
def r2694_v2711 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2150, V 2022, V 1791])
@[expose]
def r2694_v2712 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2694_v2711 V])
@[expose]
def r2694_v2713 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2694_v2710 V, r2694_v2712 V])

/-- The facts at pc 2694. -/
@[expose]
def r2694_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1784, V 1784),
  (1785, V 1785),
  (1786, V 1786),
  (1787, V 1787),
  (1788, V 1788),
  (1789, V 1789),
  (1790, V 1790),
  (1791, V 1791),
  (2021, V 2021),
  (2022, V 2022),
  (2150, V 2150),
  (2151, V 2151),
  (2152, V 2152),
  (2153, V 2153),
  (2154, V 2154),
  (2155, V 2155),
  (2156, V 2156),
  (2157, V 2157)
]

/-- The facts at pc 2710. -/
@[expose]
def r2694_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1791, V 1791),
  (1798, r2694_v2698 V),
  (1799, r2694_v2703 V),
  (1800, r2694_v2708 V),
  (2022, V 2022),
  (2150, V 2150),
  (2151, r2694_v2709 V),
  (2152, r2694_v2706 V),
  (2153, r2694_v2704 V),
  (2154, r2694_v2701 V),
  (2155, r2694_v2699 V),
  (2156, r2694_v2696 V),
  (2157, r2694_v2694 V)
]

/-- The facts at pc 2714. -/
@[expose]
def r2694_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1798, r2694_v2698 V),
  (1799, r2694_v2703 V),
  (1800, r2694_v2708 V),
  (1801, r2694_v2713 V),
  (2150, r2694_v2711 V),
  (2151, r2694_v2709 V),
  (2152, r2694_v2706 V),
  (2153, r2694_v2704 V),
  (2154, r2694_v2701 V),
  (2155, r2694_v2699 V),
  (2156, r2694_v2696 V),
  (2157, r2694_v2694 V)
]

@[expose]
def r2694_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2157 [2157, 2021, 1784]) 2157 [2157, 2021,
      1784] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 218 [2157]) 218
      [2157] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2156 [2156, 2021, 1785]) 2156 [2156, 2021,
      1785] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 219 [2156]) 219
      [2156] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1798 [218, 219]) 1798 [218,
      219] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2155 [2155, 2022, 1786]) 2155 [2155, 2022,
      1786] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 220 [2155]) 220
      [2155] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2154 [2154, 2022, 1787]) 2154 [2154, 2022,
      1787] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 221 [2154]) 221
      [2154] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1799 [220, 221]) 1799 [220,
      221] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2153 [2153, 2021, 1788]) 2153 [2153, 2021,
      1788] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 222 [2153]) 222
      [2153] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2152 [2152, 2021, 1789]) 2152 [2152, 2021,
      1789] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 223 [2152]) 223
      [2152] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1800 [222, 223]) 1800 [222,
      223] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2151 [2151, 2022, 1790]) 2151 [2151, 2022,
      1790] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2694_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 224 [2151]) 224
      [2151] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2150 [2150, 2022, 1791]) 2150 [2150, 2022,
      1791] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 225 [2150]) 225
      [2150] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1801 [224, 225]) 1801 [224,
      225] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2694`: each piece's outcomes are no fault. -/
@[expose]
def r2694_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2694_facts0 V)) r2694_items0)
      ∧ (scalarCondition (scalarLookup (r2694_facts1 V)) r2694_items1)


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

/-! ## `r2723`: pcs 2723–2742 -/

@[expose]
def r2723_v2723 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2149, V 2023, V 1802])
@[expose]
def r2723_v2724 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2723 V])
@[expose]
def r2723_v2725 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2148, V 2023, V 1803])
@[expose]
def r2723_v2726 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2725 V])
@[expose]
def r2723_v2727 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2723_v2724 V, r2723_v2726 V])
@[expose]
def r2723_v2728 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2147, V 2024, V 1804])
@[expose]
def r2723_v2729 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2728 V])
@[expose]
def r2723_v2730 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2146, V 2024, V 1805])
@[expose]
def r2723_v2731 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2730 V])
@[expose]
def r2723_v2732 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2723_v2729 V, r2723_v2731 V])
@[expose]
def r2723_v2733 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2145, V 2023, V 1810])
@[expose]
def r2723_v2734 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2733 V])
@[expose]
def r2723_v2735 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2144, V 2023, V 1811])
@[expose]
def r2723_v2736 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2735 V])
@[expose]
def r2723_v2737 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2723_v2734 V, r2723_v2736 V])
@[expose]
def r2723_v2738 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2143, V 2024, V 1812])
@[expose]
def r2723_v2739 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2738 V])
@[expose]
def r2723_v2740 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2142, V 2024, V 1813])
@[expose]
def r2723_v2741 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2723_v2740 V])
@[expose]
def r2723_v2742 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2723_v2739 V, r2723_v2741 V])

/-- The facts at pc 2723. -/
@[expose]
def r2723_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1802, V 1802),
  (1803, V 1803),
  (1804, V 1804),
  (1805, V 1805),
  (1810, V 1810),
  (1811, V 1811),
  (1812, V 1812),
  (1813, V 1813),
  (2023, V 2023),
  (2024, V 2024),
  (2142, V 2142),
  (2143, V 2143),
  (2144, V 2144),
  (2145, V 2145),
  (2146, V 2146),
  (2147, V 2147),
  (2148, V 2148),
  (2149, V 2149)
]

/-- The facts at pc 2739. -/
@[expose]
def r2723_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1813, V 1813),
  (1823, r2723_v2727 V),
  (1824, r2723_v2732 V),
  (1825, r2723_v2737 V),
  (2024, V 2024),
  (2142, V 2142),
  (2143, r2723_v2738 V),
  (2144, r2723_v2735 V),
  (2145, r2723_v2733 V),
  (2146, r2723_v2730 V),
  (2147, r2723_v2728 V),
  (2148, r2723_v2725 V),
  (2149, r2723_v2723 V)
]

/-- The facts at pc 2743. -/
@[expose]
def r2723_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1823, r2723_v2727 V),
  (1824, r2723_v2732 V),
  (1825, r2723_v2737 V),
  (1826, r2723_v2742 V),
  (2142, r2723_v2740 V),
  (2143, r2723_v2738 V),
  (2144, r2723_v2735 V),
  (2145, r2723_v2733 V),
  (2146, r2723_v2730 V),
  (2147, r2723_v2728 V),
  (2148, r2723_v2725 V),
  (2149, r2723_v2723 V)
]

@[expose]
def r2723_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2149 [2149, 2023, 1802]) 2149 [2149, 2023,
      1802] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 226 [2149]) 226
      [2149] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2148 [2148, 2023, 1803]) 2148 [2148, 2023,
      1803] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 227 [2148]) 227
      [2148] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1823 [226, 227]) 1823 [226,
      227] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2147 [2147, 2024, 1804]) 2147 [2147, 2024,
      1804] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 228 [2147]) 228
      [2147] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2146 [2146, 2024, 1805]) 2146 [2146, 2024,
      1805] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 229 [2146]) 229
      [2146] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1824 [228, 229]) 1824 [228,
      229] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2145 [2145, 2023, 1810]) 2145 [2145, 2023,
      1810] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 230 [2145]) 230
      [2145] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2144 [2144, 2023, 1811]) 2144 [2144, 2023,
      1811] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 231 [2144]) 231
      [2144] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1825 [230, 231]) 1825 [230,
      231] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2143 [2143, 2024, 1812]) 2143 [2143, 2024,
      1812] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2723_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 232 [2143]) 232
      [2143] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2142 [2142, 2024, 1813]) 2142 [2142, 2024,
      1813] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 233 [2142]) 233
      [2142] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1826 [232, 233]) 1826 [232,
      233] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2723`: each piece's outcomes are no fault. -/
@[expose]
def r2723_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2723_facts0 V)) r2723_items0)
      ∧ (scalarCondition (scalarLookup (r2723_facts1 V)) r2723_items1)

/-! ## `r2744`: pcs 2744–2763 -/

@[expose]
def r2744_v2744 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2141, V 2023, V 1814])
@[expose]
def r2744_v2745 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2744 V])
@[expose]
def r2744_v2746 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2140, V 2023, V 1815])
@[expose]
def r2744_v2747 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2746 V])
@[expose]
def r2744_v2748 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2744_v2745 V, r2744_v2747 V])
@[expose]
def r2744_v2749 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2139, V 2024, V 1816])
@[expose]
def r2744_v2750 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2749 V])
@[expose]
def r2744_v2751 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2138, V 2024, V 1817])
@[expose]
def r2744_v2752 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2751 V])
@[expose]
def r2744_v2753 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2744_v2750 V, r2744_v2752 V])
@[expose]
def r2744_v2754 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2137, V 2023, V 1818])
@[expose]
def r2744_v2755 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2754 V])
@[expose]
def r2744_v2756 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2136, V 2023, V 1819])
@[expose]
def r2744_v2757 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2756 V])
@[expose]
def r2744_v2758 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2744_v2755 V, r2744_v2757 V])
@[expose]
def r2744_v2759 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2135, V 2024, V 1820])
@[expose]
def r2744_v2760 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2759 V])
@[expose]
def r2744_v2761 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2134, V 2024, V 1821])
@[expose]
def r2744_v2762 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2744_v2761 V])
@[expose]
def r2744_v2763 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2744_v2760 V, r2744_v2762 V])

/-- The facts at pc 2744. -/
@[expose]
def r2744_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1814, V 1814),
  (1815, V 1815),
  (1816, V 1816),
  (1817, V 1817),
  (1818, V 1818),
  (1819, V 1819),
  (1820, V 1820),
  (1821, V 1821),
  (2023, V 2023),
  (2024, V 2024),
  (2134, V 2134),
  (2135, V 2135),
  (2136, V 2136),
  (2137, V 2137),
  (2138, V 2138),
  (2139, V 2139),
  (2140, V 2140),
  (2141, V 2141)
]

/-- The facts at pc 2760. -/
@[expose]
def r2744_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1821, V 1821),
  (1828, r2744_v2748 V),
  (1829, r2744_v2753 V),
  (1830, r2744_v2758 V),
  (2024, V 2024),
  (2134, V 2134),
  (2135, r2744_v2759 V),
  (2136, r2744_v2756 V),
  (2137, r2744_v2754 V),
  (2138, r2744_v2751 V),
  (2139, r2744_v2749 V),
  (2140, r2744_v2746 V),
  (2141, r2744_v2744 V)
]

/-- The facts at pc 2764. -/
@[expose]
def r2744_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1828, r2744_v2748 V),
  (1829, r2744_v2753 V),
  (1830, r2744_v2758 V),
  (1831, r2744_v2763 V),
  (2134, r2744_v2761 V),
  (2135, r2744_v2759 V),
  (2136, r2744_v2756 V),
  (2137, r2744_v2754 V),
  (2138, r2744_v2751 V),
  (2139, r2744_v2749 V),
  (2140, r2744_v2746 V),
  (2141, r2744_v2744 V)
]

@[expose]
def r2744_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2141 [2141, 2023, 1814]) 2141 [2141, 2023,
      1814] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 234 [2141]) 234
      [2141] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2140 [2140, 2023, 1815]) 2140 [2140, 2023,
      1815] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 235 [2140]) 235
      [2140] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1828 [234, 235]) 1828 [234,
      235] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2139 [2139, 2024, 1816]) 2139 [2139, 2024,
      1816] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 236 [2139]) 236
      [2139] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2138 [2138, 2024, 1817]) 2138 [2138, 2024,
      1817] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 237 [2138]) 237
      [2138] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1829 [236, 237]) 1829 [236,
      237] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2137 [2137, 2023, 1818]) 2137 [2137, 2023,
      1818] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 238 [2137]) 238
      [2137] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2136 [2136, 2023, 1819]) 2136 [2136, 2023,
      1819] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 239 [2136]) 239
      [2136] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1830 [238, 239]) 1830 [238,
      239] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2135 [2135, 2024, 1820]) 2135 [2135, 2024,
      1820] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2744_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 240 [2135]) 240
      [2135] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2134 [2134, 2024, 1821]) 2134 [2134, 2024,
      1821] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 241 [2134]) 241
      [2134] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1831 [240, 241]) 1831 [240,
      241] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2744`: each piece's outcomes are no fault. -/
@[expose]
def r2744_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2744_facts0 V)) r2744_items0)
      ∧ (scalarCondition (scalarLookup (r2744_facts1 V)) r2744_items1)

/-! ## `r2773`: pcs 2773–2792 -/

@[expose]
def r2773_v2773 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2133, V 2025, V 1832])
@[expose]
def r2773_v2774 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2773 V])
@[expose]
def r2773_v2775 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2132, V 2025, V 1833])
@[expose]
def r2773_v2776 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2775 V])
@[expose]
def r2773_v2777 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2773_v2774 V, r2773_v2776 V])
@[expose]
def r2773_v2778 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2131, V 2026, V 1834])
@[expose]
def r2773_v2779 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2778 V])
@[expose]
def r2773_v2780 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2130, V 2026, V 1835])
@[expose]
def r2773_v2781 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2780 V])
@[expose]
def r2773_v2782 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2773_v2779 V, r2773_v2781 V])
@[expose]
def r2773_v2783 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2129, V 2025, V 1840])
@[expose]
def r2773_v2784 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2783 V])
@[expose]
def r2773_v2785 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2128, V 2025, V 1841])
@[expose]
def r2773_v2786 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2785 V])
@[expose]
def r2773_v2787 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2773_v2784 V, r2773_v2786 V])
@[expose]
def r2773_v2788 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2127, V 2026, V 1842])
@[expose]
def r2773_v2789 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2788 V])
@[expose]
def r2773_v2790 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2126, V 2026, V 1843])
@[expose]
def r2773_v2791 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2773_v2790 V])
@[expose]
def r2773_v2792 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2773_v2789 V, r2773_v2791 V])

/-- The facts at pc 2773. -/
@[expose]
def r2773_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1832, V 1832),
  (1833, V 1833),
  (1834, V 1834),
  (1835, V 1835),
  (1840, V 1840),
  (1841, V 1841),
  (1842, V 1842),
  (1843, V 1843),
  (2025, V 2025),
  (2026, V 2026),
  (2126, V 2126),
  (2127, V 2127),
  (2128, V 2128),
  (2129, V 2129),
  (2130, V 2130),
  (2131, V 2131),
  (2132, V 2132),
  (2133, V 2133)
]

/-- The facts at pc 2789. -/
@[expose]
def r2773_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1843, V 1843),
  (1853, r2773_v2777 V),
  (1854, r2773_v2782 V),
  (1855, r2773_v2787 V),
  (2026, V 2026),
  (2126, V 2126),
  (2127, r2773_v2788 V),
  (2128, r2773_v2785 V),
  (2129, r2773_v2783 V),
  (2130, r2773_v2780 V),
  (2131, r2773_v2778 V),
  (2132, r2773_v2775 V),
  (2133, r2773_v2773 V)
]

/-- The facts at pc 2793. -/
@[expose]
def r2773_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1853, r2773_v2777 V),
  (1854, r2773_v2782 V),
  (1855, r2773_v2787 V),
  (1856, r2773_v2792 V),
  (2126, r2773_v2790 V),
  (2127, r2773_v2788 V),
  (2128, r2773_v2785 V),
  (2129, r2773_v2783 V),
  (2130, r2773_v2780 V),
  (2131, r2773_v2778 V),
  (2132, r2773_v2775 V),
  (2133, r2773_v2773 V)
]

@[expose]
def r2773_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2133 [2133, 2025, 1832]) 2133 [2133, 2025,
      1832] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 242 [2133]) 242
      [2133] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2132 [2132, 2025, 1833]) 2132 [2132, 2025,
      1833] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 243 [2132]) 243
      [2132] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1853 [242, 243]) 1853 [242,
      243] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2131 [2131, 2026, 1834]) 2131 [2131, 2026,
      1834] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 244 [2131]) 244
      [2131] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2130 [2130, 2026, 1835]) 2130 [2130, 2026,
      1835] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 245 [2130]) 245
      [2130] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1854 [244, 245]) 1854 [244,
      245] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2129 [2129, 2025, 1840]) 2129 [2129, 2025,
      1840] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 246 [2129]) 246
      [2129] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2128 [2128, 2025, 1841]) 2128 [2128, 2025,
      1841] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 247 [2128]) 247
      [2128] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1855 [246, 247]) 1855 [246,
      247] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2127 [2127, 2026, 1842]) 2127 [2127, 2026,
      1842] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2773_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 248 [2127]) 248
      [2127] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2126 [2126, 2026, 1843]) 2126 [2126, 2026,
      1843] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 249 [2126]) 249
      [2126] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1856 [248, 249]) 1856 [248,
      249] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2773`: each piece's outcomes are no fault. -/
@[expose]
def r2773_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2773_facts0 V)) r2773_items0)
      ∧ (scalarCondition (scalarLookup (r2773_facts1 V)) r2773_items1)

/-! ## `r2794`: pcs 2794–2813 -/

@[expose]
def r2794_v2794 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2125, V 2025, V 1844])
@[expose]
def r2794_v2795 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2794 V])
@[expose]
def r2794_v2796 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2124, V 2025, V 1845])
@[expose]
def r2794_v2797 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2796 V])
@[expose]
def r2794_v2798 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2794_v2795 V, r2794_v2797 V])
@[expose]
def r2794_v2799 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2123, V 2026, V 1846])
@[expose]
def r2794_v2800 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2799 V])
@[expose]
def r2794_v2801 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2122, V 2026, V 1847])
@[expose]
def r2794_v2802 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2801 V])
@[expose]
def r2794_v2803 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2794_v2800 V, r2794_v2802 V])
@[expose]
def r2794_v2804 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2121, V 2025, V 1848])
@[expose]
def r2794_v2805 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2804 V])
@[expose]
def r2794_v2806 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2120, V 2025, V 1849])
@[expose]
def r2794_v2807 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2806 V])
@[expose]
def r2794_v2808 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2794_v2805 V, r2794_v2807 V])
@[expose]
def r2794_v2809 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2119, V 2026, V 1850])
@[expose]
def r2794_v2810 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2809 V])
@[expose]
def r2794_v2811 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2118, V 2026, V 1851])
@[expose]
def r2794_v2812 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2794_v2811 V])
@[expose]
def r2794_v2813 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2794_v2810 V, r2794_v2812 V])

/-- The facts at pc 2794. -/
@[expose]
def r2794_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1844, V 1844),
  (1845, V 1845),
  (1846, V 1846),
  (1847, V 1847),
  (1848, V 1848),
  (1849, V 1849),
  (1850, V 1850),
  (1851, V 1851),
  (2025, V 2025),
  (2026, V 2026),
  (2118, V 2118),
  (2119, V 2119),
  (2120, V 2120),
  (2121, V 2121),
  (2122, V 2122),
  (2123, V 2123),
  (2124, V 2124),
  (2125, V 2125)
]

/-- The facts at pc 2810. -/
@[expose]
def r2794_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1851, V 1851),
  (1858, r2794_v2798 V),
  (1859, r2794_v2803 V),
  (1860, r2794_v2808 V),
  (2026, V 2026),
  (2118, V 2118),
  (2119, r2794_v2809 V),
  (2120, r2794_v2806 V),
  (2121, r2794_v2804 V),
  (2122, r2794_v2801 V),
  (2123, r2794_v2799 V),
  (2124, r2794_v2796 V),
  (2125, r2794_v2794 V)
]

/-- The facts at pc 2814. -/
@[expose]
def r2794_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1858, r2794_v2798 V),
  (1859, r2794_v2803 V),
  (1860, r2794_v2808 V),
  (1861, r2794_v2813 V),
  (2118, r2794_v2811 V),
  (2119, r2794_v2809 V),
  (2120, r2794_v2806 V),
  (2121, r2794_v2804 V),
  (2122, r2794_v2801 V),
  (2123, r2794_v2799 V),
  (2124, r2794_v2796 V),
  (2125, r2794_v2794 V)
]

@[expose]
def r2794_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2125 [2125, 2025, 1844]) 2125 [2125, 2025,
      1844] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 250 [2125]) 250
      [2125] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2124 [2124, 2025, 1845]) 2124 [2124, 2025,
      1845] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 251 [2124]) 251
      [2124] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1858 [250, 251]) 1858 [250,
      251] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2123 [2123, 2026, 1846]) 2123 [2123, 2026,
      1846] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 252 [2123]) 252
      [2123] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2122 [2122, 2026, 1847]) 2122 [2122, 2026,
      1847] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 253 [2122]) 253
      [2122] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1859 [252, 253]) 1859 [252,
      253] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2121 [2121, 2025, 1848]) 2121 [2121, 2025,
      1848] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 254 [2121]) 254
      [2121] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2120 [2120, 2025, 1849]) 2120 [2120, 2025,
      1849] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 255 [2120]) 255
      [2120] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1860 [254, 255]) 1860 [254,
      255] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2119 [2119, 2026, 1850]) 2119 [2119, 2026,
      1850] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2794_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 256 [2119]) 256
      [2119] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2118 [2118, 2026, 1851]) 2118 [2118, 2026,
      1851] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 257 [2118]) 257
      [2118] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1861 [256, 257]) 1861 [256,
      257] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2794`: each piece's outcomes are no fault. -/
@[expose]
def r2794_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2794_facts0 V)) r2794_items0)
      ∧ (scalarCondition (scalarLookup (r2794_facts1 V)) r2794_items1)

/-! ## `r2823`: pcs 2823–2842 -/

@[expose]
def r2823_v2823 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2214, V 2027, V 1862])
@[expose]
def r2823_v2824 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2823 V])
@[expose]
def r2823_v2825 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2215, V 2027, V 1863])
@[expose]
def r2823_v2826 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2825 V])
@[expose]
def r2823_v2827 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2823_v2824 V, r2823_v2826 V])
@[expose]
def r2823_v2828 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2216, V 2028, V 1864])
@[expose]
def r2823_v2829 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2828 V])
@[expose]
def r2823_v2830 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2217, V 2028, V 1865])
@[expose]
def r2823_v2831 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2830 V])
@[expose]
def r2823_v2832 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2823_v2829 V, r2823_v2831 V])
@[expose]
def r2823_v2833 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2218, V 2027, V 1870])
@[expose]
def r2823_v2834 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2833 V])
@[expose]
def r2823_v2835 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2219, V 2027, V 1871])
@[expose]
def r2823_v2836 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2835 V])
@[expose]
def r2823_v2837 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2823_v2834 V, r2823_v2836 V])
@[expose]
def r2823_v2838 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2220, V 2028, V 1872])
@[expose]
def r2823_v2839 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2838 V])
@[expose]
def r2823_v2840 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2221, V 2028, V 1873])
@[expose]
def r2823_v2841 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2823_v2840 V])
@[expose]
def r2823_v2842 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2823_v2839 V, r2823_v2841 V])

/-- The facts at pc 2823. -/
@[expose]
def r2823_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1862, V 1862),
  (1863, V 1863),
  (1864, V 1864),
  (1865, V 1865),
  (1870, V 1870),
  (1871, V 1871),
  (1872, V 1872),
  (1873, V 1873),
  (2027, V 2027),
  (2028, V 2028),
  (2214, V 2214),
  (2215, V 2215),
  (2216, V 2216),
  (2217, V 2217),
  (2218, V 2218),
  (2219, V 2219),
  (2220, V 2220),
  (2221, V 2221)
]

/-- The facts at pc 2839. -/
@[expose]
def r2823_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1873, V 1873),
  (1883, r2823_v2827 V),
  (1884, r2823_v2832 V),
  (1885, r2823_v2837 V),
  (2028, V 2028),
  (2214, r2823_v2823 V),
  (2215, r2823_v2825 V),
  (2216, r2823_v2828 V),
  (2217, r2823_v2830 V),
  (2218, r2823_v2833 V),
  (2219, r2823_v2835 V),
  (2220, r2823_v2838 V),
  (2221, V 2221)
]

/-- The facts at pc 2843. -/
@[expose]
def r2823_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1883, r2823_v2827 V),
  (1884, r2823_v2832 V),
  (1885, r2823_v2837 V),
  (1886, r2823_v2842 V),
  (2214, r2823_v2823 V),
  (2215, r2823_v2825 V),
  (2216, r2823_v2828 V),
  (2217, r2823_v2830 V),
  (2218, r2823_v2833 V),
  (2219, r2823_v2835 V),
  (2220, r2823_v2838 V),
  (2221, r2823_v2840 V)
]

@[expose]
def r2823_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2214 [2214, 2027, 1862]) 2214 [2214, 2027,
      1862] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 258 [2214]) 258
      [2214] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2215 [2215, 2027, 1863]) 2215 [2215, 2027,
      1863] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 259 [2215]) 259
      [2215] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1883 [258, 259]) 1883 [258,
      259] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2216 [2216, 2028, 1864]) 2216 [2216, 2028,
      1864] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 260 [2216]) 260
      [2216] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2217 [2217, 2028, 1865]) 2217 [2217, 2028,
      1865] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 261 [2217]) 261
      [2217] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1884 [260, 261]) 1884 [260,
      261] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2218 [2218, 2027, 1870]) 2218 [2218, 2027,
      1870] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 262 [2218]) 262
      [2218] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2219 [2219, 2027, 1871]) 2219 [2219, 2027,
      1871] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 263 [2219]) 263
      [2219] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1885 [262, 263]) 1885 [262,
      263] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2220 [2220, 2028, 1872]) 2220 [2220, 2028,
      1872] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2823_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 264 [2220]) 264
      [2220] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2221 [2221, 2028, 1873]) 2221 [2221, 2028,
      1873] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 265 [2221]) 265
      [2221] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1886 [264, 265]) 1886 [264,
      265] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2823`: each piece's outcomes are no fault. -/
@[expose]
def r2823_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2823_facts0 V)) r2823_items0)
      ∧ (scalarCondition (scalarLookup (r2823_facts1 V)) r2823_items1)

/-! ## `r2844`: pcs 2844–2863 -/

@[expose]
def r2844_v2844 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2222, V 2027, V 1874])
@[expose]
def r2844_v2845 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2844 V])
@[expose]
def r2844_v2846 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2223, V 2027, V 1875])
@[expose]
def r2844_v2847 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2846 V])
@[expose]
def r2844_v2848 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2844_v2845 V, r2844_v2847 V])
@[expose]
def r2844_v2849 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2224, V 2028, V 1876])
@[expose]
def r2844_v2850 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2849 V])
@[expose]
def r2844_v2851 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2225, V 2028, V 1877])
@[expose]
def r2844_v2852 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2851 V])
@[expose]
def r2844_v2853 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2844_v2850 V, r2844_v2852 V])
@[expose]
def r2844_v2854 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2226, V 2027, V 1878])
@[expose]
def r2844_v2855 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2854 V])
@[expose]
def r2844_v2856 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2227, V 2027, V 1879])
@[expose]
def r2844_v2857 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2856 V])
@[expose]
def r2844_v2858 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2844_v2855 V, r2844_v2857 V])
@[expose]
def r2844_v2859 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2228, V 2028, V 1880])
@[expose]
def r2844_v2860 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2859 V])
@[expose]
def r2844_v2861 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2229, V 2028, V 1881])
@[expose]
def r2844_v2862 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2844_v2861 V])
@[expose]
def r2844_v2863 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2844_v2860 V, r2844_v2862 V])

/-- The facts at pc 2844. -/
@[expose]
def r2844_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1874, V 1874),
  (1875, V 1875),
  (1876, V 1876),
  (1877, V 1877),
  (1878, V 1878),
  (1879, V 1879),
  (1880, V 1880),
  (1881, V 1881),
  (2027, V 2027),
  (2028, V 2028),
  (2222, V 2222),
  (2223, V 2223),
  (2224, V 2224),
  (2225, V 2225),
  (2226, V 2226),
  (2227, V 2227),
  (2228, V 2228),
  (2229, V 2229)
]

/-- The facts at pc 2860. -/
@[expose]
def r2844_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1881, V 1881),
  (1888, r2844_v2848 V),
  (1889, r2844_v2853 V),
  (1890, r2844_v2858 V),
  (2028, V 2028),
  (2222, r2844_v2844 V),
  (2223, r2844_v2846 V),
  (2224, r2844_v2849 V),
  (2225, r2844_v2851 V),
  (2226, r2844_v2854 V),
  (2227, r2844_v2856 V),
  (2228, r2844_v2859 V),
  (2229, V 2229)
]

/-- The facts at pc 2864. -/
@[expose]
def r2844_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1888, r2844_v2848 V),
  (1889, r2844_v2853 V),
  (1890, r2844_v2858 V),
  (1891, r2844_v2863 V),
  (2222, r2844_v2844 V),
  (2223, r2844_v2846 V),
  (2224, r2844_v2849 V),
  (2225, r2844_v2851 V),
  (2226, r2844_v2854 V),
  (2227, r2844_v2856 V),
  (2228, r2844_v2859 V),
  (2229, r2844_v2861 V)
]

@[expose]
def r2844_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2222 [2222, 2027, 1874]) 2222 [2222, 2027,
      1874] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 266 [2222]) 266
      [2222] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2223 [2223, 2027, 1875]) 2223 [2223, 2027,
      1875] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 267 [2223]) 267
      [2223] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1888 [266, 267]) 1888 [266,
      267] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2224 [2224, 2028, 1876]) 2224 [2224, 2028,
      1876] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 268 [2224]) 268
      [2224] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2225 [2225, 2028, 1877]) 2225 [2225, 2028,
      1877] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 269 [2225]) 269
      [2225] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1889 [268, 269]) 1889 [268,
      269] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2226 [2226, 2027, 1878]) 2226 [2226, 2027,
      1878] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 270 [2226]) 270
      [2226] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2227 [2227, 2027, 1879]) 2227 [2227, 2027,
      1879] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 271 [2227]) 271
      [2227] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1890 [270, 271]) 1890 [270,
      271] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2228 [2228, 2028, 1880]) 2228 [2228, 2028,
      1880] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2844_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 272 [2228]) 272
      [2228] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2229 [2229, 2028, 1881]) 2229 [2229, 2028,
      1881] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 273 [2229]) 273
      [2229] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1891 [272, 273]) 1891 [272,
      273] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2844`: each piece's outcomes are no fault. -/
@[expose]
def r2844_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2844_facts0 V)) r2844_items0)
      ∧ (scalarCondition (scalarLookup (r2844_facts1 V)) r2844_items1)


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

/-! ## `r2869`: pcs 2869–2888 -/

@[expose]
def r2869_v2869 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2230, V 2029, V 1892])
@[expose]
def r2869_v2870 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2869 V])
@[expose]
def r2869_v2871 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2231, V 2029, V 1893])
@[expose]
def r2869_v2872 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2871 V])
@[expose]
def r2869_v2873 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2869_v2870 V, r2869_v2872 V])
@[expose]
def r2869_v2874 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2232, V 2030, V 1894])
@[expose]
def r2869_v2875 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2874 V])
@[expose]
def r2869_v2876 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2233, V 2030, V 1895])
@[expose]
def r2869_v2877 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2876 V])
@[expose]
def r2869_v2878 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2869_v2875 V, r2869_v2877 V])
@[expose]
def r2869_v2879 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2234, V 2029, V 1900])
@[expose]
def r2869_v2880 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2879 V])
@[expose]
def r2869_v2881 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2235, V 2029, V 1901])
@[expose]
def r2869_v2882 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2881 V])
@[expose]
def r2869_v2883 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2869_v2880 V, r2869_v2882 V])
@[expose]
def r2869_v2884 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2236, V 2030, V 1902])
@[expose]
def r2869_v2885 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2884 V])
@[expose]
def r2869_v2886 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2237, V 2030, V 1903])
@[expose]
def r2869_v2887 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2869_v2886 V])
@[expose]
def r2869_v2888 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2869_v2885 V, r2869_v2887 V])

/-- The facts at pc 2869. -/
@[expose]
def r2869_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1892, V 1892),
  (1893, V 1893),
  (1894, V 1894),
  (1895, V 1895),
  (1900, V 1900),
  (1901, V 1901),
  (1902, V 1902),
  (1903, V 1903),
  (2029, V 2029),
  (2030, V 2030),
  (2230, V 2230),
  (2231, V 2231),
  (2232, V 2232),
  (2233, V 2233),
  (2234, V 2234),
  (2235, V 2235),
  (2236, V 2236),
  (2237, V 2237)
]

/-- The facts at pc 2885. -/
@[expose]
def r2869_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1903, V 1903),
  (1912, r2869_v2873 V),
  (1913, r2869_v2878 V),
  (1914, r2869_v2883 V),
  (2030, V 2030),
  (2230, r2869_v2869 V),
  (2231, r2869_v2871 V),
  (2232, r2869_v2874 V),
  (2233, r2869_v2876 V),
  (2234, r2869_v2879 V),
  (2235, r2869_v2881 V),
  (2236, r2869_v2884 V),
  (2237, V 2237)
]

/-- The facts at pc 2889. -/
@[expose]
def r2869_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1912, r2869_v2873 V),
  (1913, r2869_v2878 V),
  (1914, r2869_v2883 V),
  (1915, r2869_v2888 V),
  (2230, r2869_v2869 V),
  (2231, r2869_v2871 V),
  (2232, r2869_v2874 V),
  (2233, r2869_v2876 V),
  (2234, r2869_v2879 V),
  (2235, r2869_v2881 V),
  (2236, r2869_v2884 V),
  (2237, r2869_v2886 V)
]

@[expose]
def r2869_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2230 [2230, 2029, 1892]) 2230 [2230, 2029,
      1892] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 274 [2230]) 274
      [2230] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2231 [2231, 2029, 1893]) 2231 [2231, 2029,
      1893] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 275 [2231]) 275
      [2231] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1912 [274, 275]) 1912 [274,
      275] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2232 [2232, 2030, 1894]) 2232 [2232, 2030,
      1894] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 276 [2232]) 276
      [2232] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2233 [2233, 2030, 1895]) 2233 [2233, 2030,
      1895] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 277 [2233]) 277
      [2233] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1913 [276, 277]) 1913 [276,
      277] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2234 [2234, 2029, 1900]) 2234 [2234, 2029,
      1900] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 278 [2234]) 278
      [2234] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2235 [2235, 2029, 1901]) 2235 [2235, 2029,
      1901] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 279 [2235]) 279
      [2235] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1914 [278, 279]) 1914 [278,
      279] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2236 [2236, 2030, 1902]) 2236 [2236, 2030,
      1902] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2869_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 280 [2236]) 280
      [2236] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2237 [2237, 2030, 1903]) 2237 [2237, 2030,
      1903] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 281 [2237]) 281
      [2237] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1915 [280, 281]) 1915 [280,
      281] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2869`: each piece's outcomes are no fault. -/
@[expose]
def r2869_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2869_facts0 V)) r2869_items0)
      ∧ (scalarCondition (scalarLookup (r2869_facts1 V)) r2869_items1)

/-! ## `r2890`: pcs 2890–2909 -/

@[expose]
def r2890_v2890 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2238, V 2029, V 1904])
@[expose]
def r2890_v2891 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2890 V])
@[expose]
def r2890_v2892 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2239, V 2029, V 1905])
@[expose]
def r2890_v2893 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2892 V])
@[expose]
def r2890_v2894 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2890_v2891 V, r2890_v2893 V])
@[expose]
def r2890_v2895 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2240, V 2030, V 1906])
@[expose]
def r2890_v2896 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2895 V])
@[expose]
def r2890_v2897 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2241, V 2030, V 1907])
@[expose]
def r2890_v2898 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2897 V])
@[expose]
def r2890_v2899 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2890_v2896 V, r2890_v2898 V])
@[expose]
def r2890_v2900 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2242, V 2029, V 1908])
@[expose]
def r2890_v2901 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2900 V])
@[expose]
def r2890_v2902 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2243, V 2029, V 1909])
@[expose]
def r2890_v2903 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2902 V])
@[expose]
def r2890_v2904 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2890_v2901 V, r2890_v2903 V])
@[expose]
def r2890_v2905 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2244, V 2030, V 1910])
@[expose]
def r2890_v2906 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2905 V])
@[expose]
def r2890_v2907 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2245, V 2030, V 1911])
@[expose]
def r2890_v2908 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2890_v2907 V])
@[expose]
def r2890_v2909 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2890_v2906 V, r2890_v2908 V])

/-- The facts at pc 2890. -/
@[expose]
def r2890_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1904, V 1904),
  (1905, V 1905),
  (1906, V 1906),
  (1907, V 1907),
  (1908, V 1908),
  (1909, V 1909),
  (1910, V 1910),
  (1911, V 1911),
  (2029, V 2029),
  (2030, V 2030),
  (2238, V 2238),
  (2239, V 2239),
  (2240, V 2240),
  (2241, V 2241),
  (2242, V 2242),
  (2243, V 2243),
  (2244, V 2244),
  (2245, V 2245)
]

/-- The facts at pc 2906. -/
@[expose]
def r2890_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1911, V 1911),
  (1917, r2890_v2894 V),
  (1918, r2890_v2899 V),
  (1919, r2890_v2904 V),
  (2030, V 2030),
  (2238, r2890_v2890 V),
  (2239, r2890_v2892 V),
  (2240, r2890_v2895 V),
  (2241, r2890_v2897 V),
  (2242, r2890_v2900 V),
  (2243, r2890_v2902 V),
  (2244, r2890_v2905 V),
  (2245, V 2245)
]

/-- The facts at pc 2910. -/
@[expose]
def r2890_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1917, r2890_v2894 V),
  (1918, r2890_v2899 V),
  (1919, r2890_v2904 V),
  (1920, r2890_v2909 V),
  (2238, r2890_v2890 V),
  (2239, r2890_v2892 V),
  (2240, r2890_v2895 V),
  (2241, r2890_v2897 V),
  (2242, r2890_v2900 V),
  (2243, r2890_v2902 V),
  (2244, r2890_v2905 V),
  (2245, r2890_v2907 V)
]

@[expose]
def r2890_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2238 [2238, 2029, 1904]) 2238 [2238, 2029,
      1904] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 282 [2238]) 282
      [2238] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2239 [2239, 2029, 1905]) 2239 [2239, 2029,
      1905] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 283 [2239]) 283
      [2239] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1917 [282, 283]) 1917 [282,
      283] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2240 [2240, 2030, 1906]) 2240 [2240, 2030,
      1906] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 284 [2240]) 284
      [2240] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2241 [2241, 2030, 1907]) 2241 [2241, 2030,
      1907] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 285 [2241]) 285
      [2241] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1918 [284, 285]) 1918 [284,
      285] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2242 [2242, 2029, 1908]) 2242 [2242, 2029,
      1908] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 286 [2242]) 286
      [2242] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2243 [2243, 2029, 1909]) 2243 [2243, 2029,
      1909] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 287 [2243]) 287
      [2243] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1919 [286, 287]) 1919 [286,
      287] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2244 [2244, 2030, 1910]) 2244 [2244, 2030,
      1910] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2890_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 288 [2244]) 288
      [2244] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2245 [2245, 2030, 1911]) 2245 [2245, 2030,
      1911] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 289 [2245]) 289
      [2245] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1920 [288, 289]) 1920 [288,
      289] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2890`: each piece's outcomes are no fault. -/
@[expose]
def r2890_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2890_facts0 V)) r2890_items0)
      ∧ (scalarCondition (scalarLookup (r2890_facts1 V)) r2890_items1)

/-! ## `r3021`: pcs 3021–3024 -/

@[expose]
def r3021_v3021_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1129)).1
@[expose]
def r3021_v3021_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1129)).2
@[expose]
def r3021_v3022_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1128)).1
@[expose]
def r3021_v3022_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1128)).2
@[expose]
def r3021_v3023_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1127)).1
@[expose]
def r3021_v3023_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1127)).2
@[expose]
def r3021_v3024_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1126)).1
@[expose]
def r3021_v3024_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1126)).2

/-- The facts at pc 3021. -/
@[expose]
def r3021_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1126, V 1126),
  (1127, V 1127),
  (1128, V 1128),
  (1129, V 1129)
]

/-- The facts at pc 3022. -/
@[expose]
def r3021_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (106, r3021_v3021_0 V),
  (107, r3021_v3021_1 V),
  (1126, V 1126),
  (1127, V 1127),
  (1128, V 1128)
]

/-- The facts at pc 3023. -/
@[expose]
def r3021_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (106, r3021_v3021_0 V),
  (107, r3021_v3021_1 V),
  (108, r3021_v3022_0 V),
  (109, r3021_v3022_1 V),
  (1126, V 1126),
  (1127, V 1127)
]

/-- The facts at pc 3024. -/
@[expose]
def r3021_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (106, r3021_v3021_0 V),
  (107, r3021_v3021_1 V),
  (108, r3021_v3022_0 V),
  (109, r3021_v3022_1 V),
  (110, r3021_v3023_0 V),
  (111, r3021_v3023_1 V),
  (1126, V 1126)
]

/-- The facts at pc 3025. -/
@[expose]
def r3021_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (106, r3021_v3021_0 V),
  (107, r3021_v3021_1 V),
  (108, r3021_v3022_0 V),
  (109, r3021_v3022_1 V),
  (110, r3021_v3023_0 V),
  (111, r3021_v3023_1 V),
  (112, r3021_v3024_0 V),
  (113, r3021_v3024_1 V)
]

/-- The condition of `r3021`: each piece's outcomes are no fault. -/
@[expose]
def r3021_cond (V : Nat → Value) : Prop :=
  (((∃ x, unpackE 32 (scalarLookup (r3021_facts0 V) 1129) = .ok x) ∧ (∃ x, unpackE 32
          (scalarLookup (r3021_facts1 V) 1128) = .ok x)) ∧ (∃ x, unpackE 32
        (scalarLookup (r3021_facts2 V) 1127) = .ok x)) ∧
      (∃ x, unpackE 32 (scalarLookup (r3021_facts3 V) 1126)
      = .ok x)


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

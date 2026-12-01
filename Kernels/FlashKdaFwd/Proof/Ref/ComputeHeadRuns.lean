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

/-! # ComputeHead scalar run conditions and values -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

/-! ## `r554`: pcs 554–554 -/

@[expose]
def r554_v554 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 568])

/-- The facts at pc 554. -/
@[expose]
def r554_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (568, V 568)
]

/-- The facts at pc 555. -/
@[expose]
def r554_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (102, r554_v554 V)
]

@[expose]
def r554_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 102 [568]) 102
      [568] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

/-- The condition of `r554`: each piece's outcomes are no fault. -/
@[expose]
def r554_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r554_facts0 V)) r554_items0

/-! ## `r571`: pcs 571–571 -/

@[expose]
def r571_v571 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 569])

/-- The facts at pc 571. -/
@[expose]
def r571_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (569, V 569)
]

/-- The facts at pc 572. -/
@[expose]
def r571_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (103, r571_v571 V)
]

@[expose]
def r571_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 103 [569]) 103
      [569] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

/-- The condition of `r571`: each piece's outcomes are no fault. -/
@[expose]
def r571_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r571_facts0 V)) r571_items0

/-! ## `r594`: pcs 594–594 -/

@[expose]
def r594_v594 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 570])

/-- The facts at pc 594. -/
@[expose]
def r594_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (570, V 570)
]

/-- The facts at pc 595. -/
@[expose]
def r594_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (104, r594_v594 V)
]

@[expose]
def r594_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 104 [570]) 104
      [570] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

/-- The condition of `r594`: each piece's outcomes are no fault. -/
@[expose]
def r594_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r594_facts0 V)) r594_items0

/-! ## `r611`: pcs 611–611 -/

@[expose]
def r611_v611 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 571])

/-- The facts at pc 611. -/
@[expose]
def r611_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (571, V 571)
]

/-- The facts at pc 612. -/
@[expose]
def r611_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (105, r611_v611 V)
]

@[expose]
def r611_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 105 [571]) 105
      [571] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

/-- The condition of `r611`: each piece's outcomes are no fault. -/
@[expose]
def r611_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r611_facts0 V)) r611_items0

/-! ## `r2316`: pcs 2316–2320 -/

@[expose]
def r2316_v2316 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [V 1949])
@[expose]
def r2316_v2317 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.mulKE 3216550459 [r2316_v2316 V])
@[expose]
def r2316_v2318 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (r2316_v2317 V))
@[expose]
def r2316_v2319 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.addKE 1065353216 [r2316_v2318 V])
@[expose]
def r2316_v2320 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.rcpFE [r2316_v2319 V])

/-- The facts at pc 2316. -/
@[expose]
def r2316_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1949, V 1949)
]

/-- The facts at pc 2321. -/
@[expose]
def r2316_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1952, r2316_v2320 V)
]

@[expose]
def r2316_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1950 [1949]) 1950 [1949]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.mulKOp 3216550459 1564 [1950]) 1564 [1950]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.mulKE 3216550459),
  .ex2 true 1563 1564,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.addKOp 1065353216 1951 [1563]) 1951 [1563]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.addKE 1065353216),
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.rcpOp 1952 [1951]) 1952
      [1951] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.rcpFE
]

/-- The condition of `r2316`: each piece's outcomes are no fault. -/
@[expose]
def r2316_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r2316_facts0 V)) r2316_items0

/-! ## `r2322`: pcs 2322–2374 -/

@[expose]
def r2322_v2322 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [V 1953])
@[expose]
def r2322_v2323 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.mulKE 3216550459 [r2322_v2322 V])
@[expose]
def r2322_v2324 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (r2322_v2323 V))
@[expose]
def r2322_v2325 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.addKE 1065353216 [r2322_v2324 V])
@[expose]
def r2322_v2326 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.rcpFE [r2322_v2325 V])
@[expose]
def r2322_v2327_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1552)).1
@[expose]
def r2322_v2327_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1552)).2
@[expose]
def r2322_v2328 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2327_0 V])
@[expose]
def r2322_v2329 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2328 V])
@[expose]
def r2322_v2330 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2329 V) (V 1488))
@[expose]
def r2322_v2331 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2322_v2330 V))
@[expose]
def r2322_v2332 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2331 V])
@[expose]
def r2322_v2333_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1553)).1
@[expose]
def r2322_v2333_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1553)).2
@[expose]
def r2322_v2334 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2333_0 V])
@[expose]
def r2322_v2335 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2334 V])
@[expose]
def r2322_v2336 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2335 V) (V 1490))
@[expose]
def r2322_v2337 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (r2322_v2326 V) (r2322_v2336 V))
@[expose]
def r2322_v2338 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2337 V])
@[expose]
def r2322_v2339_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1554)).1
@[expose]
def r2322_v2339_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1554)).2
@[expose]
def r2322_v2340 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2339_0 V])
@[expose]
def r2322_v2341 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2340 V])
@[expose]
def r2322_v2342 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2341 V) (V 1502))
@[expose]
def r2322_v2343 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2322_v2342 V))
@[expose]
def r2322_v2344 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2343 V])
@[expose]
def r2322_v2345_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1555)).1
@[expose]
def r2322_v2345_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1555)).2
@[expose]
def r2322_v2346 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2345_0 V])
@[expose]
def r2322_v2347 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2346 V])
@[expose]
def r2322_v2348 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2347 V) (V 1504))
@[expose]
def r2322_v2349 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (r2322_v2326 V) (r2322_v2348 V))
@[expose]
def r2322_v2350 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2349 V])
@[expose]
def r2322_v2351 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2327_1 V])
@[expose]
def r2322_v2352 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2351 V])
@[expose]
def r2322_v2353 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2352 V) (V 1489))
@[expose]
def r2322_v2354 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2322_v2353 V))
@[expose]
def r2322_v2355 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2354 V])
@[expose]
def r2322_v2356 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2322_v2332 V, r2322_v2355 V])
@[expose]
def r2322_v2357 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2333_1 V])
@[expose]
def r2322_v2358 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2357 V])
@[expose]
def r2322_v2359 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2358 V) (V 1491))
@[expose]
def r2322_v2360 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (r2322_v2326 V) (r2322_v2359 V))
@[expose]
def r2322_v2361 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2360 V])
@[expose]
def r2322_v2362 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2322_v2338 V, r2322_v2361 V])
@[expose]
def r2322_v2363 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2339_1 V])
@[expose]
def r2322_v2364 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2363 V])
@[expose]
def r2322_v2365 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2364 V) (V 1503))
@[expose]
def r2322_v2366 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2322_v2365 V))
@[expose]
def r2322_v2367 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2366 V])
@[expose]
def r2322_v2368 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2322_v2344 V, r2322_v2367 V])
@[expose]
def r2322_v2369 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2322_v2345_1 V])
@[expose]
def r2322_v2370 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2322_v2369 V])
@[expose]
def r2322_v2371 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2322_v2370 V) (V 1505))
@[expose]
def r2322_v2372 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (r2322_v2326 V) (r2322_v2371 V))
@[expose]
def r2322_v2373 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2322_v2372 V])
@[expose]
def r2322_v2374 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2322_v2350 V, r2322_v2373 V])

/-- The facts at pc 2322. -/
@[expose]
def r2322_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1488, V 1488),
  (1489, V 1489),
  (1490, V 1490),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1552, V 1552),
  (1553, V 1553),
  (1554, V 1554),
  (1555, V 1555),
  (1952, V 1952),
  (1953, V 1953)
]

/-- The facts at pc 2327. -/
@[expose]
def r2322_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1488, V 1488),
  (1489, V 1489),
  (1490, V 1490),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1552, V 1552),
  (1553, V 1553),
  (1554, V 1554),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2328. -/
@[expose]
def r2322_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (290, r2322_v2327_0 V),
  (291, r2322_v2327_1 V),
  (1488, V 1488),
  (1489, V 1489),
  (1490, V 1490),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1553, V 1553),
  (1554, V 1554),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2333. -/
@[expose]
def r2322_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (114, r2322_v2332 V),
  (291, r2322_v2327_1 V),
  (1489, V 1489),
  (1490, V 1490),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1553, V 1553),
  (1554, V 1554),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2334. -/
@[expose]
def r2322_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (114, r2322_v2332 V),
  (291, r2322_v2327_1 V),
  (292, r2322_v2333_0 V),
  (293, r2322_v2333_1 V),
  (1489, V 1489),
  (1490, V 1490),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1554, V 1554),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2339. -/
@[expose]
def r2322_facts5 (V : Nat → Value) : List (Nat × Value) := [
  (114, r2322_v2332 V),
  (115, r2322_v2338 V),
  (291, r2322_v2327_1 V),
  (293, r2322_v2333_1 V),
  (1489, V 1489),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1554, V 1554),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2340. -/
@[expose]
def r2322_facts6 (V : Nat → Value) : List (Nat × Value) := [
  (114, r2322_v2332 V),
  (115, r2322_v2338 V),
  (291, r2322_v2327_1 V),
  (293, r2322_v2333_1 V),
  (294, r2322_v2339_0 V),
  (295, r2322_v2339_1 V),
  (1489, V 1489),
  (1491, V 1491),
  (1502, V 1502),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2345. -/
@[expose]
def r2322_facts7 (V : Nat → Value) : List (Nat × Value) := [
  (114, r2322_v2332 V),
  (115, r2322_v2338 V),
  (116, r2322_v2344 V),
  (291, r2322_v2327_1 V),
  (293, r2322_v2333_1 V),
  (295, r2322_v2339_1 V),
  (1489, V 1489),
  (1491, V 1491),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1555, V 1555),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2346. -/
@[expose]
def r2322_facts8 (V : Nat → Value) : List (Nat × Value) := [
  (114, r2322_v2332 V),
  (115, r2322_v2338 V),
  (116, r2322_v2344 V),
  (291, r2322_v2327_1 V),
  (293, r2322_v2333_1 V),
  (295, r2322_v2339_1 V),
  (296, r2322_v2345_0 V),
  (297, r2322_v2345_1 V),
  (1489, V 1489),
  (1491, V 1491),
  (1503, V 1503),
  (1504, V 1504),
  (1505, V 1505),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2362. -/
@[expose]
def r2322_facts9 (V : Nat → Value) : List (Nat × Value) := [
  (115, r2322_v2338 V),
  (116, r2322_v2344 V),
  (117, r2322_v2350 V),
  (119, r2322_v2361 V),
  (295, r2322_v2339_1 V),
  (297, r2322_v2345_1 V),
  (1503, V 1503),
  (1505, V 1505),
  (1575, r2322_v2356 V),
  (1952, V 1952),
  (1956, r2322_v2326 V)
]

/-- The facts at pc 2375. -/
@[expose]
def r2322_facts10 (V : Nat → Value) : List (Nat × Value) := [
  (1575, r2322_v2356 V),
  (1576, r2322_v2362 V),
  (1577, r2322_v2368 V),
  (1578, r2322_v2374 V),
  (1956, r2322_v2326 V)
]

@[expose]
def r2322_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1954 [1953]) 1954 [1953]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.mulKOp 3216550459 1566 [1954]) 1566 [1954]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.mulKE 3216550459),
  .ex2 true 1565 1566,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.addKOp 1065353216 1955 [1565]) 1955 [1565]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.addKE 1065353216),
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.rcpOp 1956 [1955]) 1956
      [1955] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.rcpFE
]

@[expose]
def r2322_items2 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1957 [290]) 1957
      [290] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1958 [1957]) 1958 [1957]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1959 1958 1488,
  .mul true 1567 1952 1959,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 114 [1567]) 114
      [1567] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2322_items4 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1960 [292]) 1960
      [292] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1961 [1960]) 1961 [1960]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1962 1961 1490,
  .mul true 1568 1956 1962,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 115 [1568]) 115
      [1568] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2322_items6 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1963 [294]) 1963
      [294] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1964 [1963]) 1964 [1963]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1965 1964 1502,
  .mul true 1569 1952 1965,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 116 [1569]) 116
      [1569] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2322_items8 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1966 [296]) 1966
      [296] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1967 [1966]) 1967 [1966]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1968 1967 1504,
  .mul true 1570 1956 1968,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 117 [1570]) 117
      [1570] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1969 [291]) 1969
      [291] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1970 [1969]) 1970 [1969]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1971 1970 1489,
  .mul true 1571 1952 1971,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 118 [1571]) 118
      [1571] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1575 [114, 118]) 1575 [114,
      118] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1972 [293]) 1972
      [293] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1973 [1972]) 1973 [1972]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1974 1973 1491,
  .mul true 1572 1956 1974,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 119 [1572]) 119
      [1572] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2322_items9 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1576 [115, 119]) 1576 [115,
      119] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1975 [295]) 1975
      [295] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1976 [1975]) 1976 [1975]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1977 1976 1503,
  .mul true 1573 1952 1977,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 120 [1573]) 120
      [1573] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1577 [116, 120]) 1577 [116,
      120] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1978 [297]) 1978
      [297] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1979 [1978]) 1979 [1978]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1980 1979 1505,
  .mul true 1574 1956 1980,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 121 [1574]) 121
      [1574] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1578 [117, 121]) 1578 [117,
      121] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2322`: each piece's outcomes are no fault. -/
@[expose]
def r2322_cond (V : Nat → Value) : Prop :=
  (((((((((scalarCondition (scalarLookup (r2322_facts0 V)) r2322_items0) ∧ (∃ x, unpackE 32
                      (scalarLookup (r2322_facts1 V) 1552) = .ok x)) ∧
                  (scalarCondition (scalarLookup (r2322_facts2 V)) r2322_items2)) ∧
            (∃ x, unpackE 32
                  (scalarLookup (r2322_facts3 V) 1553) = .ok x)) ∧
              (scalarCondition (scalarLookup (r2322_facts4 V)) r2322_items4)) ∧ (∃ x, unpackE 32
              (scalarLookup (r2322_facts5 V) 1554) = .ok x)) ∧
          (scalarCondition (scalarLookup (r2322_facts6 V)) r2322_items6)) ∧ (∃ x, unpackE 32
          (scalarLookup (r2322_facts7 V) 1555) = .ok x)) ∧
      (scalarCondition (scalarLookup (r2322_facts8 V)) r2322_items8)) ∧
      (scalarCondition (scalarLookup (r2322_facts9 V)) r2322_items9)


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
open PTX PTX.Flow PTX.Proof PTX.Assumption

noncomputable section

set_option maxRecDepth 4096

/-! ## `r2381`: pcs 2381–2440 -/

@[expose]
def r2381_v2381 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1587])
@[expose]
def r2381_v2382 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1588])
@[expose]
def r2381_v2383 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2381 V, r2381_v2382 V])
@[expose]
def r2381_v2384 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1589])
@[expose]
def r2381_v2385 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1590])
@[expose]
def r2381_v2386 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2384 V, r2381_v2385 V])
@[expose]
def r2381_v2387 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1591])
@[expose]
def r2381_v2388 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1592])
@[expose]
def r2381_v2389 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2387 V, r2381_v2388 V])
@[expose]
def r2381_v2390 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1593])
@[expose]
def r2381_v2391 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1594])
@[expose]
def r2381_v2392 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2390 V, r2381_v2391 V])
@[expose]
def r2381_v2393_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1557)).1
@[expose]
def r2381_v2393_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1557)).2
@[expose]
def r2381_v2394 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2393_0 V])
@[expose]
def r2381_v2395 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2394 V])
@[expose]
def r2381_v2396 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2395 V) (V 1524))
@[expose]
def r2381_v2397 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2381_v2396 V))
@[expose]
def r2381_v2398 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2397 V])
@[expose]
def r2381_v2399_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1558)).1
@[expose]
def r2381_v2399_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1558)).2
@[expose]
def r2381_v2400 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2399_0 V])
@[expose]
def r2381_v2401 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2400 V])
@[expose]
def r2381_v2402 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2401 V) (V 1526))
@[expose]
def r2381_v2403 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1956) (r2381_v2402 V))
@[expose]
def r2381_v2404 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2403 V])
@[expose]
def r2381_v2405_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1559)).1
@[expose]
def r2381_v2405_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1559)).2
@[expose]
def r2381_v2406 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2405_0 V])
@[expose]
def r2381_v2407 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2406 V])
@[expose]
def r2381_v2408 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2407 V) (V 1534))
@[expose]
def r2381_v2409 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2381_v2408 V))
@[expose]
def r2381_v2410 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2409 V])
@[expose]
def r2381_v2411_0 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1560)).1
@[expose]
def r2381_v2411_1 (V : Nat → Value) : Value :=
  (splitValue 32 (V 1560)).2
@[expose]
def r2381_v2412 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2411_0 V])
@[expose]
def r2381_v2413 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2412 V])
@[expose]
def r2381_v2414 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2413 V) (V 1536))
@[expose]
def r2381_v2415 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1956) (r2381_v2414 V))
@[expose]
def r2381_v2416 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2415 V])
@[expose]
def r2381_v2417 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2393_1 V])
@[expose]
def r2381_v2418 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2417 V])
@[expose]
def r2381_v2419 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2418 V) (V 1525))
@[expose]
def r2381_v2420 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2381_v2419 V))
@[expose]
def r2381_v2421 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2420 V])
@[expose]
def r2381_v2422 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2398 V, r2381_v2421 V])
@[expose]
def r2381_v2423 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2399_1 V])
@[expose]
def r2381_v2424 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2423 V])
@[expose]
def r2381_v2425 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2424 V) (V 1527))
@[expose]
def r2381_v2426 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1956) (r2381_v2425 V))
@[expose]
def r2381_v2427 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2426 V])
@[expose]
def r2381_v2428 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2404 V, r2381_v2427 V])
@[expose]
def r2381_v2429 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2405_1 V])
@[expose]
def r2381_v2430 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2429 V])
@[expose]
def r2381_v2431 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2430 V) (V 1535))
@[expose]
def r2381_v2432 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1952) (r2381_v2431 V))
@[expose]
def r2381_v2433 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2432 V])
@[expose]
def r2381_v2434 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2410 V, r2381_v2433 V])
@[expose]
def r2381_v2435 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E [r2381_v2411_1 V])
@[expose]
def r2381_v2436 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16 [r2381_v2435 V])
@[expose]
def r2381_v2437 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (r2381_v2436 V) (V 1537))
@[expose]
def r2381_v2438 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (mulE true (V 1956) (r2381_v2437 V))
@[expose]
def r2381_v2439 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2381_v2438 V])
@[expose]
def r2381_v2440 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2381_v2416 V, r2381_v2439 V])

/-- The facts at pc 2381. -/
@[expose]
def r2381_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1524, V 1524),
  (1525, V 1525),
  (1526, V 1526),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1557, V 1557),
  (1558, V 1558),
  (1559, V 1559),
  (1560, V 1560),
  (1587, V 1587),
  (1588, V 1588),
  (1589, V 1589),
  (1590, V 1590),
  (1591, V 1591),
  (1592, V 1592),
  (1593, V 1593),
  (1594, V 1594),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2393. -/
@[expose]
def r2381_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1524, V 1524),
  (1525, V 1525),
  (1526, V 1526),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1557, V 1557),
  (1558, V 1558),
  (1559, V 1559),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2394. -/
@[expose]
def r2381_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (298, r2381_v2393_0 V),
  (299, r2381_v2393_1 V),
  (1524, V 1524),
  (1525, V 1525),
  (1526, V 1526),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1558, V 1558),
  (1559, V 1559),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2399. -/
@[expose]
def r2381_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (130, r2381_v2398 V),
  (299, r2381_v2393_1 V),
  (1525, V 1525),
  (1526, V 1526),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1558, V 1558),
  (1559, V 1559),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2400. -/
@[expose]
def r2381_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (130, r2381_v2398 V),
  (299, r2381_v2393_1 V),
  (300, r2381_v2399_0 V),
  (301, r2381_v2399_1 V),
  (1525, V 1525),
  (1526, V 1526),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1559, V 1559),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2405. -/
@[expose]
def r2381_facts5 (V : Nat → Value) : List (Nat × Value) := [
  (130, r2381_v2398 V),
  (131, r2381_v2404 V),
  (299, r2381_v2393_1 V),
  (301, r2381_v2399_1 V),
  (1525, V 1525),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1559, V 1559),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2406. -/
@[expose]
def r2381_facts6 (V : Nat → Value) : List (Nat × Value) := [
  (130, r2381_v2398 V),
  (131, r2381_v2404 V),
  (299, r2381_v2393_1 V),
  (301, r2381_v2399_1 V),
  (302, r2381_v2405_0 V),
  (303, r2381_v2405_1 V),
  (1525, V 1525),
  (1527, V 1527),
  (1534, V 1534),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2411. -/
@[expose]
def r2381_facts7 (V : Nat → Value) : List (Nat × Value) := [
  (130, r2381_v2398 V),
  (131, r2381_v2404 V),
  (132, r2381_v2410 V),
  (299, r2381_v2393_1 V),
  (301, r2381_v2399_1 V),
  (303, r2381_v2405_1 V),
  (1525, V 1525),
  (1527, V 1527),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1560, V 1560),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2412. -/
@[expose]
def r2381_facts8 (V : Nat → Value) : List (Nat × Value) := [
  (130, r2381_v2398 V),
  (131, r2381_v2404 V),
  (132, r2381_v2410 V),
  (299, r2381_v2393_1 V),
  (301, r2381_v2399_1 V),
  (303, r2381_v2405_1 V),
  (304, r2381_v2411_0 V),
  (305, r2381_v2411_1 V),
  (1525, V 1525),
  (1527, V 1527),
  (1535, V 1535),
  (1536, V 1536),
  (1537, V 1537),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2428. -/
@[expose]
def r2381_facts9 (V : Nat → Value) : List (Nat × Value) := [
  (131, r2381_v2404 V),
  (132, r2381_v2410 V),
  (133, r2381_v2416 V),
  (135, r2381_v2427 V),
  (303, r2381_v2405_1 V),
  (305, r2381_v2411_1 V),
  (1535, V 1535),
  (1537, V 1537),
  (1603, r2381_v2422 V),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V),
  (1952, V 1952),
  (1956, V 1956)
]

/-- The facts at pc 2441. -/
@[expose]
def r2381_facts10 (V : Nat → Value) : List (Nat × Value) := [
  (1603, r2381_v2422 V),
  (1604, r2381_v2428 V),
  (1605, r2381_v2434 V),
  (1606, r2381_v2440 V),
  (1620, r2381_v2383 V),
  (1621, r2381_v2386 V),
  (1622, r2381_v2389 V),
  (1623, r2381_v2392 V)
]

@[expose]
def r2381_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 122 [1587]) 122
      [1587] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 123 [1588]) 123
      [1588] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1620 [122, 123]) 1620 [122,
      123] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 124 [1589]) 124
      [1589] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 125 [1590]) 125
      [1590] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1621 [124, 125]) 1621 [124,
      125] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 126 [1591]) 126
      [1591] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 127 [1592]) 127
      [1592] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1622 [126, 127]) 1622 [126,
      127] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 128 [1593]) 128
      [1593] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 129 [1594]) 129
      [1594] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1623 [128, 129]) 1623 [128,
      129] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

@[expose]
def r2381_items2 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1981 [298]) 1981
      [298] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1982 [1981]) 1982 [1981]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1983 1982 1524,
  .mul true 1595 1952 1983,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 130 [1595]) 130
      [1595] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2381_items4 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1984 [300]) 1984
      [300] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1985 [1984]) 1985 [1984]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1986 1985 1526,
  .mul true 1596 1956 1986,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 131 [1596]) 131
      [1596] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2381_items6 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1987 [302]) 1987
      [302] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1988 [1987]) 1988 [1987]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1989 1988 1534,
  .mul true 1597 1952 1989,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 132 [1597]) 132
      [1597] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2381_items8 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1990 [304]) 1990
      [304] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1991 [1990]) 1991 [1990]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1992 1991 1536,
  .mul true 1598 1956 1992,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 133 [1598]) 133
      [1598] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1993 [299]) 1993
      [299] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1994 [1993]) 1994 [1993]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1995 1994 1525,
  .mul true 1599 1952 1995,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 134 [1599]) 134
      [1599] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1603 [130, 134]) 1603 [130,
      134] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1996 [301]) 1996
      [301] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 1997 [1996]) 1997 [1996]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 1998 1997 1527,
  .mul true 1600 1956 1998,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 135 [1600]) 135
      [1600] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE
]

@[expose]
def r2381_items9 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1604 [131, 135]) 1604 [131,
      135] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 1999 [303]) 1999
      [303] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 2000 [1999]) 2000 [1999]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 2001 2000 1535,
  .mul true 1601 1952 2001,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 136 [1601]) 136
      [1601] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1605 [132, 136]) 1605 [132,
      136] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16Op 2002 [305]) 2002
      [305] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.zext16E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlOp 16 2003 [2002]) 2003 [2002]
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.shlKE 16),
  .sub true 2004 2003 1537,
  .mul true 1602 1956 2004,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 137 [1602]) 137
      [1602] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1606 [133, 137]) 1606 [133,
      137] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2381`: each piece's outcomes are no fault. -/
@[expose]
def r2381_cond (V : Nat → Value) : Prop :=
  (((((((((scalarCondition (scalarLookup (r2381_facts0 V)) r2381_items0) ∧ (∃ x, unpackE 32
                      (scalarLookup (r2381_facts1 V) 1557) = .ok x)) ∧
                  (scalarCondition (scalarLookup (r2381_facts2 V)) r2381_items2)) ∧
            (∃ x, unpackE 32
                  (scalarLookup (r2381_facts3 V) 1558) = .ok x)) ∧
              (scalarCondition (scalarLookup (r2381_facts4 V)) r2381_items4)) ∧ (∃ x, unpackE 32
              (scalarLookup (r2381_facts5 V) 1559) = .ok x)) ∧
          (scalarCondition (scalarLookup (r2381_facts6 V)) r2381_items6)) ∧ (∃ x, unpackE 32
          (scalarLookup (r2381_facts7 V) 1560) = .ok x)) ∧
      (scalarCondition (scalarLookup (r2381_facts8 V)) r2381_items8)) ∧
      (scalarCondition (scalarLookup (r2381_facts9 V)) r2381_items9)

/-! ## `r2447`: pcs 2447–2458 -/

@[expose]
def r2447_v2447 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1611])
@[expose]
def r2447_v2448 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1612])
@[expose]
def r2447_v2449 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2447_v2447 V, r2447_v2448 V])
@[expose]
def r2447_v2450 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1613])
@[expose]
def r2447_v2451 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1614])
@[expose]
def r2447_v2452 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2447_v2450 V, r2447_v2451 V])
@[expose]
def r2447_v2453 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1615])
@[expose]
def r2447_v2454 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1616])
@[expose]
def r2447_v2455 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2447_v2453 V, r2447_v2454 V])
@[expose]
def r2447_v2456 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1617])
@[expose]
def r2447_v2457 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1618])
@[expose]
def r2447_v2458 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2447_v2456 V, r2447_v2457 V])

/-- The facts at pc 2447. -/
@[expose]
def r2447_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1611, V 1611),
  (1612, V 1612),
  (1613, V 1613),
  (1614, V 1614),
  (1615, V 1615),
  (1616, V 1616),
  (1617, V 1617),
  (1618, V 1618)
]

/-- The facts at pc 2459. -/
@[expose]
def r2447_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1648, r2447_v2449 V),
  (1649, r2447_v2452 V),
  (1650, r2447_v2455 V),
  (1651, r2447_v2458 V)
]

@[expose]
def r2447_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 138 [1611]) 138
      [1611] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 139 [1612]) 139
      [1612] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1648 [138, 139]) 1648 [138,
      139] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 140 [1613]) 140
      [1613] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 141 [1614]) 141
      [1614] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1649 [140, 141]) 1649 [140,
      141] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 142 [1615]) 142
      [1615] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 143 [1616]) 143
      [1616] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1650 [142, 143]) 1650 [142,
      143] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 144 [1617]) 144
      [1617] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 145 [1618]) 145
      [1618] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1651 [144, 145]) 1651 [144,
      145] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2447`: each piece's outcomes are no fault. -/
@[expose]
def r2447_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r2447_facts0 V)) r2447_items0

/-! ## `r2467`: pcs 2467–2478 -/

@[expose]
def r2467_v2467 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1640])
@[expose]
def r2467_v2468 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1641])
@[expose]
def r2467_v2469 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2467_v2467 V, r2467_v2468 V])
@[expose]
def r2467_v2470 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1642])
@[expose]
def r2467_v2471 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1643])
@[expose]
def r2467_v2472 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2467_v2470 V, r2467_v2471 V])
@[expose]
def r2467_v2473 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1644])
@[expose]
def r2467_v2474 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1645])
@[expose]
def r2467_v2475 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2467_v2473 V, r2467_v2474 V])
@[expose]
def r2467_v2476 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1646])
@[expose]
def r2467_v2477 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1647])
@[expose]
def r2467_v2478 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2467_v2476 V, r2467_v2477 V])

/-- The facts at pc 2467. -/
@[expose]
def r2467_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1640, V 1640),
  (1641, V 1641),
  (1642, V 1642),
  (1643, V 1643),
  (1644, V 1644),
  (1645, V 1645),
  (1646, V 1646),
  (1647, V 1647)
]

/-- The facts at pc 2479. -/
@[expose]
def r2467_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1673, r2467_v2469 V),
  (1674, r2467_v2472 V),
  (1675, r2467_v2475 V),
  (1676, r2467_v2478 V)
]

@[expose]
def r2467_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 146 [1640]) 146
      [1640] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 147 [1641]) 147
      [1641] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1673 [146, 147]) 1673 [146,
      147] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 148 [1642]) 148
      [1642] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 149 [1643]) 149
      [1643] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1674 [148, 149]) 1674 [148,
      149] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 150 [1644]) 150
      [1644] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 151 [1645]) 151
      [1645] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1675 [150, 151]) 1675 [150,
      151] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 152 [1646]) 152
      [1646] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 153 [1647]) 153
      [1647] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1676 [152, 153]) 1676 [152,
      153] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2467`: each piece's outcomes are no fault. -/
@[expose]
def r2467_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r2467_facts0 V)) r2467_items0

/-! ## `r2485`: pcs 2485–2496 -/

@[expose]
def r2485_v2485 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1664])
@[expose]
def r2485_v2486 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1665])
@[expose]
def r2485_v2487 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2485_v2485 V, r2485_v2486 V])
@[expose]
def r2485_v2488 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1666])
@[expose]
def r2485_v2489 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1667])
@[expose]
def r2485_v2490 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2485_v2488 V, r2485_v2489 V])
@[expose]
def r2485_v2491 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1668])
@[expose]
def r2485_v2492 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1669])
@[expose]
def r2485_v2493 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2485_v2491 V, r2485_v2492 V])
@[expose]
def r2485_v2494 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1670])
@[expose]
def r2485_v2495 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [V 1671])
@[expose]
def r2485_v2496 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2485_v2494 V, r2485_v2495 V])

/-- The facts at pc 2485. -/
@[expose]
def r2485_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1664, V 1664),
  (1665, V 1665),
  (1666, V 1666),
  (1667, V 1667),
  (1668, V 1668),
  (1669, V 1669),
  (1670, V 1670),
  (1671, V 1671)
]

/-- The facts at pc 2497. -/
@[expose]
def r2485_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1678, r2485_v2487 V),
  (1679, r2485_v2490 V),
  (1680, r2485_v2493 V),
  (1681, r2485_v2496 V)
]

@[expose]
def r2485_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 154 [1664]) 154
      [1664] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 155 [1665]) 155
      [1665] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1678 [154, 155]) 1678 [154,
      155] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 156 [1666]) 156
      [1666] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 157 [1667]) 157
      [1667] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1679 [156, 157]) 1679 [156,
      157] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 158 [1668]) 158
      [1668] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 159 [1669]) 159
      [1669] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1680 [158, 159]) 1680 [158,
      159] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 160 [1670]) 160
      [1670] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 161 [1671]) 161
      [1671] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1681 [160, 161]) 1681 [160,
      161] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2485`: each piece's outcomes are no fault. -/
@[expose]
def r2485_cond (V : Nat → Value) : Prop :=
  scalarCondition (scalarLookup (r2485_facts0 V)) r2485_items0

/-! ## `r2523`: pcs 2523–2542 -/

@[expose]
def r2523_v2523 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2213, V 2015, V 1683])
@[expose]
def r2523_v2524 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2523 V])
@[expose]
def r2523_v2525 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2212, V 2015, V 1684])
@[expose]
def r2523_v2526 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2525 V])
@[expose]
def r2523_v2527 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2523_v2524 V, r2523_v2526 V])
@[expose]
def r2523_v2528 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2211, V 2016, V 1685])
@[expose]
def r2523_v2529 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2528 V])
@[expose]
def r2523_v2530 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2210, V 2016, V 1686])
@[expose]
def r2523_v2531 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2530 V])
@[expose]
def r2523_v2532 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2523_v2529 V, r2523_v2531 V])
@[expose]
def r2523_v2533 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2209, V 2015, V 1691])
@[expose]
def r2523_v2534 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2533 V])
@[expose]
def r2523_v2535 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2208, V 2015, V 1692])
@[expose]
def r2523_v2536 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2535 V])
@[expose]
def r2523_v2537 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2523_v2534 V, r2523_v2536 V])
@[expose]
def r2523_v2538 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2207, V 2016, V 1693])
@[expose]
def r2523_v2539 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2538 V])
@[expose]
def r2523_v2540 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2206, V 2016, V 1694])
@[expose]
def r2523_v2541 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2523_v2540 V])
@[expose]
def r2523_v2542 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2523_v2539 V, r2523_v2541 V])

/-- The facts at pc 2523. -/
@[expose]
def r2523_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1683, V 1683),
  (1684, V 1684),
  (1685, V 1685),
  (1686, V 1686),
  (1691, V 1691),
  (1692, V 1692),
  (1693, V 1693),
  (1694, V 1694),
  (2015, V 2015),
  (2016, V 2016),
  (2206, V 2206),
  (2207, V 2207),
  (2208, V 2208),
  (2209, V 2209),
  (2210, V 2210),
  (2211, V 2211),
  (2212, V 2212),
  (2213, V 2213)
]

/-- The facts at pc 2539. -/
@[expose]
def r2523_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1694, V 1694),
  (1704, r2523_v2527 V),
  (1705, r2523_v2532 V),
  (1706, r2523_v2537 V),
  (2016, V 2016),
  (2206, V 2206),
  (2207, r2523_v2538 V),
  (2208, r2523_v2535 V),
  (2209, r2523_v2533 V),
  (2210, r2523_v2530 V),
  (2211, r2523_v2528 V),
  (2212, r2523_v2525 V),
  (2213, r2523_v2523 V)
]

/-- The facts at pc 2543. -/
@[expose]
def r2523_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1704, r2523_v2527 V),
  (1705, r2523_v2532 V),
  (1706, r2523_v2537 V),
  (1707, r2523_v2542 V),
  (2206, r2523_v2540 V),
  (2207, r2523_v2538 V),
  (2208, r2523_v2535 V),
  (2209, r2523_v2533 V),
  (2210, r2523_v2530 V),
  (2211, r2523_v2528 V),
  (2212, r2523_v2525 V),
  (2213, r2523_v2523 V)
]

@[expose]
def r2523_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2213 [2213, 2015, 1683]) 2213 [2213, 2015,
      1683] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 162 [2213]) 162
      [2213] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2212 [2212, 2015, 1684]) 2212 [2212, 2015,
      1684] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 163 [2212]) 163
      [2212] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1704 [162, 163]) 1704 [162,
      163] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2211 [2211, 2016, 1685]) 2211 [2211, 2016,
      1685] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 164 [2211]) 164
      [2211] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2210 [2210, 2016, 1686]) 2210 [2210, 2016,
      1686] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 165 [2210]) 165
      [2210] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1705 [164, 165]) 1705 [164,
      165] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2209 [2209, 2015, 1691]) 2209 [2209, 2015,
      1691] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 166 [2209]) 166
      [2209] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2208 [2208, 2015, 1692]) 2208 [2208, 2015,
      1692] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 167 [2208]) 167
      [2208] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1706 [166, 167]) 1706 [166,
      167] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2207 [2207, 2016, 1693]) 2207 [2207, 2016,
      1693] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2523_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 168 [2207]) 168
      [2207] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2206 [2206, 2016, 1694]) 2206 [2206, 2016,
      1694] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 169 [2206]) 169
      [2206] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1707 [168, 169]) 1707 [168,
      169] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2523`: each piece's outcomes are no fault. -/
@[expose]
def r2523_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2523_facts0 V)) r2523_items0)
      ∧ (scalarCondition (scalarLookup (r2523_facts1 V)) r2523_items1)

/-! ## `r2544`: pcs 2544–2563 -/

@[expose]
def r2544_v2544 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2205, V 2015, V 1695])
@[expose]
def r2544_v2545 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2544 V])
@[expose]
def r2544_v2546 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2204, V 2015, V 1696])
@[expose]
def r2544_v2547 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2546 V])
@[expose]
def r2544_v2548 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2544_v2545 V, r2544_v2547 V])
@[expose]
def r2544_v2549 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2203, V 2016, V 1697])
@[expose]
def r2544_v2550 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2549 V])
@[expose]
def r2544_v2551 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2202, V 2016, V 1698])
@[expose]
def r2544_v2552 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2551 V])
@[expose]
def r2544_v2553 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2544_v2550 V, r2544_v2552 V])
@[expose]
def r2544_v2554 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2201, V 2015, V 1699])
@[expose]
def r2544_v2555 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2554 V])
@[expose]
def r2544_v2556 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2200, V 2015, V 1700])
@[expose]
def r2544_v2557 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2556 V])
@[expose]
def r2544_v2558 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2544_v2555 V, r2544_v2557 V])
@[expose]
def r2544_v2559 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2199, V 2016, V 1701])
@[expose]
def r2544_v2560 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2559 V])
@[expose]
def r2544_v2561 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE [V 2198, V 2016, V 1702])
@[expose]
def r2544_v2562 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE [r2544_v2561 V])
@[expose]
def r2544_v2563 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E [r2544_v2560 V, r2544_v2562 V])

/-- The facts at pc 2544. -/
@[expose]
def r2544_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1695, V 1695),
  (1696, V 1696),
  (1697, V 1697),
  (1698, V 1698),
  (1699, V 1699),
  (1700, V 1700),
  (1701, V 1701),
  (1702, V 1702),
  (2015, V 2015),
  (2016, V 2016),
  (2198, V 2198),
  (2199, V 2199),
  (2200, V 2200),
  (2201, V 2201),
  (2202, V 2202),
  (2203, V 2203),
  (2204, V 2204),
  (2205, V 2205)
]

/-- The facts at pc 2560. -/
@[expose]
def r2544_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1702, V 1702),
  (1708, r2544_v2548 V),
  (1709, r2544_v2553 V),
  (1710, r2544_v2558 V),
  (2016, V 2016),
  (2198, V 2198),
  (2199, r2544_v2559 V),
  (2200, r2544_v2556 V),
  (2201, r2544_v2554 V),
  (2202, r2544_v2551 V),
  (2203, r2544_v2549 V),
  (2204, r2544_v2546 V),
  (2205, r2544_v2544 V)
]

/-- The facts at pc 2564. -/
@[expose]
def r2544_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (1708, r2544_v2548 V),
  (1709, r2544_v2553 V),
  (1710, r2544_v2558 V),
  (1711, r2544_v2563 V),
  (2198, r2544_v2561 V),
  (2199, r2544_v2559 V),
  (2200, r2544_v2556 V),
  (2201, r2544_v2554 V),
  (2202, r2544_v2551 V),
  (2203, r2544_v2549 V),
  (2204, r2544_v2546 V),
  (2205, r2544_v2544 V)
]

@[expose]
def r2544_items0 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2205 [2205, 2015, 1695]) 2205 [2205, 2015,
      1695] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 170 [2205]) 170
      [2205] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2204 [2204, 2015, 1696]) 2204 [2204, 2015,
      1696] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 171 [2204]) 171
      [2204] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1708 [170, 171]) 1708 [170,
      171] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2203 [2203, 2016, 1697]) 2203 [2203, 2016,
      1697] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 172 [2203]) 172
      [2203] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2202 [2202, 2016, 1698]) 2202 [2202, 2016,
      1698] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 173 [2202]) 173
      [2202] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1709 [172, 173]) 1709 [172,
      173] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2201 [2201, 2015, 1699]) 2201 [2201, 2015,
      1699] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 174 [2201]) 174
      [2201] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2200 [2200, 2015, 1700]) 2200 [2200, 2015,
      1700] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 175 [2200]) 175
      [2200] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1710 [174, 175]) 1710 [174,
      175] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2199 [2199, 2016, 1701]) 2199 [2199, 2016,
      1701] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE
]

@[expose]
def r2544_items1 : List ScalarStep := [
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 176 [2199]) 176
      [2199] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaOp 2198 [2198, 2016, 1702]) 2198 [2198, 2016,
      1702] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.fmaE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowOp 177 [2198]) 177
      [2198] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.narrowE,
  .fn (PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32Op 1711 [176, 177]) 1711 [176,
      177] PTX.Kernels.FlashKdaFwd.Proof.Thread.Rules.pack32E
]

/-- The condition of `r2544`: each piece's outcomes are no fault. -/
@[expose]
def r2544_cond (V : Nat → Value) : Prop :=
  (scalarCondition (scalarLookup (r2544_facts0 V)) r2544_items0)
      ∧ (scalarCondition (scalarLookup (r2544_facts1 V)) r2544_items1)


end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

end
end
